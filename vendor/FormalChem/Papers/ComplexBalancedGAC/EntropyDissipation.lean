import Papers.ComplexBalancedGAC.BalancedFlux
import ChemPaperLib.Dynamics.Flow

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

def activity (c x : S → ℝ) (j : C) : ℝ :=
  monomial (N.complexVec j) x / monomial (N.complexVec j) c

theorem activity_pos {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    0 < activity N c x j := div_pos (monomial_pos _ hx) (monomial_pos _ hc)

theorem flux_scale (k : Rates R) {c : S → ℝ} (hc : IsPos c) (x : S → ℝ) (r : R) :
    flux N k x r = flux N k c r * activity N c x (N.source r) := by
  unfold flux activity
  field_simp [(monomial_pos (N.complexVec (N.source r)) hc).ne']

def phi (u v : ℝ) : ℝ := u * (Real.log u - Real.log v) - u + v

private theorem phi_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    0 < phi u v := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hv hu)
    (fun h => hne ((div_eq_one_iff_eq hu.ne').mp h).symm)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have h' := mul_lt_mul_of_pos_left h hu
  have hid : u * (v / u) = v := by field_simp
  unfold phi
  linarith only [h', hid]

theorem phi_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ phi u v := by
  by_cases h : u = v
  · simp [phi, h]
  · exact (phi_pos hu hv h).le

theorem phi_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : phi u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hn
    exact (phi_pos hu hv hn).ne' h
  · rintro rfl
    simp [phi]

def dissipation (k : Rates R) (c x : S → ℝ) : ℝ :=
  ∑ r, flux N k c r * phi (activity N c x (N.source r)) (activity N c x (N.target r))

theorem dissipation_nonneg {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : IsPos c) (hx : IsPos x) : 0 ≤ dissipation N k c x :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (flux_pos N hk hc r).le
    (phi_nonneg (activity_pos N hc hx _) (activity_pos N hc hx _)))

theorem zero_iff_edges {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : IsPos c) (hx : IsPos x) :
    dissipation N k c x = 0 ↔
      ∀ r, activity N c x (N.source r) = activity N c x (N.target r) := by
  unfold dissipation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_nonneg (flux_pos N hk hc r).le
    (phi_nonneg (activity_pos N hc hx _) (activity_pos N hc hx _)))]
  simp [mul_eq_zero, (flux_pos N hk hc _).ne', phi_zero (activity_pos N hc hx _)
    (activity_pos N hc hx _)]

omit [DecidableEq S] in
private theorem log_monomial (y : S → ℕ) {x : S → ℝ} (hx : IsPos x) :
    Real.log (monomial y x) = ∑ i, (y i : ℝ) * Real.log (x i) := by
  unfold monomial
  rw [Real.log_prod (fun i _ => (pow_pos (hx i) _).ne')]
  simp only [Real.log_pow]

theorem log_activity {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    Real.log (activity N c x j) =
      ∑ i, Real.log (x i / c i) * (N.complexVec j i : ℝ) := by
  rw [activity, Real.log_div (monomial_pos _ hx).ne' (monomial_pos _ hc).ne',
    log_monomial _ hx, log_monomial _ hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hx i).ne' (hc i).ne']
  ring

theorem log_rxn {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (r : R) :
    ∑ i, Real.log (x i / c i) * N.rxnVec r i =
      Real.log (activity N c x (N.target r)) - Real.log (activity N c x (N.source r)) := by
  simp only [log_activity N hc hx, ReactionNetwork.rxnVec, mul_sub, Finset.sum_sub_distrib]

theorem edges_iff_annihilates {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) :
    (∀ r, activity N c x (N.source r) = activity N c x (N.target r)) ↔
      ∀ w ∈ N.stoichSubspace, ∑ i, Real.log (x i / c i) * w i = 0 := by
  let L := ReactionNetwork.columnMap (fun i => Real.log (x i / c i))
  have eval (w : S → ℝ) : L w = ∑ i, Real.log (x i / c i) * w i := by
    simp [L, ReactionNetwork.columnMap, mul_comm]
  constructor
  · intro h
    have inc : N.stoichSubspace ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      change L (N.rxnVec r) = 0
      rw [eval, log_rxn N hc hx r, h r, sub_self]
    intro w hw
    exact (eval w) ▸ (LinearMap.mem_ker.mp (inc hw))
  · intro h r
    have hr := h (N.rxnVec r) (Submodule.subset_span ⟨r, rfl⟩)
    rw [log_rxn N hc hx] at hr
    exact Real.log_injOn_pos (activity_pos N hc hx _) (activity_pos N hc hx _)
      (sub_eq_zero.mp hr).symm

theorem entropy_identity {k : Rates R} {c x : S → ℝ}
    (hc : N.IsComplexBalanced k c) (hx : IsPos x) :
    ∑ i, Real.log (x i / c i) * N.massActionVF k x i = -dissipation N k c x := by
  let a := activity N c x
  let q := flux N k c
  have hb : (∑ r, q r * (a (N.target r) - a (N.source r))) = 0 := by
    rw [← BalancedFlux.weighted]
    simp [q, balance_div N hc]
  calc
    _ = ∑ r, flux N k x r * (∑ i, Real.log (x i / c i) * N.rxnVec r i) := by
      simp only [ReactionNetwork.massActionVF_apply, flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ r, q r * (a (N.target r) - a (N.source r))) - dissipation N k c x := by
      unfold dissipation
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [flux_scale N k hc.1 x r, log_rxn N hc.1 hx]
      dsimp [phi, a, q]
      ring
    _ = _ := by rw [hb, zero_sub]

theorem energy_hasDerivWithinAt {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hc : N.IsComplexBalanced k c) (hs : IsForwardSolutionIci (N.massActionVF k) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) (hx : IsPos (x t)) :
    HasDerivWithinAt (fun u => hornJacksonEnergy c (x u))
      (-dissipation N k c (x t)) (Set.Ici 0) t := by
  rw [← entropy_identity N hc hx]
  apply HasDerivWithinAt.fun_sum
  intro i _
  have h := hasDerivWithinAt_pi.mp (hs.2 t ht) i
  have hlog := ((h.div_const (c i)).log (div_pos (hx i) (hc.1 i)).ne').sub_const 1
  convert (h.mul hlog).add_const (c i) using 1
  field_simp [(hx i).ne', (hc.1 i).ne']
  ring

end
end Papers.ComplexBalancedGAC.Core
