import Papers.ComplexBalancedGAC.AndersonPersistence
import Papers.ComplexBalancedGAC.Defs



namespace Papers.ComplexBalancedGAC.SingleLinkageGAC.Core

open ChemPaperLib.Kinetics
open scoped BigOperators
noncomputable section

namespace BalancedFlux

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C]
variable (s t : R → C) (q : R → ℝ)

def div (j : C) : ℝ :=
  (∑ r with t r = j, q r) - ∑ r with s r = j, q r

private theorem fibers (f : R → C) (a : C → ℝ) :
    ∑ j, a j * (∑ r with f r = j, q r) = ∑ r, q r * a (f r) := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun r => q r * a (f r))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2, mul_comm]

theorem weighted (a : C → ℝ) :
    ∑ j, a j * div s t q j = ∑ r, q r * (a (t r) - a (s r)) := by
  simp only [div, mul_sub, Finset.sum_sub_distrib, fibers]

theorem returnPath (hq : ∀ r, 0 < q r) (hb : ∀ j, div s t q j = 0) (e : R) :
    Relation.ReflTransGen
      (fun u v => ∃ r, s r = u ∧ t r = v ∧ 0 < q r) (t e) (s e) := by
  classical
  let A := Relation.ReflTransGen
    (fun u v => ∃ r, s r = u ∧ t r = v ∧ 0 < q r) (t e)
  let a : C → ℝ := fun j => if A j then 1 else 0
  have ht : A (t e) := .refl
  have closed (r : R) (h : A (s r)) : A (t r) :=
    h.tail ⟨r, rfl, rfl, hq r⟩
  have hn (r : R) : 0 ≤ q r * (a (t r) - a (s r)) := by
    by_cases h : A (s r)
    · simp [a, h, closed r h]
    · by_cases h' : A (t r) <;> simp [a, h, h', (hq r).le]
  have hz := (weighted s t q a).symm
  simp only [hb, mul_zero, Finset.sum_const_zero] at hz
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hn r)).mp hz e
    (Finset.mem_univ e)
  change A (s e)
  by_contra h
  simp [a, ht, h, (hq e).ne'] at he

end BalancedFlux

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

def flux (k : Rates R) (x : S → ℝ) (r : R) : ℝ :=
  k r * monomial (N.complexVec (N.source r)) x

omit [DecidableEq S] in
theorem monomial_pos (y : S → ℕ) {x : S → ℝ} (hx : IsPos x) :
    0 < monomial y x :=
  Finset.prod_pos (fun i _ => pow_pos (hx i) _)

theorem flux_pos {k : Rates R} {x : S → ℝ} (hk : PosRates k) (hx : IsPos x) (r : R) :
    0 < flux N k x r := mul_pos (hk r) (monomial_pos _ hx)

theorem laplacian_apply (k : Rates R) (x : S → ℝ) (j : C) :
    N.laplacian k (fun u => monomial (N.complexVec u) x) j =
      BalancedFlux.div N.source N.target (flux N k x) j := by
  change (∑ r, flux N k x r • N.incidenceColumn r) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ReactionNetwork.incidenceColumn, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, BalancedFlux.div, Finset.sum_filter]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro r _
  · by_cases h : N.target r = j <;> simp [h]
  · by_cases h : N.source r = j <;> simp [h]

theorem balance_div {k : Rates R} {c : S → ℝ} (hc : N.IsComplexBalanced k c) (j : C) :
    BalancedFlux.div N.source N.target (flux N k c) j = 0 := by
  rw [← laplacian_apply]
  exact congrFun hc.2 j

theorem weaklyReversible {k : Rates R} {c : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) : N.IsWeaklyReversible := by
  intro r
  have p := BalancedFlux.returnPath N.source N.target (flux N k c)
    (flux_pos N hk hc.1) (balance_div N hc) r
  exact Relation.ReflTransGen.mono (p := N.HasEdge)
    (fun _ _ ⟨e, hs, ht, _⟩ => ⟨e, hs, ht⟩) _ _ p

end
end Papers.ComplexBalancedGAC.SingleLinkageGAC.Core


namespace Papers.ComplexBalancedGAC.SingleLinkageGAC.Core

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
end Papers.ComplexBalancedGAC.SingleLinkageGAC.Core


namespace Papers.ComplexBalancedGAC.SingleLinkageGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

omit [Fintype C] [DecidableEq R] in
private theorem factor_fiber (f : R → C) (j : C) (u v : R → ℝ) (b : ℝ)
    (h : ∀ r, f r = j → u r = b * v r) :
    (∑ r with f r = j, u r) = b * ∑ r with f r = j, v r := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r hr => h r (Finset.mem_filter.mp hr).2)

theorem balanced_of_edges {k : Rates R} {c x : S → ℝ}
    (hc : N.IsComplexBalanced k c) (hx : IsPos x)
    (he : ∀ r, activity N c x (N.source r) = activity N c x (N.target r)) :
    N.IsComplexBalanced k x := by
  refine ⟨hx, funext (fun j => ?_)⟩
  rw [laplacian_apply]
  change BalancedFlux.div N.source N.target (flux N k x) j = 0
  have hin := factor_fiber N.target j (flux N k x) (flux N k c) (activity N c x j)
    (fun r hr => by rw [flux_scale N k hc.1 x r, he r, hr, mul_comm])
  have hout := factor_fiber N.source j (flux N k x) (flux N k c) (activity N c x j)
    (fun r hr => by rw [flux_scale N k hc.1 x r, hr, mul_comm])
  rw [BalancedFlux.div, hin, hout, ← mul_sub, ← BalancedFlux.div, balance_div N hc, mul_zero]

theorem zero_of_stationary {k : Rates R} {c x : S → ℝ}
    (hc : N.IsComplexBalanced k c) (hx : IsPos x) (h : N.massActionVF k x = 0) :
    dissipation N k c x = 0 := by
  have hid := entropy_identity N hc hx
  simpa [h] using hid

theorem zero_iff_balanced {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hx : IsPos x) :
    dissipation N k c x = 0 ↔ N.IsComplexBalanced k x :=
  ⟨fun h => balanced_of_edges N hc hx ((zero_iff_edges N hk hc.1 hx).mp h),
   fun h => zero_of_stationary N hc hx (ReactionNetwork.IsComplexBalanced.isPosEquilibrium N h).2⟩

theorem balanced_iff_stationary {k : Rates R} {c x : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hx : IsPos x) :
    N.IsComplexBalanced k x ↔ N.massActionVF k x = 0 :=
  ⟨fun h => (ReactionNetwork.IsComplexBalanced.isPosEquilibrium N h).2,
   fun h => (zero_iff_balanced N hk hc hx).mp (zero_of_stationary N hc hx h)⟩

private theorem log_product_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < (Real.log a - Real.log b) * (a - b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.strictMonoOn_log ha hb h)) (sub_neg.mpr h)
  · exact mul_pos (sub_pos.mpr (Real.strictMonoOn_log hb ha h)) (sub_pos.mpr h)

theorem unique_in_class {k : Rates R} {x₀ y z : S → ℝ} (hk : PosRates k)
    (hy : N.IsComplexBalanced k y) (hz : N.IsComplexBalanced k z)
    (hy₀ : N.PosCompatClass x₀ y) (hz₀ : N.PosCompatClass x₀ z) : y = z := by
  have hmem : y - z ∈ N.stoichSubspace := by
    simpa only [sub_sub_sub_cancel_right] using N.stoichSubspace.sub_mem hy₀.2 hz₀.2
  have hd := (zero_iff_balanced N hk hz hy.1).mpr hy
  have he := (zero_iff_edges N hk hz.1 hy.1).mp hd
  have h := (edges_iff_annihilates N hz.1 hy.1).mp he (y - z) hmem
  simp only [Pi.sub_apply, Real.log_div (hy.1 _).ne' (hz.1 _).ne'] at h
  have hn (i : S) : 0 ≤ (Real.log (y i) - Real.log (z i)) * (y i - z i) := by
    by_cases hi : y i = z i
    · simp [hi]
    · exact (log_product_pos (hy.1 i) (hz.1 i) hi).le
  funext i
  by_contra hne
  exact (log_product_pos (hy.1 i) (hz.1 i) hne).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp h i (Finset.mem_univ i))

end
end Papers.ComplexBalancedGAC.SingleLinkageGAC.Core


namespace Papers.ComplexBalancedGAC.SingleLinkageGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

theorem vf_mem (k : Rates R) (x : S → ℝ) : N.massActionVF k x ∈ N.stoichSubspace := by
  rw [N.massActionVF_eq_sum]
  exact N.stoichSubspace.sum_mem (fun r _ =>
    N.stoichSubspace.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩))

theorem trajectory_mem {k : Rates R} {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hs : IsForwardSolutionIci (N.massActionVF k) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t - x₀ ∈ N.stoichSubspace := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  let F : (S → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  have hd (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt (fun v => F (x v)) 0 (Set.Ici 0) u := by
    have h := F.hasFDerivAt.comp_hasDerivWithinAt u (hs.2 u hu)
    have hz : F (N.massActionVF k (x u)) = 0 :=
      ((Submodule.mem_dualAnnihilator L).mp hL) _ (vf_mem N k (x u))
    simpa only [Function.comp_def, hz] using h
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun _ _ => by simp) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht
  change ‖F (x t) - F (x 0)‖ ≤ 0 * ‖t - 0‖ at h
  rw [map_sub, ← hs.1]
  exact norm_le_zero_iff.mp (by simpa using h : ‖F (x t) - F (x 0)‖ ≤ 0)

theorem affineClass_closed (x₀ : S → ℝ) :
    IsClosed {x | x - x₀ ∈ N.stoichSubspace} :=
  N.stoichSubspace.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

end
end Papers.ComplexBalancedGAC.SingleLinkageGAC.Core

namespace Papers.ComplexBalancedGAC.SingleLinkageGAC

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open Filter Set
open scoped BigOperators Topology NNReal
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

theorem hasExit_of_singleLinkage (hlink : N.IsSingleLinkageClass)
    (hwr : N.IsWeaklyReversible) : Anderson.HasExit N.source N.target := by
  classical
  intro U hU hproper
  by_contra h
  have closed (r : R) (hr : N.source r ∈ U) : N.target r ∈ U := by
    by_contra hn
    exact h ⟨r, hr, hn⟩
  have reach_closed {a b : C} (hab : N.Reaches a b) : a ∈ U → b ∈ U := by
    induction hab with
    | refl => exact id
    | @tail b c hbc hedge ih =>
      obtain ⟨r, rfl, rfl⟩ := hedge
      exact fun ha => closed r (ih ha)
  have edges {a b : C} (hab : N.HasEdge a b) : a ∈ U ↔ b ∈ U := by
    obtain ⟨r, rfl, rfl⟩ := hab
    exact ⟨closed r, reach_closed (hwr r)⟩
  have invariant {a b : C} (hab : Relation.EqvGen N.HasEdge a b) : a ∈ U ↔ b ∈ U := by
    induction hab with
    | rel a b hab => exact edges hab
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc
  have hcard : Nat.card N.LinkageClass = 1 := hlink
  let : Subsingleton N.LinkageClass := (Nat.card_eq_one_iff_unique.mp hcard).1
  obtain ⟨a, ha⟩ := hU
  apply hproper
  apply Set.eq_univ_of_forall
  intro b
  have hab : N.linkageClassOf a = N.linkageClassOf b := Subsingleton.elim _ _
  exact (invariant (Quotient.exact hab)).mp ha

theorem hasExit_of_complexBalanced {k : Rates R} {c : S → ℝ}
    (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hc : N.IsComplexBalanced k c) : Anderson.HasExit N.source N.target :=
  hasExit_of_singleLinkage N hlink (Core.weaklyReversible N hk hc)

private theorem finite_rate_bounds (k : Rates R) (hk : PosRates k) :
    ∃ l B : ℝ, 0 < l ∧ ∀ r, l ≤ k r ∧ k r ≤ B := by
  classical
  have low (A : Finset R) : ∃ l : ℝ, 0 < l ∧ ∀ r ∈ A, l ≤ k r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert r A hr ih =>
      obtain ⟨l, hl, hA⟩ := ih
      refine ⟨min l (k r), lt_min hl (hk r), ?_⟩
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hA e he)
  obtain ⟨l, hl, hlo⟩ := low Finset.univ
  obtain ⟨B, hB⟩ := (Set.finite_range k).bddAbove
  exact ⟨l, B, hl, fun r => ⟨hlo r (Finset.mem_univ r), hB (Set.mem_range_self r)⟩⟩

/-- A bounded positive forward solution has an interior accumulation point.
The shift by one only supplies two-sided derivatives for the analytic lemma. -/
theorem exists_positive_cluster {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) :
    ∃ b, Anderson.Cluster x b ∧ IsPos b := by
  classical
  obtain ⟨L⟩ := (Nat.card_eq_one_iff_unique.mp
    (show Nat.card N.LinkageClass = 1 from hlink)).2
  obtain ⟨a, _⟩ := Quotient.exists_rep L
  let : Nonempty C := ⟨a⟩
  obtain ⟨l, B, hl, hkb⟩ := finite_rate_bounds k hk
  let y (t : ℝ) := x (t + 1)
  have ode (r : ℝ) (hr : 0 ≤ r) (i : S) :
      HasDerivAt (fun v => y v i)
        (Anderson.velocity N.complexVec N.source N.target k (y r) i) r := by
    have hi := hasDerivAt_pi.mp (hs.2 (r + 1) (by linarith)) i
    have hd := hi.comp r ((hasDerivAt_id r).add_const 1)
    simpa [Function.comp_def, y, Anderson.velocity, Anderson.mon, Anderson.delta,
      ReactionNetwork.massActionVF_apply, monomial, ReactionNetwork.rxnVec] using hd
  obtain ⟨b, ⟨τ, hτ, hτpos, hlim⟩, hb⟩ :=
    Anderson.not_all_clusters_boundary N.complexVec N.source N.target
      (hasExit_of_complexBalanced N hk hlink hc) (fun _ => k) y hK
      (fun r hr => hin (r + 1) (by linarith))
      (fun r hr => hp (r + 1) (by linarith))
      (fun _ => continuousOn_const) hl (fun _ _ => hkb) ode
  refine ⟨b, ⟨fun n => τ n + 1, ?_, ?_, hlim⟩, hb⟩
  · exact tendsto_atTop_add_const_right _ 1 hτ
  · intro n
    linarith [hτpos n]

private theorem continuous_vf (k : Rates R) : Continuous (N.massActionVF k) := by
  have eqn : N.massActionVF k = fun x i =>
      ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i :=
    funext fun x => funext fun i => N.massActionVF_apply k x i
  rw [eqn]
  unfold monomial
  fun_prop

private theorem bounded_speed {k : Rates R} {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) :
    ∃ v : ℝ≥0, LipschitzOnWith v x (Ici 0) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_vf N k).norm.continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hs.1.2
  intro t ht
  change ‖N.massActionVF k (x t)‖ ≤ max B 0
  exact (hB (Set.mem_image_of_mem _ (hin t ht))).trans (le_max_left _ _)

private theorem continuous_activity (c : S → ℝ) (j : C) : Continuous (fun x => Core.activity N c x j) := by
  unfold Core.activity monomial
  fun_prop

private theorem continuousAt_dissipation {k : Rates R} {c b : S → ℝ}
    (hc : IsPos c) (hb : IsPos b) : ContinuousAt (Core.dissipation N k c) b := by
  unfold Core.dissipation
  apply tendsto_finsetSum
  intro r _
  have hu := (continuous_activity N c (N.source r)).continuousAt (x := b)
  have hv := (continuous_activity N c (N.target r)).continuousAt (x := b)
  exact continuousAt_const.mul
    (((hu.mul ((hu.log (Core.activity_pos N hc hb _).ne').sub
      (hv.log (Core.activity_pos N hc hb _).ne'))).sub hu).add hv)

omit [DecidableEq S] in
private theorem energy_eq_entropy {c : S → ℝ} (hc : IsPos c) (x : S → ℝ) :
    hornJacksonEnergy c x = Anderson.entropy (fun i => Real.log (c i)) x + ∑ i, c i := by
  rw [hornJacksonEnergy, Anderson.entropy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi, Anderson.cell]
  · rw [Real.log_div hi (hc i).ne']
    unfold Anderson.cell
    ring

omit [DecidableEq S] in
private theorem continuous_energy {c : S → ℝ} (hc : IsPos c) :
    Continuous (hornJacksonEnergy c) := by
  have h := (Anderson.continuous_entropy (fun i => Real.log (c i))).add
    (continuous_const (y := ∑ i, c i))
  exact h.congr fun x => (energy_eq_entropy hc x).symm

private theorem energy_antitone {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t)) : AntitoneOn (hornJacksonEnergy c ∘ x) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) := Core.energy_hasDerivWithinAt N hc hs.1 ht (hp t ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
  · exact fun t ht => (hd t ht).continuousWithinAt
  · intro t ht
    have htp : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    exact ((hd t htp.le).hasDerivAt (Ici_mem_nhds htp)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htp : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    change deriv (fun u => hornJacksonEnergy c (x u)) t ≤ 0
    rw [((hd t htp.le).hasDerivAt (Ici_mem_nhds htp)).deriv]
    exact neg_nonpos.mpr (Core.dissipation_nonneg N hk hc.1 (hp t htp.le))

/-- Any positive cluster point of a bounded positive complex-balanced
trajectory is a complex-balanced equilibrium in its stoichiometric class. -/
theorem positive_cluster_balanced {k : Rates R} {c x₀ b : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K)
    (hb : Anderson.Cluster x b) (hbp : IsPos b) :
    N.PosCompatClass x₀ b ∧ N.IsComplexBalanced k b := by
  obtain ⟨v, hv⟩ := bounded_speed N hs hK hin
  have hz := Anderson.dissipation_zero_at_cluster hb (continuous_energy hc.1).continuousAt
    (continuousAt_dissipation N hc.1 hbp) (Core.dissipation_nonneg N hk hc.1 hbp)
    (energy_antitone N hk hc hs hp)
    (fun t ht => (Core.energy_hasDerivWithinAt N hc hs.1 ht.le (hp t ht.le)).hasDerivAt
      (Ici_mem_nhds ht)) hv
  refine ⟨⟨hbp, ?_⟩, (Core.zero_iff_balanced N hk hc hbp).mp hz⟩
  obtain ⟨τ, _, hτpos, hlim⟩ := hb
  exact (Core.affineClass_closed N x₀).mem_of_tendsto hlim
    (Eventually.of_forall fun n => Core.trajectory_mem N hs.1 (hτpos n))

omit [DecidableEq S] in
private theorem energy_zero_iff {c x : S → ℝ} (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) :
    hornJacksonEnergy c x = 0 ↔ x = c := by
  have heq : hornJacksonEnergy c x = ∑ i, Core.phi (x i) (c i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [Core.phi, hi]
    · rw [Real.log_div hi (hc i).ne']
      unfold Core.phi
      ring
  have hn (i : S) : 0 ≤ Core.phi (x i) (c i) := by
    by_cases hi : x i = 0
    · simpa [Core.phi, hi] using (hc i).le
    · exact Core.phi_nonneg (lt_of_le_of_ne (hx i) (Ne.symm hi)) (hc i)
  constructor
  · intro hz
    rw [heq] at hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz
    funext i
    have hi := hz' i (Finset.mem_univ i)
    by_cases hxi : x i = 0
    · have : c i = 0 := by simpa [Core.phi, hxi] using hi
      exact ((hc i).ne' this).elim
    · exact (Core.phi_zero (lt_of_le_of_ne (hx i) (Ne.symm hxi)) (hc i)).mp hi
  · rintro rfl
    simp [hornJacksonEnergy, (hc _).ne']

/-- An interior complex-balanced cluster point attracts the entire bounded
positive trajectory. The compact set may include boundary points. -/
theorem converges_of_positive_cluster {k : Rates R} {b x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K)
    (hcluster : Anderson.Cluster x b) : Tendsto x atTop (𝓝 b) := by
  have hanti := energy_antitone N hk hb hs hp
  obtain ⟨τ, hτ, hτpos, hlim⟩ := hcluster
  have hzero : hornJacksonEnergy b b = 0 := (energy_zero_iff hb.1 (fun i => (hb.1 i).le)).mpr rfl
  have helim : Tendsto (fun n => hornJacksonEnergy b (x (τ n))) atTop (𝓝 0) := by
    have h := (continuous_energy hb.1).continuousAt.tendsto.comp hlim
    rwa [hzero] at h
  have henergy : Tendsto (hornJacksonEnergy b ∘ x) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (helim.eventually (eventually_lt_nhds hε)).exists
    refine ⟨τ n, fun t ht => ?_⟩
    have htpos := (hτpos n).trans ht
    have hnonneg := hornJacksonEnergy_nonneg hb.1 (fun i => (hp t htpos i).le)
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg hnonneg]
    exact (hanti (hτpos n) htpos ht).trans_lt hn
  apply hK.tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hin t ht)
  intro z _ hz
  obtain ⟨σ, hσlim, hσ⟩ := hz.exists_seq_tendsto
  have hnz (i : S) : 0 ≤ z i := by
    apply ge_of_tendsto (tendsto_pi_nhds.mp hσlim i)
    filter_upwards [hσ.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    exact (hp _ hn i).le
  apply (energy_zero_iff hb.1 hnz).mp
  exact tendsto_nhds_unique ((continuous_energy hb.1).continuousAt.tendsto.comp hσlim)
    (henergy.comp hσ)

/-- Anderson's single-linkage argument, with global existence and the compact
positive trajectory supplied separately. -/
theorem bounded_positive_solution_converges {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) :
    ∃ b, (N.PosCompatClass x₀ b ∧ N.IsComplexBalanced k b) ∧
      (∀ y, N.PosCompatClass x₀ y ∧ N.IsComplexBalanced k y → y = b) ∧
      Tendsto x atTop (𝓝 b) := by
  obtain ⟨b, hcluster, hb⟩ := exists_positive_cluster N hk hlink hc hs hp hK hin
  have hbeq := positive_cluster_balanced N hk hc hs hp hK hin hcluster hb
  exact ⟨b, hbeq, fun y hy => Core.unique_in_class N hk hy.2 hbeq.2 hy.1 hbeq.1,
    converges_of_positive_cluster N hk hbeq.2 hs hp hK hin hcluster⟩

/-- Polynomial mass action has unique forward solutions, without any
positivity or boundedness premise. -/
theorem forward_solution_unique (k : Rates R) {x₀ : S → ℝ} {x y : ℝ → S → ℝ}
    (hx : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hy : IsGlobalForwardSolution (N.massActionVF k) x₀ y) : EqOn x y (Ici 0) := by
  have hcd : ContDiff ℝ 1 (N.massActionVF k) := by
    have eqn : N.massActionVF k = fun x i =>
        ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i :=
      funext fun x => funext fun i => N.massActionVF_apply k x i
    rw [eqn]
    unfold monomial
    fun_prop
  intro T hT
  have hxc : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 T) :=
    fun t ht => (hy.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hcompact := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨B, hB⟩ := hcompact.isBounded.subset_closedBall (0 : S → ℝ)
  obtain ⟨L, hL⟩ := hcd.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall (0 : S → ℝ) B) (isCompact_closedBall (0 : S → ℝ) B)
  have heq : EqOn x y (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => N.massActionVF k) (s := fun _ => Metric.closedBall (0 : S → ℝ) B)
    (fun _ _ => hL) hxc
    (fun t ht => (hx.1.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => hB (Set.mem_union_left _ (Set.mem_image_of_mem x ⟨ht.1, ht.2.le⟩)))
    hyc (fun t ht => (hy.1.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => hB (Set.mem_union_right _ (Set.mem_image_of_mem y ⟨ht.1, ht.2.le⟩)))
    (hx.1.1.trans hy.1.1.symm)
  exact heq ⟨hT, le_rfl⟩

/-- Assembly of the GAC conclusion from one global bounded positive solution.
The remaining existence premise is explicit in the theorem name and type. -/
theorem single_linkage_gac_of_bounded_positive_solution
    (k : Rates R) (x₀ : S → ℝ) (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c)
    (hex : ∃ x : ℝ → S → ℝ, IsGlobalForwardSolution (N.massActionVF k) x₀ x ∧
      (∀ t ≥ 0, IsPos (x t)) ∧
      ∃ K : Set (S → ℝ), IsCompact K ∧ ∀ t ≥ 0, x t ∈ K) :
    Papers.ComplexBalancedGAC.ComplexBalancedGACAt N k x₀ := by
  obtain ⟨c, _, hc⟩ := hcb
  obtain ⟨x, hx, hp, K, hK, hin⟩ := hex
  obtain ⟨b, hb, hbu, hlim⟩ := bounded_positive_solution_converges N hk hlink hc hx hp hK hin
  refine ⟨b, hb, hbu, ⟨x, hx⟩, ?_, ?_⟩
  · intro y hy
    have heq := forward_solution_unique N k hy hx
    refine ⟨fun t ht => (heq ht).symm ▸ hp t ht, ?_⟩
    exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq ht).symm)
  · intro y z hy hz
    exact forward_solution_unique N k hy hz

/-- The Horn--Jackson sublevel bound supplies a compact box for every
positive global solution. No persistence assumption is used here. -/
theorem positive_solution_bounded {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hp : ∀ t ≥ 0, IsPos (x t)) :
    ∃ K : Set (S → ℝ), IsCompact K ∧ ∀ t ≥ 0, x t ∈ K := by
  let B (i : S) := max (hornJacksonEnergy c x₀) (c i * Real.exp 2)
  refine ⟨Icc 0 B, isCompact_Icc, ?_⟩
  intro t ht
  refine ⟨fun i => (hp t ht i).le, fun i => ?_⟩
  have hE : hornJacksonEnergy c (x t) ≤ hornJacksonEnergy c x₀ := by
    have h := energy_antitone N hk hc hs hp (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
    simpa only [Function.comp_apply, hs.1.1] using h
  by_cases hi : x t i ≤ c i * Real.exp 2
  · exact hi.trans (le_max_right _ _)
  have hlog : 2 ≤ Real.log (x t i / c i) := by
    apply (Real.le_log_iff_exp_le (div_pos (hp t ht i) (hc.1 i))).mpr
    apply (le_div_iff₀ (hc.1 i)).mpr
    simpa only [mul_comm] using (le_of_not_ge hi)
  have hcell (j : S) : 0 ≤ x t j * (Real.log (x t j / c j) - 1) + c j := by
    have h := Core.phi_nonneg (hp t ht j) (hc.1 j)
    rw [Real.log_div (hp t ht j).ne' (hc.1 j).ne']
    unfold Core.phi at h
    nlinarith
  have hterm := Finset.single_le_sum (fun j _ => hcell j) (Finset.mem_univ i)
  change x t i * (Real.log (x t i / c i) - 1) + c i ≤ hornJacksonEnergy c (x t) at hterm
  have hxi : x t i ≤ hornJacksonEnergy c (x t) := by
    nlinarith [hp t ht i, hc.1 i]
  exact (hxi.trans hE).trans (le_max_left _ _)

/-- Only global positive existence remains as an external premise in this
assembly theorem; compactness and uniqueness follow from mass action. -/
theorem single_linkage_gac_of_global_positive_solution
    (k : Rates R) (x₀ : S → ℝ) (hk : PosRates k) (hlink : N.IsSingleLinkageClass)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c)
    (hex : ∃ x : ℝ → S → ℝ, IsGlobalForwardSolution (N.massActionVF k) x₀ x ∧
      ∀ t ≥ 0, IsPos (x t)) :
    Papers.ComplexBalancedGAC.ComplexBalancedGACAt N k x₀ := by
  obtain ⟨x, hx, hp⟩ := hex
  obtain ⟨c, _, hc⟩ := hcb
  exact single_linkage_gac_of_bounded_positive_solution N k x₀ hk hlink
    ⟨c, hc.1, hc⟩ ⟨x, hx, hp, positive_solution_bounded N hk hc hx hp⟩

end
end Papers.ComplexBalancedGAC.SingleLinkageGAC
