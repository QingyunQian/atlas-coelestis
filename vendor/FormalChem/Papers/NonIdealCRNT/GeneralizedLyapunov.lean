import Papers.NonIdealCRNT.Defs
import Papers.ComplexBalancedGAC.Statement
import Papers.ComplexBalancedGAC.EntropyDissipation

namespace Papers.NonIdealCRNT.GeneralizedLyapunov

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open Papers.ComplexBalancedGAC.Core

open scoped BigOperators Matrix Topology

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-! ## Degeneration to ideal mass action at `G = 0` -/

theorem nonIdealActivity_zero (N : ReactionNetwork S C R) (x : S → ℝ) :
    nonIdealActivity N (0 : Matrix S S ℝ) x = fun c => monomial (N.complexVec c) x := by
  funext c
  simp [nonIdealActivity]

theorem isNonIdealComplexBalanced_zero_iff (N : ReactionNetwork S C R) (k : Rates R)
    (x : S → ℝ) :
    IsNonIdealComplexBalanced N (0 : Matrix S S ℝ) k x ↔ N.IsComplexBalanced k x := by
  simp [IsNonIdealComplexBalanced, ReactionNetwork.IsComplexBalanced, nonIdealActivity_zero]

theorem nonIdealVF_zero (N : ReactionNetwork S C R) (k : Rates R) (x : S → ℝ) :
    nonIdealVF N (0 : Matrix S S ℝ) k x = N.massActionVF k x := by
  simp [nonIdealVF, ReactionNetwork.massActionVF, nonIdealActivity_zero]

/-! ## The relative free energy -/

omit [DecidableEq S] in
theorem interQuad_nonneg {G : Matrix S S ℝ} (hG : ∀ v : S → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v))
    (v : S → ℝ) : 0 ≤ interQuad G v := hG v

private theorem hornJacksonTerm_eq_phi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (Real.log (b / a) - 1) + a = phi b a := by
  rw [Real.log_div hb.ne' ha.ne', phi]
  ring

theorem hornJacksonTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ b * (Real.log (b / a) - 1) + a := by
  rcases hb.eq_or_lt with rfl | h
  · simpa using ha.le
  · rw [hornJacksonTerm_eq_phi ha h]
    exact phi_nonneg h ha

theorem hornJacksonTerm_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b * (Real.log (b / a) - 1) + a = 0 ↔ b = a := by
  rcases hb.eq_or_lt with rfl | h
  · simp [ha.ne', ha.ne]
  · rw [hornJacksonTerm_eq_phi ha h, phi_zero h ha]

omit [DecidableEq S] in
theorem hornJacksonEnergy_eq_zero_iff {c x : S → ℝ} (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) :
    hornJacksonEnergy c x = 0 ↔ x = c := by
  constructor
  · intro h
    funext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset S), 0 ≤ x j * (Real.log (x j / c j) - 1) + c j :=
      fun j _ => hornJacksonTerm_nonneg (hc j) (hx j)
    have hzero : x i * (Real.log (x i / c i) - 1) + c i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
      simpa [hornJacksonEnergy] using this
    exact (hornJacksonTerm_eq_zero_iff (hc i) (hx i)).mp hzero
  · rintro rfl
    simp [hornJacksonEnergy]

omit [DecidableEq S] in
theorem generalizedFreeEnergy_nonneg {G : Matrix S S ℝ} {c x : S → ℝ}
    (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) (hG : ∀ v : S → ℝ, 0 ≤ interQuad G v) :
    0 ≤ generalizedFreeEnergy G c x := by
  have h1 : 0 ≤ hornJacksonEnergy c x := hornJacksonEnergy_nonneg hc hx
  have h2 : 0 ≤ interQuad G (x - c) := hG _
  simp only [generalizedFreeEnergy]
  linarith

omit [DecidableEq S] in
/-- The relative free energy vanishes only at the reference state. -/
theorem generalizedFreeEnergy_eq_zero_iff {G : Matrix S S ℝ} {c x : S → ℝ}
    (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) (hG : ∀ v : S → ℝ, 0 ≤ interQuad G v) :
    generalizedFreeEnergy G c x = 0 ↔ x = c := by
  constructor
  · intro h
    have h1 : 0 ≤ hornJacksonEnergy c x := hornJacksonEnergy_nonneg hc hx
    have h2 : 0 ≤ interQuad G (x - c) := hG _
    have h3 : hornJacksonEnergy c x = 0 := by
      simp only [generalizedFreeEnergy] at h; linarith
    exact hornJacksonEnergy_eq_zero_iff hc hx |>.mp h3
  · intro hxeq
    rw [hxeq]
    have hzero : hornJacksonEnergy c c = 0 := by
      simp only [hornJacksonEnergy]
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [div_self (hc i).ne']
      simp
    have hq : interQuad G (c - c) = 0 := by
      simp [interQuad, sub_self]
    rw [generalizedFreeEnergy, hzero, hq]
    ring

theorem nonIdeal_reduces_to_ideal_gac (N : ReactionNetwork S C R) (k : Rates R)
    (x₀ : S → ℝ) (hk : PosRates k)
    (hcb : ∃ c, IsPos c ∧ IsNonIdealComplexBalanced N 0 k c) (hx₀ : IsPos x₀) :
    ∃ xStar : S → ℝ,
      (N.PosCompatClass x₀ xStar ∧ IsNonIdealComplexBalanced N 0 k xStar) ∧
      (∀ y, N.PosCompatClass x₀ y ∧ IsNonIdealComplexBalanced N 0 k y → y = xStar) ∧
      (∃ x, IsGlobalForwardSolution (nonIdealVF N 0 k) x₀ x) ∧
      (∀ x, IsGlobalForwardSolution (nonIdealVF N 0 k) x₀ x →
        (∀ t ≥ 0, IsPos (x t)) ∧ Filter.Tendsto x Filter.atTop (𝓝 xStar)) ∧
      (∀ x y, IsGlobalForwardSolution (nonIdealVF N 0 k) x₀ x →
        IsGlobalForwardSolution (nonIdealVF N 0 k) x₀ y → Set.EqOn x y (Set.Ici 0)) := by
  have vf : nonIdealVF N 0 k = N.massActionVF k := funext (nonIdealVF_zero N k)
  simpa only [vf, isNonIdealComplexBalanced_zero_iff, ComplexBalancedGAC.ComplexBalancedGACAt,
    ChemPaperLib.Dynamics.ComplexBalancedGACAt] using ComplexBalancedGAC.general_complex_balanced_gac
      N k x₀ hk (by simpa only [isNonIdealComplexBalanced_zero_iff] using hcb) hx₀

variable (N : ReactionNetwork S C R) (G : Matrix S S ℝ)

theorem nonIdealActivity_pos {x : S → ℝ} (hx : IsPos x) (j : C) :
    0 < nonIdealActivity N G x j :=
  mul_pos (monomial_pos _ hx) (Real.exp_pos _)

theorem activityRatio_pos {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    0 < activityRatio N G c x j :=
  div_pos (nonIdealActivity_pos N G hx j) (nonIdealActivity_pos N G hc j)

theorem log_activityRatio_eq {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    Real.log (activityRatio N G c x j) =
      ∑ i, (N.complexVec j i : ℝ) * (Real.log (x i / c i) + (G *ᵥ (x - c)) i) := by
  have hid := log_activity N hc hx j
  rw [activity, Real.log_div (monomial_pos _ hx).ne' (monomial_pos _ hc).ne'] at hid
  rw [activityRatio, Real.log_div (nonIdealActivity_pos N G hx j).ne'
    (nonIdealActivity_pos N G hc j).ne']
  simp only [nonIdealActivity,
    Real.log_mul (monomial_pos _ hx).ne' (Real.exp_pos _).ne',
    Real.log_mul (monomial_pos _ hc).ne' (Real.exp_pos _).ne', Real.log_exp,
    Matrix.mulVec_sub, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_comm (Real.log _)] at hid
  linarith

omit [DecidableEq S] in
/-- Chain rule along a curve on an arbitrary time set. Symmetry makes the two
terms from differentiating the interaction quadratic form equal. -/
private theorem energy_curve {c : S → ℝ} {x : ℝ → S → ℝ} {v : S → ℝ}
    {t : ℝ} {s : Set ℝ} (hG : Gᵀ = G) (hc : IsPos c) (hx : IsPos (x t))
    (hd : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u => generalizedFreeEnergy G c (x u))
      (∑ i, (Real.log (x t i / c i) + (G *ᵥ (x t - c)) i) * v i) s t := by
  have hj : HasDerivWithinAt (fun u => hornJacksonEnergy c (x u))
      (∑ i, Real.log (x t i / c i) * v i) s t := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    have h := hasDerivWithinAt_pi.mp hd i
    have hl := ((h.div_const (c i)).log (div_pos (hx i) (hc i)).ne').sub_const 1
    convert (h.mul hl).add_const (c i) using 1
    field_simp [(hx i).ne', (hc i).ne']
    ring
  let z := fun u => x u - c
  have dz (i : S) : HasDerivWithinAt (fun u => z u i) (v i) s t :=
    (hasDerivWithinAt_pi.mp hd i).sub_const (c i)
  have dg (i : S) : HasDerivWithinAt (fun u => (G *ᵥ z u) i) ((G *ᵥ v) i) s t :=
    HasDerivWithinAt.fun_sum (fun j _ => (dz j).const_mul (G i j))
  have dq : HasDerivWithinAt (fun u => interQuad G (z u))
      (∑ i, (v i * (G *ᵥ z t) i + z t i * (G *ᵥ v) i)) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => (dz i).mul (dg i))
  have sym : (z t) ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ z t) := by
    calc
      _ = (z t) ⬝ᵥ (Gᵀ *ᵥ v) := by rw [hG]
      _ = _ := Matrix.dotProduct_transpose_mulVec _ _ _
  convert hj.add (dq.const_mul (1 / 2 : ℝ)) using 1
  · rfl
  simp only [add_mul, Finset.sum_add_distrib]
  change _ = _ + _ * (v ⬝ᵥ (G *ᵥ z t) + z t ⬝ᵥ (G *ᵥ v))
  rw [sym, dotProduct_comm v]
  dsimp [dotProduct, z]
  ring

omit [DecidableEq S] in
theorem generalizedFreeEnergy_line {c x : S → ℝ} (hG : Gᵀ = G)
    (hc : IsPos c) (hx : IsPos x) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => generalizedFreeEnergy G c (x + t • v))
      (∑ i, (Real.log (x i / c i) + (G *ᵥ (x - c)) i) * v i) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i))
  have hp : IsPos (x + (0 : ℝ) • v) := by simpa using hx
  simpa using hasDerivWithinAt_univ.mp (energy_curve G hG hc hp hd.hasDerivWithinAt)

private theorem laplacian_div (k : Rates R) (z : C → ℝ) (j : C) :
    N.laplacian k z j =
      BalancedFlux.div N.source N.target (fun r => k r * z (N.source r)) j := by
  change (∑ r, (k r * z (N.source r)) • N.incidenceColumn r) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ReactionNetwork.incidenceColumn, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, BalancedFlux.div, Finset.sum_filter]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro r _
  · by_cases h : N.target r = j <;> simp [h]
  · by_cases h : N.source r = j <;> simp [h]

theorem laplacian_eq_inflow_sub_outflow (k : Rates R) (z : C → ℝ) (j : C) :
    N.laplacian k z j = (∑ r with N.target r = j, k r * z (N.source r)) -
      ∑ r with N.source r = j, k r * z j := by
  rw [laplacian_div, BalancedFlux.div]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

/-- The activity gradient paired with the vector field equals the signed
dissipation. Complex balance cancels the weighted sum of target minus source
ratios, completing the logarithmic edge terms to the nonnegative function φ. -/
theorem entropy_identity {k : Rates R} {c x : S → ℝ}
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos x) :
    (∑ i, (Real.log (x i / c i) + (G *ᵥ (x - c)) i) * nonIdealVF N G k x i) =
      -∑ r, (k r * nonIdealActivity N G c (N.source r)) *
        phi (activityRatio N G c x (N.source r)) (activityRatio N G c x (N.target r)) := by
  let a := activityRatio N G c x
  let q := fun r => k r * nonIdealActivity N G c (N.source r)
  let z := nonIdealActivity N G x
  have hb : (∑ r, q r * (a (N.target r) - a (N.source r))) = 0 := by
    rw [← BalancedFlux.weighted]
    simp only [q, ← laplacian_div, hcb.2, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have scale (r : R) : k r * z (N.source r) = q r * a (N.source r) := by
    dsimp [q, a, z, activityRatio]
    field_simp [(nonIdealActivity_pos N G hcb.1 (N.source r)).ne']
  calc
    _ = ∑ j, Real.log (a j) * N.laplacian k z j := by
      simp only [a, log_activityRatio_eq N G hcb.1 hx, nonIdealVF, ReactionNetwork.complexMap,
        ReactionNetwork.columnMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [z]
      ring
    _ = ∑ r, k r * z (N.source r) * (Real.log (a (N.target r)) - Real.log (a (N.source r))) := by
      simp only [laplacian_div, BalancedFlux.weighted]
    _ = (∑ r, q r * (a (N.target r) - a (N.source r))) -
          ∑ r, q r * phi (a (N.source r)) (a (N.target r)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [scale, phi]
      ring
    _ = _ := by rw [hb, zero_sub]


theorem dissipation_hasDerivAt {k : Rates R} {c : S → ℝ} {x : ℝ → S → ℝ} {t : ℝ}
    (_ht : 0 < t) (_hk : PosRates k) (hG : Gᵀ = G) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos (x t))
    (hd : HasDerivAt x (nonIdealVF N G k (x t)) t) :
    HasDerivAt (fun u => generalizedFreeEnergy G c (x u))
      (-∑ r, (k r * nonIdealActivity N G c (N.source r)) *
        phi (activityRatio N G c (x t) (N.source r)) (activityRatio N G c (x t) (N.target r))) t := by
  rw [← entropy_identity N G hcb hx]
  exact hasDerivWithinAt_univ.mp (energy_curve G hG hc hx hd.hasDerivWithinAt)

theorem dissipation_hasDerivWithinAt_zero {k : Rates R} {c : S → ℝ} {x : ℝ → S → ℝ}
    (_hk : PosRates k) (hG : Gᵀ = G) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos (x 0))
    (hd : HasDerivWithinAt x (nonIdealVF N G k (x 0)) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun u => generalizedFreeEnergy G c (x u))
      (-∑ r, (k r * nonIdealActivity N G c (N.source r)) *
        phi (activityRatio N G c (x 0) (N.source r)) (activityRatio N G c (x 0) (N.target r)))
      (Set.Ici 0) 0 := by
  rw [← entropy_identity N G hcb hx]
  exact energy_curve G hG hc hx hd

theorem dissipation_nonpos {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (hc : IsPos c)
    (_hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos x) :
    - (∑ r, (k r * nonIdealActivity N G c (N.source r)) *
      phi (activityRatio N G c x (N.source r)) (activityRatio N G c x (N.target r))) ≤ 0 :=
  neg_nonpos.mpr (Finset.sum_nonneg fun r _ => mul_nonneg
    (mul_pos (hk r) (nonIdealActivity_pos N G hc _)).le
    (phi_nonneg (activityRatio_pos N G hc hx _) (activityRatio_pos N G hc hx _)))

theorem dissipation_eq_zero_iff {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (hc : IsPos c)
    (_hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos x) :
    - (∑ r, (k r * nonIdealActivity N G c (N.source r)) *
      phi (activityRatio N G c x (N.source r)) (activityRatio N G c x (N.target r))) = 0 ↔
      ∀ r, activityRatio N G c x (N.target r) = activityRatio N G c x (N.source r) := by
  have hq (r : R) := mul_pos (hk r) (nonIdealActivity_pos N G hc (N.source r))
  have hu := activityRatio_pos N G hc hx
  rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => mul_nonneg (hq r).le (phi_nonneg (hu _) (hu _)))]
  simp [(hq _).ne', phi_zero (hu _) (hu _), eq_comm]

end
end Papers.NonIdealCRNT.GeneralizedLyapunov
