import Papers.NonIdealCRNT.Uniqueness
import Papers.NonIdealCRNT.FrumkinBridge
import Papers.NonIdealCRNT.Counterexample

namespace Papers.NonIdealCRNT

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Filter
open Papers.FrumkinMultistationarity Papers.FrumkinMultistationarity.Monostability
open Papers.ComplexBalancedGAC.Core (phi)
open scoped BigOperators Matrix Topology

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable {n : ℕ}

theorem nonIdealActivity_zero (N : ReactionNetwork S C R) (x : S → ℝ) :
    nonIdealActivity N (0 : Matrix S S ℝ) x = fun c => monomial (N.complexVec c) x :=
  GeneralizedLyapunov.nonIdealActivity_zero N x

theorem isNonIdealComplexBalanced_zero_iff (N : ReactionNetwork S C R) (k : Rates R)
    (x : S → ℝ) :
    IsNonIdealComplexBalanced N (0 : Matrix S S ℝ) k x ↔ N.IsComplexBalanced k x :=
  GeneralizedLyapunov.isNonIdealComplexBalanced_zero_iff N k x

theorem nonIdealVF_zero (N : ReactionNetwork S C R) (k : Rates R) (x : S → ℝ) :
    nonIdealVF N (0 : Matrix S S ℝ) k x = N.massActionVF k x :=
  GeneralizedLyapunov.nonIdealVF_zero N k x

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
        IsGlobalForwardSolution (nonIdealVF N 0 k) x₀ y → Set.EqOn x y (Set.Ici 0)) :=
  GeneralizedLyapunov.nonIdeal_reduces_to_ideal_gac N k x₀ hk hcb hx₀

omit [DecidableEq S] in
theorem interQuad_nonneg {G : Matrix S S ℝ} (hG : ∀ v : S → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v))
    (v : S → ℝ) : 0 ≤ interQuad G v :=
  GeneralizedLyapunov.interQuad_nonneg hG v

theorem hornJacksonTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ b * (Real.log (b / a) - 1) + a :=
  GeneralizedLyapunov.hornJacksonTerm_nonneg ha hb

theorem hornJacksonTerm_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b * (Real.log (b / a) - 1) + a = 0 ↔ b = a :=
  GeneralizedLyapunov.hornJacksonTerm_eq_zero_iff ha hb

omit [DecidableEq S] in
theorem hornJacksonEnergy_eq_zero_iff {c x : S → ℝ} (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) :
    hornJacksonEnergy c x = 0 ↔ x = c :=
  GeneralizedLyapunov.hornJacksonEnergy_eq_zero_iff hc hx

omit [DecidableEq S] in
theorem generalizedFreeEnergy_nonneg {G : Matrix S S ℝ} {c x : S → ℝ}
    (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) (hG : ∀ v : S → ℝ, 0 ≤ interQuad G v) :
    0 ≤ generalizedFreeEnergy G c x :=
  GeneralizedLyapunov.generalizedFreeEnergy_nonneg hc hx hG

omit [DecidableEq S] in
theorem generalizedFreeEnergy_eq_zero_iff {G : Matrix S S ℝ} {c x : S → ℝ}
    (hc : IsPos c) (hx : ∀ i, 0 ≤ x i) (hG : ∀ v : S → ℝ, 0 ≤ interQuad G v) :
    generalizedFreeEnergy G c x = 0 ↔ x = c :=
  GeneralizedLyapunov.generalizedFreeEnergy_eq_zero_iff hc hx hG

theorem activityRatio_pos (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    0 < activityRatio N G c x j :=
  GeneralizedLyapunov.activityRatio_pos N G hc hx j

theorem log_activityRatio_eq (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {c x : S → ℝ} (hc : IsPos c) (hx : IsPos x) (j : C) :
    Real.log (activityRatio N G c x j) =
      ∑ i, (N.complexVec j i : ℝ) * (Real.log (x i / c i) + (G *ᵥ (x - c)) i) :=
  GeneralizedLyapunov.log_activityRatio_eq N G hc hx j

omit [DecidableEq S] in
theorem generalizedFreeEnergy_line (G : Matrix S S ℝ)
    {c x : S → ℝ} (hG : Gᵀ = G)
    (hc : IsPos c) (hx : IsPos x) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => generalizedFreeEnergy G c (x + t • v))
      (∑ i, (Real.log (x i / c i) + (G *ᵥ (x - c)) i) * v i) 0 :=
  GeneralizedLyapunov.generalizedFreeEnergy_line G hG hc hx v

theorem laplacian_eq_inflow_sub_outflow (N : ReactionNetwork S C R) (k : Rates R) (z : C → ℝ) (j : C) :
    N.laplacian k z j = (∑ r with N.target r = j, k r * z (N.source r)) -
      ∑ r with N.source r = j, k r * z j :=
  GeneralizedLyapunov.laplacian_eq_inflow_sub_outflow N k z j

theorem dissipation_hasDerivAt (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c : S → ℝ} {x : ℝ → S → ℝ} {t : ℝ}
    (ht : 0 < t) (hk : PosRates k) (hG : Gᵀ = G) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos (x t))
    (hd : HasDerivAt x (nonIdealVF N G k (x t)) t) :
    HasDerivAt (fun u => generalizedFreeEnergy G c (x u))
      (-∑ r, (k r * nonIdealActivity N G c (N.source r)) *
        phi (activityRatio N G c (x t) (N.source r)) (activityRatio N G c (x t) (N.target r))) t :=
  GeneralizedLyapunov.dissipation_hasDerivAt N G ht hk hG hc hcb hx hd

theorem dissipation_hasDerivWithinAt_zero (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hG : Gᵀ = G) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos (x 0))
    (hd : HasDerivWithinAt x (nonIdealVF N G k (x 0)) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun u => generalizedFreeEnergy G c (x u))
      (-∑ r, (k r * nonIdealActivity N G c (N.source r)) *
        phi (activityRatio N G c (x 0) (N.source r)) (activityRatio N G c (x 0) (N.target r)))
      (Set.Ici 0) 0 :=
  GeneralizedLyapunov.dissipation_hasDerivWithinAt_zero N G hk hG hc hcb hx hd

theorem dissipation_nonpos (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos x) :
    - (∑ r, (k r * nonIdealActivity N G c (N.source r)) *
      phi (activityRatio N G c x (N.source r)) (activityRatio N G c x (N.target r))) ≤ 0 :=
  GeneralizedLyapunov.dissipation_nonpos N G hk hc hcb hx

theorem dissipation_eq_zero_iff (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (hc : IsPos c)
    (hcb : IsNonIdealComplexBalanced N G k c) (hx : IsPos x) :
    - (∑ r, (k r * nonIdealActivity N G c (N.source r)) *
      phi (activityRatio N G c x (N.source r)) (activityRatio N G c x (N.target r))) = 0 ↔
      ∀ r, activityRatio N G c x (N.target r) = activityRatio N G c x (N.source r) :=
  GeneralizedLyapunov.dissipation_eq_zero_iff N G hk hc hcb hx

theorem nonIdealComplexBalanced_unique_pos (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    {k : Rates R} {c x : S → ℝ} (hk : PosRates k) (hG : Gᵀ = G)
    (hpsd : ∀ v, 0 ≤ interQuad G v) (hc : IsPos c) (hcb : IsNonIdealComplexBalanced N G k c)
    (hx : IsPos x) (hxcb : IsNonIdealComplexBalanced N G k x)
    (hclass : x - c ∈ N.stoichSubspace) : x = c :=
  Uniqueness.nonIdealComplexBalanced_unique_pos N G hk hG hpsd hc hcb hx hxcb hclass

theorem nonIdealBalanced_witness_identity :
    let G := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 2 → ℝ := fun _ => 1
    let k : Rates (Fin 2) := fun _ => 1
    G ≠ 0 ∧ Gᵀ = G ∧ (∀ v, 0 ≤ interQuad G v) ∧ PosRates k ∧ IsPos x ∧
      (∀ j, nonIdealActivity exchangeNetwork G x j = Real.exp 1) ∧
      IsNonIdealComplexBalanced exchangeNetwork G k x :=
  Uniqueness.nonIdealBalanced_witness_identity

/-- The converse fails for `twoIntermG 1`, which meets the monostability threshold
despite a negative diagonal entry. For `a > 4`, the system exhibits a bistable window
with three equilibria (two stable nodes and one saddle). -/
theorem frumkinMonostableMatrix_of_psd (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v)) :
    FrumkinMonostableMatrix G :=
  FrumkinBridge.frumkinMonostableMatrix_of_psd G hG

theorem curvature_twoInterm_dir (a : ℝ) :
    curvature (twoIntermG a) ![1/2, 1/4] ![2, -1] = 16 - 4 * a :=
  FrumkinBridge.curvature_twoInterm_dir a

theorem curvature_twoInterm_dir_neg_iff (a : ℝ) :
    curvature (twoIntermG a) ![1/2, 1/4] ![2, -1] < 0 ↔ 4 < a :=
  FrumkinBridge.curvature_twoInterm_dir_neg_iff a

theorem nonWR_posEquilibrium_not_persistent :
    ∃ (N : ReactionNetwork (Fin 1) (Fin 4) (Fin 2)) (k : Rates (Fin 2)) (xstar : Fin 1 → ℝ),
      PosRates k ∧ ¬ N.IsWeaklyReversible ∧ N.IsPosEquilibrium k xstar ∧
      N.PosCompatClass xstar (fun _ => 1 / 2) ∧
      ∃ x : ℝ → Fin 1 → ℝ,
        IsGlobalForwardSolution (N.massActionVF k) (fun _ => 1 / 2) x ∧
        (∀ t ≥ 0, IsPos (x t)) ∧ Tendsto (fun t => x t 0) atTop (𝓝 0) :=
  Counterexample.nonWR_posEquilibrium_not_persistent

end
end Papers.NonIdealCRNT
