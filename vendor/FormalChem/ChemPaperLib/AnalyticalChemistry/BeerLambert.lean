import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.TFAE

/-! # Multicomponent Beer–Lambert inversion

Each monochromatic channel measures the sum of the component absorbances in a dilute
solution, with strictly positive path length and no interaction, fluorescence or
scattering terms. Concentrations in the inverse problem range over all real vectors.
-/

namespace ChemPaperLib.AnalyticalChemistry.BeerLambert

open Matrix
open scoped Matrix
noncomputable section

variable {W S : Type*} [Fintype W] [Fintype S]

def absorbance (l : ℝ) (E : Matrix W S ℝ) (c : S → ℝ) : W → ℝ :=
  (l • E) *ᵥ c

def gramMatrix (E : Matrix W S ℝ) : Matrix S S ℝ := Eᵀ * E

def recoverConc (l : ℝ) (L : Matrix S W ℝ) (A : W → ℝ) : S → ℝ :=
  l⁻¹ • (L *ᵥ A)

variable [DecidableEq S]

def leftInvOLS (E : Matrix W S ℝ) : Matrix S W ℝ := (gramMatrix E)⁻¹ * Eᵀ

def toEuclideanCLM (E : Matrix W S ℝ) : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ W :=
  E.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq S] in
private theorem gram_posDef (E : Matrix W S ℝ) (hE : Function.Injective E.mulVec) :
    (gramMatrix E).PosDef := by
  simpa only [gramMatrix, conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self E hE

omit [Fintype W] [DecidableEq S] in
private theorem absorbance_injective {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) : Function.Injective (absorbance l E) := by
  intro x y h
  apply hE
  apply smul_right_injective (W → ℝ) hl.ne'
  simpa only [absorbance, smul_mulVec] using h

omit [DecidableEq S] in
theorem identifiable_tfae {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ) :
    List.TFAE [Function.Injective (absorbance l E), Function.Injective E.mulVec,
      LinearMap.ker E.mulVecLin = ⊥, E.rank = Fintype.card S, (gramMatrix E).PosDef] := by
  tfae_have 1 → 2 := fun h x y hxy => h (by simp only [absorbance, smul_mulVec, hxy])
  tfae_have 2 → 1 := absorbance_injective hl E
  tfae_have 2 ↔ 3 := by rw [← coe_mulVecLin, LinearMap.ker_eq_bot]
  tfae_have 3 ↔ 4 := by
    have h := E.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h
    rw [← Submodule.finrank_eq_zero, ← Matrix.finrank_range_mulVecLin]
    omega
  tfae_have 2 → 5 := gram_posDef E
  tfae_have 5 → 2 := fun h x y hxy => h.mulVec_injective (by
    simp only [gramMatrix, ← mulVec_mulVec, hxy])
  tfae_finish

theorem leftInvOLS_mul_self (E : Matrix W S ℝ) (hE : Function.Injective E.mulVec) :
    leftInvOLS E * E = 1 := by
  rw [leftInvOLS, Matrix.mul_assoc]
  exact (gramMatrix E).nonsing_inv_mul ((isUnit_iff_isUnit_det _).mp (gram_posDef E hE).isUnit)

private theorem recover_absorbance {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) :
    recoverConc l L (absorbance l E c) = c := by
  simp [absorbance, recoverConc, smul_mulVec, mulVec_smul, mulVec_mulVec, hL, smul_smul, hl.ne']

theorem recoverConc_leftInvOLS {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (c : S → ℝ) :
    recoverConc l (leftInvOLS E) (absorbance l E c) = c :=
  recover_absorbance hl (leftInvOLS_mul_self E hE) c

theorem error_propagation_exact {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) (δA : W → ℝ) :
    recoverConc l L (absorbance l E c + δA) - c = l⁻¹ • (L *ᵥ δA) := by
  simpa only [recoverConc, mulVec_add, smul_add, add_sub_cancel_left] using
    congrArg (fun z => (z + l⁻¹ • (L *ᵥ δA)) - c) (recover_absorbance hl hL c)

theorem error_propagation_bound [DecidableEq W] {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) (δA : W → ℝ) :
    ‖WithLp.toLp 2 (recoverConc l L (absorbance l E c + δA) - c)‖ ≤
      l⁻¹ * ‖toEuclideanCLM L‖ * ‖WithLp.toLp 2 δA‖ := by
  rw [error_propagation_exact hl hL, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((toEuclideanCLM L).le_opNorm _) (inv_nonneg.mpr hl.le)

private theorem injective_of_leftInv {E : Matrix W S ℝ} {L : Matrix S W ℝ}
    (hL : L * E = 1) : Function.Injective E.mulVec := by
  intro x y hxy
  simpa only [mulVec_mulVec, hL, one_mulVec] using congrArg L.mulVec hxy

theorem leftInv_gram_pythagoras {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    L * Lᵀ = leftInvOLS E * (leftInvOLS E)ᵀ +
      (L - leftInvOLS E) * (L - leftInvOLS E)ᵀ := by
  let D := L - leftInvOLS E
  have hDE : D * E = 0 := by
    simp [D, Matrix.sub_mul, hL, leftInvOLS_mul_self E (injective_of_leftInv hL)]
  have hcross : D * (leftInvOLS E)ᵀ = 0 := by
    rw [leftInvOLS, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hDE, Matrix.zero_mul]
  have hcross' : leftInvOLS E * Dᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hcross
  have hsum : leftInvOLS E + D = L := add_sub_cancel _ _
  calc
    L * Lᵀ = (leftInvOLS E + D) * (leftInvOLS E + D)ᵀ := by rw [hsum]
    _ = leftInvOLS E * (leftInvOLS E)ᵀ + D * Dᵀ := by
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, hcross, hcross', add_zero, zero_add]

omit [DecidableEq S] in
private theorem gram_quadratic_norm (M : Matrix S W ℝ) (v : S → ℝ) :
    v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

theorem leftInvOLS_gauss_markov_optimal {E : Matrix W S ℝ} {L : Matrix S W ℝ}
    (hL : L * E = 1) (v : S → ℝ) :
    v ⬝ᵥ ((leftInvOLS E * (leftInvOLS E)ᵀ) *ᵥ v) ≤ v ⬝ᵥ ((L * Lᵀ) *ᵥ v) := by
  rw [leftInv_gram_pythagoras hL, add_mulVec, dotProduct_add, le_add_iff_nonneg_right,
    gram_quadratic_norm]
  exact sq_nonneg _

theorem leftInvOLS_frobenius_sq_eq {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    (L * Lᵀ).trace = (leftInvOLS E * (leftInvOLS E)ᵀ).trace +
      ((L - leftInvOLS E) * (L - leftInvOLS E)ᵀ).trace := by
  rw [leftInv_gram_pythagoras hL, trace_add]

omit [DecidableEq S] in
private theorem trace_mul_transpose_eq (M : Matrix S W ℝ) :
    (M * Mᵀ).trace = ∑ i, ∑ j, (M i j) ^ 2 := by
  simp [trace, diag, Matrix.mul_apply, sq]

theorem leftInvOLS_frobenius_le {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    ∑ i, ∑ j, (leftInvOLS E i j) ^ 2 ≤ ∑ i, ∑ j, (L i j) ^ 2 := by
  rw [← trace_mul_transpose_eq, ← trace_mul_transpose_eq, leftInvOLS_frobenius_sq_eq hL,
    le_add_iff_nonneg_right, trace_mul_transpose_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem norm_transpose [DecidableEq W] (M : Matrix S W ℝ) :
    ‖toEuclideanCLM Mᵀ‖ = ‖toEuclideanCLM M‖ := by
  rw [toEuclideanCLM, ← conjTranspose_eq_transpose_of_trivial M,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map _

theorem leftInvOLS_opNorm_le [DecidableEq W] {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    ‖toEuclideanCLM (leftInvOLS E)‖ ≤ ‖toEuclideanCLM L‖ := by
  rw [← norm_transpose (leftInvOLS E), ← norm_transpose L]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply le_trans _ ((toEuclideanCLM Lᵀ).le_opNorm v)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WithLp.toLp 2 ((leftInvOLS E)ᵀ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖WithLp.toLp 2 (Lᵀ *ᵥ v.ofLp)‖ ^ 2
  simpa only [gram_quadratic_norm] using leftInvOLS_gauss_markov_optimal hL (WithLp.ofLp v)

private theorem normal_equations {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) :
    Eᵀ *ᵥ (absorbance l E (recoverConc l (leftInvOLS E) A) - A) = 0 := by
  have hunit := (isUnit_iff_isUnit_det _).mp (gram_posDef E hE).isUnit
  have hnormal : Eᵀ * (E * leftInvOLS E) = Eᵀ := by
    rw [← Matrix.mul_assoc, leftInvOLS]
    exact (gramMatrix E).mul_nonsing_inv_cancel_left _ hunit
  rw [mulVec_sub, absorbance, smul_mulVec, recoverConc, mulVec_smul E, smul_smul,
    mul_inv_cancel₀ hl.ne', one_smul, mulVec_mulVec A E, mulVec_mulVec, hnormal, sub_self]

theorem recoverConc_leftInvOLS_min_residual {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) :
    let cStar := recoverConc l (leftInvOLS E) A
    ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 =
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ^ 2 +
      ‖WithLp.toLp 2 (absorbance l E (c - cStar))‖ ^ 2 := by
  let cStar := recoverConc l (leftInvOLS E) A
  let r := absorbance l E cStar - A
  let d := absorbance l E (c - cStar)
  have hsplit : absorbance l E c - A = r + d := by
    dsimp only [r, d, absorbance]
    rw [mulVec_sub]
    abel
  have horth : d ⬝ᵥ r = 0 := by
    rw [dotProduct_comm]
    simp only [d, absorbance, smul_mulVec, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose]
    rw [show Eᵀ *ᵥ r = 0 from normal_equations hl E hE A, zero_dotProduct, smul_zero]
  change ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 =
    ‖WithLp.toLp 2 r‖ ^ 2 + ‖WithLp.toLp 2 d‖ ^ 2
  rw [hsplit, WithLp.toLp_add]
  simp only [sq]
  apply norm_add_sq_eq_norm_sq_add_norm_sq_real
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial] using horth

theorem recoverConc_leftInvOLS_min_residual_eq_iff {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) :
    let cStar := recoverConc l (leftInvOLS E) A
    ‖WithLp.toLp 2 (absorbance l E c - A)‖ =
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ↔ c = cStar := by
  let cStar := recoverConc l (leftInvOLS E) A
  constructor
  · intro heq
    have h := recoverConc_leftInvOLS_min_residual hl E hE A c
    rw [heq] at h
    have hz : ‖WithLp.toLp 2 (absorbance l E (c - cStar))‖ = 0 := by
      simpa only [sq_eq_zero_iff] using add_eq_left.mp h.symm
    have hd := (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hz)
    apply sub_eq_zero.mp
    apply absorbance_injective hl E hE
    simpa only [absorbance, mulVec_zero] using hd
  · rintro rfl
    rfl

end
end ChemPaperLib.AnalyticalChemistry.BeerLambert
