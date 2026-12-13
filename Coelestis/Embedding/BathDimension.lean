import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# EM-02 · DMET bath dimension bound (proof)

Proof of the statement in `CoelestisStatements/Embedding/BathDimension.lean`, under the same name:
for a Hermitian idempotent density matrix `P` on fragment `A` and environment `E`, the number of
eigenvalues of the environment block `P_EE` that are neither 0 nor 1 (the bath orbitals) is at most
`|A|`.

Proof sketch:
1. The EE block of `P * P = P` gives `P_EE - P_EE * P_EE = P_EA * P_AE`.
2. The spectral theorem gives `P_EE - P_EE * P_EE = U diag(λ - λ²) U*`, so its rank is
   `#{λ - λ² ≠ 0} = #{λ ≠ 0 ∧ λ ≠ 1}`.
3. `rank (P_EA * P_AE) ≤ rank P_EA ≤ |A|`.

Originally written for the retired theory multi-agent pilot (MAS_QAS project E, task T4); recovered
from commit fa55326 unchanged in substance. Catalogue id EM-02 (proposition EM-02.1).
-/

namespace Coelestis.Embedding

open Matrix Unitary

theorem bath_dimension_le_fragment {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian)
    (hidem : P * P = P) :
    Nat.card {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
      (hP.submatrix Sum.inr).eigenvalues i ≠ 1} ≤ Fintype.card A := by
  have hM : (P.submatrix Sum.inr Sum.inr).IsHermitian := hP.submatrix Sum.inr
  set ev := (hP.submatrix Sum.inr).eigenvalues
  -- Step 1: the EE block of P * P = P.
  have hblock : P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr * P.submatrix Sum.inr Sum.inr
      = P.submatrix Sum.inr Sum.inl * P.submatrix Sum.inl Sum.inr := by
    refine Matrix.ext fun i j => ?_
    have h := congrArg (fun Q => Q (Sum.inr i) (Sum.inr j)) hidem
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [submatrix_apply]
    rw [← h]
    ring
  -- Step 2: diagonalize, then count the nonzero diagonal entries.
  have hspec : P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr * P.submatrix Sum.inr Sum.inr
      = conjStarAlgAut 𝕜 _ hM.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ fun i => ev i - ev i * ev i)) := by
    have hd : diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ fun i => ev i - ev i * ev i) =
        diagonal (RCLike.ofReal ∘ ev) - diagonal (RCLike.ofReal ∘ ev) * diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hd, map_sub, map_mul, ← hM.spectral_theorem]
  have hrank : (P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr * P.submatrix Sum.inr Sum.inr).rank
      = Fintype.card {i : E // ev i - ev i * ev i ≠ 0} := by
    rw [hspec, conjStarAlgAut_apply, ← coe_star]
    simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [RCLike.algebraMap_eq_ofReal]; norm_cast)
  have hcard : Nat.card {i : E // ev i ≠ 0 ∧ ev i ≠ 1} = Fintype.card {i : E // ev i - ev i * ev i ≠ 0} := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [show ev i - ev i * ev i = ev i * (1 - ev i) by ring, mul_ne_zero_iff, sub_ne_zero,
      ne_comm (a := (1 : ℝ))]
  -- Step 3: the rank of a product is at most the width of its left factor.
  calc Nat.card {i : E // ev i ≠ 0 ∧ ev i ≠ 1}
      = (P.submatrix Sum.inr Sum.inr - P.submatrix Sum.inr Sum.inr * P.submatrix Sum.inr Sum.inr).rank := by
        rw [hcard, hrank]
    _ = (P.submatrix Sum.inr Sum.inl * P.submatrix Sum.inl Sum.inr).rank := by rw [hblock]
    _ ≤ (P.submatrix Sum.inr Sum.inl).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card A := rank_le_card_width _

end Coelestis.Embedding
