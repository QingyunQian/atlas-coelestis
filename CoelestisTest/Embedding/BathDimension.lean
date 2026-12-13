import Coelestis.Embedding.BathDimension

/-!
# Tests for EM-02 · DMET bath dimension bound

1. **The hypotheses can hold together** (the statement is not vacuous): the half-filled two-orbital
   projector `P = ½ [[1, 1], [1, 1]]` (one fragment orbital, one environment orbital, one electron
   pair in the bonding orbital) is Hermitian and idempotent.
2. **Known answer**: for this `P` the environment block is `P_EE = [½]`, whose single eigenvalue is
   `½`, so there is exactly one bath orbital. The bound `≤ |A| = 1` is attained.
-/

namespace Coelestis.Embedding.Test

open Matrix

/-- One fragment orbital and one environment orbital, the bonding orbital `(|A⟩ + |E⟩)/√2` filled. -/
noncomputable def Phalf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ => 1 / 2

theorem Phalf_isHermitian : Phalf.IsHermitian := by
  ext i j; simp [Phalf, conjTranspose_apply]

theorem Phalf_idem : Phalf * Phalf = Phalf := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Phalf]
  norm_num

/-- Test 1: the hypotheses of `bath_dimension_le_fragment` are satisfiable. -/
example : ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, P.IsHermitian ∧ P * P = P :=
  ⟨Phalf, Phalf_isHermitian, Phalf_idem⟩

/-- Test 2a: the environment block of `Phalf` is the scalar `½`. -/
theorem Phalf_EE : Phalf.submatrix Sum.inr Sum.inr = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) := by
  ext i j
  fin_cases i; fin_cases j
  simp [Phalf, algebraMap_matrix_apply]

/-- Test 2b: its single eigenvalue is `½`. -/
theorem Phalf_eigenvalue (i : Fin 1) : (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i = 1 / 2 := by
  have h := (Phalf_isHermitian.submatrix Sum.inr).eigenvalues_mem_spectrum_real i
  generalize (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i = x at h ⊢
  rwa [Phalf_EE, spectrum.scalar_eq, Set.mem_singleton_iff] at h

/-- Test 2c: exactly one bath orbital, so the bound `≤ |A| = 1` is attained. -/
example : Nat.card {i : Fin 1 // (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
    (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1} = Fintype.card (Fin 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Phalf_eigenvalue]

example : Nat.card {i : Fin 1 // (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 0 ∧
    (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i ≠ 1} ≤ Fintype.card (Fin 1) :=
  bath_dimension_le_fragment Phalf Phalf_isHermitian Phalf_idem

end Coelestis.Embedding.Test
