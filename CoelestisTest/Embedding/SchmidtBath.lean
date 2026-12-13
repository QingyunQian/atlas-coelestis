import Coelestis.Embedding.SchmidtBath

/-!
# Tests for EM-01 · Schmidt bath from a mean-field one-particle density matrix

1. **The hypotheses can hold together** (the statements are not vacuous):
   * matrix level (EM-01.1 to EM-01.5): the half-filled two-orbital projector
     `P = ½ [[1, 1], [1, 1]]` (one fragment orbital, one environment orbital, bonding orbital
     filled) and the projector `diag(0, 1)` (only the environment orbital filled);
   * state level (EM-01.6): the two-electron configuration `|{0, 1}⟩` in two spin orbitals, with
     mode 0 the fragment and mode 1 the environment.
2. **Known answers**:
   * for `P = diag(0, 1)` the environment orbital is a core orbital (eigenvalue `1` of `P_EE = [1]`),
     there is one core orbital, and the embedding part `P − Q` holds `tr P − 1 = 0` electrons;
   * for `P = ½ [[1, 1], [1, 1]]` there is no core orbital (the single eigenvalue `½` is a bath
     eigenvalue), so `Q = 0`;
   * for `|{0, 1}⟩` the one-particle density matrix is the identity, the environment orbital is a
     core orbital, and the factorization of EM-01.6 has exactly one core orbital and one embedding
     orbital (`nC = 1`, `nE = 2 − 1 = 1`).
-/

namespace Coelestis.Embedding.SchmidtBathTest

open Matrix QM.ManyBody

/-! ### Matrix level -/

/-- One fragment orbital, one environment orbital, the bonding orbital `(|A⟩ + |E⟩)/√2` filled. -/
noncomputable def Phalf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ => 1 / 2

theorem Phalf_isHermitian : Phalf.IsHermitian := by
  ext i j; simp [Phalf, conjTranspose_apply]

theorem Phalf_idem : Phalf * Phalf = Phalf := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Phalf]
  norm_num

/-- Only the environment orbital filled: `P = diag(0, 1)`. -/
def Penv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := diagonal (Sum.elim 0 1)

theorem Penv_isHermitian : Penv.IsHermitian := by
  rw [Penv]; exact isHermitian_diagonal _

theorem Penv_idem : Penv * Penv = Penv := by
  rw [Penv, diagonal_mul_diagonal]
  congr 1
  funext x
  rcases x with a | i <;> simp

/-- Test 1a: the hypotheses of the matrix-level statements are satisfiable. -/
example : ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, P.IsHermitian ∧ P * P = P :=
  ⟨Phalf, Phalf_isHermitian, Phalf_idem⟩

/-- `P_EE` of `Penv` is the `1 × 1` identity. -/
theorem Penv_EE : Penv.submatrix Sum.inr Sum.inr = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Penv]

/-- Its single eigenvalue is `1`: the environment orbital is a core orbital. -/
theorem Penv_eigenvalue (i : Fin 1) : (Penv_isHermitian.submatrix Sum.inr).eigenvalues i = 1 := by
  have h := (Penv_isHermitian.submatrix Sum.inr).eigenvalues_mem_spectrum_real i
  generalize (Penv_isHermitian.submatrix Sum.inr).eigenvalues i = x at h ⊢
  rwa [Penv_EE, spectrum.one_eq, Set.mem_singleton_iff] at h

/-- Test 2a (known answer, EM-01.1): the eigenvalue `1` lies in `[0, 1]`, as it must. -/
example : 0 ≤ (Penv_isHermitian.submatrix Sum.inr).eigenvalues 0 ∧
    (Penv_isHermitian.submatrix Sum.inr).eigenvalues 0 ≤ 1 :=
  env_eigenvalue_mem_Icc Penv Penv_isHermitian Penv_idem 0

/-- Test 2b (known answer, EM-01.5): for `diag(0, 1)` there is exactly one core orbital, and the
embedding part `P − Q` carries `tr P − 1 = 0` electrons. -/
example : Fintype.card {i : Fin 1 // (Penv_isHermitian.submatrix Sum.inr).eigenvalues i = 1} = 1 ∧
    (Penv - ∑ i : {i : Fin 1 // (Penv_isHermitian.submatrix Sum.inr).eigenvalues i = 1},
      vecMulVec (Sum.elim 0 ⇑((Penv_isHermitian.submatrix Sum.inr).eigenvectorBasis i))
        (star (Sum.elim 0 ⇑((Penv_isHermitian.submatrix Sum.inr).eigenvectorBasis i)) :
          Fin 1 ⊕ Fin 1 → ℝ)).trace = 0 := by
  have hcard : Fintype.card {i : Fin 1 //
      (Penv_isHermitian.submatrix Sum.inr).eigenvalues i = 1} = 1 := by
    rw [Fintype.card_subtype]
    simp [Penv_eigenvalue]
  refine ⟨hcard, ?_⟩
  have h := (occupied_space_split Penv Penv_isHermitian Penv_idem).2.2.2.2.2
  rw [h, hcard]
  simp [Penv, trace, Fintype.sum_sum_type]

/-- The single eigenvalue of `P_EE` for `Phalf` is `½`. -/
theorem Phalf_eigenvalue (i : Fin 1) :
    (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i = 1 / 2 := by
  have h := (Phalf_isHermitian.submatrix Sum.inr).eigenvalues_mem_spectrum_real i
  have hEE : Phalf.submatrix Sum.inr Sum.inr =
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Phalf, algebraMap_matrix_apply]
  generalize (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i = x at h ⊢
  rwa [hEE, spectrum.scalar_eq, Set.mem_singleton_iff] at h

/-- Test 2c (known answer): for the bonding orbital there is no core orbital. -/
example : Fintype.card {i : Fin 1 // (Phalf_isHermitian.submatrix Sum.inr).eigenvalues i = 1} = 0 := by
  rw [Fintype.card_subtype]
  simp [Phalf_eigenvalue]

/-! ### State level -/

/-- The configuration `|{0, 1}⟩`: both spin orbitals filled. -/
noncomputable def conf₀₁ : Fock 2 := EuclideanSpace.single ({0, 1} : Finset (Fin 2)) 1

/-- Mode `0` is the fragment orbital, mode `1` the environment orbital. -/
def eAE : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

theorem rdm1_conf₀₁ : rdm1 conf₀₁ = 1 := by
  rw [conf₀₁, rdm1_single, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem conf₀₁_P : (rdm1 conf₀₁)ᵀ.submatrix eAE eAE = 1 := by
  rw [rdm1_conf₀₁, transpose_one, submatrix_one_equiv]

/-- Test 1b: the hypotheses of `slater_factorizes_embedding_core` are satisfiable. -/
theorem conf₀₁_hyp : IsNState 2 conf₀₁ ∧ rdm1 conf₀₁ * rdm1 conf₀₁ = rdm1 conf₀₁ ∧
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian ∧
    (rdm1 conf₀₁)ᵀ.submatrix eAE eAE = 1 := by
  refine ⟨?_, by rw [rdm1_conf₀₁, one_mul], isHermitian_one, conf₀₁_P⟩
  have h := isNState_single (M := 2) ({0, 1} : Finset (Fin 2))
  rwa [Finset.card_pair (by decide)] at h

theorem one_eigenvalue (i : Fin 1) :
    ((isHermitian_one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian).submatrix
      Sum.inr).eigenvalues i = 1 := by
  have h := ((isHermitian_one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian).submatrix
      Sum.inr).eigenvalues_mem_spectrum_real i
  generalize ((isHermitian_one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).IsHermitian).submatrix
      Sum.inr).eigenvalues i = x at h ⊢
  rwa [submatrix_one _ Sum.inr_injective, spectrum.one_eq, Set.mem_singleton_iff] at h

/-- Test 2d (known answer, EM-01.6): for `|{0, 1}⟩` the factorization has one core orbital and one
embedding orbital. -/
example : ∃ nE nC : ℕ, nE = 1 ∧ nC = 1 ∧ nE + nC = 2 := by
  obtain ⟨nE, nC, hN, σ, -, -, -, -, -, -, -, -⟩ := slater_factorizes_embedding_core eAE
    conf₀₁_hyp.1 conf₀₁_hyp.2.1 1 isHermitian_one conf₀₁_hyp.2.2.2
  have hC : nC = 1 := by
    rw [← Fintype.card_fin nC, Fintype.card_congr σ, Fintype.card_subtype]
    simp [one_eigenvalue]
  exact ⟨nE, nC, by omega, hC, hN⟩

end Coelestis.Embedding.SchmidtBathTest
