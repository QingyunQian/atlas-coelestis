import Coelestis.Correlation.LowdinPartitioning

/-!
# Tests for CR-03 · Löwdin partitioning

1. **The hypotheses can hold together** (the statements are not vacuous): the block Hamiltonians
   below are Hermitian, `E` is not an eigenvalue of `H_QQ`, and nonzero eigenvectors exist.
2. **Known answers**, with a one-dimensional model space `P`:
   * the two-configuration model `H = [[0, g], [g, Δ]]` (the subsystem CI matrix of CR-02) with
     `g = 2`, `Δ = 3`: `H_eff(E) = g² / (E − Δ) = 4 / (E − 3)`. Its exact eigenvalues are
     `(Δ ∓ √(Δ² + 4g²)) / 2 = −1, 4`, and indeed `H_eff(−1) = −1`, `H_eff(4) = 4`; the eigenvector
     for `E = −1` is `(1, −1/2)`, and `d H_eff/dE (−1) = −g²/(E − Δ)² = −1/4`;
   * the 3×3 matrix `H = [[0, 1, 1], [1, 1, 0], [1, 0, 1]]` (`P` = first basis vector): here
     `H_eff(E) = 2 / (E − 1)`. Its eigenvalues `2` and `−1` satisfy `H_eff(2) = 2`,
     `H_eff(−1) = −1`. The third eigenvalue `1` has eigenvector `(0, 1, −1)` and lies at a
     pole, so it is excluded by the invertibility hypothesis.
-/

namespace Coelestis.Correlation.Test

open Matrix
open scoped ComplexOrder

/-! ### The two-configuration model `[[0, 2], [2, 3]]` -/

/-- Blocks of `[[0, 2], [2, 3]]`. -/
noncomputable abbrev A₂ : Matrix (Fin 1) (Fin 1) ℂ := !![0]
noncomputable abbrev B₂ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
noncomputable abbrev C₂ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
noncomputable abbrev D₂ : Matrix (Fin 1) (Fin 1) ℂ := !![3]

/-- Test 1a: the two-configuration Hamiltonian is Hermitian. -/
theorem pair_isHermitian : (fromBlocks A₂ B₂ C₂ D₂).IsHermitian := by
  refine IsHermitian.fromBlocks ?_ ?_ ?_ <;>
    · ext i j; fin_cases i; fin_cases j; simp

theorem pair_res_neg_one : ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂) = !![-4] := by
  ext i j; fin_cases i; fin_cases j; norm_num

/-- Test 1b: `E = −1` is not an eigenvalue of `H_QQ = 3`. -/
theorem pair_det_neg_one : ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂).det ≠ 0 := by
  rw [pair_res_neg_one]; norm_num

theorem pair_inv_neg_one : ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂)⁻¹ = !![-1 / 4] := by
  rw [pair_res_neg_one]
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i; fin_cases j; norm_num

/-- Test 2a: `H_eff(−1) = 4 / (−1 − 3) = −1`, so `E = −1 = H_eff(E)`. -/
theorem pair_effHam_neg_one : effHam A₂ B₂ C₂ D₂ (-1) = !![-1] := by
  rw [effHam, pair_inv_neg_one]
  ext i j; fin_cases i; fin_cases j; norm_num

theorem pair_res_four : ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂) = !![1] := by
  ext i j; fin_cases i; fin_cases j; norm_num

/-- Test 2b: `H_eff(4) = 4 / (4 − 3) = 4`, so the other eigenvalue `E = 4` also solves
`E = H_eff(E)`. -/
theorem pair_effHam_four : effHam A₂ B₂ C₂ D₂ 4 = !![4] := by
  rw [effHam, pair_res_four]
  have : (!![1] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = !![1] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i; fin_cases j; norm_num
  rw [this]
  ext i j; fin_cases i; fin_cases j; norm_num

/-- Test 2c: via CR-03.1, `(1, −1/2)` is an eigenvector of `[[0, 2], [2, 3]]` with eigenvalue `−1`. -/
example : fromBlocks A₂ B₂ C₂ D₂ *ᵥ Sum.elim ![1] ![-1 / 2] =
    (-1 : ℂ) • Sum.elim ![1] ![-1 / 2] := by
  rw [lowdin_eigenvector_iff _ _ _ _ _ pair_det_neg_one, pair_effHam_neg_one, pair_inv_neg_one]
  constructor
  · ext i; fin_cases i; norm_num
  · ext i; fin_cases i; norm_num [vecHead, mulVec, dotProduct]

/-- Test 1c: the hypotheses of CR-03.3 hold with a nonzero eigenvector. -/
example : ∃ v : Fin 1 ⊕ Fin 1 → ℂ, v ≠ 0 ∧ fromBlocks A₂ B₂ C₂ D₂ *ᵥ v = (-1 : ℂ) • v := by
  rw [lowdin_eigenvalue_iff _ _ _ _ _ pair_det_neg_one, pair_effHam_neg_one]
  refine ⟨![1], fun h => by simpa using congrFun h 0, ?_⟩
  ext i; fin_cases i; norm_num

/-- Test 2d: via CR-03.5, `−1` is in the spectrum of `[[0, 2], [2, 3]]`. -/
example : (-1 : ℂ) ∈ spectrum ℂ (fromBlocks A₂ B₂ C₂ D₂) := by
  rw [lowdin_spectrum_iff _ _ _ _ _ pair_det_neg_one, pair_effHam_neg_one, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det]
  norm_num

/-- Test 2e: via CR-03.4, `det(−1 − H) = 0`. -/
example : ((-1 : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) -
    fromBlocks A₂ B₂ C₂ D₂).det = 0 := by
  rw [lowdin_det _ _ _ _ _ pair_det_neg_one, pair_effHam_neg_one]
  norm_num

/-- Test 2f: `d H_eff/dE` at `E = −1` is `−g² / (E − Δ)² = −4/16 = −1/4`. -/
example : HasDerivAt (fun E => effHam A₂ B₂ C₂ D₂ E 0 0) (-1 / 4) (-1) := by
  have := effHam_hasDerivAt A₂ B₂ C₂ D₂ (-1) pair_det_neg_one 0 0
  rw [pair_inv_neg_one] at this
  convert this using 1
  norm_num

/-- Test 1d: the hypotheses of CR-03.6 and CR-03.9 hold for the two-configuration model. -/
example (E : ℝ) : (effHam A₂ B₂ C₂ D₂ (E : ℂ)).IsHermitian ∧
    (B₂ * ((E : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂)⁻¹ *
      ((E : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - D₂)⁻¹ * C₂).PosSemidef :=
  ⟨effHam_isHermitian _ _ _ _ pair_isHermitian E,
    effHam_coupling_posSemidef _ _ _ _ pair_isHermitian E⟩

/-! ### A 3×3 example `[[0, 1, 1], [1, 1, 0], [1, 0, 1]]` -/

/-- Blocks of `[[0, 1, 1], [1, 1, 0], [1, 0, 1]]` with `P` the first basis vector. -/
noncomputable abbrev A₃ : Matrix (Fin 1) (Fin 1) ℂ := !![0]
noncomputable abbrev B₃ : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
noncomputable abbrev C₃ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
noncomputable abbrev D₃ : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Test 1e: the 3×3 Hamiltonian is Hermitian. -/
example : (fromBlocks A₃ B₃ C₃ D₃).IsHermitian := by
  refine IsHermitian.fromBlocks ?_ ?_ ?_
  · ext i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · exact isHermitian_one

/-- Test 2g: `H_eff(2) = 2 / (2 − 1) = 2`. -/
example : effHam A₃ B₃ C₃ D₃ 2 = !![2] := by
  have h : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₃) = 1 := by
    rw [two_smul]; simp [D₃]
  rw [effHam, h, inv_one]
  ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Test 2h: `H_eff(−1) = 2 / (−1 − 1) = −1`. -/
example : effHam A₃ B₃ C₃ D₃ (-1) = !![-1] := by
  have h : ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₃) = (-2 : ℂ) • 1 := by
    rw [neg_smul, neg_smul, one_smul, two_smul, D₃]; abel
  have hinv : ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = (-1 / 2 : ℂ) • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num
  rw [effHam, h, hinv]
  ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Test 1f: `E = 2` is not an eigenvalue of `H_QQ = 1`, so CR-03.5 applies:
`2 ∈ spec H ↔ 2 ∈ spec H_eff(2)`. -/
example : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₃).det ≠ 0 := by
  rw [two_smul]; simp [D₃]

/-- Directly check the dark state, independent of the partitioning theorems. -/
example : (!![0, 1, 1; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
    ![0, 1, -1] = ![0, 1, -1] := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Its energy is excluded from the resolvent hypothesis. -/
example : (((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₃).det) = 0 := by
  simp [D₃]

end Coelestis.Correlation.Test
