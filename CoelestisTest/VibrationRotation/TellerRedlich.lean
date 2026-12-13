import Coelestis.VibrationRotation.TellerRedlich

/-!
# Tests for VR-07 · Teller–Redlich product rule

1. **The hypotheses can hold together**: masses `(4, 1)` and `(8, 1)` are positive and the
   coupled force-constant matrix `K = [[2, -1], [-1, 2]]` is symmetric with `det K = 3 ≠ 0`.
2. **Known answer**: for masses `(4, 1)` and `K = diagonal (2, 3)` the mass-weighted Hessian is
   `diagonal (1/2, 3)`, so `Π ω_k² = 3/2 = det K / det M = 6 / 4`.
3. **Known answer**: for the coupled `K` and masses `(1, 1)`, `Π ω_k² = det K = 3`.
4. **Known answer**: substituting the first mass `4 → 8` halves the frequency product:
   `Π ω'² / Π ω² = (4/8)(1/1) = 1/2`.
-/

namespace Coelestis.VibrationRotation.Test

open Matrix

/-- Two coupled coordinates with force constants `2` and coupling `-1`. -/
def Kc : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

theorem Kc_hermitian : Kc.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Kc]

theorem Kc_det : Kc.det = 3 := by
  rw [det_fin_two]; norm_num [Kc]

theorem pos_41 : ∀ i, (0 : ℝ) < ![4, 1] i := by
  intro i; fin_cases i <;> norm_num

theorem pos_81 : ∀ i, (0 : ℝ) < ![8, 1] i := by
  intro i; fin_cases i <;> norm_num

/-- Test 1: the hypotheses of `tellerRedlich` hold together. -/
example : Kc.IsHermitian ∧ (∀ i, (0 : ℝ) < ![4, 1] i) ∧ (∀ i, (0 : ℝ) < ![8, 1] i) ∧
    Kc.det ≠ 0 :=
  ⟨Kc_hermitian, pos_41, pos_81, by rw [Kc_det]; norm_num⟩

/-- Test 2a: the mass-weighted Hessian of `diagonal (2, 3)` with masses `(4, 1)`. -/
example : massWeightedHessian ![4, 1] (diagonal ![2, 3]) = diagonal ![1 / 2, 3] := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [massWeightedHessian, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [h4]

/-- Test 2b: the product of squared frequencies for that system is `3/2`. -/
example : ∏ k, sqFrequencies ![4, 1] (diagonal ![2, 3]) (isHermitian_diagonal _) k = 3 / 2 := by
  have hdet := (isHermitian_conjTranspose_mul_mul
    (diagonal fun i => (Real.sqrt (![4, 1] i))⁻¹) (isHermitian_diagonal ![2, 3])).det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hdet
  rw [sqFrequencies, ← hdet]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, det_diagonal]
  simp [Fin.prod_univ_two, h4]
  norm_num

/-- Test 3: unit masses and the coupled `K` give `Π ω_k² = det K = 3`. -/
example : ∏ k, sqFrequencies ![1, 1] Kc Kc_hermitian k = 3 := by
  rw [prod_sqFrequencies _ _ _ (by intro i; fin_cases i <;> norm_num), Kc_det]
  simp [Fin.prod_univ_two]

/-- Test 4: doubling the first mass halves the frequency product. -/
example : (∏ k, sqFrequencies ![8, 1] Kc Kc_hermitian k) /
    (∏ k, sqFrequencies ![4, 1] Kc Kc_hermitian k) = 1 / 2 := by
  rw [tellerRedlich _ _ _ _ pos_41 pos_81 (by rw [Kc_det]; norm_num)]
  simp [Fin.prod_univ_two]; norm_num

end Coelestis.VibrationRotation.Test
