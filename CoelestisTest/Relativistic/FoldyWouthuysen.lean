import Coelestis.Relativistic.FoldyWouthuysen

/-!
# Tests for RQ-04 · Foldy–Wouthuysen transformation of the free Dirac Hamiltonian

1. **The hypotheses can hold together**: `m = 3 > 0`, `c = 1 > 0`, momentum `p = (0, 0, 4)`;
   the main theorem then gives `U H Uᴴ = 5 β`, with upper-left entry `5` and lower-right `−5`.
2. **Known answers**: `p = 0` gives `U = 1` (with `c = m = 1`). For `m = 3`, `c = 1`,
   `p = (0, 0, 4)`: `E_p = 5`, and `U₀₀ = 2/√5`, `U₀₂ = 1/√5`. These are `cos(θ/2)` and
   `sin(θ/2)` for `tan θ = |p|/(mc) = 4/3` (`cos θ = 3/5`), as the exponential form
   `exp(β α·p̂ θ/2)` predicts.
-/

namespace Coelestis.Relativistic.Test

open Matrix Complex

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- Known answer: `E_p = 5` for `m = 3`, `c = 1`, `p = (0, 0, 4)`. -/
theorem diracEnergy_034 : diracEnergy 1 3 !₂[0, 0, 4] = 5 := by
  rw [diracEnergy, norm_sq_eq, show (5 : ℝ) = Real.sqrt (5 ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]]
  congr 1
  simp; norm_num

/-- Test 2: at rest the transformation is the identity. -/
example : foldyWouthuysen 1 1 0 = 1 := foldyWouthuysen_zero one_pos one_pos

/-- Test 1: the hypotheses hold and the transformed Hamiltonian is `5 β`. -/
example : foldyWouthuysen 1 3 !₂[0, 0, 4] * diracHamiltonian 1 3 !₂[0, 0, 4] *
      (foldyWouthuysen 1 3 !₂[0, 0, 4])ᴴ = (5 : ℂ) • diracBeta := by
  rw [foldyWouthuysen_conj_diracHamiltonian (by norm_num) one_pos, diracEnergy_034]
  norm_num

/-- Test 1, entries: upper block `+5`, lower block `−5`. -/
example : (foldyWouthuysen 1 3 !₂[0, 0, 4] * diracHamiltonian 1 3 !₂[0, 0, 4] *
      (foldyWouthuysen 1 3 !₂[0, 0, 4])ᴴ) 0 0 = 5 ∧
    (foldyWouthuysen 1 3 !₂[0, 0, 4] * diracHamiltonian 1 3 !₂[0, 0, 4] *
      (foldyWouthuysen 1 3 !₂[0, 0, 4])ᴴ) 3 3 = -5 := by
  rw [foldyWouthuysen_conj_upper (by norm_num) one_pos _ 0 0 (by decide) (by decide),
    foldyWouthuysen_conj_lower (by norm_num) one_pos _ 3 3 (by decide) (by decide),
    diracEnergy_034]
  norm_num

private theorem sqrt80 : Real.sqrt (2 * 5 * (5 + 3 * 1 ^ 2)) = 4 * Real.sqrt 5 := by
  rw [show (2 * 5 * (5 + 3 * 1 ^ 2) : ℝ) = 4 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Test 2: explicit entries `U₀₀ = 2/√5 = cos(θ/2)` and `U₀₂ = 1/√5 = sin(θ/2)`. -/
example : foldyWouthuysen 1 3 !₂[0, 0, 4] 0 0 = ((2 / Real.sqrt 5 : ℝ) : ℂ) ∧
    foldyWouthuysen 1 3 !₂[0, 0, 4] 0 2 = ((1 / Real.sqrt 5 : ℝ) : ℂ) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [foldyWouthuysen, diracEnergy_034, sqrt80]
  constructor
  · simp [diracAlphaDot, diracBeta, diracAlpha, Fin.sum_univ_three]
    field_simp; norm_num
  · simp [diracAlphaDot, diracBeta, diracAlpha, Fin.sum_univ_three]

end Coelestis.Relativistic.Test
