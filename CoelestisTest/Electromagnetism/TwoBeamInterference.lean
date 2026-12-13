import Coelestis.Electromagnetism.TwoBeamInterference

/-!
# Tests for EL-03 · Two-beam interference

1. **The hypotheses can hold together** (the statements are not vacuous): `I₁ = 4`, `I₂ = 1`
   satisfy `0 ≤ I₁`, `0 ≤ I₂`, `0 < I₁ + I₂`, and `I₁ = I₂ = 1` satisfies them with `I₁ = I₂`.
2. **Known answers**:
   - beams of intensity 4 and 1 give bright and dark fringes `9 = (2 + 1)²` and `1 = (2 − 1)²`, and
     visibility `(9 − 1)/(9 + 1) = 4/5`;
   - two unit beams in antiphase (`δ = π`) cancel completely, intensity 0; in phase they give 4,
     not 2;
   - two equal beams have visibility 1.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Test 1: the hypotheses of `visibility_eq_one_iff` are satisfiable, both with and without
`I₁ = I₂`. -/
example : (0 : ℝ) ≤ 4 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 4 + 1 := by norm_num
example : (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 + 1 := by norm_num

/-- Test 2a: `√(4 · 1) = 2`. -/
theorem sqrt_four_mul_one : Real.sqrt (4 * 1) = 2 := by
  rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 2b: beams of intensity 4 and 1 give a bright fringe of 9 ... -/
example : IsGreatest (Set.range (fringe 4 1)) 9 := by
  have := fringe_isGreatest 4 1
  rwa [sqrt_four_mul_one, show (4 : ℝ) + 1 + 2 * 2 = 9 by norm_num] at this

/-- ... a dark fringe of 1 ... -/
example : IsLeast (Set.range (fringe 4 1)) 1 := by
  have := fringe_isLeast 4 1
  rwa [sqrt_four_mul_one, show (4 : ℝ) + 1 - 2 * 2 = 1 by norm_num] at this

/-- ... and visibility `4/5`. -/
example : visibility 4 1 = 4 / 5 := by
  rw [visibility_eq, sqrt_four_mul_one]
  norm_num

/-- Test 2c: two unit beams in antiphase cancel (dark fringe of zero intensity). -/
example : intensity (Real.sqrt 1 * Complex.exp ((Real.pi : ℝ) * Complex.I) +
    Real.sqrt 1 * Complex.exp ((0 : ℝ) * Complex.I)) = 0 := by
  rw [two_beam_intensity (by norm_num) (by norm_num), fringe]
  norm_num

/-- Test 2d: two unit beams in phase give intensity 4, not `1 + 1 = 2`. -/
example : intensity (Real.sqrt 1 * Complex.exp ((0 : ℝ) * Complex.I) +
    Real.sqrt 1 * Complex.exp ((0 : ℝ) * Complex.I)) = 4 := by
  rw [two_beam_intensity (by norm_num) (by norm_num), fringe]
  norm_num

/-- Test 2e: equal beams have full visibility. -/
example : visibility 1 1 = 1 :=
  (visibility_eq_one_iff (by norm_num) (by norm_num) (by norm_num)).mpr rfl

end Coelestis.Electromagnetism.Test
