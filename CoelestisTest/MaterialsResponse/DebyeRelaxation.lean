import Coelestis.MaterialsResponse.DebyeRelaxation

/-!
# Tests for MR-05 · Debye relaxation

1. **The hypotheses can hold together**: `ε_∞ = 2`, `ε_s = 80` (water-like), `τ = 1` satisfy
   `ε_∞ < ε_s`, `τ > 0`; at `ω = 1` the loss is nonnegative and the Cole–Cole surjectivity
   theorem applies to the top point `(41, 39)` of the circle.
2. **Known answer**: with `ε_∞ = 2`, `ε_s = 6`, `τ = 1`, `ω = 1`:
   `ε(1) = 2 + 4/(1 + i) = 4 − 2i`, so `ε' = 4`, `ε'' = 2 = Δε/2` (the loss peak).
3. **Known answer**: with `ε_∞ = 1`, `ε_s = 11`, `τ = 1/2`, `ω = 4` (`ωτ = 2`):
   `ε' = 1 + 10/5 = 3`, `ε'' = 10·2/5 = 4`, and `(3 − 6)² + 4² = 5²`.
4. **Known answer**: the static value `ε(0) = ε_s`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Complex

/-- Test 1a: the hypotheses hold for water-like parameters and give a nonnegative loss. -/
theorem water_loss_nonneg : 0 ≤ -(debyeEps 2 80 1 1).im :=
  debyeLoss_nonneg (by norm_num) one_pos zero_le_one

/-- Test 1b: the top of the water-like Cole–Cole circle is reached at some `ω ≥ 0`. -/
theorem water_top_reached :
    ∃ ω : ℝ, 0 ≤ ω ∧ (debyeEps 2 80 1 ω).re = 41 ∧ -(debyeEps 2 80 1 ω).im = 39 :=
  debye_cole_cole_surj (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- Test 2a: `ε(1) = 4 − 2i` for `ε_∞ = 2`, `ε_s = 6`, `τ = 1`. -/
theorem eps_value : debyeEps 2 6 1 1 = 4 - 2 * I := by
  have h : (1 : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hq : (4 : ℂ) / (1 + I) = 2 - 2 * I := by
    rw [div_eq_iff h]
    ring_nf
    rw [I_sq]
    ring
  unfold debyeEps
  push_cast
  rw [mul_one, mul_one, show (6 : ℂ) - 2 = 4 by norm_num, hq]
  ring

/-- Test 2b: the loss at `ωτ = 1` is the peak value `Δε/2 = 2`. -/
theorem loss_peak_value : -(debyeEps 2 6 1 1).im = 2 := by
  rw [debyeEps_neg_im]; norm_num

/-- Test 2c: the peak criterion agrees: `ωτ = 1` gives `ε'' = Δε/2`. -/
theorem loss_peak_iff : -(debyeEps 2 6 1 1).im = (6 - 2) / 2 :=
  (debyeLoss_eq_half_iff (by norm_num) 1 1).mpr (by norm_num)

/-- Test 3: `ε' = 3`, `ε'' = 4` at `ωτ = 2`, on the circle of centre 6 and radius 5. -/
theorem parts_value :
    (debyeEps 1 11 (1 / 2) 4).re = 3 ∧ -(debyeEps 1 11 (1 / 2) 4).im = 4 ∧
      ((3 : ℝ) - (11 + 1) / 2) ^ 2 + 4 ^ 2 = ((11 - 1) / 2) ^ 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [debyeEps_re]; norm_num
  · rw [debyeEps_neg_im]; norm_num

/-- Test 4: static value `ε(0) = ε_s = 80`. -/
theorem static_value : debyeEps 2 80 1 0 = 80 := by
  simpa using debyeEps_zero 2 80 1

end Coelestis.MaterialsResponse.Test
