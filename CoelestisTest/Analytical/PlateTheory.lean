import Coelestis.Analytical.PlateTheory

/-!
# Tests for AN-05 · Plate theory of chromatography (finite-step transfer model)

1. **The hypotheses can hold together** (the statements are not vacuous): `q = 1/2` satisfies
   `0 ≤ q ≤ 1` and `0 ≤ q < 1`.
2. **Known answer from the recursion alone**: with `q = 1/2`, after two transfers the tubes hold
   `1/4, 1/2, 1/4` (computed by unfolding `plateFraction`, not from the binomial formula), and
   the binomial theorem gives the same `C(2, 1) (1/2)(1/2) = 1/2`.
3. **Known answer for the moments**: with `q = 1/2`, `n = 2`, the mean is `1`, the variance `1/2`,
   the plate number `2`, and the peak is at `⌊3 · 1/2⌋ = 1`.
4. **Edge case**: `q = 0` (no transfer, solute never leaves tube 0).
-/

namespace Coelestis.Analytical.Test

open Coelestis.Analytical Finset

/-- Test 1: the hypotheses of `plateFraction_nonneg` and `plateFraction_mode` are satisfiable. -/
example : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q < 1 := ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- Test 2a: two transfers with `q = 1/2`, straight from the recursion. -/
example : plateFraction (1 / 2) 2 0 = 1 / 4 ∧ plateFraction (1 / 2) 2 1 = 1 / 2 ∧
    plateFraction (1 / 2) 2 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [plateFraction] <;> norm_num

/-- Test 2b: the derived binomial formula agrees with the recursion value. -/
example : plateFraction (1 / 2) 2 1 = 1 / 2 := by
  rw [plateFraction_eq_binomial]; norm_num [Nat.choose]

/-- Test 3: mean `1`, variance `1/2`, plate number `2`, peak at tube `1`. -/
example : plateMean (1 / 2) 2 = 1 ∧ plateVariance (1 / 2) 2 = 1 / 2 ∧
    plateMean (1 / 2) 2 ^ 2 / plateVariance (1 / 2) 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [plateMean_eq]; norm_num
  · rw [plateVariance_eq]; norm_num
  · rw [plateNumber_eq]; norm_num

example : ⌊((2 : ℕ) + 1 : ℝ) * (1 / 2)⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Test 4: with `q = 0` nothing moves. -/
example (n : ℕ) : plateFraction 0 n 0 = 1 := by
  rw [plateFraction_eq_binomial]; simp

end Coelestis.Analytical.Test
