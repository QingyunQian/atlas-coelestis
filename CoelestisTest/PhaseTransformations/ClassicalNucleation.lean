import Coelestis.PhaseTransformations.ClassicalNucleation

/-!
# Tests for PT-03 · Classical nucleation

1. **The hypotheses can hold together**: `γ = 1`, `Δg = 2` satisfy `0 < γ` and `0 < Δg`, and
   `r = 1` is a positive radius.
2. **Known answer**: for `γ = 1`, `Δg = 2` the critical radius is `1`, the barrier is `4π/3`, and
   `ΔG(1) = 4π − 8π/3 = 4π/3` agrees with it; the theorems then give a zero derivative at `r = 1`.
3. **Known answer**: `ΔG(0) = 0`, and at `r = 3` (beyond `r*`) `ΔG(3) = 36π − 72π = −36π`, below
   the barrier, as the maximum theorem requires.
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 := ⟨one_pos, two_pos, one_pos⟩

/-- Test 2: the critical radius for `γ = 1`, `Δg = 2` is `1`. -/
theorem criticalRadius_one_two : criticalRadius 1 2 = 1 := by
  norm_num [criticalRadius]

/-- Test 2: the barrier for `γ = 1`, `Δg = 2` is `4π/3`. -/
theorem nucleationBarrier_one_two : nucleationBarrier 1 2 = 4 * π / 3 := by
  rw [nucleationBarrier]; ring

/-- Test 2: direct evaluation of `ΔG(1)` agrees with the barrier. -/
example : nucleationFreeEnergy 1 2 1 = 4 * π / 3 := by
  rw [nucleationFreeEnergy]; ring

example : nucleationFreeEnergy 1 2 (criticalRadius 1 2) = 4 * π / 3 := by
  rw [nucleationFreeEnergy_criticalRadius one_pos two_pos, nucleationBarrier_one_two]

/-- Test 2 checked against the theorem: `ΔG` has zero derivative at `r = 1`. -/
example : HasDerivAt (nucleationFreeEnergy 1 2) 0 1 :=
  (hasDerivAt_nucleationFreeEnergy_zero_iff two_pos one_pos).mpr criticalRadius_one_two.symm

/-- Test 3: `ΔG(0) = 0` and `ΔG(3) = −36π`. -/
example : nucleationFreeEnergy 1 2 0 = 0 := by
  norm_num [nucleationFreeEnergy]

example : nucleationFreeEnergy 1 2 3 = -36 * π := by
  rw [nucleationFreeEnergy]; ring

/-- Test 3 checked against the theorem: `ΔG(3)` lies below the barrier. -/
example : nucleationFreeEnergy 1 2 3 ≤ 4 * π / 3 := by
  have h := nucleationFreeEnergy_le_criticalRadius (γ := 1) (Δg := 2) (r := 3)
    one_pos two_pos (by norm_num)
  rwa [nucleationFreeEnergy_criticalRadius one_pos two_pos, nucleationBarrier_one_two] at h

end Coelestis.PhaseTransformations.Test
