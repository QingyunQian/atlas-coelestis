import Coelestis.PhaseTransformations.HeterogeneousNucleation

/-!
# Tests for PT-08 · Heterogeneous nucleation on a flat substrate

1. **The hypotheses can hold together**: `θ = π/2`, `γ_lv = 1`, `γ_ls = γ_sv = 1`, `Δg_v = 2`
   satisfy Young's equation (`cos(π/2) = 0`), `0 < θ < π`, `0 < γ_lv`, `0 < Δg_v`, and `r = 1`
   is a positive radius.
2. **Known answer**: in that case `f(π/2) = 1/2`, the critical radius is `1` (as in PT-03) and the
   heterogeneous barrier is `(1/2)(4π/3) = 2π/3`; direct evaluation of `ΔG_het(1)` from the cap
   formulas (hemisphere: `V = 2π/3`, `A_cap = 2π`, `A_base = π`) gives `−4π/3 + 2π + 0 = 2π/3`.
3. **Geometry check**: at `θ = π` the cap is the full sphere: `V = 4πr³/3`, `A_cap = 4πr²`,
   `A_base = 0`.
4. **Known answer**: `f(0) = 0` (complete wetting).
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 1: Young's equation and the sign hypotheses hold together at `θ = π/2`. -/
example : (1 : ℝ) = 1 + 1 * cos (π / 2) ∧ 0 < π / 2 ∧ π / 2 < π ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 :=
  ⟨by simp, by positivity, by linarith [pi_pos], one_pos, two_pos⟩

private theorem young_half : (1 : ℝ) = 1 + 1 * cos (π / 2) := by simp

/-- Test 2: heterogeneous barrier at `θ = π/2` from the theorem. -/
example : hetNucleationFreeEnergy 1 1 1 2 (π / 2) (criticalRadius 1 2) = 2 * π / 3 := by
  rw [hetNucleationFreeEnergy_criticalRadius young_half one_pos two_pos, shapeFactor_pi_div_two,
    nucleationBarrier]
  ring

/-- Test 2: direct evaluation of the hemispherical cap at `r = 1` agrees. -/
example : hetNucleationFreeEnergy 1 1 1 2 (π / 2) 1 = 2 * π / 3 := by
  norm_num [hetNucleationFreeEnergy, capVolume, capArea, capBaseArea]
  ring

/-- Test 2: the theorem gives a zero derivative at `r = 1 = r*`. -/
example : HasDerivAt (hetNucleationFreeEnergy 1 1 1 2 (π / 2)) 0 1 :=
  (hasDerivAt_hetNucleationFreeEnergy_zero_iff young_half (by positivity)
    (by linarith [pi_pos]) two_pos one_pos).mpr (by norm_num [criticalRadius])

/-- Test 3: the full sphere at `θ = π`. -/
example (r : ℝ) : capVolume r π = 4 / 3 * π * r ^ 3 := by
  norm_num [capVolume]; ring

example (r : ℝ) : capArea r π = 4 * π * r ^ 2 := by
  norm_num [capArea]; ring

example (r : ℝ) : capBaseArea r π = 0 := by
  norm_num [capBaseArea]

/-- Test 4: `f(0) = 0`. -/
example : shapeFactor 0 = 0 := by
  norm_num [shapeFactor]

/-- Test: `f(π/3) = (5/2)(1/2)²/4 = 5/32`, strictly between `0` and `1`. -/
example : shapeFactor (π / 3) = 5 / 32 := by
  norm_num [shapeFactor]

end Coelestis.PhaseTransformations.Test
