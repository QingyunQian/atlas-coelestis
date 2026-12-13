import Coelestis.Microstructure.ParabolicGrainGrowth

/-!
# Tests for MK-07 · Parabolic grain growth

1. **The hypotheses can hold together** (the statements are not vacuous): `α = M = γ = 1`,
   `R₀ = 1` satisfy every positivity hypothesis; `parabolicRadius 1 1 1 1` is continuous, positive
   on `[0, 1]` and solves the growth law on `(0, 1)`, so it is a solution to which the parabolic law
   and the uniqueness theorem apply.
2. **Known answers**: with `α = 1/2`, `M = 2`, `γ = 3`, `R₀ = 1` the rate constant is
   `2 α M γ = 6`, so at `t = 4` the radius is `√(1 + 24) = 5`, the diameter law has `k = 8αMγ = 24`
   and `d² − d₀² = 100 − 4 = 96 = 24 · 4`; the driving rate at `R = 3` is `M · αγ / R = 1`.
-/

namespace Coelestis.Microstructure.Test.PGG

open Real Set Coelestis.Microstructure

/-- Witness: the explicit solution for `α = M = γ = R₀ = 1` fulfils all hypotheses of the
parabolic law on `[0, 1]`, which then returns `R(t)² − 1 = 2t`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, parabolicRadius 1 1 1 1 t ^ 2 - 1 ^ 2 = 2 * 1 * 1 * 1 * t := by
  refine grain_radius_sq_linear (parabolicRadius 1 1 1 1) ?_ ?_ ?_ ?_
  · exact fun _ ht => (parabolicRadius_hasDerivAt one_pos one_pos one_pos one_pos ht.1)
      |>.continuousAt.continuousWithinAt
  · exact fun _ ht => parabolicRadius_pos one_pos one_pos one_pos one_pos ht.1.le
  · exact fun _ ht => parabolicRadius_hasDerivAt one_pos one_pos one_pos one_pos ht.1.le
  · exact parabolicRadius_zero 1 1 1 one_pos

/-- Witness for uniqueness: the same solution is recovered as `parabolicRadius`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, parabolicRadius 1 1 1 1 t = parabolicRadius 1 1 1 1 t :=
  grain_radius_eq_parabolicRadius (parabolicRadius 1 1 1 1)
    (fun _ ht => (parabolicRadius_hasDerivAt one_pos one_pos one_pos one_pos ht.1)
      |>.continuousAt.continuousWithinAt)
    (fun _ ht => parabolicRadius_pos one_pos one_pos one_pos one_pos ht.1)
    (fun _ ht => parabolicRadius_hasDerivAt one_pos one_pos one_pos one_pos ht.1.le)
    (parabolicRadius_zero 1 1 1 one_pos)

/-- Known answer: `R(4) = 5` for `α = 1/2`, `M = 2`, `γ = 3`, `R₀ = 1`. -/
example : parabolicRadius (1 / 2) 2 3 1 4 = 5 := by
  rw [parabolicRadius, show (1 : ℝ) ^ 2 + 2 * (1 / 2) * 2 * 3 * 4 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Known answer: the diameter law with `k = 8 α M γ = 24` at `t = 4`: `d² − d₀² = 96`. -/
example : (2 * parabolicRadius (1 / 2) 2 3 1 4) ^ 2 - (2 * 1) ^ 2 = 96 := by
  rw [parabolicRadius_diameter (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)]
  norm_num

/-- Known answer: the growth rate `M · αγ / R` at `R = 3` is `1`. -/
example : boundaryVelocity 2 (drivingPressure (1 / 2) 3 3) = 1 := by
  rw [meanField_rate]; norm_num

/-- Known answer: the growth-exponent prefactor is `√(2 α M γ) = √6`. -/
example : Filter.Tendsto (fun t => parabolicRadius (1 / 2) 2 3 1 t / Real.sqrt t) Filter.atTop
    (nhds (Real.sqrt 6)) := by
  have h := parabolicRadius_div_sqrt_tendsto (R₀ := 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
  norm_num at h
  exact h

end Coelestis.Microstructure.Test.PGG
