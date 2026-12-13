import Coelestis.SpecialRelativity.DopplerAberration

/-!
# Tests for SR-04 · Relativistic Doppler shift and aberration of light

Units with `c = 1`, wave of angular frequency `ω = 1`, boost speed `β = 3/5` (so `γ = 5/4`).

1. **The hypotheses can hold together** (the statements are not vacuous): `0 < c`, `0 < ω`,
   `|β| = 3/5 < 1`, and the unit directions `x̂ = (1, 0, 0)`, `ŷ = (0, 1, 0)` have norm `1`.
2. **Known answer** (longitudinal Doppler, `θ = 0`): computing the boost directly with Physlib's
   `boost_time_eq`, `ω' = γ (ω - β ω) = (5/4)(2/5) = 1/2`; and `√((1 - β)/(1 + β)) = √(1/4) = 1/2`,
   in agreement with `doppler_longitudinal`.
3. **Known answer** (aberration of a wave at right angles, `θ = π/2`): for `n̂ = ŷ`,
   `cos θ' = (0 - 3/5)/(1 - 0) = -3/5`; the wave is seen tilted backwards. Its frequency is
   `ω' = γ ω = 5/4` (the transverse Doppler shift seen by the moving observer).
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector LorentzGroup

/-- `|3/5| < 1`. -/
theorem abs_β35 : |(3 / 5 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num

/-- The unit vector `x̂` along the boost. -/
noncomputable def xhat : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
/-- The unit vector `ŷ` transverse to the boost. -/
noncomputable def yhat : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

theorem norm_xhat : ‖xhat‖ = 1 := by simp [xhat]
theorem norm_yhat : ‖yhat‖ = 1 := by simp [yhat]

/-- Test 1: all hypotheses of `aberration` hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ |(3 / 5 : ℝ)| < 1 ∧ ‖xhat‖ = 1 ∧ ‖yhat‖ = 1 :=
  ⟨one_pos, one_pos, abs_β35, norm_xhat, norm_yhat⟩

/-- `γ(3/5) = 5/4`. -/
theorem γ_β35 : γ (3 / 5) = 5 / 4 := by
  rw [γ, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 2a: the boosted frequency for `n̂ = x̂`, computed from Physlib's boost directly. -/
theorem boosted_frequency_xhat :
    1 * (boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 xhat).timeComponent = 1 / 2 := by
  rw [timeComponent, boost_time_eq, γ_β35]
  simp [waveVector, xhat]
  norm_num

/-- Test 2b: the closed form `√((1 - β)/(1 + β))` at `β = 3/5` is `1/2`. -/
theorem sqrt_ratio_β35 : √((1 - 3 / 5 : ℝ) / (1 + 3 / 5)) = 1 / 2 := by
  rw [show (1 - 3 / 5 : ℝ) / (1 + 3 / 5) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 2c: `doppler_longitudinal` agrees with the direct computation. -/
example : 1 * (boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 xhat).timeComponent / 1 =
    1 / 2 := by
  rw [xhat, doppler_longitudinal one_pos one_pos abs_β35, sqrt_ratio_β35]

/-- Test 3a: the aberration of a wave travelling along `ŷ` gives `cos θ' = -3/5`. -/
example : (boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 yhat).spatialPart 0 /
    ‖(boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 yhat).spatialPart‖ = -(3 / 5) := by
  rw [aberration one_pos one_pos abs_β35 norm_yhat]
  simp [yhat]

/-- Test 3b: the transverse wave's frequency in the moving frame is `γ ω = 5/4`. -/
example : 1 * (boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 yhat).timeComponent = 5 / 4 := by
  rw [doppler_frequency yhat one_pos abs_β35, γ_β35]
  simp [yhat]

/-- Test 3c: the transverse component is unchanged, `k'_y = ω/c = 1`. -/
example : (boost (0 : Fin 3) (3 / 5) abs_β35 • waveVector 1 1 yhat).spatialPart 1 = 1 := by
  rw [boost_waveVector_transverse yhat abs_β35 (by decide)]
  simp [yhat]

end Coelestis.SpecialRelativity.Test
