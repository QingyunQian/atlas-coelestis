import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

/-- For mass two, the factors are the angular coefficient 1/12, the radial
Jacobian, and the mass to the power 2/3. -/
noncomputable def angularCoefficient (kernelCube : ℝ) : ℝ :=
  (1/12) * (4*Real.pi*kernelCube)^(1/3 : ℝ) * (2:ℝ)^(2/3 : ℝ)

private theorem angular_cube {k : ℝ} (hk : 0 ≤ k) :
    angularCoefficient k ^ 3 = Real.pi*k/108 := by
  unfold angularCoefficient
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*Real.pi*k),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  ring

theorem dipole_angular_margin {C : ℝ} (hC : 27/25 ≤ C) :
    angularCoefficient (400/1089) + 1/1000 < C*(1-(2:ℝ)^(-(1/3 : ℝ))) := by
  have hk : angularCoefficient (400/1089) < 221/1000 := by
    apply (Odd.pow_lt_pow (by decide : Odd 3)).mp
    rw [angular_cube (by norm_num)]
    linarith only [Real.pi_lt_d4]
  have hb : (2:ℝ)^(-(1/3 : ℝ)) < 794/1000 := by
    apply (Odd.pow_lt_pow (by decide : Odd 3)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ 1-(2:ℝ)^(-(1/3 : ℝ)) by linarith)]

theorem ordinary_young_angular_coefficient :
    234/1000 < angularCoefficient (4/9) := by
  apply (Odd.pow_lt_pow (by decide : Odd 3)).mp
  rw [angular_cube (by norm_num)]
  linarith only [Real.pi_gt_d4]

end PerdewSunFx.N2
