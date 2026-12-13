import Conjectures.PerdewSunFx.N2.SlackCurvature

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Real Set

theorem rpow_four_thirds_chord_bound (s : ℝ) (hs₁ : -1 ≤ s) (hs₂ : s ≤ 1) :
    ((1+s)/2) ^ (4/3 : ℝ) + ((1-s)/2) ^ (4/3 : ℝ) ≤
      1 - (1 - (2 : ℝ) ^ (-(1/3 : ℝ))) * (1-s^2) := by
  have h₀ : splitProfile 0 = (2 : ℝ)^(-(1/3 : ℝ)) := by
    simp only [splitProfile,sqrt_zero,add_zero,sub_zero,one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Real.rpow_neg (by norm_num), ← two_mul, mul_comm, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have h₁ : splitProfile 1 = 1 := by norm_num [splitProfile,Real.zero_rpow]
  have hsq := (sq_le_one_iff_abs_le_one s).2 (abs_le.mpr ⟨hs₁,hs₂⟩)
  have h := splitProfile_strictConvexOn.convexOn.2 (x := 0) (y := 1)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (sub_nonneg.mpr hsq) (sq_nonneg s) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,h₀,h₁] at h
  have hv : splitProfile (s^2) = ((1+s)/2)^(4/3 : ℝ) + ((1-s)/2)^(4/3 : ℝ) := by
    rw [splitProfile, sqrt_sq_eq_abs]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  rw [hv] at h
  linarith only [h]

end PerdewSunFx.N2
