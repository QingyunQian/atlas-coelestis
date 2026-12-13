import Conjectures.PerdewSunFx.N2Bridge.SphereProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric
open scoped InnerProductSpace Interval

noncomputable section

private theorem sphere_integral_zonal (w : UnitSphere3) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ η : UnitSphere3, f ⟪η.val,w.val⟫_ℝ ∂sphereArea) = 2*π * ∫ z in (-1:ℝ)..1, f z := by
  rw [← integral_map (φ := fun η : UnitSphere3 => ⟪η.val,w.val⟫_ℝ)
    (by fun_prop) hf.aestronglyMeasurable, sphereArea_map_inner, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π), smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]

theorem sphere_shell_distance {r s : ℝ} (w η : UnitSphere3) :
    dist (r • w.val) (s • η.val) = √(r^2+s^2-2*r*s*⟪η.val,w.val⟫_ℝ) := by
  rw [dist_eq_norm, ← sqrt_sq (norm_nonneg (r • w.val - s • η.val)), norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w.val η.val]
  simp [norm_smul, mem_sphere_zero_iff_norm.mp w.2, mem_sphere_zero_iff_norm.mp η.2]
  ring

private theorem shell_scalar_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ z in (-1:ℝ)..1, (√(r^2+s^2-2*r*s*z))⁻¹) = 2 / max r s := by
  let c := -(2*r*s)
  let d := r^2+s^2
  have hc : c ≠ 0 := by dsimp [c]; exact neg_ne_zero.mpr (by positivity)
  have heq : (∫ z in (-1:ℝ)..1, (√(r^2+s^2-2*r*s*z))⁻¹) =
      ∫ z in (-1:ℝ)..1, (c*z+d)^(-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    have hq : 0 ≤ c*z+d := by
      dsimp [c,d]
      nlinarith [sq_nonneg (r-s), mul_nonneg (mul_nonneg hr.le hs.le) (sub_nonneg.mpr hz.2)]
    dsimp only
    rw [rpow_neg hq, ← sqrt_eq_rpow]
    congr 2
    dsimp [c,d]; ring
  rw [heq, intervalIntegral.integral_comp_mul_add (fun x : ℝ => x^(-(1/2:ℝ))) hc d, integral_rpow (Or.inl (by norm_num))]
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    show c*1+d = (r-s)^2 by dsimp [c,d]; ring,
    show c*(-1)+d = (r+s)^2 by dsimp [c,d]; ring,
    sqrt_sq_eq_abs, sqrt_sq (by positivity : 0 ≤ r+s), smul_eq_mul]
  rcases le_total r s with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    dsimp [c]; field_simp; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    dsimp [c]; field_simp; ring

theorem sphereArea_newton_shell {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : UnitSphere3) :
    (∫ η : UnitSphere3, (dist (r • w.val) (s • η.val))⁻¹ ∂sphereArea) = 4*π / max r s := by
  simp_rw [sphere_shell_distance]
  rw [sphere_integral_zonal w (f := fun z => (√(r^2+s^2-2*r*s*z))⁻¹) (by fun_prop),
    shell_scalar_integral hr hs]
  ring

theorem sphereArea_dipole_shell {r s : ℝ} (hs : 0 < s) (hr : s < r) (w : UnitSphere3) :
    (∫ η : UnitSphere3, ⟪η.val,w.val⟫_ℝ / dist (r • w.val) (s • η.val) ∂sphereArea) =
      4*π*s / (3*r^2) := by
  simp_rw [sphere_shell_distance]
  rw [sphere_integral_zonal w (f := fun z => z / √(r^2+s^2-2*r*s*z)) (by fun_prop)]
  have h := (shellAverage_monopole_dipole r s hs hr).2
  unfold shellAverage at h
  simp only [id_eq] at h
  linear_combination (4*π) * h

end
end PerdewSunFx.N2
