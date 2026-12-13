import Conjectures.PerdewSunFx.N2Bridge.SphereMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal

noncomputable section

/-- Physical radial volume on the positive half-line. -/
def radialVolume : Measure ℝ :=
  ENNReal.ofReal (4*π) • (volume.restrict (Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal (r^2))

instance : SFinite radialVolume := by unfold radialVolume; infer_instance
instance : NullSingletonClass radialVolume where
  measure_singleton x := by rw [radialVolume, smul_apply, measure_singleton, smul_zero]

def sphereProbability : Measure UnitSphere3 := ENNReal.ofReal ((4*π)⁻¹) • sphereArea

instance : IsProbabilityMeasure sphereProbability := by
  constructor
  have ha : sphereArea univ = ENNReal.ofReal (4*π) := by
    rw [← sphereArea_real_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [sphereProbability, smul_apply, smul_eq_mul, ha, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*π)⁻¹),
    inv_mul_cancel₀ (by positivity : 4*π ≠ 0), ENNReal.ofReal_one]

theorem radialVolume_ae_pos : ∀ᵐ r ∂radialVolume, 0 < r :=
  Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ))))) _

theorem integral_radialVolume (f : ℝ → ℝ) :
    (∫ r, f r ∂radialVolume) = 4*π * ∫ r in Ioi (0:ℝ), r^2 * f r := by
  rw [radialVolume, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*π), ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem integral_norm_eq_radialVolume (f : ℝ → ℝ) :
    (∫ x : Point3, f ‖x‖) = ∫ r, f r ∂radialVolume := by
  rw [integral_fun_norm_addHaar (volume : Measure Point3), integral_radialVolume]
  simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3), smul_eq_mul]
  ring

theorem integrable_norm_iff_radialVolume (f : ℝ → ℝ) :
    Integrable (fun x : Point3 => f ‖x‖) ↔ Integrable f radialVolume := by
  rw [integrable_fun_norm_addHaar (volume : Measure Point3), radialVolume,
    integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [IntegrableOn, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem integral_sphereProbability (f : UnitSphere3 → ℝ) :
    (∫ ω, f ω ∂sphereProbability) = (4*π)⁻¹ * ∫ ω, f ω ∂sphereArea := by
  rw [sphereProbability, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integral_radialVolume_sphereProbability {f : Point3 → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r, ∫ ω : UnitSphere3, f (r • ω.val) ∂sphereProbability ∂radialVolume := by
  rw [integral_spherical_coordinates hf, integral_radialVolume]
  simp_rw [integral_sphereProbability, mul_left_comm (_^2) ((4*π)⁻¹)]
  rw [integral_const_mul]
  field_simp

end
end PerdewSunFx.N2
