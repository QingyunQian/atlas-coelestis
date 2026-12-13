import Conjectures.PerdewSunFx.N2Bridge.RadialVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Filter
open scoped ENNReal

noncomputable section

private theorem radius_inclusion : MeasurePreserving (Subtype.val : Ioi (0:ℝ) → ℝ)
    (Measure.volumeIoiPow 2)
    ((volume.restrict (Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal (r^2))) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, Measure.volumeIoiPow,
    withDensity_apply _ (measurable_subtype_coe hs), withDensity_apply _ hs,
    setLIntegral_subtype measurableSet_Ioi _ (fun x : ℝ => ENNReal.ofReal (x^2)),
    Measure.restrict_restrict hs, Subtype.image_preimage_coe, inter_comm]

theorem measurePreserving_sphereRadius :
    MeasurePreserving (fun p : UnitSphere3 × ℝ => p.2 • p.1.val)
      (sphereProbability.prod radialVolume) volume := by
  have hp := (MeasurePreserving.id sphereArea).prod radius_inclusion
  have hm : Measurable (fun p : UnitSphere3 × ℝ => p.2 • p.1.val) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [sphereProbability, radialVolume, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*π)⁻¹),
    inv_mul_cancel₀ (by positivity : 4*π ≠ 0), ENNReal.ofReal_one, one_smul,
    ← hp.map_eq, Measure.map_map hm hp.measurable]
  exact polar_preserves.map_eq

theorem measurePreserving_radius :
    MeasurePreserving (fun x : Point3 => ‖x‖) volume radialVolume := by
  refine ⟨measurable_norm, ?_⟩
  rw [← measurePreserving_sphereRadius.map_eq, Measure.map_map measurable_norm
    measurePreserving_sphereRadius.measurable]
  calc
    _ = (sphereProbability.prod radialVolume).map Prod.snd := by
      apply Measure.map_congr
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae radialVolume_ae_pos] with p hp
      simp [norm_smul, abs_of_pos hp, mem_sphere_zero_iff_norm.mp p.1.2]
    _ = _ := measurePreserving_snd.map_eq

end
end PerdewSunFx.N2
