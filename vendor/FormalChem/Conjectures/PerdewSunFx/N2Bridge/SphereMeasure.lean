import Conjectures.PerdewSunFx.N2.RadialN2Bound
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory Set Metric Real Filter
open scoped InnerProductSpace ENNReal Topology Interval

noncomputable section

abbrev UnitSphere3 := sphere (0 : Point3) 1

def sphereArea : Measure UnitSphere3 := (volume : Measure Point3).toSphere

instance : IsFiniteMeasure sphereArea := inferInstanceAs (IsFiniteMeasure (volume : Measure Point3).toSphere)

theorem sphereArea_real_univ : sphereArea.real univ = 4 * π := by
  rw [sphereArea, Measure.toSphere_real_apply_univ]
  simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

def polarPoint (p : UnitSphere3 × Ioi (0:ℝ)) : Point3 := p.2.val • p.1.val

theorem polar_preserves : MeasurePreserving polarPoint
    (sphereArea.prod (.volumeIoiPow 2)) volume := by
  let e := homeomorphUnitSphereProd Point3
  have he : MeasurePreserving e (volume.comap Subtype.val) (sphereArea.prod (.volumeIoiPow 2)) := by
    simpa [e, sphereArea] using (volume : Measure Point3).measurePreserving_homeomorphUnitSphereProd
  have hs := he.symm (e := e.toMeasurableEquiv)
  have hc := measurePreserving_subtype_coe (μa := (volume : Measure Point3))
    (measurableSet_singleton (0 : Point3)).compl
  rw [restrict_compl_singleton] at hc
  exact hc.comp hs

private theorem polar_integrable {f : Point3 → ℝ} (hf : Integrable f) :
    Integrable (f ∘ polarPoint) (sphereArea.prod (.volumeIoiPow 2)) :=
  (polar_preserves.integrable_comp hf.aestronglyMeasurable).2 hf

theorem integral_spherical_coordinates {f : Point3 → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), r^2 * ∫ ω : UnitSphere3, f (r • ω.val) ∂sphereArea := by
  have emb : MeasurableEmbedding polarPoint :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:Point3)).compl).comp
      (homeomorphUnitSphereProd Point3).symm.measurableEmbedding
  rw [← polar_preserves.integral_comp emb f,
    integral_prod_symm (fun x => f (polarPoint x)) (polar_integrable hf)]
  change (∫ r : Ioi (0:ℝ), (∫ ω : UnitSphere3, f (r.val • ω.val) ∂sphereArea)
      ∂Measure.volumeIoiPow 2) = _
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  exact integral_subtype_comap (measurableSet_Ioi (a := (0:ℝ))) (fun r => r^2 * ∫ ω : UnitSphere3, f (r • ω.val) ∂sphereArea)

private theorem angular_continuous {f : Point3 → ℝ} (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ ω : UnitSphere3, f (r • ω.val) ∂sphereArea) := by
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := sphereArea) (f := fun (r : ℝ) (ω : UnitSphere3) => f (r • ω.val))
    (show Continuous _ from hf.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
    isCompact_univ

private theorem integral_ball_polar {f : Point3 → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    (∫ x in ball 0 R, f x) = ∫ r in (0:ℝ)..R, r^2 * ∫ ω : UnitSphere3, f (r • ω.val) ∂sphereArea := by
  rw [← integral_indicator measurableSet_ball]
  have hi := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0:Point3) R)
  rw [integral_spherical_coordinates ((integrable_indicator_iff measurableSet_ball).2
    (hi.mono_set ball_subset_closedBall))]
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  change _ = ∫ r in Ioo 0 R, _
  rw [← Set.Iio_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  have hn (ω : UnitSphere3) : ‖r • ω.val‖ = r := by
    simp [norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp ω.2]
  by_cases h : r < R
  · simp [indicator, hn, h]
  · simp [indicator, hn, h]

theorem integral_ball_hasDerivAt_sphere {f : Point3 → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun b => ∫ x in ball 0 b, f x)
      (R^2 * ∫ ω : UnitSphere3, f (R • ω.val) ∂sphereArea) R := by
  apply ((continuous_id.pow 2 |>.mul (angular_continuous hf)).integral_hasStrictDerivAt 0 R).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hR] with b hb using integral_ball_polar hf hb

end
end PerdewSunFx.N2
