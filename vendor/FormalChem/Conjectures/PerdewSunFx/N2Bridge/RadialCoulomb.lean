import Conjectures.PerdewSunFx.N2Bridge.PolarTransport
import Conjectures.PerdewSunFx.N2Bridge.NewtonShell

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric Filter
open scoped ENNReal

noncomputable section

theorem sphereProbability_newton_shell {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : UnitSphere3) :
    (∫ η : UnitSphere3, (dist (r • w.val) (s • η.val))⁻¹ ∂sphereProbability) = (max r s)⁻¹ := by
  rw [integral_sphereProbability, sphereArea_newton_shell hr hs]
  field_simp

private theorem sphere_lintegral_kernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : UnitSphere3) :
    (∫⁻ η : UnitSphere3, ENNReal.ofReal ((dist (r • w.val) (s • η.val))⁻¹) ∂sphereProbability) =
      ENNReal.ofReal ((max r s)⁻¹) := by
  have h := sphereProbability_newton_shell hr hs w
  have hi := Integrable.of_integral_ne_zero (h.trans_ne (inv_ne_zero (hr.trans_le (le_max_left ..)).ne'))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => inv_nonneg.mpr dist_nonneg), h]

/-- Radial marginal of the three-dimensional Coulomb kernel, including infinite integrals. -/
theorem lintegral_radial_coulomb (W : ℝ × ℝ → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ p : Point3 × Point3, W (‖p.1‖,‖p.2‖) * ENNReal.ofReal ((dist p.1 p.2)⁻¹) ∂pairVolume) =
      ∫⁻ p : ℝ × ℝ, W p * ENNReal.ofReal ((max p.1 p.2)⁻¹) ∂radialVolume.prod radialVolume := by
  let G (p : ℝ × ℝ) := W p * ENNReal.ofReal ((max p.1 p.2)⁻¹)
  have hG : Measurable G := by dsimp [G]; fun_prop
  change _ = ∫⁻ p, G p ∂radialVolume.prod radialVolume
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ hG.aemeasurable,
    ← measurePreserving_radius.lintegral_comp hG.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0 : Point3)] with x hx
  have hr := norm_pos_iff.mpr hx
  let w : UnitSphere3 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hr.ne'])⟩
  have he : ‖x‖ • w.val = x := by simp [w, smul_smul, hr.ne']
  let F (y : Point3) := W (‖x‖,‖y‖) * ENNReal.ofReal ((dist x y)⁻¹)
  have hF : Measurable F := by dsimp [F]; fun_prop
  change (∫⁻ y, F y) = ∫⁻ s, G (‖x‖,s) ∂radialVolume
  rw [← measurePreserving_sphereRadius.lintegral_comp hF,
    lintegral_prod_symm (fun p : UnitSphere3 × ℝ => F (p.2 • p.1.val)) (hF.comp measurePreserving_sphereRadius.measurable).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [radialVolume_ae_pos] with s hs
  have hn (η : UnitSphere3) : ‖s • η.val‖ = s := by
    simp [norm_smul, abs_of_pos hs, mem_sphere_zero_iff_norm.mp η.2]
  simp only [F, hn, G]
  rw [lintegral_const_mul _ (by fun_prop)]
  exact congrArg (fun y => W (‖x‖,s) * y) (by simpa only [he] using sphere_lintegral_kernel hr hs w)

private theorem radial_kernel_lintegral {q : ℝ → ℝ} (hq : AEMeasurable q radialVolume) :
    (∫⁻ p : Point3 × Point3, ENNReal.ofReal (q ‖p.1‖ * q ‖p.2‖ * (dist p.1 p.2)⁻¹) ∂pairVolume) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (q p.1 * q p.2 / max p.1 p.2) ∂radialVolume.prod radialVolume := by
  let q' := hq.mk q
  have he : q =ᵐ[radialVolume] q' := hq.ae_eq_mk
  have hx := measurePreserving_radius.quasiMeasurePreserving.ae he
  have h := lintegral_radial_coulomb (fun p => ENNReal.ofReal (q' p.1 * q' p.2))
    (by dsimp [q']; fun_prop (disch := exact hq.measurable_mk))
  refine Eq.trans (lintegral_congr_ae ?_) (h.trans (lintegral_congr_ae ?_))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx, Measure.quasiMeasurePreserving_snd.ae hx] with p h₁ h₂
    rw [← h₁, ← h₂, ENNReal.ofReal_mul' (inv_nonneg.mpr dist_nonneg)]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he, Measure.quasiMeasurePreserving_snd.ae he,
      Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos] with p h₁ h₂ hp
    rw [h₁, h₂, div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr (hp.le.trans (le_max_left ..)))]

theorem coulombSelf_radial_eq_newtonSelf {q : ℝ → ℝ} (hq : Integrable q radialVolume)
    (h₀ : ∀ᵐ r ∂radialVolume, 0 ≤ q r) :
    coulombSelf (fun x => q ‖x‖) = newtonSelf radialVolume q := by
  have hqm := hq.aestronglyMeasurable.aemeasurable
  have hm := hqm.comp_quasiMeasurePreserving measurePreserving_radius.quasiMeasurePreserving
  have hp := measurePreserving_radius.quasiMeasurePreserving.ae h₀
  unfold coulombSelf newtonSelf
  congr 1
  change (∫ p : Point3 × Point3, q ‖p.1‖ * q ‖p.2‖ * (dist p.1 p.2)⁻¹ ∂pairVolume) = _
  simp only [Real.inner_apply]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : Point3 × Point3 => q ‖p.1‖ * q ‖p.2‖ * (dist p.1 p.2)⁻¹) _ ((hm.comp_fst.mul hm.comp_snd).mul (by fun_prop)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ => q p.1 * q p.2 / max p.1 p.2) _ ((hqm.comp_fst.mul hqm.comp_snd).div (by fun_prop)).aestronglyMeasurable,
    radial_kernel_lintegral hqm]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀, Measure.quasiMeasurePreserving_snd.ae h₀,
      Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos] with p ha hb hc
    exact div_nonneg (mul_nonneg ha hb) (hc.le.trans (le_max_left ..))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp, Measure.quasiMeasurePreserving_snd.ae hp] with p ha hb
    exact mul_nonneg (mul_nonneg ha hb) (inv_nonneg.mpr dist_nonneg)

theorem finiteCoulomb_radial_iff {q : ℝ → ℝ} (hq : Integrable q radialVolume)
    (h₀ : ∀ᵐ r ∂radialVolume, 0 ≤ q r) :
    FiniteCoulomb (fun x => q ‖x‖) ↔
      Integrable (fun p : ℝ × ℝ => q p.1 * q p.2 / max p.1 p.2) (radialVolume.prod radialVolume) := by
  have hqm := hq.aestronglyMeasurable.aemeasurable
  have hm := hqm.comp_quasiMeasurePreserving measurePreserving_radius.quasiMeasurePreserving
  have hp := measurePreserving_radius.quasiMeasurePreserving.ae h₀
  change Integrable (fun p : Point3 × Point3 => q ‖p.1‖ * q ‖p.2‖ * (dist p.1 p.2)⁻¹) pairVolume ↔ _
  have hA : AEStronglyMeasurable (fun p : Point3 × Point3 => q ‖p.1‖ * q ‖p.2‖ * (dist p.1 p.2)⁻¹) pairVolume :=
    ((hm.comp_fst.mul hm.comp_snd).mul (by fun_prop)).aestronglyMeasurable
  have hB : AEStronglyMeasurable (fun p : ℝ × ℝ => q p.1 * q p.2 / max p.1 p.2) (radialVolume.prod radialVolume) :=
    ((hqm.comp_fst.mul hqm.comp_snd).div (by fun_prop)).aestronglyMeasurable
  simp only [Integrable, hA, hB, true_and]
  rw [hasFiniteIntegral_iff_ofReal, hasFiniteIntegral_iff_ofReal, radial_kernel_lintegral hqm]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀, Measure.quasiMeasurePreserving_snd.ae h₀,
      Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos] with p ha hb hc
    exact div_nonneg (mul_nonneg ha hb) (hc.le.trans (le_max_left ..))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp, Measure.quasiMeasurePreserving_snd.ae hp] with p ha hb
    exact mul_nonneg (mul_nonneg ha hb) (inv_nonneg.mpr dist_nonneg)

end
end PerdewSunFx.N2
