import Conjectures.PerdewSunFx.N2Bridge.RadialVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Filter
open scoped ENNReal

noncomputable section

private def logJac (t : ℝ) := 4*π*exp (3*t)

private theorem logJac_eq (t : ℝ) : logJac t = 4*π*(exp t * (exp t)^2) := by
  rw [logJac, ← exp_nat_mul, ← exp_add]; congr 2; ring

private theorem log_integral (f : ℝ → ℝ) :
    (∫ t, logJac t * f (exp t)) = ∫ r, f r ∂radialVolume := by
  rw [integral_radialVolume, ← integral_comp_exp (fun r => r^2*f r), ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun t => by dsimp only; rw [logJac_eq]; simp only [smul_eq_mul]; ring

private theorem log_integrable {f : ℝ → ℝ} (h : Integrable f radialVolume) :
    Integrable (fun t => logJac t * f (exp t)) := by
  rw [radialVolume, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h
  have hi := ((integrable_comp_exp (fun r => r^2*f r)).2 h).const_mul (4*π)
  apply hi.congr
  exact .of_forall fun t => by dsimp only; rw [logJac_eq]; simp only [smul_eq_mul]; ring

private theorem lintegral_log (F : ℝ → ℝ≥0∞) :
    (∫⁻ r, F r ∂radialVolume) = ∫⁻ t, ENNReal.ofReal (logJac t)*F (exp t) := by
  rw [radialVolume, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have H := lintegral_image_eq_lintegral_abs_deriv_mul (s := (univ : Set ℝ)) .univ
    (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn
    (fun r : ℝ => ENNReal.ofReal (r^2)*F r)
  simp only [image_univ, range_exp, Measure.restrict_univ, abs_of_pos (exp_pos _)] at H
  simp only [Pi.mul_apply]
  rw [H, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [logJac_eq, ENNReal.ofReal_mul (by positivity : 0 ≤ 4*π),
    ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

private theorem log_preserves : MeasurePreserving exp
    (volume.withDensity fun t => ENNReal.ofReal (logJac t)) radialVolume := by
  refine ⟨measurable_exp, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_exp, lintegral_log,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by dsimp [logJac]; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

private theorem pair_lintegral_log (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p, F p ∂radialVolume.prod radialVolume) =
      ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (logJac p.1)*ENNReal.ofReal (logJac p.2))*F (exp p.1,exp p.2) := by
  have he : MeasurableEmbedding exp :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp expOrderIso.toHomeomorph.measurableEmbedding
  rw [← (log_preserves.prod log_preserves).lintegral_comp_emb (he.prodMap he) F,
    prod_withDensity (by dsimp [logJac]; fun_prop) (by dsimp [logJac]; fun_prop),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by dsimp [logJac]; fun_prop)
      (.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  rfl

def radialDipoleTerm (ρ a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1/12) * (ρ p.1 * √(1-a p.1^2)) * (ρ p.2 * √(1-a p.2^2)) *
    (min p.1 p.2 / (max p.1 p.2)^2)

theorem radialDipoleTerm_aestronglyMeasurable {ρ a : ℝ → ℝ}
    (hρ : AEStronglyMeasurable ρ radialVolume) (ha : AEStronglyMeasurable a radialVolume) :
    AEStronglyMeasurable (radialDipoleTerm ρ a) (radialVolume.prod radialVolume) := by
  have h : AEStronglyMeasurable (fun r => ρ r * √(1-a r^2)) radialVolume :=
    hρ.mul (Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub (ha.pow 2)))
  exact (((aestronglyMeasurable_const.mul h.comp_fst).mul h.comp_snd).aemeasurable.mul
    (show AEMeasurable (fun p : ℝ × ℝ => min p.1 p.2 / (max p.1 p.2)^2) (radialVolume.prod radialVolume)
      by fun_prop)).aestronglyMeasurable

theorem radialDipoleTerm_ae_nonneg {ρ : ℝ → ℝ} (hρ : ∀ r, 0 ≤ ρ r) (a : ℝ → ℝ) :
    0 ≤ᵐ[radialVolume.prod radialVolume] radialDipoleTerm ρ a := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae radialVolume_ae_pos,
    Measure.quasiMeasurePreserving_snd.ae radialVolume_ae_pos] with p hp hq
  have := hρ p.1
  have := hρ p.2
  change 0 ≤ radialDipoleTerm ρ a p
  unfold radialDipoleTerm; positivity

theorem radial_dipole_mass_two {ρ a : ℝ → ℝ} (hρ : Integrable ρ radialVolume)
    (h₀ : ∀ r, 0 ≤ ρ r) (hm : (∫ r, ρ r ∂radialVolume) = 2)
    (ha : ∀ r, |a r| ≤ 1)
    (hJ : Integrable (fun r => ρ r ^ (4/3:ℝ)*(1-a r^2)) radialVolume) :
    (∫⁻ p, ENNReal.ofReal (radialDipoleTerm ρ a p) ∂radialVolume.prod radialVolume) ≤
      ENNReal.ofReal (angularCoefficient (400/1089) *
        ∫ r, ρ r^(4/3:ℝ)*(1-a r^2) ∂radialVolume) := by
  let m := fun t => logJac t * ρ (exp t)
  let j := fun t => logJac t * (ρ (exp t)^(4/3:ℝ)*(1-a (exp t)^2))
  have mpos (t) : 0 ≤ m t := mul_nonneg (by dsimp [logJac]; positivity) (h₀ _)
  have jpos (t) : 0 ≤ j t := mul_nonneg (by dsimp [logJac]; positivity)
    (mul_nonneg (rpow_nonneg (h₀ _) _) (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (ha _))))
  have hM : (∫ t, ‖m t‖) = 2 := by simp_rw [Real.norm_of_nonneg (mpos _)]; exact (log_integral ρ).trans hm
  have H := mass_two_dipole_bound (log_integrable hρ) (log_integrable hJ) hM
  change _ ≤ ENNReal.ofReal (angularCoefficient _ * ∫ t, ‖j t‖) at H
  simp_rw [Real.norm_of_nonneg (jpos _)] at H
  rw [show (∫ t, j t) = _ from log_integral (fun r => ρ r^(4/3:ℝ)*(1-a r^2))] at H
  rw [pair_lintegral_log]
  refine le_trans (le_of_eq ?_) H
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  rintro ⟨x,y⟩
  change ENNReal.ofReal (logJac x)*ENNReal.ofReal (logJac y)*ENNReal.ofReal (radialDipoleTerm ρ a (exp x,exp y)) =
    ENNReal.ofReal _ * ENNReal.ofReal ((logForcing m j x * logForcing m j y) * dipoleLogKernel x y)
  have force (t) : logForcing m j t = (4*π)^(5/6:ℝ)*exp (5/2*t)*ρ (exp t)*√(1-a (exp t)^2) := by
    simpa only [m,j,logJac,mul_assoc] using logForcing_shell_density ρ a t (h₀ _) (ha _)
  have hjac (t) : 0 ≤ logJac t := by dsimp [logJac]; positivity
  rw [← ENNReal.ofReal_mul (hjac x), ← ENNReal.ofReal_mul (mul_nonneg (hjac x) (hjac y)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*π)^(1/3:ℝ)/12), force, force]
  congr 1
  simp only [logJac, radialDipoleTerm, dipoleKernel_log_radius]
  have hc : (4*π)^(1/3:ℝ)*(4*π)^(5/6:ℝ)*(4*π)^(5/6:ℝ) = (4*π)^2 := by
    rw [← rpow_add (by positivity), ← rpow_add (by positivity)]
    norm_num
  have he : exp (3*x)*exp (3*y)*exp (-(x+y)/2) = exp (5/2*x)*exp (5/2*y) := by
    simp only [← exp_add]; congr 1; ring
  linear_combination (norm := ring_nf) (1/12 * ρ (exp x) * √(1-a (exp x)^2) * ρ (exp y) * √(1-a (exp y)^2) *
    dipoleLogKernel x y) * ((4*π)^2 * he - exp (5/2*x)*exp (5/2*y) * hc)

end
end PerdewSunFx.N2
