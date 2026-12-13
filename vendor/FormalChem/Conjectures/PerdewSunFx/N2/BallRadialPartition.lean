import Conjectures.PerdewSunFx.N2.Newton
import Conjectures.PerdewSunFx.N2.ShellKernels

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory Real Set Filter
open scoped InnerProductSpace

noncomputable section

/-- The spin charge includes the radial Jacobian 6 r². Any balanced
radial binary partition satisfies this absolute bound and the zero integral.
The statement also covers all its scalar relaxations. -/
theorem uniformBall_radial_partition_bound {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1)) (hb : ∀ r ∈ Ioc (0:ℝ) 1, |f r| ≤ 6*r^2)
    (hz : ∫ r in Ioc (0:ℝ) 1, f r = 0) :
    (uniformBallShellEnergy (fun _ => 1) + newtonSelf (volume.restrict (Ioc 0 1)) f)/2 ≤ 7/5 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hr := hmem.mono fun x hx => hx.1
  have hfin : Integrable (fun p : ℝ × ℝ => ⟪f p.1,f p.2⟫_ℝ / max p.1 p.2) (μ.prod μ) := by
    have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
    apply (integrable_const (μ := μ.prod μ) (36:ℝ)).mono'
    · simp only [Real.inner_apply]
      exact ((hfm.aemeasurable.comp_fst.mul hfm.aemeasurable.comp_snd).div
        (show AEMeasurable (fun p : ℝ × ℝ => max p.1 p.2) (μ.prod μ) by fun_prop)).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with p hp hq
    have hp0 := hp.1
    have hq0 := hq.1
    have hd := hp0.trans_le (le_max_left p.1 p.2)
    rw [Real.inner_apply, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hd, div_le_iff₀ hd]
    calc
      _ ≤ (6*p.1^2)*(6*p.2^2) := mul_le_mul (hb _ hp) (hb _ hq) (abs_nonneg _) (by positivity)
      _ ≤ 36*p.1 := by
        have h2 := pow_le_one₀ (n := 2) hq0.le hq.2
        nlinarith [mul_nonneg (sq_nonneg p.1) (sub_nonneg.mpr h2),
          mul_nonneg hp0.le (sub_nonneg.mpr hp.2)]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have he := newtonSelf_enclosedCharge (μ := μ) hf hr hfin
  have hbnd (r) (hr' : r ∈ Ioc (0:ℝ) 1) : ‖enclosedCharge μ f r‖ ≤ 2*r^3 := by
    unfold enclosedCharge μ
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hr'.2]
    have hi : IntegrableOn (fun x : ℝ => 6*x^2) (Ioc 0 r) :=
      (show Continuous (fun x : ℝ => 6*x^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ ≤ ∫ x in Ioc 0 r, 6*x^2 := norm_integral_le_of_norm_le hi
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hb x ⟨hx.1,hx.2.trans hr'.2⟩)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hr'.1.le, intervalIntegral.integral_const_mul, integral_pow]
        ring
  have outside (r) (h : r ∉ Ioc (0:ℝ) 1) : enclosedCharge μ f r = 0 := by
    unfold enclosedCharge μ
    rw [Measure.restrict_restrict measurableSet_Iic]
    by_cases hl : r ≤ 0
    · rw [Iic_inter_Ioc_of_le (hl.trans zero_le_one), Ioc_eq_empty_of_le hl]
      simp
    · have hr' : 1 ≤ r := le_of_not_ge fun h' => h ⟨lt_of_not_ge hl,h'⟩
      rw [inter_eq_right.mpr (show Ioc (0 : ℝ) 1 ⊆ Iic r from fun _ hx => hx.2.trans hr')]
      exact hz
  have integral_le : (∫ x, ‖enclosedCharge μ f x‖^2/x^2) ≤ 4/5 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0:ℝ) 1)
      (fun x hx => by rw [outside x hx]; simp)]
    calc
      _ ≤ ∫ x in Ioc (0:ℝ) 1, 4*x^4 := by
        apply integral_mono_of_nonneg (.of_forall fun _ => by positivity)
          ((show Continuous (fun x : ℝ => 4*x^4) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hur
        apply (div_le_iff₀ (sq_pos_of_pos hur.1)).2
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hbnd r hur) 2]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), intervalIntegral.integral_const_mul, integral_pow]
        norm_num
  change (uniformBallShellEnergy (fun _ => 1) + newtonSelf μ f)/2 ≤ 7/5
  rw [uniformBall_monopole_hedgehog.1, he]
  linarith

end
end PerdewSunFx.N2
