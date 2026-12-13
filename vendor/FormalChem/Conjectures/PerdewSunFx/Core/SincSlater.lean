import Conjectures.PerdewSunFx.Core.BallFourier
import Conjectures.PerdewSunFx.Core.SlaterSpectral
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory Set Metric
open scoped InnerProductSpace Topology

noncomputable section

/-- Monotonicity of the integrated ball spectrum gives positivity of its radius derivative. -/
theorem sinc_bochner_psd_form {N : ℕ} (φ : SlaterOrbitals N) (w : Point3 → ℝ)
    (hw : AEMeasurable w volume) {B : ℝ} (hb : ∀ x, |w x| ≤ B) {k : ℝ} (hk : 0 < k) :
    0 ≤ ∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 *
        (w p.1 * w p.2 * Real.sinc (k * dist p.1 p.2)) ∂pairVolume := by
  let A (p : Point3 × Point3) := exchangeKernel φ p.1 p.2 * (w p.1 * w p.2)
  have hA : Integrable A pairVolume := (exchangeKernel_integrable φ).mul_bdd
    (hw.comp_fst.mul hw.comp_snd).aestronglyMeasurable (ae_of_all _ (fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb p.1))))
  let μ (R : ℝ) := (volume : Measure Point3).restrict (ball 0 R)
  let G (R : ℝ) (p : Point3 × Point3) := A p * ballFourier R (p.1 - p.2)
  let F (p : Point3 × Point3) (ξ : Point3) := A p * Real.cos ⟪ξ, p.1 - p.2⟫_ℝ
  let P (ξ : Point3) := ∫ p, F p ξ ∂pairVolume
  have hP (ξ : Point3) : 0 ≤ P ξ := by
    simpa only [P,F,A,mul_assoc] using exchangeKernel_weighted_cos_nonneg φ w hw hb ξ
  have joint (R : ℝ) : Integrable (Function.uncurry F) (pairVolume.prod (μ R)) := by
    let : IsFiniteMeasure (μ R) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h := hA.mul_prod (integrable_const (μ := μ R) (1 : ℝ))
    simp only [mul_one] at h
    exact h.mul_bdd (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have hG (R) : Integrable (G R) pairVolume := by
    simpa only [G,ballFourier,μ,F,Function.uncurry_apply_pair,integral_const_mul] using
      (joint R).integral_prod_left
  have hcum (R : ℝ) : (∫ p, G R p ∂pairVolume) = ∫ ξ, P ξ ∂μ R := by
    simpa only [G,ballFourier,μ,F,P,integral_const_mul] using integral_integral_swap (joint R)
  have hmono : Monotone (fun R => ∫ p, G R p ∂pairVolume) := by
    intro a b hab
    change (∫ p, G a p ∂pairVolume) ≤ ∫ p, G b p ∂pairVolume
    rw [hcum,hcum]
    exact setIntegral_mono_set (joint b).integral_prod_right (ae_of_all _ hP)
      (Filter.Eventually.of_forall (ball_subset_ball hab))
  let D (R : ℝ) (p : Point3 × Point3) := A p * (4 * Real.pi * R^2 * Real.sinc (R*dist p.1 p.2))
  have dm : AEStronglyMeasurable (D k) pairVolume :=
    hA.aestronglyMeasurable.mul (by fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := pairVolume) (F := G) (F' := D) (x₀ := k) (s := Ioo 0 (k+1))
    (bound := fun p => ‖A p‖ * (4 * Real.pi * (k+1)^2))
    (Ioo_mem_nhds hk (lt_add_one k)) (Filter.Eventually.of_forall (fun r => (hG r).aestronglyMeasurable))
    (hG k) dm (ae_of_all _ fun p R hR => by
      dsimp only [D]
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg Real.pi_nonneg, abs_of_nonneg (sq_nonneg R),
        abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq₀ hR.1.le (by linarith) |>.2 hR.2.le) (by positivity)))
    (hA.norm.mul_const _) (ae_of_all _ fun p R hR => by
      simpa only [G,D,dist_eq_norm] using (ballFourier_hasDerivAt hR.1 (p.1-p.2)).const_mul (A p))
  have hnon : 0 ≤ ∫ p, D k p ∂pairVolume := hd.2.deriv ▸ hmono.deriv_nonneg
  have eq (p : Point3 × Point3) : D k p = (4 * Real.pi * k^2) *
      (exchangeKernel φ p.1 p.2 * (w p.1 * w p.2 * Real.sinc (k*dist p.1 p.2))) := by
    dsimp only [D,A]; ring
  simp_rw [eq] at hnon
  rw [integral_const_mul] at hnon
  exact nonneg_of_mul_nonneg_right hnon (by positivity)

end
end PerdewSunFx
