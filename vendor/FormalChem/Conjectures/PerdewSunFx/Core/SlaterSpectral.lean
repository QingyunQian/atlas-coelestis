import Conjectures.PerdewSunFx.Core.SlaterExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {N : ℕ} (φ : SlaterOrbitals N)

private theorem transition_memL1 (t : Fin N × Fin N) : Integrable (transition φ t) := by
  have h := Complex.continuous_conj.comp_aestronglyMeasurable (φ.measurable t.1)
  have hi : MemLp (fun x => conj (φ.orbital t.1 x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm h).2 (by simpa using φ.square_integrable t.1)
  exact hi.integrable_mul ((memLp_two_iff_integrable_sq_norm (φ.measurable t.2)).2
    (φ.square_integrable t.2))

private theorem integrable_conjugate {f : Point3 → ℂ} (hf : Integrable f) :
    Integrable (fun x => conj (f x)) := by
  apply hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact ae_of_all _ fun _ => (Complex.norm_conj _).le

/-- A bounded complex multiplier in the Slater Gram representation. -/
theorem exchangeKernel_weighted_gram (v : Point3 → ℂ) (hv : AEStronglyMeasurable v volume)
    {B : ℝ} (hB : ∀ x, ‖v x‖ ≤ B) :
    (∫ p : Point3 × Point3, (exchangeKernel φ p.1 p.2 : ℂ) * (v p.1 * conj (v p.2))
        ∂pairVolume) =
      ((∑ t, ‖∫ x, conj (transition φ t x) * v x‖ ^ 2 : ℝ) : ℂ) := by
  let f (t : Fin N × Fin N) (x : Point3) := conj (transition φ t x) * v x
  have hf (t) : Integrable (f t) :=
    (integrable_conjugate (transition_memL1 φ t)).mul_bdd hv (ae_of_all _ hB)
  let F (t : Fin N × Fin N) (p : Point3 × Point3) := f t p.1 * conj (f t p.2)
  have hF (t) : Integrable (F t) pairVolume :=
    Integrable.mul_prod (f := f t) (g := fun x => conj (f t x)) (hf t) (integrable_conjugate (f := f t) (hf t))
  have hid (p : Point3 × Point3) : (exchangeKernel φ p.1 p.2 : ℂ) * (v p.1 * conj (v p.2)) =
      ∑ t, F t p := by
    rw [exchangeKernel_gram, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    simp [F, f, mul_left_comm, mul_comm]
  simp_rw [hid]
  rw [integral_finsetSum (f := F) Finset.univ (fun t _ => hF t), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← integral_conj]
  exact integral_prod_mul (f t) (fun x => conj (f t x))

set_option maxHeartbeats 800000 in
theorem exchangeKernel_weighted_cos_nonneg (w : Point3 → ℝ) (hw : AEMeasurable w volume)
    {B : ℝ} (hB : ∀ x, |w x| ≤ B) (k : Point3) :
    0 ≤ ∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 *
      (w p.1 * w p.2 * Real.cos ⟪k, p.1 - p.2⟫_ℝ) ∂pairVolume := by
  let v (x : Point3) := (w x : ℂ) * planeWave k x
  have hvm : AEStronglyMeasurable v volume :=
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hw).aestronglyMeasurable).mul
      (by unfold planeWave; fun_prop)
  have hv (x) : ‖v x‖ ≤ B := by simpa [v, planeWave] using hB x
  have hi := exchangeKernel_weighted_gram φ v hvm hv
  have hm : Integrable (fun p : Point3 × Point3 =>
      (exchangeKernel φ p.1 p.2 : ℂ) * (v p.1 * conj (v p.2))) pairVolume :=
    (exchangeKernel_integrable φ).ofReal.mul_bdd
      ((hvm.aemeasurable.comp_fst).aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hvm.aemeasurable.comp_snd.aestronglyMeasurable))
      (ae_of_all _ fun p => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hv _) (hv _) (norm_nonneg _) ((norm_nonneg _).trans (hv p.1)))
  have wave (x y : Point3) :
      (planeWave k x * conj (planeWave k y)).re = Real.cos ⟪k, x - y⟫_ℝ := by
    simp only [planeWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub,
      Complex.exp_ofReal_mul_I_re, inner_sub_right]
  have hr (p : Point3 × Point3) :
      RCLike.re ((exchangeKernel φ p.1 p.2 : ℂ) * (v p.1 * conj (v p.2))) =
      exchangeKernel φ p.1 p.2 * (w p.1 * w p.2 * Real.cos ⟪k, p.1 - p.2⟫_ℝ) := by
    change Complex.re _ = _
    rw [← wave, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.re_ofReal_mul, Complex.ofReal_mul]
    simp [v, mul_left_comm, mul_assoc]
  simp_rw [← hr]
  rw [integral_re hm, hi]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end PerdewSunFx
