import Conjectures.PerdewSunFx.N2.Median

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory Set Filter Real
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ : Measure ℝ} [SFinite μ]

private def tailWeight (b t : ℝ) := (Ici b).indicator (fun x : ℝ => (x^2)⁻¹) t

private theorem tail_integrable {b : ℝ} (hb : 0 < b) : Integrable (tailWeight b) := by
  apply (integrable_indicator_iff measurableSet_Ici).2
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb

private theorem tail_integral {b : ℝ} (hb : 0 < b) : (∫ t, tailWeight b t) = b⁻¹ := by
  unfold tailWeight
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  convert integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb using 1 <;> norm_num [Real.rpow_neg_one]

/-- Newton's radial kernel, including the self-energy normalization. -/
def newtonSelf (μ : Measure ℝ) (f : ℝ → E) : ℝ :=
  (1/2) * ∫ p : ℝ × ℝ, ⟪f p.1, f p.2⟫_ℝ / max p.1 p.2 ∂(μ.prod μ)

private theorem newton_layer {f : ℝ → E} (hf : Integrable f μ)
    (hr : ∀ᵐ r ∂μ, 0 < r)
    (hfin : Integrable (fun p : ℝ × ℝ => ⟪f p.1,f p.2⟫_ℝ / max p.1 p.2) (μ.prod μ)) :
    Integrable (fun t => ‖enclosedCharge μ f t‖^2 / t^2) ∧
    newtonSelf μ f = (1/2) * ∫ t, ‖enclosedCharge μ f t‖^2 / t^2 := by
  let c := fun p : ℝ × ℝ => ⟪f p.1,f p.2⟫_ℝ
  let b := fun p : ℝ × ℝ => max p.1 p.2
  let K := fun p t => c p * tailWeight (b p) t
  have hc : AEStronglyMeasurable c (μ.prod μ) :=
    hf.aestronglyMeasurable.comp_fst.inner hf.aestronglyMeasurable.comp_snd
  have hm : AEStronglyMeasurable (Function.uncurry K) ((μ.prod μ).prod volume) := by
    apply hc.comp_fst.mul
    change AEStronglyMeasurable (fun z : (ℝ × ℝ) × ℝ => if b z.1 ≤ z.2 then (z.2^2)⁻¹ else 0) _
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_le (by dsimp [b]; fun_prop) measurable_snd)
      (by fun_prop) measurable_const
  have hb : ∀ᵐ p ∂μ.prod μ, 0 < b p :=
    (Measure.quasiMeasurePreserving_fst.ae hr).mono fun p h => h.trans_le (le_max_left _ _)
  have iK : Integrable (Function.uncurry K) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hm).2
    constructor
    · exact hb.mono fun p hp => (tail_integrable hp).const_mul (c p)
    · apply hfin.norm.congr
      filter_upwards [hb] with p hp
      change ‖c p / b p‖ = ∫ t, ‖c p * tailWeight (b p) t‖
      have hn (t) : 0 ≤ tailWeight (b p) t := by unfold tailWeight; exact indicator_nonneg (fun _ _ => by positivity) _
      simp_rw [norm_mul, Real.norm_of_nonneg (hn _)]
      rw [integral_const_mul, tail_integral hp, norm_div, Real.norm_of_nonneg hp.le, div_eq_mul_inv]
  have row (t : ℝ) : (∫ p, K p t ∂μ.prod μ) = ‖enclosedCharge μ f t‖^2 / t^2 := by
    have he (p : ℝ × ℝ) : K p t =
        ((Iic t ×ˢ Iic t).indicator c p) * (t^2)⁻¹ := by
      by_cases h : b p ≤ t
      · have h' : p ∈ Iic t ×ˢ Iic t := max_le_iff.mp h
        simp only [K,tailWeight, indicator_of_mem h', indicator_of_mem (show t ∈ Ici (b p) from h)]
      · have h' : p ∉ Iic t ×ˢ Iic t := fun hp => h (max_le hp.1 hp.2)
        simp only [K,tailWeight, indicator_of_notMem h', indicator_of_notMem (show t ∉ Ici (b p) from h),mul_zero,zero_mul]
    simp_rw [he]
    rw [integral_mul_const, integral_indicator (measurableSet_Iic.prod measurableSet_Iic),
      ← Measure.prod_restrict]
    have hj := integral_prod_bilin (innerSL ℝ (E := E)) (hf.integrableOn (s := Iic t)) (hf.integrableOn (s := Iic t))
    change (∫ p, c p ∂(μ.restrict (Iic t)).prod (μ.restrict (Iic t))) * _ = _
    change (∫ p, c p ∂(μ.restrict (Iic t)).prod (μ.restrict (Iic t))) = ⟪enclosedCharge μ f t, enclosedCharge μ f t⟫_ℝ at hj
    rw [hj, real_inner_self_eq_norm_sq, div_eq_mul_inv]
  have col : (fun p => ∫ t, K p t) =ᵐ[μ.prod μ] fun p => c p / b p := by
    filter_upwards [hb] with p hp
    simp [K,integral_const_mul,tail_integral hp, div_eq_mul_inv]
  constructor
  · exact iK.integral_prod_right.congr (.of_forall row)
  · unfold newtonSelf
    congr 1
    calc
      _ = ∫ p, ∫ t, K p t ∂volume ∂μ.prod μ := integral_congr_ae col.symm
      _ = _ := by rw [integral_integral_swap iK]; simp_rw [row]

theorem newtonSelf_enclosedCharge {f : ℝ → E} (hf : Integrable f μ) (hr : ∀ᵐ r ∂μ, 0 < r)
    (hfin : Integrable (fun p : ℝ × ℝ => ⟪f p.1,f p.2⟫_ℝ / max p.1 p.2) (μ.prod μ)) :
    newtonSelf μ f = (1/2) * ∫ t, ‖enclosedCharge μ f t‖^2 / t^2 :=
  (newton_layer hf hr hfin).2

omit [SFinite μ] in
private theorem inner_kernel_integrable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {f : ℝ → G} {w : ℝ → ℝ}
    (hr : ∀ᵐ r ∂μ, 0 < r)
    (hfin : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 / max p.1 p.2) (μ.prod μ))
      (hf : Integrable f μ) (hb : ∀ᵐ r ∂μ, ‖f r‖ ≤ w r) :
      Integrable (fun p : ℝ × ℝ => ⟪f p.1,f p.2⟫_ℝ / max p.1 p.2) (μ.prod μ) := by
    apply hfin.mono'
    · apply AEMeasurable.aestronglyMeasurable
      exact (hf.aestronglyMeasurable.comp_fst.inner hf.aestronglyMeasurable.comp_snd).aemeasurable.div
        (continuous_fst.max continuous_snd).aemeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb, Measure.quasiMeasurePreserving_snd.ae hb,
      Measure.quasiMeasurePreserving_fst.ae hr] with p hp hq hp0
    have hd : 0 ≤ max p.1 p.2 := hp0.le.trans (le_max_left _ _)
    simp only [norm_div, Real.norm_of_nonneg hd]
    exact div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans
      (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))) hd

theorem newtonSelf_le_median_split [NullSingletonClass μ] {v : ℝ → E} {w : ℝ → ℝ}
    (hv : Integrable v μ) (hw : Integrable w μ) (hvw : ∀ᵐ r ∂μ, ‖v r‖ ≤ w r)
    (hz : ∫ r, v r ∂μ = 0) (hr : ∀ᵐ r ∂μ, 0 < r)
    (hfin : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 / max p.1 p.2) (μ.prod μ)) :
    ∃ R, 0 ≤ R ∧ (∫ r, medianCharge w R r ∂μ) = 0 ∧ newtonSelf μ v ≤ newtonSelf μ (medianCharge w R) := by
  obtain ⟨r₀, hb, hcum, _⟩ := monopole_le_median_split hv hw hvw hz
  let R := max r₀ 0
  have heq : medianCharge w R =ᵐ[μ] medianCharge w r₀ := by
    filter_upwards [hr] with x hx
    have he : x ≤ R ↔ x ≤ r₀ := by simp [R, le_max_iff, hx.not_ge]
    simp [medianCharge, piecewise, he]
  have hR := (integral_congr_ae heq).trans hb
  have hpoint (t) : ‖enclosedCharge μ v t‖ ≤ enclosedCharge μ (medianCharge w R) t := by
    unfold enclosedCharge
    rw [integral_congr_ae (ae_restrict_of_ae heq)]
    exact hcum t
  let s := medianCharge w R
  have hs : Integrable s μ := Integrable.piecewise measurableSet_Iic.nullMeasurableSet hw.integrableOn hw.neg.integrableOn
  have hsm : ∀ᵐ x ∂μ, ‖s x‖ ≤ w x := by
    filter_upwards [hvw] with x hx
    have hn := (norm_nonneg _).trans hx
    dsimp [s,medianCharge,piecewise]
    split_ifs <;> simp [abs_of_nonneg hn]
  obtain ⟨hi, he⟩ := newton_layer hv hr (inner_kernel_integrable hr hfin hv hvw)
  obtain ⟨hi', he'⟩ := newton_layer hs hr (inner_kernel_integrable hr hfin hs hsm)
  refine ⟨R,le_max_right _ _,hR,?_⟩
  change newtonSelf μ v ≤ newtonSelf μ s
  rw [he,he']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono hi hi'
  intro t
  have h := (hpoint t).trans (le_abs_self _)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

end
end PerdewSunFx.N2
