import Conjectures.PerdewSunFx.N2.ConvexSlack

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure ℝ}

/-- The radial measure can include the spherical Jacobian. -/
def enclosedCharge (μ : Measure ℝ) (v : ℝ → E) (r : ℝ) : E := ∫ x in Iic r, v x ∂μ

def medianCharge (w : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := (Iic R).piecewise w (-w)

private theorem half_mass_radius [NullSingletonClass μ] {w : ℝ → ℝ}
    (hw : Integrable w μ) (hn : 0 ≤ᵐ[μ] w) :
    ∃ R, enclosedCharge μ w R = (∫ x, w x ∂μ)/2 := by
  let M := ∫ x, w x ∂μ
  have split (r : ℝ) : enclosedCharge μ w r + (∫ x in Ioi r, w x ∂μ) = M := by
    simpa [enclosedCharge, M] using integral_add_compl (measurableSet_Iic (a := r)) hw
  have hc : Continuous (enclosedCharge μ w) := by
    have h := (intervalIntegral.continuous_primitive (fun a b => hw.intervalIntegrable (a := a) (b := b)) 0)
    convert h.add (continuous_const (y := enclosedCharge μ w 0)) using 1
    ext r
    dsimp [enclosedCharge]
    rw [← intervalIntegral.integral_Iic_sub_Iic hw.integrableOn hw.integrableOn]
    abel
  have hM : 0 ≤ M := integral_nonneg_of_ae hn
  rcases hM.eq_or_lt with hz | hp
  · refine ⟨0, ?_⟩
    have h₁ := integral_nonneg_of_ae (ae_restrict_of_ae (s := Iic (0:ℝ)) hn)
    have h₂ := integral_nonneg_of_ae (ae_restrict_of_ae (s := Ioi (0:ℝ)) hn)
    change 0 ≤ enclosedCharge μ w 0 at h₁
    change _ = M / 2
    linarith [split 0]
  · have left : Tendsto (enclosedCharge μ w) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
    have tail : Tendsto (fun r => ∫ x in Ioi r, w x ∂μ) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    obtain ⟨a, ha⟩ := (left.eventually_lt_const (show 0 < M/2 by linarith)).exists
    obtain ⟨b, hb⟩ := (tail.eventually_lt_const (show 0 < M/2 by linarith)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, by linarith [split b]⟩

private theorem median_integrable {w : ℝ → ℝ} (hw : Integrable w μ) (R : ℝ) :
    Integrable (medianCharge w R) μ :=
  Integrable.piecewise measurableSet_Iic.nullMeasurableSet hw.integrableOn hw.neg.integrableOn

private theorem median_balance {w : ℝ → ℝ} (hw : Integrable w μ) {R : ℝ}
    (hR : enclosedCharge μ w R = (∫ x, w x ∂μ)/2) : ∫ x, medianCharge w R x ∂μ = 0 := by
  have h := integral_add_compl (measurableSet_Iic (a := R)) hw
  simp only [medianCharge, integral_piecewise measurableSet_Iic hw.integrableOn hw.neg.integrableOn,
    Pi.neg_apply, integral_neg]
  unfold enclosedCharge at hR
  linarith

private theorem inside_le {w : ℝ → ℝ} {v : ℝ → E} (hw : Integrable w μ)
    (hv : Integrable v μ) (hvw : ∀ᵐ x ∂μ, ‖v x‖ ≤ w x) (s : Set ℝ) :
    ‖∫ x in s, v x ∂μ‖ ≤ ∫ x in s, w x ∂μ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hv.norm.integrableOn hw.integrableOn (ae_restrict_of_ae hvw))

/-- The same switch balances the scalar charge and dominates all vector
cumulative charges, also after integration against the Newton weight. -/
theorem monopole_le_median_split [NullSingletonClass μ] {v : ℝ → E} {w : ℝ → ℝ}
    (hv : Integrable v μ) (hw : Integrable w μ) (hvw : ∀ᵐ x ∂μ, ‖v x‖ ≤ w x)
    (hz : ∫ x, v x ∂μ = 0) :
    ∃ R : ℝ, (∫ x, medianCharge w R x ∂μ) = 0 ∧
      (∀ r, ‖enclosedCharge μ v r‖ ≤ enclosedCharge μ (medianCharge w R) r) ∧
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (‖enclosedCharge μ v r‖ ^ 2 / r ^ 2)) ≤
       ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (enclosedCharge μ (medianCharge w R) r ^ 2 / r ^ 2) := by
  obtain ⟨R, hR⟩ := half_mass_radius hw (hvw.mono fun x hx => (norm_nonneg _).trans hx)
  have hb := median_balance hw hR
  have h (r) : ‖enclosedCharge μ v r‖ ≤ enclosedCharge μ (medianCharge w R) r := by
    rcases le_total r R with hr | hr
    · have he : enclosedCharge μ (medianCharge w R) r = enclosedCharge μ w r :=
        setIntegral_congr_fun measurableSet_Iic fun x hx => piecewise_eq_of_mem _ _ _ (hx.trans hr)
      rw [he]
      exact inside_le hw hv hvw _
    · have he : (∫ x in Ioi r, medianCharge w R x ∂μ) = -(∫ x in Ioi r, w x ∂μ) := by
        rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
          piecewise_eq_of_notMem _ _ _ (not_le.mpr (lt_of_le_of_lt hr hx))
      have hs := integral_add_compl (measurableSet_Iic (a := r)) (median_integrable hw R)
      rw [compl_Iic, he, hb] at hs
      have ht := integral_add_compl (measurableSet_Iic (a := r)) hv
      rw [compl_Iic, hz, add_eq_zero_iff_eq_neg] at ht
      unfold enclosedCharge
      rw [ht, norm_neg]
      linarith [inside_le hw hv hvw (Ioi r)]
  refine ⟨R, hb, h, lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h r) 2) (sq_nonneg _)

/-- The two scalar densities have unit mass and inherit the integrated
pointwise deficit. The measure may absorb the radial Jacobian. -/
theorem mass_split_slack {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ρ s : X → ℝ} (hρ : Integrable ρ ν) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hm : ∫ x, ρ x ∂ν = 2) (hs : AEStronglyMeasurable s ν)
    (hs₁ : ∀ x, |s x| ≤ 1) (hb : ∫ x, ρ x * s x ∂ν = 0)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) ν) :
    let plus := fun x => ρ x * ((1+s x)/2)
    let minus := fun x => ρ x * ((1-s x)/2)
    (∫ x, plus x ∂ν) = 1 ∧ (∫ x, minus x ∂ν) = 1 ∧
      (∫ x, plus x ^ (4/3 : ℝ) ∂ν) + (∫ x, minus x ^ (4/3 : ℝ) ∂ν) ≤
        (∫ x, ρ x ^ (4/3 : ℝ) ∂ν) - (1-(2 : ℝ)^(-(1/3 : ℝ))) *
          ∫ x, ρ x ^ (4/3 : ℝ) * (1-s x ^ 2) ∂ν := by
  dsimp only
  have hρs := hρ.mul_bdd (g := s) hs (c := 1) (.of_forall fun x => hs₁ x)
  have plus (x) : ρ x * ((1+s x)/2) = (ρ x + ρ x * s x) / 2 := by ring
  have minus (x) : ρ x * ((1-s x)/2) = (ρ x - ρ x * s x) / 2 := by ring
  constructor
  · simp_rw [plus]
    rw [integral_div, integral_add hρ hρs, hm, hb]
    norm_num
  constructor
  · simp_rw [minus]
    rw [integral_div, integral_sub hρ hρs, hm, hb]
    norm_num
  let I := fun x => ρ x ^ (4/3 : ℝ)
  let b := 1-(2 : ℝ)^(-(1/3 : ℝ))
  have L (x) := (abs_le.mp (hs₁ x)).1
  have U (x) := (abs_le.mp (hs₁ x)).2
  have lo (x) : 0 ≤ (1+s x)/2 := by linarith [L x]
  have hi (x) : 0 ≤ (1-s x)/2 := by linarith [U x]
  have bounded (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : ‖u ^ (4/3 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu _)]
    exact Real.rpow_le_one hu hu' (by norm_num)
  have ip : Integrable (fun x => I x * (((1+s x)/2) ^ (4/3 : ℝ))) ν := by
    apply hI.mul_bdd (by fun_prop (disch := positivity)) (c := 1)
    exact .of_forall fun x => bounded _ (lo x) (by linarith [U x])
  have im : Integrable (fun x => I x * (((1-s x)/2) ^ (4/3 : ℝ))) ν := by
    apply hI.mul_bdd (by fun_prop (disch := positivity)) (c := 1)
    exact .of_forall fun x => bounded _ (hi x) (by linarith [L x])
  have ij : Integrable (fun x => I x * (1-s x ^ 2)) ν := by
    apply hI.mul_bdd (by fun_prop) (c := 1)
    refine .of_forall fun x => abs_le.mpr ⟨?_, by nlinarith [sq_nonneg (s x)]⟩
    nlinarith [L x, U x, (sq_le_one_iff_abs_le_one (a := s x)).2 (hs₁ x)]
  simp_rw [Real.mul_rpow (hρ₀ _) (lo _), Real.mul_rpow (hρ₀ _) (hi _)]
  change (∫ x, I x * _ ∂ν) + (∫ x, I x * _ ∂ν) ≤ (∫ x, I x ∂ν) - b * _
  rw [← integral_add ip im, ← integral_const_mul,
    ← integral_sub hI (ij.const_mul b)]
  apply integral_mono (ip.add im) (hI.sub (ij.const_mul b))
  intro x
  have h := mul_le_mul_of_nonneg_left (rpow_four_thirds_chord_bound (s x) (L x) (U x))
      (Real.rpow_nonneg (hρ₀ x) (4/3))
  dsimp [I,b] at *
  linarith only [h]

end
end PerdewSunFx.N2
