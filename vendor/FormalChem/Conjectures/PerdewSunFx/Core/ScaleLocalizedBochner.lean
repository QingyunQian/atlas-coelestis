import Conjectures.PerdewSunFx.Core.SincSlater
import Conjectures.PerdewSunFx.Core.ExchangeEnvelope
import Conjectures.PerdewSunFx.Core.SincTaylor
import Conjectures.PerdewSunFx.Core.StepWindows
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate InnerProductSpace Interval

noncomputable section

abbrev sinc := Real.sinc

def sincPrim (k x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, sinc (k * u)

theorem sincPrim_taylor_bounds (n : ℕ) {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    sincPrimTaylor (2*n+1) k x ≤ sincPrim k x ∧ sincPrim k x ≤ sincPrimTaylor (2*n) k x :=
  sinc_integral_taylor_bounds n hk hx

theorem sincPrim_deriv (k : ℝ) : deriv (sincPrim k) = fun x => sinc (k * x) := by
  funext x
  exact (Continuous.integral_hasStrictDerivAt (by fun_prop : Continuous (fun u : ℝ => Real.sinc (k * u))) 0 x).hasDerivAt.deriv

theorem sinc_eq_integral_cos (x : ℝ) : sinc x = ∫ u in (0 : ℝ)..1, Real.cos (u * x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sinc, intervalIntegral.integral_comp_mul_right Real.cos hx, Real.sinc_of_ne_zero hx]
  simp [integral_cos, div_eq_mul_inv, mul_comm]

theorem sinc_scaled_lipschitz {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    |sinc (k*y) - sinc (k*x)| ≤ k/2 * |y-x| := by
  simp only [sinc_eq_integral_cos]
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, u * (k * |y - x|) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro u hu
      exact (Real.abs_cos_sub_cos_le _ _).trans_eq (by
        rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hk])
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

theorem sincPrim_abs_deriv2_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    |deriv (deriv (sincPrim k)) x| ≤ k / 2 := by
  rw [sincPrim_deriv, ← Real.norm_eq_abs]
  exact norm_deriv_le_of_lip' (by positivity) (Filter.Eventually.of_forall (sinc_scaled_lipschitz hk x))

/-- Linear interpolation in barycentric coordinates, including both endpoints. -/
theorem sincPrim_interpolation_error {k t : ℝ} (hk : 0 ≤ k) (ht : t ∈ Icc 0 1) (a b : ℝ) :
    |sincPrim k ((1-t)*a+t*b) - ((1-t)*sincPrim k a+t*sincPrim k b)| ≤ k*(b-a)^2/16 := by
  let x := (1-t)*a+t*b
  have derivP (z : ℝ) : HasDerivAt (sincPrim k) (sinc (k*z)) z :=
    ((by fun_prop : Continuous (fun u : ℝ => Real.sinc (k*u))).integral_hasStrictDerivAt 0 z).hasDerivAt
  have error (e : ℝ) (he : |e| ≤ 1) :
      e * (sincPrim k x - ((1-t)*sincPrim k a+t*sincPrim k b)) ≤ k/4*t*(1-t)*(b-a)^2 := by
    let G (z : ℝ) := k/4*z^2+e*sincPrim k z
    have hd (z : ℝ) : HasDerivAt G (k/2*z + e*sinc (k*z)) z := by
      convert (((hasDerivAt_pow 2 z).const_mul (k/4)).add ((derivP z).const_mul e)) using 1
      ring
    have mon : Monotone (deriv G) := by
      intro u v huv
      rw [(hd u).deriv,(hd v).deriv]
      have lip := sinc_scaled_lipschitz hk u v
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at lip
      have h := mul_le_mul he lip (abs_nonneg _) zero_le_one
      rw [← abs_mul, one_mul] at h
      linarith only [(abs_le.mp h).1]
    have cv := Monotone.convexOn_univ_of_deriv (fun z => (hd z).differentiableAt) mon
    have h := cv.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = 1)
    simp only [smul_eq_mul,G] at h
    dsimp only [x]
    linarith only [h]
  have upper : k/4*t*(1-t)*(b-a)^2 ≤ k*(b-a)^2/16 := by
    nlinarith [mul_nonneg (mul_nonneg hk (sq_nonneg (b-a))) (sq_nonneg (t-1/2))]
  apply abs_le.mpr
  constructor
  · have h := (error (-1) (by norm_num)).trans upper
    dsimp only [x] at h; linarith
  · simpa [x] using (error 1 (by norm_num)).trans upper

/-- Curvature of Si(kx) on a positive grid cell, including the improved large-x bound. -/
theorem sincPrim_rescaled_curvature {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    |deriv (deriv (fun z => sincPrim 1 (k*z))) x| ≤ min (k^2/2) (k/x+1/x^2) := by
  have hd : deriv (fun z => sincPrim 1 (k*z)) = fun z => k * sinc (k*z) := by
    funext z
    have h := ((Real.continuous_sinc.integral_hasStrictDerivAt 0 (k*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul k)).deriv
    simpa [sincPrim, sinc, Function.comp_def, mul_comm] using h
  rw [hd]
  apply le_min
  · rw [← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards with y
    change |k*sinc (k*y)-k*sinc (k*x)| ≤ k^2/2*|y-x|
    rw [← mul_sub, abs_mul, abs_of_pos hk]
    calc
      _ ≤ k*(k/2*|y-x|) := mul_le_mul_of_nonneg_left (sinc_scaled_lipschitz hk.le x y) hk.le
      _ = _ := by ring
  · have hsin := (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k)
    have he : HasDerivAt (fun z => k * sinc (k*z))
        (k*Real.cos (k*x)/x - Real.sin (k*x)/x^2) x := by
      apply HasDerivAt.congr_deriv ((hsin.div (hasDerivAt_id x) hx.ne').congr_of_eventuallyEq ?_)
      · simp only [id_eq, mul_one, Function.comp_apply]; field_simp
      · filter_upwards [Ioi_mem_nhds hx] with z hz
        change k*sinc (k*z) = Real.sin (k*z)/z
        rw [sinc,Real.sinc_of_ne_zero (mul_pos hk hz).ne']
        field_simp
    rw [he.deriv]
    rw [← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hk,abs_of_pos hx,abs_of_nonneg (sq_nonneg x)]
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_of_le_one_right hk.le (Real.abs_cos_le_one _)) hx.le)
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _))

/-- Integration by parts gives a bound uniform in the upper endpoint. -/
theorem sincPrim_tail_bound {k a U : ℝ} (hk : 0 < k) (ha : 0 < a) (hU : a ≤ U) :
    |∫ x in a..U, sinc (k*x)| ≤ 2 / (k^2*a) := by
  have pos {x : ℝ} (hx : x ∈ [[a,U]]) : 0 < x :=
    ha.trans_le ((uIcc_of_le hU) ▸ hx : x ∈ Icc a U).1
  have hpos : 0 < U := ha.trans_le hU
  have fc : ContinuousOn (fun x : ℝ => x⁻¹) [[a,U]] :=
    continuousOn_id.inv₀ (fun _ hx => (pos hx).ne')
  have dc : ContinuousOn (fun x : ℝ => (x^2)⁻¹) [[a,U]] :=
    (continuousOn_id.pow 2).inv₀ (fun _ hx => pow_ne_zero 2 (pos hx).ne')
  have hid (x : ℝ) (hx : 0 < x) :
      k^2 * sinc (k*x) = x⁻¹ * (k * Real.sin (k*x)) := by
    rw [sinc, Real.sinc_of_ne_zero (mul_pos hk hx).ne']
    field_simp
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := U) (u' := fun x : ℝ => -(x^2)⁻¹) (v' := fun x => k * Real.sin (k*x))
    fc (by fun_prop : ContinuousOn (fun x : ℝ => -Real.cos (k*x)) [[a,U]])
    (fun x hx => hasDerivAt_inv (lt_of_lt_of_le (ha.trans_le (by simpa [min_eq_left hU] using hx.1.le)) le_rfl).ne')
    (fun x _ => by
      convert ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)).fun_neg using 1 <;> first | rfl | simp [mul_comm])
    dc.neg.intervalIntegrable (by apply Continuous.intervalIntegrable; fun_prop)
  have hI : (∫ x in a..U, (x^2)⁻¹) = a⁻¹ - U⁻¹ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -x⁻¹) (f' := fun x : ℝ => (x^2)⁻¹)
      (fun x hx => by simpa using (hasDerivAt_inv (pos hx).ne').fun_neg) dc.intervalIntegrable
    linarith
  have hrem : |∫ x in a..U, -(x^2)⁻¹ * -Real.cos (k*x)| ≤ a⁻¹ - U⁻¹ := by
    rw [← hI]
    apply (intervalIntegral.abs_integral_le_integral_abs hU).trans
    apply intervalIntegral.integral_mono_on hU (dc.neg.mul (by fun_prop)).abs.intervalIntegrable dc.intervalIntegrable
    intro x _
    change |-(x^2)⁻¹ * -Real.cos (k*x)| ≤ (x^2)⁻¹
    rw [abs_mul, abs_neg, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hend (x : ℝ) (hx : 0 < x) : |x⁻¹ * -Real.cos (k*x)| ≤ x⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hx)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hx.le) (Real.abs_cos_le_one _)
  have h : k^2 * |∫ x in a..U, sinc (k*x)| ≤ 2*a⁻¹ := by
    rw [← abs_of_nonneg (sq_nonneg k), ← abs_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (fun x hx => hid x (pos hx)), hip]
    have tri (a b : ℝ) : |a-b| ≤ |a| + |b| := norm_sub_le a b
    exact ((tri _ _).trans (add_le_add ((tri _ _).trans
      (add_le_add (hend U hpos) (hend a ha))) hrem)).trans_eq (by ring)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hk) ha)).2
  calc
    _ = (k^2 * |∫ x in a..U, sinc (k*x)|) * a := by ring
    _ ≤ (2*a⁻¹) * a := mul_le_mul_of_nonneg_right h ha.le
    _ = 2 := by field_simp

/-- A bounded profile acts on the dimensionless ratio of local scale to integration scale. -/
def channelKernel (w : ℝ → ℝ) (k lam : ℝ) (ρ : Point3 → ℝ) (x y : Point3) : ℝ :=
  ∫ t in Ioi (0 : ℝ), w (lam * (ρ x) ^ (1 / 3 : ℝ) / t) *
    w (lam * (ρ y) ^ (1 / 3 : ℝ) / t) * sinc (k * t * dist x y)

abbrev positiveScales := (volume : Measure ℝ).restrict (Ioi 0)

/-- Absolute-integrability estimate before applying Fubini. -/
theorem channel_integrable_bound {N : ℕ} (φ : SlaterOrbitals N)
    (hρ : Integrable (fun x => (density φ x)^(4/3 : ℝ)))
    (w : ℝ → ℝ) (hw : Measurable w) {B c lam : ℝ} (hB : ∀ u, |w u| ≤ B)
    (hc : 0 < c) (hl : 0 ≤ lam) (hsupp : ∀ u, u ∉ Icc c 1 → w u = 0) (k : ℝ) :
    let s := localScale lam (density φ)
    let F := fun q : (Point3 × Point3) × ℝ => exchangeKernel φ q.1.1 q.1.2 *
      (w (s q.1.1/q.2) * w (s q.1.2/q.2) * sinc (k*q.2*dist q.1.1 q.1.2))
    Integrable F (pairVolume.prod positiveScales) ∧
      ∫ q, |F q| ∂pairVolume.prod positiveScales ≤ B^2 * lam / c * ∫ x, (density φ x)^(4/3 : ℝ) := by
  intro s F
  let E (p : Point3 × Point3) := exchangeKernel φ p.1 p.2
  have hE := exchangeKernel_integrable φ
  have sm : AEMeasurable s volume := scale_meas φ lam
  have s0 (x) : 0 ≤ s x := mul_nonneg hl (Real.rpow_nonneg (density_nonneg φ x) _)
  have e0 (p) : 0 ≤ E p := exchangeKernel_nonneg φ _ _
  have b0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let M (p : Point3 × Point3) := E p * (s p.1 * (B^2/c))
  have m0 (p) : 0 ≤ M p := mul_nonneg (e0 p) (mul_nonneg (s0 _) (by positivity))
  have aux (x) : density φ x * (s x * (B^2/c)) =
      (B^2*lam/c) * (density φ x)^(4/3 : ℝ) := by
    rw [← mul_assoc, density_mul_scale]; ring
  have mrow (x) : ∫ y, M (x,y) = (B^2*lam/c) * (density φ x)^(4/3 : ℝ) := by
    dsimp only [M, E]
    rw [integral_mul_const, exchangeKernel_sum_rule, aux]
  have mI : Integrable M pairVolume := by
    apply (integrable_prod_iff (f := M) (hE.aestronglyMeasurable.mul
      (sm.comp_fst.mul_const _).aestronglyMeasurable)).2
    constructor
    · filter_upwards [hE.prod_right_ae] with x hx using hx.mul_const (s x * (B^2/c))
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (m0 _), mrow]
      exact hρ.const_mul _
  have mval : (∫ p, M p ∂pairVolume) = (B^2*lam/c) * ∫ x, (density φ x)^(4/3 : ℝ) := by
    rw [integral_prod M mI]; simp_rw [mrow]; rw [integral_const_mul]
  let D (q : (Point3 × Point3) × ℝ) := (Ioc 0 (s q.1.1/c)).indicator (fun _ => E q.1 * B^2) q.2
  have drow (p : Point3 × Point3) :
      Integrable (fun t => D (p,t)) positiveScales ∧ ∫ t, D (p,t) ∂positiveScales = M p := by
    have hsub : Ioc 0 (s p.1/c) ⊆ Ioi 0 := fun _ h => h.1
    have hfin : Integrable ((Ioc 0 (s p.1/c)).indicator (fun _ => E p * B^2)) :=
      (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
    refine ⟨hfin.integrableOn, ?_⟩
    change (∫ t in Ioi (0 : ℝ), (Ioc 0 (s p.1/c)).indicator (fun _ => E p * B^2) t) = M p
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub, setIntegral_const,
      Real.volume_real_Ioc_of_le (div_nonneg (s0 _) hc.le), sub_zero, smul_eq_mul]
    dsimp [M]; ring
  have Db (p : Point3 × Point3) (t : ℝ) (ht : 0 < t) : |F (p,t)| ≤ D (p,t) := by
    by_cases h : t ≤ s p.1/c
    · have hh : t ∈ Ioc 0 (s p.1/c) := ⟨ht,h⟩
      simp only [F, D, indicator_of_mem hh, abs_mul, abs_of_nonneg (exchangeKernel_nonneg φ _ _)]
      apply mul_le_mul_of_nonneg_left _ (e0 p)
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)).trans
        (by simpa [sq] using mul_le_mul (hB (s p.1/t)) (hB (s p.2/t)) (abs_nonneg _) b0)
    · have hn : s p.1/t ∉ Icc c 1 := fun hh => h ((le_div_iff₀ hc).2
          (by rw [mul_comm]; exact (le_div_iff₀ ht).1 hh.1))
      simp [F, D, hsupp _ hn, h]
  have Fm : AEStronglyMeasurable F (pairVolume.prod positiveScales) := by
    have sx : AEMeasurable (fun q : (Point3 × Point3) × ℝ => s q.1.1) (pairVolume.prod positiveScales) :=
      sm.comp_fst.comp_fst
    have sy : AEMeasurable (fun q : (Point3 × Point3) × ℝ => s q.1.2) (pairVolume.prod positiveScales) :=
      sm.comp_snd.comp_fst
    exact hE.aestronglyMeasurable.aemeasurable.comp_fst.aestronglyMeasurable.mul
      (((hw.comp_aemeasurable (sx.div measurable_snd.aemeasurable)).mul
        (hw.comp_aemeasurable (sy.div measurable_snd.aemeasurable))).aestronglyMeasurable.mul (by
          change AEStronglyMeasurable (fun q : (Point3 × Point3) × ℝ =>
            Real.sinc (k*q.2*dist q.1.1 q.1.2)) _; fun_prop))
  have bound (p) : ∀ᵐ t ∂positiveScales, ‖F (p,t)‖ ≤ D (p,t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => Db p t ht
  have fr : ∀ᵐ p ∂pairVolume, Integrable (fun t => F (p,t)) positiveScales := by
    filter_upwards [Fm.prodMk_left] with p hp using (drow p).1.mono' hp (bound p)
  have br : ∀ᵐ p ∂pairVolume, (∫ t, ‖F (p,t)‖ ∂positiveScales) ≤ M p := by
    filter_upwards [fr] with p hp using (integral_mono_ae hp.norm (drow p).1 (bound p)).trans_eq (drow p).2
  have FI : Integrable F (pairVolume.prod positiveScales) := by
    refine (integrable_prod_iff Fm).2 ⟨fr, mI.mono' Fm.norm.integral_prod_right' ?_⟩
    filter_upwards [br] with p hp
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine ⟨FI, ?_⟩
  rw [← mval, integral_prod _ FI.abs]
  exact integral_mono_ae FI.abs.integral_prod_left mI br

theorem scaleLocalized_bochner_nonneg {N : ℕ} (φ : SlaterOrbitals N)
    (hρ : Integrable (fun x => (density φ x)^(4/3 : ℝ)))
    (w : ℝ → ℝ) (hw : Measurable w) {B c lam k : ℝ} (hB : ∀ u, |w u| ≤ B)
    (hc : 0 < c) (hl : 0 ≤ lam) (hk : 0 < k) (hsupp : ∀ u, u ∉ Icc c 1 → w u = 0) :
    Integrable (fun p : Point3 × Point3 =>
      exchangeKernel φ p.1 p.2 * channelKernel w k lam (density φ) p.1 p.2) pairVolume ∧
    0 ≤ ∫ p : Point3 × Point3,
      exchangeKernel φ p.1 p.2 * channelKernel w k lam (density φ) p.1 p.2 ∂pairVolume := by
  have hi := (channel_integrable_bound φ hρ w hw hB hc hl hsupp k).1
  constructor
  · simpa only [channelKernel,localScale,positiveScales,integral_const_mul] using hi.integral_prod_left
  · simp_rw [channelKernel, ← integral_const_mul]
    rw [integral_integral_swap hi]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact sinc_bochner_psd_form φ (fun x => w (localScale lam (density φ) x / t))
      (hw.comp_aemeasurable ((scale_meas φ lam).div_const t)) (fun _ => hB _) (mul_pos hk ht)

def window (c : ℝ) : ℝ → ℝ := (Icc c 1).indicator (fun _ => 1)

def windowDelta (c k a b : ℝ) : ℝ :=
  if max a b < min a b / c then
    ∫ u in max a b..min a b / c, sinc (k * u)
  else 0

/-- Positive dilation removes the physical length scale for every weight profile. -/
theorem channelKernel_dimensionless (w : ℝ → ℝ) (k lam : ℝ) (ρ : Point3 → ℝ)
    {x y : Point3} (hxy : x ≠ y) :
    dist x y * channelKernel w k lam ρ x y =
      ∫ u in Ioi (0 : ℝ), w ((lam * (ρ x) ^ (1 / 3 : ℝ) * dist x y) / u) *
        w ((lam * (ρ y) ^ (1 / 3 : ℝ) * dist x y) / u) * sinc (k * u) := by
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  let g := fun u : ℝ => w (lam * (ρ x) ^ (1 / 3 : ℝ) * r / u) *
    w (lam * (ρ y) ^ (1 / 3 : ℝ) * r / u) * sinc (k * u)
  have eq := integral_comp_mul_right_Ioi' g 0 hr
  dsimp only [g] at eq
  simp only [zero_mul, smul_eq_mul, mul_div_mul_right _ _ hr.ne'] at eq
  simpa only [channelKernel, r, mul_assoc] using eq

theorem window_integral_eq_delta {a b c k : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), window c (a/u) * window c (b/u) * sinc (k*u)) =
      windowDelta c k a b := by
  simpa only [band,window,windowDelta,bandOverlap,div_one,min_div_div_right hc.le] using
    (band_overlap_integral (b := b) ha hc zero_lt_one hc zero_lt_one k).2

theorem channelKernel_step_dimensionless {ι : Type*} (S : Finset ι) (l h v : ι → ℝ)
    (hl : ∀ i ∈ S, 0 < l i) (hh : ∀ i ∈ S, 0 < h i) (k : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : Point3 → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {x y : Point3} (hxy : x ≠ y) :
    let a := localScale lam ρ x * dist x y
    let b := localScale lam ρ y * dist x y
    dist x y * channelKernel (stepProfile S l h v) k lam ρ x y =
      ∑ i ∈ S, ∑ j ∈ S, (v i*v j) * bandOverlap k (max (a/h i) (b/h j)) (min (a/l i) (b/l j)) := by
  intro a b
  rw [channelKernel_dimensionless _ _ _ _ hxy]
  exact stepProfile_integral S l h v hl hh
    (mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg (hρ x) _)) dist_nonneg) b k

theorem channelKernel_window_dimensionless {c : ℝ} (hc : 0 < c) (k : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : Point3 → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {x y : Point3} (hxy : x ≠ y) :
    dist x y * channelKernel (window c) k lam ρ x y =
      windowDelta c k (lam * (ρ x) ^ (1 / 3 : ℝ) * dist x y)
        (lam * (ρ y) ^ (1 / 3 : ℝ) * dist x y) := by
  rw [channelKernel_dimensionless _ _ _ _ hxy]
  exact window_integral_eq_delta (mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg (hρ _) _)) dist_nonneg)
    (mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg (hρ _) _)) dist_nonneg) hc

theorem windowDelta_eq_sincPrim (c k a b : ℝ) :
    windowDelta c k a b = if max a b < min a b / c then
      sincPrim k (min a b / c) - sincPrim k (max a b) else 0 := by
  unfold windowDelta
  split_ifs
  · have h := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := max a b) (c := min a b / c)
      (μ := volume) (f := fun u : ℝ => sinc (k*u))
      (by apply Continuous.intervalIntegrable; unfold sinc; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold sinc; fun_prop)
    unfold sincPrim; linarith
  · rfl

def profileDelta (w : ℝ → ℝ) (k a b : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), w (a/u) * w (b/u) * sinc (k*u)

/-- Finite weighted families of signed, bounded profiles. -/
theorem scaleLocalized_exchange_bound_of_profiles {ι : Type*} (S : Finset ι)
    (w : ι → ℝ → ℝ) (c k B α : ι → ℝ)
    (hw : ∀ i ∈ S, Measurable (w i)) (hb : ∀ i ∈ S, ∀ t, |w i t| ≤ B i)
    (hc : ∀ i ∈ S, 0 < c i) (hk : ∀ i ∈ S, 0 < k i) (hα : ∀ i ∈ S, 0 ≤ α i)
    (hs : ∀ i ∈ S, ∀ t, t ∉ Icc (c i) 1 → w i t = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ r, 0 ≤ f r)
    (hJ : Integrable (fun z : Point3 => f ‖z‖ / ‖z‖^7))
    (henv : ∀ a b : ℝ, 0 < b → b ≤ a →
      a^3*b^3*(1-a-b + ∑ i ∈ S, α i * profileDelta (w i) (k i) a b) ≤ f a + f b)
    {N : ℕ} (φ : SlaterOrbitals N) {lam : ℝ} (hl : 0 < lam) :
    negExchangeEnergy φ ≤ ENNReal.ofReal (lam + (∫ z : Point3, f ‖z‖ / ‖z‖^7)/lam^2) *
        densityFourThirds (density φ) := by
  by_cases hfin : densityFourThirds (density φ) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (add_pos_of_pos_of_nonneg hl
      (div_nonneg (integral_nonneg fun z => div_nonneg (hn _) (by positivity)) (sq_nonneg _))))]
    exact le_top
  have hρ := (lintegral_ofReal_ne_top_iff_integrable
    ((density_aemeasurable φ).pow_const (4/3 : ℝ)).aestronglyMeasurable
    (ae_of_all _ fun x => Real.rpow_nonneg (density_nonneg φ x) _)).1 hfin
  let C (i : ι) (p : Point3 × Point3) := channelKernel (w i) (k i) lam (density φ) p.1 p.2
  let K (p : Point3 × Point3) := ∑ i ∈ S, α i * C i p
  let F (i : ι) (p : Point3 × Point3) := α i * (exchangeKernel φ p.1 p.2 * C i p)
  have pos (i) (hi : i ∈ S) := scaleLocalized_bochner_nonneg φ hρ (w i) (hw i hi) (hb i hi)
    (hc i hi) hl.le (hk i hi) (hs i hi)
  have FI (i) (hi : i ∈ S) : Integrable (F i) pairVolume := (pos i hi).1.const_mul _
  have fe (p : Point3 × Point3) : exchangeKernel φ p.1 p.2 * K p = ∑ i ∈ S, F i p := by
    simp [K,F,Finset.mul_sum,mul_left_comm]
  apply exchange_bound_of_dimensionless_kernel φ hl f hf hn hJ K
  · simp_rw [fe]; exact integrable_finsetSum S FI
  · simp_rw [fe]
    rw [integral_finsetSum S FI]
    exact Finset.sum_nonneg fun i hi => by
      dsimp only [F]; rw [integral_const_mul]; exact mul_nonneg (hα i hi) (pos i hi).2
  · intro x y hxy dx dy
    let a := localScale lam (density φ) x * dist x y
    let b := localScale lam (density φ) y * dist x y
    let delta (u v : ℝ) := ∑ i ∈ S, α i * profileDelta (w i) (k i) u v
    have hd : dist x y * K (x,y) = delta a b := by
      dsimp only [K,delta]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm]
      exact congrArg (α i * ·) (channelKernel_dimensionless _ _ _ _ hxy)
    change a^3*b^3*(1-a-b+dist x y*K (x,y)) ≤ f a + f b
    rw [hd]
    have ap : 0 < a := mul_pos (mul_pos hl (Real.rpow_pos_of_pos dx _)) (dist_pos.mpr hxy)
    have bp : 0 < b := mul_pos (mul_pos hl (Real.rpow_pos_of_pos dy _)) (dist_pos.mpr hxy)
    rcases le_total b a with h | h
    · exact henv a b bp h
    have symm : delta b a = delta a b := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      unfold profileDelta
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [mul_comm (w i (b/t)) (w i (a/t))]
    have he := henv b a ap h
    change b^3*a^3*(1-b-a+delta b a) ≤ _ at he
    rw [symm] at he
    linarith only [he]

/-- The single-window family used by a two-variable envelope certificate. -/
theorem scaleLocalized_exchange_bound_of_envelope {ι : Type*} (S : Finset ι)
    (c k α : ι → ℝ) (hc : ∀ i ∈ S, 0 < c i) (hk : ∀ i ∈ S, 0 < k i)
    (hα : ∀ i ∈ S, 0 ≤ α i)
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ r, 0 ≤ f r)
    (hJ : Integrable (fun z : Point3 => f ‖z‖ / ‖z‖^7))
    (henv : ∀ a b : ℝ, 0 < b → b ≤ a →
      a^3*b^3*(1-a-b + ∑ i ∈ S, α i * windowDelta (c i) (k i) a b) ≤ f a + f b)
    {N : ℕ} (φ : SlaterOrbitals N) {lam : ℝ} (hl : 0 < lam) :
    negExchangeEnergy φ ≤ ENNReal.ofReal (lam + (∫ z : Point3, f ‖z‖ / ‖z‖^7)/lam^2) *
        densityFourThirds (density φ) := by
  refine scaleLocalized_exchange_bound_of_profiles S (fun i => window (c i)) c k (fun _ => 1) α
    (fun _ _ => measurable_const.indicator measurableSet_Icc) (fun i _ t => by
      by_cases h : t ∈ Icc (c i) 1 <;> simp [window,h]) hc hk hα
    (fun i _ t ht => indicator_of_notMem ht _) f hf hn hJ ?_ φ hl
  · intro a b hb hab
    have h (i) (hi : i ∈ S) : profileDelta (window (c i)) (k i) a b = windowDelta (c i) (k i) a b :=
      window_integral_eq_delta (hb.le.trans hab) hb.le (hc i hi)
    simpa only [Finset.sum_congr rfl (fun i hi => congrArg (α i * ·) (h i hi))] using henv a b hb hab

private theorem radial_step_reduce {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (p : ι → ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ 2 * ((u ^ 6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (p i) u) / u ^ 7) =
      ∑ i ∈ S, (Ico (a i) (b i)).indicator (fun v => p i v * v) u := by
  have h : u ≠ 0 := hu.ne'
  field_simp
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hmem : u ∈ Ico (a i) (b i)
  · simp [hmem]
    ring
  · simp [hmem]

private theorem radial_bin_integrable (a b : ℝ) (p : ℝ → ℝ) (hp : Continuous p) :
    Integrable ((Ico a b).indicator (fun u => p u*u)) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact ((by fun_prop : Continuous (fun u : ℝ => p u*u)).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self

theorem radial_integrable_bins {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (p : ι → ℝ → ℝ) (hp : ∀ i ∈ S, Continuous (p i)) :
    Integrable (fun z : Point3 => (‖z‖^6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (p i) ‖z‖) /
      ‖z‖^7) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Point3)
    (f := fun r => (r^6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (p i) r) / r^7)).2
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul]
  apply (integrable_finsetSum S (fun i hi => radial_bin_integrable (a i) (b i) (p i) (hp i hi))).integrableOn.congr
  exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (radial_step_reduce S a b p hu).symm

/-- Finite compactly supported radial step densities, with half-open bins. -/
theorem radial_integral_bins {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (p : ι → ℝ → ℝ)
    (hp : ∀ i ∈ s, Continuous (p i)) (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    (∫ z : Point3, (‖z‖ ^ 6 * ∑ i ∈ s, (Ico (a i) (b i)).indicator (p i) ‖z‖) /
       ‖z‖ ^ 7) = 4 * Real.pi * ∑ i ∈ s, (∫ t in (a i)..(b i), p i t * t) := by
  let q (i : ι) := (Ico (a i) (b i)).indicator (fun u => p i u * u)
  have hval (i) (hi : i ∈ s) : ∫ u in Ioi (0 : ℝ), q i u = (∫ t in (a i)..(b i), p i t * t) := by
    rw [show (∫ u in Ioi (0 : ℝ), q i u) = ∫ u in Ici (0 : ℝ), q i u from integral_Ici_eq_integral_Ioi.symm]
    dsimp only [q]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr
      (show Ico (a i) (b i) ⊆ Ici 0 from fun _ hu => (ha i hi).trans hu.1), integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hab i hi)]
  rw [integral_fun_norm_addHaar (volume : Measure Point3)
    (fun r => (r ^ 6 * ∑ i ∈ s, (Ico (a i) (b i)).indicator (p i) r) / r ^ 7)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul,
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  have he : (∫ u in Ioi (0 : ℝ), u ^ 2 * ((u ^ 6 * ∑ i ∈ s,
      (Ico (a i) (b i)).indicator (p i) u) / u ^ 7)) =
      ∫ u in Ioi (0 : ℝ), ∑ i ∈ s, q i u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact radial_step_reduce s a b p hu
  rw [he, integral_finsetSum s (fun i hi => (radial_bin_integrable (a i) (b i) (p i) (hp i hi)).integrableOn), Finset.sum_congr rfl hval]
  norm_num
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring


theorem radial_integrable_piecewise_p {ι : Type*} (S : Finset ι) (a b p : ι → ℝ) :
    Integrable (fun z : Point3 => (‖z‖^6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (fun _ => p i) ‖z‖) /
      ‖z‖^7) := radial_integrable_bins S a b (fun i _ => p i) (fun _ _ => continuous_const)

theorem radial_integral_piecewise_p {ι : Type*} (S : Finset ι) (a b p : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i ≤ b i) :
    (∫ z : Point3, (‖z‖^6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (fun _ => p i) ‖z‖) /
      ‖z‖^7) = 4 * Real.pi * ∑ i ∈ S, p i * ((b i)^2 - (a i)^2) / 2 := by
  rw [radial_integral_bins S a b (fun i _ => p i) (fun _ _ => continuous_const) ha hab]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_id,mul_div_assoc]

/-- Linear interpolation between endpoint values for a radial bin. -/
def binAffine (a b p q x : ℝ) : ℝ := ((b-x)*p + (x-a)*q)/(b-a)

theorem radial_integral_piecewise_affine {ι : Type*} (S : Finset ι) (a b p q : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i < b i) :
    let P := fun i => binAffine (a i) (b i) (p i) (q i)
    let g := fun z : Point3 => (‖z‖^6 * ∑ i ∈ S, (Ico (a i) (b i)).indicator (P i) ‖z‖) / ‖z‖^7
    Integrable g ∧ (∫ z, g z) = 4 * Real.pi * ∑ i ∈ S,
      (b i - a i) * ((2*a i+b i)*p i+(a i+2*b i)*q i)/6 := by
  intro P g
  have hp (i : ι) : Continuous (P i) := by
    change Continuous (fun x : ℝ => ((b i-x)*p i+(x-a i)*q i)/(b i-a i))
    fun_prop
  refine ⟨radial_integrable_bins S a b P (fun i _ => hp i), ?_⟩
  dsimp only [g]
  rw [radial_integral_bins S a b P (fun i _ => hp i) ha (fun i hi => (hab i hi).le)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have he (t : ℝ) : P i t * t =
      ((b i*p i-a i*q i) * t + (q i-p i)*t^2)/(b i-a i) := by dsimp [P,binAffine]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
  have h := (sub_pos.mpr (hab i hi)).ne'
  norm_num
  field_simp
  ring

end
end PerdewSunFx
