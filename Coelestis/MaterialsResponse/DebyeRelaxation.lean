import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# MR-05 · Debye relaxation (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/DebyeRelaxation.lean`, under
the same names. Catalogue id MR-05.

**Proof sketch.** Multiplying numerator and denominator of `Δε/(1 + iωτ)` by `1 − iωτ` gives
`ε' = ε_∞ + Δε/(1 + u²)` and `ε'' = Δε u/(1 + u²)` with `u = ωτ`. Then `ε'' ≥ 0` for `u ≥ 0`,
and `Δε/2 − ε'' = Δε (u − 1)²/(2(1 + u²))`, so `ε'' ≤ Δε/2` with equality iff `u = 1`. The
Cole–Cole circle is the identity `(1/(1+u²) − 1/2)² + (u/(1+u²))² = 1/4`. Conversely a point
`(ε_∞ + a, y)` of the circle with `a ≠ 0`, `y ≥ 0` satisfies `a² + y² = aΔε`, hence `a > 0`, and
`u = y/a` hits it. `ε' = ε_∞` would force `Δε/(1+u²) = 0`; `ε(ω) → ε_∞` since
`1 + iωτ → ∞`. Causality: the pulse is an indicator of `[0, ∞)`, its integrand is
`(Δε/τ) e^{(−1/τ − iω) t}`, and Mathlib's `integral_exp_mul_complex_Ioi` gives
`(Δε/τ)/(1/τ + iω) = Δε/(1 + iωτ)`.
-/

namespace Coelestis.MaterialsResponse

open Real Complex Filter Topology MeasureTheory Set

/-- Debye dielectric function `ε(ω) = ε_∞ + (ε_s − ε_∞)/(1 + iωτ)` (time dependence `e^{+iωt}`,
so `ε = ε' − iε''`). -/
noncomputable def debyeEps (εinf εs τ ω : ℝ) : ℂ :=
  (εinf : ℂ) + ((εs - εinf : ℝ) : ℂ) / (1 + I * ω * τ)

/-- Causal Debye response pulse `f(t) = (Δε/τ) e^{−t/τ}` for `t ≥ 0` and `0` for `t < 0`
(`Δε = ε_s − ε_∞`); it is `−dφ/dt` of the relaxation function `φ(t) = Δε e^{−t/τ}`. -/
noncomputable def debyePulse (εinf εs τ t : ℝ) : ℝ :=
  if 0 ≤ t then (εs - εinf) / τ * Real.exp (-t / τ) else 0

private theorem one_add_I_mul_ne_zero (ω τ : ℝ) : (1 : ℂ) + I * ω * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem debyeEps_eq (εinf εs τ ω : ℝ) :
    debyeEps εinf εs τ ω = ((εinf + (εs - εinf) / (1 + ω ^ 2 * τ ^ 2) : ℝ) : ℂ) -
      (((εs - εinf) * ω * τ / (1 + ω ^ 2 * τ ^ 2) : ℝ) : ℂ) * I := by
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  have hD := one_add_I_mul_ne_zero ω τ
  have hR : ((1 + ω ^ 2 * τ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  unfold debyeEps
  push_cast at hR ⊢
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Real part (dispersion).** `ε'(ω) = Re ε(ω) = ε_∞ + Δε/(1 + ω²τ²)`. -/
theorem debyeEps_re (εinf εs τ ω : ℝ) :
    (debyeEps εinf εs τ ω).re = εinf + (εs - εinf) / (1 + ω ^ 2 * τ ^ 2) := by
  rw [debyeEps_eq]
  simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  ring

/-- **Loss (absorption).** `ε''(ω) = −Im ε(ω) = Δε ωτ/(1 + ω²τ²)`. -/
theorem debyeEps_neg_im (εinf εs τ ω : ℝ) :
    -(debyeEps εinf εs τ ω).im = (εs - εinf) * ω * τ / (1 + ω ^ 2 * τ ^ 2) := by
  rw [debyeEps_eq]
  simp only [sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]
  ring

/-- **Static limit.** `ε(0) = ε_s`. -/
theorem debyeEps_zero (εinf εs τ : ℝ) : debyeEps εinf εs τ 0 = εs := by
  simp [debyeEps]

/-- **Positive loss.** For `ε_∞ < ε_s`, `τ > 0` and `ω ≥ 0`, `ε''(ω) ≥ 0`. -/
theorem debyeLoss_nonneg {εinf εs τ ω : ℝ} (hΔ : εinf < εs) (hτ : 0 < τ) (hω : 0 ≤ ω) :
    0 ≤ -(debyeEps εinf εs τ ω).im := by
  rw [debyeEps_neg_im]
  have : 0 ≤ εs - εinf := by linarith
  positivity

/-- **Loss bound.** For `ε_∞ < ε_s`, `ε''(ω) ≤ Δε/2` at every frequency. -/
theorem debyeLoss_le_half {εinf εs : ℝ} (hΔ : εinf < εs) (τ ω : ℝ) :
    -(debyeEps εinf εs τ ω).im ≤ (εs - εinf) / 2 := by
  rw [debyeEps_neg_im]
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos two_pos]
  have : 0 ≤ (εs - εinf) * (ω * τ - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- **Loss peak.** For `ε_∞ < ε_s`, `ε''(ω) = Δε/2` exactly when `ωτ = 1`. -/
theorem debyeLoss_eq_half_iff {εinf εs : ℝ} (hΔ : εinf < εs) (τ ω : ℝ) :
    -(debyeEps εinf εs τ ω).im = (εs - εinf) / 2 ↔ ω * τ = 1 := by
  rw [debyeEps_neg_im]
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  have hΔ' : εs - εinf ≠ 0 := by linarith
  rw [div_eq_div_iff hpos.ne' two_ne_zero]
  constructor
  · intro h
    have h2 : (εs - εinf) * (ω * τ - 1) ^ 2 = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hΔ'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
      linarith
  · intro h
    have : ω ^ 2 * τ ^ 2 = 1 := by rw [← mul_pow, h]; norm_num
    rw [this]
    linear_combination (2 * (εs - εinf)) * h

/-- **Cole–Cole circle.** The point `(ε', ε'')` lies on the circle with centre
`((ε_s + ε_∞)/2, 0)` and radius `(ε_s − ε_∞)/2`, for every `ω` and `τ`. -/
theorem debye_cole_cole (εinf εs τ ω : ℝ) :
    ((debyeEps εinf εs τ ω).re - (εs + εinf) / 2) ^ 2 + (-(debyeEps εinf εs τ ω).im) ^ 2 =
      ((εs - εinf) / 2) ^ 2 := by
  rw [debyeEps_re, debyeEps_neg_im]
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  field_simp
  ring

/-- **The high-frequency endpoint is not attained.** For `ε_s ≠ ε_∞`, `ε'(ω) ≠ ε_∞` at every
finite `ω`. -/
theorem debyeEps_re_ne_inf {εinf εs : ℝ} (hΔ : εinf ≠ εs) (τ ω : ℝ) :
    (debyeEps εinf εs τ ω).re ≠ εinf := by
  rw [debyeEps_re]
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  have hΔ' : εs - εinf ≠ 0 := sub_ne_zero.mpr (Ne.symm hΔ)
  intro h
  have : (εs - εinf) / (1 + ω ^ 2 * τ ^ 2) = 0 := by linarith
  rcases div_eq_zero_iff.mp this with h' | h'
  · exact hΔ' h'
  · exact hpos.ne' h'

/-- **Upper semicircle is filled.** For `ε_∞ < ε_s` and `τ > 0`, every point `(x, y)` of the
Cole–Cole circle with `y ≥ 0` and `x ≠ ε_∞` is `(ε'(ω), ε''(ω))` for some `ω ≥ 0`. -/
theorem debye_cole_cole_surj {εinf εs τ : ℝ} (hΔ : εinf < εs) (hτ : 0 < τ) {x y : ℝ}
    (hcirc : (x - (εs + εinf) / 2) ^ 2 + y ^ 2 = ((εs - εinf) / 2) ^ 2) (hy : 0 ≤ y)
    (hx : x ≠ εinf) :
    ∃ ω : ℝ, 0 ≤ ω ∧ (debyeEps εinf εs τ ω).re = x ∧ -(debyeEps εinf εs τ ω).im = y := by
  set a := x - εinf with ha
  have ha0 : a ≠ 0 := sub_ne_zero.mpr hx
  have hrel : a ^ 2 + y ^ 2 = a * (εs - εinf) := by
    rw [ha]; linear_combination hcirc
  have hapos : 0 < a := by
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · nlinarith [sq_nonneg y]
    · exact hpos
  refine ⟨y / a / τ, by positivity, ?_, ?_⟩
  · rw [debyeEps_re]
    have hu : (y / a / τ) ^ 2 * τ ^ 2 = y ^ 2 / a ^ 2 := by field_simp
    rw [hu]
    have hden : 1 + y ^ 2 / a ^ 2 = (εs - εinf) / a := by
      field_simp; linear_combination hrel
    rw [hden]
    have hΔ' : εs - εinf ≠ 0 := by linarith
    field_simp
    rw [ha]; ring
  · rw [debyeEps_neg_im]
    have hu : (y / a / τ) ^ 2 * τ ^ 2 = y ^ 2 / a ^ 2 := by field_simp
    rw [hu]
    have hden : 1 + y ^ 2 / a ^ 2 = (εs - εinf) / a := by
      field_simp; linear_combination hrel
    rw [hden]
    have hΔ' : εs - εinf ≠ 0 := by linarith
    field_simp

/-- **High-frequency limit.** For `τ ≠ 0`, `ε(ω) → ε_∞` as `ω → ∞`. -/
theorem debyeEps_tendsto_inf {εinf εs τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun ω => debyeEps εinf εs τ ω) atTop (𝓝 (εinf : ℂ)) := by
  have hnorm : Tendsto (fun ω : ℝ => ‖(1 : ℂ) + I * ω * τ‖) atTop atTop := by
    have hlin : Tendsto (fun ω : ℝ => ω * |τ|) atTop atTop :=
      tendsto_id.atTop_mul_const (abs_pos.mpr hτ)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 0] with ω hω
    refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    simp [abs_mul, abs_of_nonneg hω]
  have hinv := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hnorm))
  have h := (hinv.const_mul (((εs - εinf : ℝ) : ℂ))).const_add (εinf : ℂ)
  simpa [debyeEps, Function.comp_def, div_eq_mul_inv] using h

/-- **Causality.** The Debye pulse vanishes before the stimulus: `f(t) = 0` for `t < 0`. -/
theorem debyePulse_of_neg (εinf εs τ : ℝ) {t : ℝ} (ht : t < 0) : debyePulse εinf εs τ t = 0 := by
  simp [debyePulse, not_le.mpr ht]

/-- **Causal response.** For `τ > 0`, the Fourier transform `∫ f(t) e^{−iωt} dt` of the causal
pulse is the Debye susceptibility `ε(ω) − ε_∞ = Δε/(1 + iωτ)`. -/
theorem debye_response_integral (εinf εs : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) :
    ∫ t : ℝ, (debyePulse εinf εs τ t : ℂ) * cexp (-(I * ω * t)) =
      debyeEps εinf εs τ ω - εinf := by
  set a : ℂ := -(1 / (τ : ℂ)) - I * ω with ha
  have hare : a.re < 0 := by simp [ha]; exact hτ
  have hfun : (fun t : ℝ => (debyePulse εinf εs τ t : ℂ) * cexp (-(I * ω * t))) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ => (((εs - εinf) / τ : ℝ) : ℂ) * cexp (a * t)) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [debyePulse, ite_eq_left_iff.mpr (fun h => absurd ht h), indicator_of_mem (mem_Ici.mpr ht)]
      push_cast
      rw [mul_assoc, ← Complex.exp_add, ha]
      congr 2
      ring
    · simp [debyePulse, ht]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi hare 0]
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hD := one_add_I_mul_ne_zero ω τ
  have ha' : a = -(1 + I * ω * τ) / τ := by rw [ha]; field_simp; ring
  unfold debyeEps
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [ha']
  push_cast
  field_simp
  ring

end Coelestis.MaterialsResponse
