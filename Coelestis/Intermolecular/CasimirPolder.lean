import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite-oscillator Casimir–Polder integral (IM-04)

In atomic units, take scalar imaginary-frequency polarizabilities of two isotropic
systems in finite oscillator-sum form. Every transition frequency is strictly positive,
including when two frequencies coincide. The strengths are real coefficients. The
integration is with respect to Lebesgue measure on the positive real frequency axis.
These statements identify the nonretarded dipole coefficient within this model and
do not derive transition strengths, anisotropic coefficients, or retardation effects.
For distinct frequencies we use partial fractions and for repeated frequencies we
use an arctangent plus a rational antiderivative. Finite sums commute with the integral
because each oscillator pair has an integrable majorant.
-/

open Filter MeasureTheory Set Topology

namespace Coelestis.Intermolecular

/-- The scalar model polarizability evaluated at imaginary frequency iω. -/
noncomputable def oscillatorPolarizability {n : ℕ} (frequency strength : Fin n → ℝ)
    (ω : ℝ) : ℝ :=
  ∑ i, strength i / (frequency i ^ 2 + ω ^ 2)

private theorem integrable_oscillatorPole {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ => (a ^ 2 + ω ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_div ha.ne').const_mul ((a ^ 2)⁻¹)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  change (a ^ 2)⁻¹ * (1 + (ω / a) ^ 2)⁻¹ = (a ^ 2 + ω ^ 2)⁻¹
  have hPole : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hScaled : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', hPole, hScaled]

private theorem integral_oscillatorPole {a : ℝ} (ha : 0 < a) :
    (∫ ω in Ioi (0 : ℝ), (a ^ 2 + ω ^ 2)⁻¹) = Real.pi / (2 * a) := by
  have hDeriv (ω : ℝ) :
      HasDerivAt (fun x : ℝ => a⁻¹ * Real.arctan (x / a)) (a ^ 2 + ω ^ 2)⁻¹ ω := by
    refine (((Real.hasDerivAt_arctan (ω / a)).comp ω
      ((hasDerivAt_id' ω).div_const a)).const_mul a⁻¹).congr_deriv ?_
    have hPole : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
    have hScaled : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hPole, hScaled]
  have hLimit : Tendsto (fun x : ℝ => Real.arctan (x / a)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const ha)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hDeriv x)
    (integrable_oscillatorPole ha).integrableOn (hLimit.const_mul a⁻¹)]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem integrable_oscillatorKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun ω : ℝ => ((a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2))⁻¹) := by
  have hMajorant := (integrable_oscillatorPole ha).const_mul ((b ^ 2)⁻¹)
  refine hMajorant.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · have hDenominator (ω : ℝ) : (a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2) ≠ 0 := by
      positivity
    exact (show Continuous (fun ω : ℝ => ((a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2))⁻¹) by
      exact (by fun_prop : Continuous (fun ω : ℝ => (a ^ 2 + ω ^ 2) *
        (b ^ 2 + ω ^ 2))).inv₀ hDenominator).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (le_add_of_nonneg_right (sq_nonneg ω))) (by positivity) |>.trans_eq (mul_comm _ _)

private theorem integral_oscillatorKernel_equal {a : ℝ} (ha : 0 < a) :
    (∫ ω in Ioi (0 : ℝ), ((a ^ 2 + ω ^ 2) * (a ^ 2 + ω ^ 2))⁻¹) =
      Real.pi / (2 * a * a * (a + a)) := by
  let F (x : ℝ) := x / (2 * a ^ 2 * (a ^ 2 + x ^ 2)) +
    (2 * a ^ 3)⁻¹ * Real.arctan (x / a)
  have hDeriv (ω : ℝ) :
      HasDerivAt F ((a ^ 2 + ω ^ 2) * (a ^ 2 + ω ^ 2))⁻¹ ω := by
    have hQuadratic : HasDerivAt (fun x : ℝ => a ^ 2 + x ^ 2) (2 * ω) ω := by
      simpa using (hasDerivAt_pow 2 ω).const_add (a ^ 2)
    have hRational := (hasDerivAt_id' ω).div (hQuadratic.const_mul (2 * a ^ 2))
      (by positivity)
    have hArctan := ((Real.hasDerivAt_arctan (ω / a)).comp ω
      ((hasDerivAt_id' ω).div_const a)).const_mul ((2 * a ^ 3)⁻¹)
    refine (hRational.add hArctan).congr_deriv ?_
    have hPole : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
    have hScaled : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hPole, hScaled]
    ring
  have hRationalLimit : Tendsto (fun x : ℝ => x / (2 * a ^ 2 * (a ^ 2 + x ^ 2)))
      atTop (𝓝 0) := by
    have hUpper := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((2 * a ^ 2)⁻¹)
    rw [mul_zero] at hUpper
    refine squeeze_zero' ?_ ?_ hUpper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hPole : 0 < a ^ 2 + x ^ 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      field_simp [ha.ne', hx.ne']
      nlinarith [sq_nonneg a]
  have hArctanLimit : Tendsto (fun x : ℝ => Real.arctan (x / a)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const ha)
  have hLimit : Tendsto F atTop (𝓝 ((2 * a ^ 3)⁻¹ * (Real.pi / 2))) := by
    simpa only [F, zero_add] using hRationalLimit.add (hArctanLimit.const_mul ((2 * a ^ 3)⁻¹))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hDeriv x)
    (integrable_oscillatorKernel ha ha).integrableOn hLimit]
  simp [F]
  field_simp [ha.ne', show a + a ≠ 0 by positivity]
  ring

/-- A pair of positive frequencies gives the elementary Casimir–Polder kernel integral. -/
theorem integral_oscillatorKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ ω in Ioi (0 : ℝ), ((a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2))⁻¹) =
      Real.pi / (2 * a * b * (a + b)) := by
  by_cases hEqual : a = b
  · subst b
    exact integral_oscillatorKernel_equal ha
  have hDistinct : b ^ 2 - a ^ 2 ≠ 0 := by
    have hFactor : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    rw [hFactor]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hEqual)) (by positivity)
  have hPartial (ω : ℝ) :
      ((a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2))⁻¹ =
        (b ^ 2 - a ^ 2)⁻¹ * ((a ^ 2 + ω ^ 2)⁻¹ - (b ^ 2 + ω ^ 2)⁻¹) := by
    have hA : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
    have hB : b ^ 2 + ω ^ 2 ≠ 0 := by positivity
    field_simp [hA, hB, hDistinct]
    ring
  simp_rw [hPartial]
  rw [integral_const_mul, integral_sub (integrable_oscillatorPole ha).integrableOn
    (integrable_oscillatorPole hb).integrableOn, integral_oscillatorPole ha,
    integral_oscillatorPole hb]
  field_simp [ha.ne', hb.ne', hDistinct, show a + b ≠ 0 by positivity]
  ring

/-- For finite positive-frequency spectra, the Casimir–Polder expression for C₆ equals
the corresponding London double sum. Positivity of the frequencies ensures integrability. -/
theorem casimir_polder_eq_london_sum {m n : ℕ}
    (frequencyA strengthA : Fin m → ℝ) (frequencyB strengthB : Fin n → ℝ)
    (hFrequencyA : ∀ i, 0 < frequencyA i) (hFrequencyB : ∀ j, 0 < frequencyB j) :
    (3 / Real.pi) *
      (∫ ω in Ioi (0 : ℝ), oscillatorPolarizability frequencyA strengthA ω *
        oscillatorPolarizability frequencyB strengthB ω) =
      (3 / 2) * ∑ i, ∑ j,
        strengthA i * strengthB j /
          (frequencyA i * frequencyB j * (frequencyA i + frequencyB j)) := by
  have hExpand (ω : ℝ) :
      oscillatorPolarizability frequencyA strengthA ω *
        oscillatorPolarizability frequencyB strengthB ω =
      ∑ i, ∑ j, (strengthA i * strengthB j) *
        ((frequencyA i ^ 2 + ω ^ 2) * (frequencyB j ^ 2 + ω ^ 2))⁻¹ := by
    simp only [oscillatorPolarizability, Fintype.sum_mul_sum, div_eq_mul_inv, mul_inv]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hIntegrable (i : Fin m) (j : Fin n) :
      IntegrableOn (fun ω : ℝ => (strengthA i * strengthB j) *
        ((frequencyA i ^ 2 + ω ^ 2) * (frequencyB j ^ 2 + ω ^ 2))⁻¹) (Ioi 0) :=
    ((integrable_oscillatorKernel (hFrequencyA i) (hFrequencyB j)).const_mul _).integrableOn
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hIntegrable i j))]
  have hInner (i : Fin m) := integral_finsetSum Finset.univ (fun j _ => hIntegrable i j)
  simp_rw [hInner, integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [integral_oscillatorKernel (hFrequencyA i) (hFrequencyB j)]
  field_simp [Real.pi_ne_zero, (hFrequencyA i).ne', (hFrequencyB j).ne',
    show frequencyA i + frequencyB j ≠ 0 from (add_pos (hFrequencyA i) (hFrequencyB j)).ne']

end Coelestis.Intermolecular
