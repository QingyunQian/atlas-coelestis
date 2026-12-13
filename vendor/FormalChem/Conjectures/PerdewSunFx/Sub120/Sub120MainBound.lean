import Conjectures.PerdewSunFx.Sub120.Sub120Envelope
import Conjectures.PerdewSunFx.Sub120.Sub120Exchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx
open scoped ENNReal
noncomputable section

/-- Density integral for a closed shell, with each spatial orbital occupied twice. -/
abbrev unpolarizedDensityFourThirds {N : ℕ} (φ : SlaterOrbitals N) : ℝ≥0∞ :=
  densityFourThirds (unpolarizedDensity φ)

/-- Dirac exchange coefficient for a single fully polarized spin channel. -/
abbrev ldaPolarizedConst : ℝ := (3 / 4 : ℝ) * (6 / Real.pi) ^ (1 / 3 : ℝ)

namespace Sub120

theorem slater_exchange_bound_polarized_11159 {N : ℕ} (φ : SlaterOrbitals N) :
    negExchangeEnergy φ ≤ ENNReal.ofReal ((2789639 : ℝ) / 2500000) *
      densityFourThirds (density φ) :=
  (exchange_of_envelope envelope φ).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [coefficient])) _)

private theorem cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem slater_exchange_bound_unpolarized_08857 {N : ℕ} (φ : SlaterOrbitals N) :
    (2 : ℝ≥0∞) * negExchangeEnergy φ ≤
      ENNReal.ofReal ((1107069 : ℝ) / 1250000) * unpolarizedDensityFourThirds φ := by
  have h := (unpolarized_polarized_equiv φ _).mp (exchange_of_envelope envelope φ)
  apply h.trans (mul_le_mul_left _ _)
  have two : (2 : ℝ≥0∞) ^ (1 / 3 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [two, ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by positivity)).2
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow, cube (by norm_num)]
  norm_num [coefficient]

theorem slater_exchange_enhancement_factor_11992 {N : ℕ} (φ : SlaterOrbitals N) :
    negExchangeEnergy φ ≤ ENNReal.ofReal (((2997917 : ℝ) / 2500000) * ldaPolarizedConst) *
      densityFourThirds (density φ) := by
  apply (exchange_of_envelope envelope φ).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _)
  unfold ldaPolarizedConst coefficient
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  simp only [mul_pow, cube (show 0 ≤ 6 / Real.pi by positivity)]
  field_simp [Real.pi_pos.ne']
  linarith only [Real.pi_lt_d20]

theorem sub120_enhancement_factor_lt_six_fifths :
    (2997917 : ℝ) / 2500000 < 6 / 5 := by norm_num

theorem slater_exchange_enhancement_factor_lt_120 {N : ℕ} (φ : SlaterOrbitals N) :
    negExchangeEnergy φ ≤ ENNReal.ofReal (((6 : ℝ) / 5) * ldaPolarizedConst) *
      densityFourThirds (density φ) := by
  apply (slater_exchange_enhancement_factor_11992 φ).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _)
  exact mul_le_mul_of_nonneg_right sub120_enhancement_factor_lt_six_fifths.le
    (by unfold ldaPolarizedConst; positivity)

theorem sub120_bound_lt_prev_signed_bound :
    (2789639 : ℝ) / 2500000 < 5698489 / 5000000 := by norm_num

theorem sub120_bound_lt_classical_neg_corr_barrier :
    (2789639 : ℝ) / 2500000 < (3 / 2 : ℝ) * (Real.pi / 6) ^ (1 / 3 : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  rw [mul_pow, cube (by positivity)]
  linarith only [Real.pi_gt_d2]

end Sub120
end
end PerdewSunFx
