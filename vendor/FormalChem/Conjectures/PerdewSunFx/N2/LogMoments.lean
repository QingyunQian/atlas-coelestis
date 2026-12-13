import Conjectures.PerdewSunFx.N2.LogKernelLp
import Conjectures.PerdewSunFx.N2.AngularConstants

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Real MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- With shell mass m(t) and deficit j(t) per unit log-radius, the product
below is the dipole forcing, including (4π)^(5/6). -/
def logForcing (m j : ℝ → ℝ) (t : ℝ) := ‖m t‖^(1/3 : ℝ) * ‖j t‖^(1/2 : ℝ)

theorem dipole_log_mass_deficit_bound {m j : ℝ → ℝ} (hm : Integrable m) (hj : Integrable j) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((logForcing m j p.1 * logForcing m j p.2) * dipoleLogKernel p.1 p.2)) ≤
      ENNReal.ofReal ((400/1089 : ℝ)^(1/3 : ℝ) * (∫ t, ‖m t‖)^(2/3 : ℝ) * ∫ t, ‖j t‖) := by
  let p : ℝ≥0∞ := ENNReal.ofReal (6/5)
  let f := fun t => ‖m t‖^(1/3 : ℝ)
  let h := fun t => ‖j t‖^(1/2 : ℝ)
  have : ENNReal.HolderTriple 3 2 p := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by dsimp [p]; finiteness)).mp
    norm_num [p,ENNReal.toReal_add]
  have hf : MemLp f 3 volume := by
    convert ((memLp_one_iff_integrable.mpr hm).norm_rpow_div (q := ENNReal.ofReal (1/3)) (Or.inl one_ne_zero) ENNReal.ofReal_ne_top) using 1 <;> norm_num [f, ENNReal.ofReal_div_of_pos]
  have hh : MemLp h 2 volume := by
    convert ((memLp_one_iff_integrable.mpr hj).norm_rpow_div (q := ENNReal.ofReal (1/2)) (Or.inl one_ne_zero) ENNReal.ofReal_ne_top) using 1 <;> norm_num [h, ENNReal.ofReal_div_of_pos]
  have hlp : MemLp (logForcing m j) p volume := hf.mul hh
  have holder : eLpNorm (logForcing m j) p volume ≤ eLpNorm f 3 volume * eLpNorm h 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hh.aestronglyMeasurable
  dsimp only [f,h] at holder
  rw [eLpNorm_norm_rpow _ hm.aestronglyMeasurable (by norm_num),
      eLpNorm_norm_rpow _ hj.aestronglyMeasurable (by norm_num)] at holder
  have three : (3:ℝ≥0∞) * ENNReal.ofReal (1/3) = 1 := by norm_num [ENNReal.ofReal_div_of_pos, ENNReal.mul_inv_cancel]
  have two : (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 := by norm_num [ENNReal.ofReal_div_of_pos, ENNReal.mul_inv_cancel]
  rw [three,two,eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hj.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hm, ← ofReal_integral_norm_eq_lintegral_eNorm hj] at holder
  have h₁ : 0 ≤ ∫ t, ‖m t‖ := integral_nonneg fun _ => norm_nonneg _
  have h₂ : 0 ≤ ∫ t, ‖j t‖ := integral_nonneg fun _ => norm_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg h₁ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg h₂ (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h₁ _)] at holder
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top holder
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  rw [mul_pow, ← rpow_mul_natCast h₁, ← rpow_mul_natCast h₂] at hpow
  norm_num at hpow
  have pos (t) : 0 ≤ logForcing m j t := by dsimp [logForcing]; positivity
  have H := dipole_log_Lp_bound hlp
  simp_rw [Real.norm_of_nonneg (pos _)] at H
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (400/1089 : ℝ)^(1/3 : ℝ) * ((∫ t, ‖m t‖)^(2/3 : ℝ) * (∫ t, ‖j t‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [Real.norm_eq_abs] using hpow
    _ = _ := by ring

/-- Mass-two coefficient for the reduced angular energy, before summing it
with the monopole. Its finiteness follows from the displayed domination. -/
theorem mass_two_dipole_bound {m j : ℝ → ℝ} (hm : Integrable m) (hj : Integrable j)
    (hM : (∫ t, ‖m t‖) = 2) :
    ENNReal.ofReal ((4*π)^(1/3 : ℝ)/12) *
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((logForcing m j p.1*logForcing m j p.2)*dipoleLogKernel p.1 p.2)) ≤
        ENNReal.ofReal (angularCoefficient (400/1089)*(∫ t, ‖j t‖)) := by
  have hb := dipole_log_mass_deficit_bound hm hj
  rw [hM] at hb
  refine (mul_le_mul (le_refl (ENNReal.ofReal ((4*π)^(1/3 : ℝ)/12))) hb bot_le bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*π)^(1/3 : ℝ)/12)]
  congr 1
  unfold angularCoefficient
  rw [Real.mul_rpow (by positivity : 0 ≤ 4*π) (by norm_num : (0:ℝ) ≤ 400/1089)]
  ring

theorem logForcing_shell_density (ρ a : ℝ → ℝ) (t : ℝ) (hρ : 0 ≤ ρ (exp t))
    (ha : |a (exp t)| ≤ 1) :
    logForcing (fun u => 4*π*exp (3*u)*ρ (exp u))
      (fun u => 4*π*exp (3*u)*ρ (exp u)^(4/3 : ℝ)*(1-a (exp u)^2)) t =
    (4*π)^(5/6 : ℝ) * exp (5/2*t) * ρ (exp t) * √(1-a (exp t)^2) := by
  have h₁ : 0 ≤ 1-a (exp t)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ha)
  have hπ : 0 ≤ 4*π := by positivity
  have h₄ := rpow_nonneg hρ (4/3)
  simp only [logForcing, Real.norm_of_nonneg (show 0 ≤ 4*π*exp (3*t)*ρ (exp t) by positivity),
    Real.norm_of_nonneg (show 0 ≤ 4*π*exp (3*t)*ρ (exp t)^(4/3 : ℝ)*(1-a (exp t)^2) by positivity),
    Real.mul_rpow (mul_nonneg hπ (exp_pos _).le) hρ, Real.mul_rpow (by positivity : 0 ≤ 4*π*exp (3*t)*ρ (exp t)^(4/3 : ℝ)) h₁,
    Real.mul_rpow (mul_nonneg hπ (exp_pos _).le) h₄, Real.mul_rpow hπ (exp_pos _).le,
    ← Real.exp_mul, ← Real.rpow_mul hρ, Real.sqrt_eq_rpow]
  rw [show (4*π)^(5/6 : ℝ) = (4*π)^(1/3 : ℝ)*(4*π)^(1/2 : ℝ) by
    rw [← Real.rpow_add (by positivity)]; norm_num]
  have den : ρ (exp t)^(1/3 : ℝ) * ρ (exp t)^((4/3 : ℝ)*(1/2)) = ρ (exp t) := by
    rw [← Real.rpow_add' hρ (by norm_num)]; norm_num
  have ex : exp (3*t*(1/3)) * exp (3*t*(1/2)) = exp (5/2*t) := by rw [← exp_add]; congr 1; ring
  conv_rhs => rw [← den, ← ex]
  ring

end
end PerdewSunFx.N2
