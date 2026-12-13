import Coelestis.DefectsDiffusion.VacancyConcentration

/-!
# Tests for DD-03 · Equilibrium vacancy concentration

1. **The hypotheses can hold together**: `N = 1`, `kT = 1`, `g_f = ln 2` satisfy `N > 0`,
   `kT > 0`, `g_f > 0`, and the minimum theorem applies to them.
2. **Known answer**: for these values `e^{−g_f/kT} = 1/2`, so `n* = 1 · (1/2)/(1 − 1/2) = 1`
   and `n*/(N + n*) = 1/2`.
3. **Known answer**: `G(1) = ln 2 − [2 ln 2 − 1 · ln 1 − 1 · ln 1] = −ln 2`, and
   `G'(1) = ln 2 + ln(1/2) = 0`.
4. **Known answer**: away from `n*`, `G(2) = 2 ln 2 − [3 ln 3 − 2 ln 2] = 4 ln 2 − 3 ln 3`, which
   the minimum theorem places strictly above `G(1) = −ln 2`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion Set

theorem boltzmann_half : Real.exp (-Real.log 2 / 1) = 1 / 2 := by
  rw [div_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Test 1: the hypotheses hold together, and the minimum theorem applies. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < Real.log 2 ∧
    IsMinOn (configFreeEnergy 1 1 (Real.log 2)) (Ioi 0)
      (equilibriumVacancies 1 1 (Real.log 2)) :=
  ⟨one_pos, one_pos, Real.log_pos (by norm_num),
    configFreeEnergy_isMinOn one_pos one_pos (Real.log_pos (by norm_num))⟩

/-- Test 2: `n* = 1` for `N = 1`, `kT = 1`, `g_f = ln 2`. -/
theorem equilibriumVacancies_example : equilibriumVacancies 1 1 (Real.log 2) = 1 := by
  rw [equilibriumVacancies, boltzmann_half]
  norm_num

example : (1 : ℝ) / (1 + 1) = Real.exp (-Real.log 2 / 1) := by
  rw [boltzmann_half]; norm_num

/-- Test 3: `G(1) = −ln 2` and `G'(1) = 0`. -/
theorem configFreeEnergy_one : configFreeEnergy 1 1 (Real.log 2) 1 = -Real.log 2 := by
  simp only [configFreeEnergy, Real.log_one]
  norm_num
  ring

example : deriv (configFreeEnergy 1 1 (Real.log 2)) 1 = 0 := by
  rw [(hasDerivAt_configFreeEnergy one_pos one_pos).deriv]
  rw [show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Test 4: `G(2) = 4 ln 2 − 3 ln 3 > −ln 2 = G(1)`. -/
theorem configFreeEnergy_two :
    configFreeEnergy 1 1 (Real.log 2) 2 = 4 * Real.log 2 - 3 * Real.log 3 := by
  simp only [configFreeEnergy, Real.log_one]
  norm_num
  ring

example : -Real.log 2 < 4 * Real.log 2 - 3 * Real.log 3 := by
  have h := configFreeEnergy_lt (N := 1) (kT := 1) (gf := Real.log 2) (n := 2) one_pos one_pos
    (Real.log_pos (by norm_num)) (by norm_num) (by rw [equilibriumVacancies_example]; norm_num)
  rwa [equilibriumVacancies_example, configFreeEnergy_one, configFreeEnergy_two] at h

end Coelestis.DefectsDiffusion.Test
