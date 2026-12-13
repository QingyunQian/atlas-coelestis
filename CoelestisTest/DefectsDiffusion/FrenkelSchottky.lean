import Coelestis.DefectsDiffusion.FrenkelSchottky

/-!
# Tests for DD-04 · Frenkel and Schottky pair concentrations

1. **The hypotheses can hold together** (Frenkel): `N = 1`, `N' = 2`, `kT = 1`, `E = 0`, and the
   minimum theorem applies.
2. **Known answer** (Frenkel): for these values `q = 1`, so
   `n* = 2·1·2 / (3 + √(1 + 8)) = 2/3`, and indeed `(2/3)² / ((1/3)(4/3)) = 1 = q`; the dilute
   bound reads `2/3 < √2`.
3. **The hypotheses can hold together** (Schottky): `N = 1`, `kT = 1`, `E = 2 ln 2 > 0`, and the
   minimum theorem applies.
4. **Known answer** (Schottky): `e^{−E/2kT} = 1/2`, so `n* = (1/2)/(1 − 1/2) = 1`,
   `n*/(N + n*) = 1/2`, `G(1) = 2 ln 2 − 2 · 2 ln 2 = −2 ln 2`, and `G'(1) = 0`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion Set

/-! ### Frenkel pairs -/

/-- Test 1: the hypotheses hold together and the minimum theorem applies. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
    IsMinOn (frenkelFreeEnergy 1 2 1 0) (Ioo 0 (min 1 2)) (frenkelPairs 1 2 1 0) :=
  ⟨one_pos, two_pos, one_pos, (frenkelFreeEnergy_isMinOn one_pos two_pos one_pos).2⟩

/-- Test 2: `n* = 2/3` for `N = 1`, `N' = 2`, `E = 0`. -/
theorem frenkelPairs_example : frenkelPairs 1 2 1 0 = 2 / 3 := by
  have hs : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [frenkelPairs, neg_zero, zero_div, Real.exp_zero]
  norm_num [hs]

example : (2 / 3 : ℝ) ^ 2 / ((1 - 2 / 3) * (2 - 2 / 3)) = Real.exp (-0 / 1) := by
  rw [neg_zero, zero_div, Real.exp_zero]; norm_num

example : (2 / 3 : ℝ) < Real.sqrt (1 * 2) * Real.exp (-0 / (2 * 1)) := by
  have := frenkel_stationary_lt (N := 1) (N' := 2) (kT := 1) (E := 0) (n := frenkelPairs 1 2 1 0)
    one_pos (frenkelPairs_pos one_pos two_pos) (frenkelPairs_lt_left one_pos two_pos)
    (frenkelPairs_lt_right one_pos two_pos)
    ((deriv_frenkelFreeEnergy_eq_zero_iff_eq one_pos (frenkelPairs_pos one_pos two_pos)
      (frenkelPairs_lt_left one_pos two_pos) (frenkelPairs_lt_right one_pos two_pos)).2 rfl)
  rwa [frenkelPairs_example] at this

/-! ### Schottky pairs -/

theorem schottky_boltzmann_half : Real.exp (-(2 * Real.log 2) / (2 * 1)) = 1 / 2 := by
  rw [show -(2 * Real.log 2) / (2 * 1) = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

theorem two_log_two_pos : (0 : ℝ) < 2 * Real.log 2 := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith

/-- Test 3: the hypotheses hold together and the minimum theorem applies. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < 2 * Real.log 2 ∧
    IsMinOn (schottkyFreeEnergy 1 1 (2 * Real.log 2)) (Ioi 0)
      (schottkyPairs 1 1 (2 * Real.log 2)) :=
  ⟨one_pos, one_pos, two_log_two_pos, schottkyFreeEnergy_isMinOn one_pos one_pos two_log_two_pos⟩

/-- Test 4: `n* = 1` for `N = 1`, `kT = 1`, `E = 2 ln 2`. -/
theorem schottkyPairs_example : schottkyPairs 1 1 (2 * Real.log 2) = 1 := by
  rw [schottkyPairs, schottky_boltzmann_half]
  norm_num

example : (1 : ℝ) / (1 + 1) = Real.exp (-(2 * Real.log 2) / (2 * 1)) := by
  rw [schottky_boltzmann_half]; norm_num

theorem schottkyFreeEnergy_one :
    schottkyFreeEnergy 1 1 (2 * Real.log 2) 1 = -(2 * Real.log 2) := by
  simp only [schottkyFreeEnergy, Real.log_one]
  norm_num
  ring

example : deriv (schottkyFreeEnergy 1 1 (2 * Real.log 2)) 1 = 0 := by
  rw [(hasDerivAt_schottkyFreeEnergy one_pos one_pos).deriv]
  rw [show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.log_inv]
  ring

end Coelestis.DefectsDiffusion.Test
