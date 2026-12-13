import Coelestis.PhaseTransformations.BraggWilliams

/-!
# Tests for PT-05 · Bragg–Williams mean-field order–disorder

1. **The hypotheses can hold together**: `k = 1`, `T_c = 2`, `T = 1` satisfy `0 < k`, `0 < T`,
   `T < T_c`, and `η = 1/2 ∈ (−1, 1)`; `T_c = 1`, `T = 2` satisfy `0 < T`, `T_c ≤ T`.
2. **Known answer (critical temperature)**: `z = 8`, `V = 1`, `k = 2` give `T_c = zV/(2k) = 2`,
   and `k T_c/2 = zV/4`.
3. **Known answer (free energy)**: `f(0) = −kT ln 2` (ideal mixing entropy `k ln 2` per site);
   for `k = 1`, `T = 1`, `f(0) = −ln 2`.
4. **Known answer (curvature)**: `f''(0) = k(T − T_c)`; for `k = 1`, `T_c = 2`, `T = 3` it is `1`,
   and it vanishes at `T = T_c`.
5. **Disordered solution**: `η = 0` solves `η = tanh(T_c η / T)` and is stationary for every `T`.
6. **Ordered phase**: for `T_c = 2`, `T = 1` there is an ordered stationary point
   `η ∈ (0, 1)` of `f`, with `η² ≤ 3`.
7. **Disordered phase**: for `T_c = 1`, `T = 2` no positive solution exists.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
    (0 : ℝ) < 2 ∧ (1 : ℝ) ≤ 2 :=
  ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Test 2: `T_c = zV/(2k) = 2` for `z = 8`, `V = 1`, `k = 2`. -/
example : braggWilliamsCriticalTemperature 8 1 2 = 2 := by
  norm_num [braggWilliamsCriticalTemperature]

/-- Test 2: the normalization `k T_c/2 = zV/4` for `k ≠ 0`. -/
example (z V k : ℝ) (hk : k ≠ 0) : k * braggWilliamsCriticalTemperature z V k / 2 = z * V / 4 := by
  unfold braggWilliamsCriticalTemperature; field_simp; ring

/-- Test 3: `f(0) = −kT ln 2`. -/
example (k Tc T : ℝ) : braggWilliamsFreeEnergy k Tc T 0 = -(k * T * log 2) := by
  simp only [braggWilliamsFreeEnergy, add_zero, sub_zero]
  rw [one_div, log_inv]; ring

/-- Test 3: `f(0) = −ln 2` for `k = 1`, `T = 1`. -/
example : braggWilliamsFreeEnergy 1 2 1 0 = -log 2 := by
  simp only [braggWilliamsFreeEnergy, add_zero, sub_zero]
  rw [one_div, log_inv]; ring

/-- Test 4: `f''(0) = 1` for `k = 1`, `T_c = 2`, `T = 3`. -/
example : deriv (deriv (braggWilliamsFreeEnergy 1 2 3)) 0 = 1 := by
  rw [deriv_deriv_braggWilliamsFreeEnergy 1 2 3 ⟨by norm_num, by norm_num⟩]; norm_num

/-- Test 4: `f''(0) = 0` at `T = T_c`. -/
example (k Tc : ℝ) : deriv (deriv (braggWilliamsFreeEnergy k Tc Tc)) 0 = 0 := by
  rw [deriv_deriv_braggWilliamsFreeEnergy k Tc Tc ⟨by norm_num, by norm_num⟩]; ring

/-- Test 5: `η = 0` solves the self-consistency equation and is stationary. -/
example (k Tc T : ℝ) (hk : 0 < k) (hT : 0 < T) :
    (0 : ℝ) = tanh (Tc * 0 / T) ∧ deriv (braggWilliamsFreeEnergy k Tc T) 0 = 0 := by
  have h0 : (0 : ℝ) = tanh (Tc * 0 / T) := by simp
  exact ⟨h0, (braggWilliams_stationary_iff hk hT ⟨by norm_num, by norm_num⟩).mpr h0⟩

/-- Test 6: an ordered stationary point of `f` for `k = 1`, `T_c = 2`, `T = 1`, with `η² ≤ 3`. -/
example : ∃ η ∈ Ioo (0 : ℝ) 1, deriv (braggWilliamsFreeEnergy 1 2 1) η = 0 ∧ η ^ 2 ≤ 3 := by
  obtain ⟨η, hmem, hη⟩ := braggWilliams_exists_pos_selfConsistent (Tc := 2) (T := 1)
    (by norm_num) (by norm_num)
  refine ⟨η, hmem, ?_, ?_⟩
  · exact (braggWilliams_stationary_iff (by norm_num) (by norm_num)
      ⟨by linarith [hmem.1], hmem.2⟩).mpr hη
  · have := braggWilliams_sq_le (by norm_num) (by norm_num) hη
    norm_num at this; exact this

/-- Test 7: no positive solution for `T_c = 1`, `T = 2`. -/
example : ¬ ∃ η : ℝ, 0 < η ∧ η = tanh (1 * η / 2) := by
  rw [braggWilliams_exists_pos_selfConsistent_iff (by norm_num)]; norm_num

end Coelestis.PhaseTransformations.Test
