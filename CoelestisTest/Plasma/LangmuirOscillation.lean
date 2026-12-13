import Coelestis.Plasma.LangmuirOscillation

/-!
# Tests for PL-03 · Langmuir plasma oscillations

1. **Known answer**: `ω_p² = n₀ e² / (ε₀ m)` gives `2 · 3² / (1 · 1) = 18`, and with all
   constants `1` gives `ω_p² = ω_p = 1`.
2. **The hypotheses can hold together**: with `n₀ = e = ε₀ = m = 1`, the spatially uniform
   density perturbation `δn = cos t` with `u = x sin t` and `E = −x cos t` satisfies
   continuity, momentum, Gauss, mixed-partial symmetry and the differentiability hypotheses.
3. **Known answer**: `langmuir_oscillation` applied to that witness returns `cos t`
   (`δn(0) = 1`, `δṅ(0) = 0`).
4. **Known answer**: energy conservation for `cos`, `−sin` at `ω = 1` gives
   `sin² t + cos² t = 1`.
-/

namespace Coelestis.Plasma.Test

open Coelestis.Plasma

/-- Test 1a: `ω_p² = 2 · 3² / (1 · 1) = 18`. -/
example : plasmaFreqSq 2 3 1 1 = 18 := by norm_num [plasmaFreqSq]

/-- Test 1b: with unit constants `ω_p = 1`. -/
example : plasmaFreq 1 1 1 1 = 1 := by norm_num [plasmaFreq, plasmaFreqSq]

/-- The witness fields. -/
noncomputable def δn₀ (_x t : ℝ) : ℝ := Real.cos t
noncomputable def u₀ (x t : ℝ) : ℝ := x * Real.sin t
noncomputable def E₀ (x t : ℝ) : ℝ := -(x * Real.cos t)

theorem witness_cont : ∀ x t, deriv (fun t => δn₀ x t) t + 1 * deriv (fun x => u₀ x t) x = 0 := by
  intro x t; simp [δn₀, u₀]

theorem witness_mom : ∀ x t, 1 * deriv (fun t => u₀ x t) t = -1 * E₀ x t := by
  intro x t; simp [u₀, E₀]

theorem witness_gauss : ∀ x t, deriv (fun x => E₀ x t) x = -1 * δn₀ x t / 1 := by
  intro x t; simp [E₀, δn₀]

theorem witness_swap : ∀ x t, deriv (fun t => deriv (fun x => u₀ x t) x) t =
    deriv (fun x => deriv (fun t => u₀ x t) t) x := by
  intro x t; simp [u₀]

/-- Test 2: all hypotheses of `langmuir_oscillation` hold together. -/
theorem witness_langmuir : ∀ x t, δn₀ x t = δn₀ x 0 * Real.cos (plasmaFreq 1 1 1 1 * t) +
    deriv (fun t => δn₀ x t) 0 / plasmaFreq 1 1 1 1 * Real.sin (plasmaFreq 1 1 1 1 * t) :=
  langmuir_oscillation 1 1 1 1 δn₀ u₀ E₀ one_pos one_pos one_pos one_pos
    witness_cont witness_mom witness_gauss witness_swap
    (fun _ _ => Real.differentiable_cos _)
    (fun _ t => by simp [δn₀])

/-- Test 3: the closed form returned for the witness is `cos t`. -/
example (x t : ℝ) :
    δn₀ x 0 * Real.cos (plasmaFreq 1 1 1 1 * t) +
      deriv (fun t => δn₀ x t) 0 / plasmaFreq 1 1 1 1 * Real.sin (plasmaFreq 1 1 1 1 * t) =
      Real.cos t := by
  norm_num [δn₀, plasmaFreq, plasmaFreqSq]

/-- Test 4: energy conservation for `y = cos`, `ẏ = −sin`, `ω = 1`. -/
example (t : ℝ) : oscillatorEnergy 1 (Real.cos t) (-Real.sin t) = 1 := by
  have := oscillatorEnergy_const 1 Real.cos (fun t => -Real.sin t)
    (fun t => Real.hasDerivAt_cos t) (fun t => by convert (Real.hasDerivAt_sin t).neg using 1; simp) t
  rw [this]; norm_num [oscillatorEnergy]

end Coelestis.Plasma.Test
