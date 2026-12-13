import Coelestis.ParticlePhysics.NeutrinoOscillation

/-!
# Tests for PP-05 · Two-flavour neutrino oscillation probability

1. **The hypotheses can hold together** (the statements are not vacuous): the baseline hypotheses
   `E ≠ 0`, `Δm² ≠ 0`, `E₂ - E₁ = Δm² / (2E)` hold for `E₁ = 0`, `E₂ = 1/2`, `E = Δm² = 1`.
2. **Known answers**:
   * at `t = 0` nothing has oscillated: `U(0) = 1`, `P(ν_e → ν_μ; 0) = 0`, `P(ν_e → ν_e; 0) = 1`;
   * maximal mixing `θ = π/4` with `E₂ - E₁ = 1` at `t = π` (half an oscillation period
     `2π / (E₂ - E₁)`) gives full conversion `P(ν_e → ν_μ) = 1`;
   * the mixing matrix at `θ = 0` is the identity (flavour = mass eigenstates).
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics Matrix Complex

/-- Test 1: the hypotheses of `full_conversion_maximal_mixing` are satisfiable. -/
example : ∃ E₁ E₂ E Δm2 : ℝ, E ≠ 0 ∧ Δm2 ≠ 0 ∧ E₂ - E₁ = Δm2 / (2 * E) :=
  ⟨0, 1 / 2, 1, 1, one_ne_zero, one_ne_zero, by norm_num⟩

/-- Known answer: no mixing means the flavour and mass bases coincide. -/
example : mixing 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mixing]

/-- Known answer: `U(0) = 1`. -/
example (θ E₁ E₂ : ℝ) : flavourEvolution θ E₁ E₂ 0 = 1 := by
  rw [flavourEvolution_eq_exp]; simp

/-- Known answer: at `t = 0` no `ν_μ` has appeared. -/
example (θ E₁ E₂ : ℝ) : transitionProb θ E₁ E₂ 0 0 1 = 0 := by
  rw [transitionProb_e_mu]; simp

/-- Known answer: at `t = 0` the `ν_e` survives with certainty (via unitarity). -/
example (θ E₁ E₂ : ℝ) : transitionProb θ E₁ E₂ 0 0 0 = 1 := by
  have h := survival_add_transition θ E₁ E₂ 0
  rw [transitionProb_e_mu] at h; simpa using h

/-- Known answer: maximal mixing, `E₂ - E₁ = 1`, at `t = π`: full conversion. -/
example : transitionProb (Real.pi / 4) 0 1 Real.pi 0 1 = 1 := by
  rw [transitionProb_e_mu, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show (1 - 0) * Real.pi / 2 = Real.pi / 2 by ring]
  simp

/-- Known answer: the baseline formula agrees with the direct formula at `E₁ = 0`, `E₂ = 1/2`,
`E = Δm² = 1`, `L = 2π`: both give `P = sin²(2θ)`. -/
example (θ : ℝ) : transitionProb θ 0 (1 / 2) (2 * Real.pi) 0 1 = Real.sin (2 * θ) ^ 2 := by
  rw [transition_baseline θ 0 (1 / 2) 1 1 (2 * Real.pi) one_ne_zero (by norm_num),
    show (1 : ℝ) * (2 * Real.pi) / (4 * 1) = Real.pi / 2 by ring]
  simp

end Coelestis.ParticlePhysics.Test
