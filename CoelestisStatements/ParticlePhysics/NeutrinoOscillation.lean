import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PP-05 · Two-flavour neutrino oscillation probability (statement)

**Theory.** Neutrinos are produced and detected in flavour states (`ν_e`, `ν_μ`), but propagate as
mass eigenstates (`ν₁`, `ν₂`) with energies `E₁`, `E₂`. The two bases are related by a rotation
through the mixing angle `θ`:
`ν_e = cos θ ν₁ + sin θ ν₂`, `ν_μ = -sin θ ν₁ + cos θ ν₂`, i.e. `(ν_e, ν_μ) = R(θ) (ν₁, ν₂)` with
`R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. In the mass basis the Hamiltonian is
`diag(E₁, E₂)`, so after a time `t` (`ħ = 1`) the flavour-basis evolution operator is
`U(t) = R(θ) diag(e^{-iE₁t}, e^{-iE₂t}) R(θ)ᵀ = e^{-iHt}` with the flavour-basis Hamiltonian
`H = R(θ) diag(E₁, E₂) R(θ)ᵀ`. The probability of detecting flavour `β` after producing `α` is
`P(α → β; t) = |⟨ν_β| U(t) |ν_α⟩|² = |U(t)_{βα}|²`, and
`P(ν_e → ν_μ; t) = sin²(2θ) sin²((E₂ - E₁) t / 2)`.
For ultrarelativistic neutrinos with momentum magnitude `p > 0` and `m_i² ≪ p²`,
`E_i ≈ p + m_i² / (2p)`, so `E₂ - E₁ ≈ Δm² / (2p)` with `Δm² = m₂² - m₁²`;
with `t = L` (`c = 1`) this gives the familiar approximate expression
`P = sin²(2θ) sin²(Δm² L / (4E))`, `E ≈ p` the neutrino energy.

**Setting.** Finite-dimensional, two flavours. The flavour basis is indexed by `Fin 2`
(`0 = e`, `1 = μ`); the flavour states `|ν_e⟩`, `|ν_μ⟩` are the standard basis vectors, so
`⟨ν_β| U |ν_α⟩ = U β α`. The mixing angle `θ`, the energies `E₁`, `E₂` and the time `t` are
arbitrary real numbers (the energies are general; the relativistic form `E_i = p + m_i²/(2p)` is
entered as given energies in `transition_ultrarelativistic`, the approximation itself and its
physical conditions `p > 0`, `m_i² ≪ p²` are not
derived from `E_i = √(p² + m_i²)`). Matrices are complex (`Matrix (Fin 2) (Fin 2) ℂ`); the
exponential is Mathlib's `NormedSpace.exp` on matrices. Natural units `ħ = c = 1`.

**Not covered here.** Three flavours and the PMNS matrix (a CP phase and `P_eμ ≠ P_μe` in general);
matter (MSW) effects; wave-packet decoherence and the averaging over energy resolution; the
derivation of `E_i ≈ p + m_i²/(2p)` from the relativistic dispersion relation and the equal-momentum
assumption; Majorana phases.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/NeutrinoOscillation.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PP-05 (propositions
PP-05.1–PP-05.8).
-/

namespace Coelestis.ParticlePhysics

open Matrix Complex

/-- The two-flavour mixing matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`: row `α` gives the
flavour state `ν_α` in the mass basis (`ν_e = cos θ ν₁ + sin θ ν₂`, `ν_μ = -sin θ ν₁ + cos θ ν₂`). -/
noncomputable def mixing (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- The flavour-basis Hamiltonian `H = R(θ) diag(E₁, E₂) R(θ)ᵀ`. -/
noncomputable def flavourHamiltonian (θ E₁ E₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mixing θ * diagonal ![(E₁ : ℂ), (E₂ : ℂ)] * (mixing θ)ᵀ

/-- The flavour-basis evolution operator `U(t) = R(θ) diag(e^{-iE₁t}, e^{-iE₂t}) R(θ)ᵀ`. -/
noncomputable def flavourEvolution (θ E₁ E₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mixing θ * diagonal ![cexp (-(E₁ * t : ℝ) * I), cexp (-(E₂ * t : ℝ) * I)] * (mixing θ)ᵀ

/-- The transition probability `P(α → β; t) = |⟨ν_β| U(t) |ν_α⟩|² = |U(t)_{βα}|²`. -/
noncomputable def transitionProb (θ E₁ E₂ t : ℝ) (α β : Fin 2) : ℝ :=
  Complex.normSq (flavourEvolution θ E₁ E₂ t β α)

/-- **Schrödinger evolution (link to QD-01).** `U(t)` is the propagator `e^{-iHt}` of the
flavour-basis Hamiltonian `H = R(θ) diag(E₁, E₂) R(θ)ᵀ`. -/
theorem flavourEvolution_eq_exp (θ E₁ E₂ t : ℝ) :
    flavourEvolution θ E₁ E₂ t =
      NormedSpace.exp ((-(t : ℂ) * I) • flavourHamiltonian θ E₁ E₂) := by
  sorry

/-- **Two-flavour oscillation formula.**
`P(ν_e → ν_μ; t) = sin²(2θ) sin²((E₂ - E₁) t / 2)`. -/
theorem transitionProb_e_mu (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((E₂ - E₁) * t / 2) ^ 2 := by
  sorry

/-- **Unitarity (probability conservation).** `P(ν_e → ν_e; t) + P(ν_e → ν_μ; t) = 1`. -/
theorem survival_add_transition (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 0 + transitionProb θ E₁ E₂ t 0 1 = 1 := by
  sorry

/-- **Baseline form.** If `E₂ - E₁ = Δm² / (2E)` and the neutrino travels a distance `L` in time
`t = L` (`c = 1`), then `P(ν_e → ν_μ) = sin²(2θ) sin²(Δm² L / (4E))`. -/
theorem transition_baseline (θ E₁ E₂ E Δm2 L : ℝ) (hE : E ≠ 0)
    (hSplit : E₂ - E₁ = Δm2 / (2 * E)) :
    transitionProb θ E₁ E₂ L 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin (Δm2 * L / (4 * E)) ^ 2 := by
  sorry

/-- **Ultrarelativistic energies.** With `E_i = p + m_i² / (2p)` (entered as given energies) and
`t = L`, `P(ν_e → ν_μ) = sin²(2θ) sin²((m₂² - m₁²) L / (4p))`. -/
theorem transition_ultrarelativistic (θ p m₁ m₂ L : ℝ) (hp : p ≠ 0) :
    transitionProb θ (p + m₁ ^ 2 / (2 * p)) (p + m₂ ^ 2 / (2 * p)) L 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((m₂ ^ 2 - m₁ ^ 2) * L / (4 * p)) ^ 2 := by
  sorry

/-- **Zero transition for `θ = 0` or equal energies.** If `θ = 0` or `E₁ = E₂`
(`Δm² = 0`), then `P(ν_e → ν_μ; t) = 0` for every `t`. -/
theorem transitionProb_eq_zero (θ E₁ E₂ t : ℝ) (hNo : θ = 0 ∨ E₁ = E₂) :
    transitionProb θ E₁ E₂ t 0 1 = 0 := by
  sorry

/-- **Full conversion at maximal mixing.** For `θ = π/4`, `E₂ - E₁ = Δm² / (2E)` with
`Δm² ≠ 0`, `E ≠ 0`, the transition probability at the signed argument `L = 2πE / Δm²` is 1.
It represents a positive propagation distance when `E / Δm² > 0`; for the opposite sign, the
positive distance has the same probability by evenness. -/
theorem full_conversion_maximal_mixing (E₁ E₂ E Δm2 : ℝ) (hE : E ≠ 0) (hΔ : Δm2 ≠ 0)
    (hSplit : E₂ - E₁ = Δm2 / (2 * E)) :
    transitionProb (Real.pi / 4) E₁ E₂ (2 * Real.pi * E / Δm2) 0 1 = 1 := by
  sorry

/-- **Reciprocity for two flavours (T/CPT-type symmetry).**
`P(ν_e → ν_μ; t) = P(ν_μ → ν_e; t)`. -/
theorem transitionProb_symm (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 1 = transitionProb θ E₁ E₂ t 1 0 := by
  sorry

end Coelestis.ParticlePhysics
