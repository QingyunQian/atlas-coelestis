import BosonicLean.Fock.Ladder
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# VR-08 · Franck–Condon principle: Poisson factors of displaced oscillators (statement)

**Theory.** In an electronic transition the nuclei do not move while the electron jumps
(Franck 1926; Condon 1926), so the intensity of the band ending in vibrational level `n′` is
proportional to `|μ_el|² |⟨n′|0⟩|²`, the squared overlap of the initial vibrational ground state
`|0⟩` with the final vibrational state `|n′⟩` (the Franck–Condon factor). For two harmonic
potential curves with the **same frequency** whose minima are displaced by `d` (dimensionless
normal coordinate, natural units `ħ = m = ω = 1`), the initial ground state is a coherent state
of the final oscillator and the Franck–Condon factors form a Poisson distribution
`|⟨n′|0⟩|² = e^{-S} S^{n′} / n′!` with Huang–Rhys factor `S = d² / 2`. They sum to `1` and the
mean number of final-state vibrational quanta is `S` (and so is the variance).

**Setting (the model, stated explicitly).**
* One vibrational mode. States are coefficient families in the number basis `|n′⟩` of the
  *final* (upper) oscillator: BosonicLean's formal Fock space `FormalFock Unit ℂ` with one mode
  `()`, the coefficient of `|n′⟩` being `ψ.coeff (Finsupp.single () n′)`. Its ladder operators
  `annihilate ()` and `create ()` (`a′|n′⟩ = √n′ |n′-1⟩`, `a′†|n′⟩ = √(n′+1) |n′+1⟩`, the VR-03
  import) are reused, not redefined.
* Dimensionless position and momentum of the final oscillator, measured from its own minimum:
  `X = (a′ + a′†)/√2`, `P = -i (a′ - a′†)/√2` (`oscPosition`, `oscMomentum`).
* **Equal frequencies, displacement `d`:** the initial (lower) oscillator has the same frequency
  and its minimum at `X = -d`, so its lowering operator is `b = (X + d + iP)/√2`
  (`lowerLowering d`). Its vibrational ground state `|0⟩` is a state `ψ` with `b ψ = 0`, normalized
  by `Σ_{n′} |⟨n′|0⟩|² = 1` (a `HasSum` hypothesis, so `ψ` is square-summable).
* **Condon approximation:** the electronic transition dipole is taken to be independent of the
  nuclear coordinate, so the relative intensities of the vibronic bands are exactly the
  Franck–Condon factors `|⟨n′|0⟩|²`. This is the physical reading of the result; the Lean
  statements are about the overlaps themselves.
* Sign convention: displacing the final minimum by `+d` instead of `-d` changes `α = -d/√2` to
  `+d/√2` and leaves every Franck–Condon factor unchanged (they depend on `S = d²/2` only).

**What is assumed and what is derived.** Assumed: the harmonic, equal-frequency, displaced model
above (encoded in the definition of `lowerLowering`) and the normalization of `|0⟩`. Derived:
`b = a′ + d/√2` (`lowerLowering_eq`), so `a′|0⟩ = -(d/√2)|0⟩`, i.e. `|0⟩` is a coherent state of
the final oscillator; every normalized solution of `b ψ = 0` has `|⟨n′|0⟩|² = e^{-S} S^{n′}/n′!`
(`franckCondon`, uniqueness up to phase); the explicit coherent state `fcAmplitude d` with
`⟨n′|0⟩ = e^{-S/2} αⁿ′ / √n′!`, `α = -d/√2`, solves `b ψ = 0` (`lowerLowering_fcAmplitude`); its
factors are Poisson (`fcFactor_eq_poisson`), sum to `1` (`fcFactor_hasSum_one`, a consequence,
not an assumption), have mean `S` (`fcFactor_mean`) and variance `S` (`fcFactor_variance`).

**Not covered.** Different frequencies in the two states (frequency change, Duschinsky
rotation, several modes), thermal populations of initial vibrational levels (`T > 0`), non-Condon
(Herzberg–Teller) coordinate dependence of the transition dipole, anharmonic potentials, line
shapes, and the derivation of the harmonic potentials from the Born–Oppenheimer approximation
(QM-09). The canonical commutation relation of the reused ladder operators is BosonicLean's
`lie_annihilate_create`; it is not needed here.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/VibrationRotation/FranckCondon.lean` under the same names.
-/

namespace Coelestis.VibrationRotation

open Complex BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Dimensionless position `X = (a′ + a′†)/√2` of the final oscillator, from its minimum. -/
noncomputable def oscPosition (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (annihilate () ψ + create () ψ)

/-- Dimensionless momentum `P = -i (a′ - a′†)/√2` of the final oscillator. -/
noncomputable def oscMomentum (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  (-I * (Real.sqrt 2 : ℂ)⁻¹) • (annihilate () ψ - create () ψ)

/-- Lowering operator `b = (X + d + iP)/√2` of the initial oscillator: same frequency, minimum
at `X = -d` in the final oscillator's coordinate. -/
noncomputable def lowerLowering (d : ℝ) (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (oscPosition ψ + (d : ℂ) • ψ + I • oscMomentum ψ)

/-- Huang–Rhys factor `S = d²/2` (natural units). -/
noncomputable def huangRhys (d : ℝ) : ℝ := d ^ 2 / 2

/-- The coherent state `⟨n′|0⟩ = e^{-S/2} αⁿ′/√n′!` with `α = -d/√2`, as a one-mode Fock state. -/
noncomputable def fcAmplitude (d : ℝ) : FormalFock Unit ℂ :=
  ⟨fun m => (Real.exp (-huangRhys d / 2) * (-(d / Real.sqrt 2)) ^ m () /
    Real.sqrt (m ()).factorial : ℝ)⟩

/-- Franck–Condon factor `|⟨n′|0⟩|²` of the coherent state `fcAmplitude d`. -/
noncomputable def fcFactor (d : ℝ) (n : ℕ) : ℝ :=
  ‖(fcAmplitude d).coeff (Finsupp.single () n)‖ ^ 2

/-- **Displaced lowering operator.** `b = a′ + d/√2`: the two oscillators differ by a constant
shift of the ladder operator (equal frequencies). -/
theorem lowerLowering_eq (d : ℝ) (ψ : FormalFock Unit ℂ) :
    lowerLowering d ψ = annihilate () ψ + ((d / Real.sqrt 2 : ℝ) : ℂ) • ψ := by
  sorry

/-- **Poisson Franck–Condon factors.** `|⟨n′|0⟩|² = e^{-S} S^{n′}/n′!`. -/
theorem fcFactor_eq_poisson (d : ℝ) (n : ℕ) :
    fcFactor d n = Real.exp (-huangRhys d) * huangRhys d ^ n / n.factorial := by
  sorry

/-- **Sum rule.** `Σ_{n′} |⟨n′|0⟩|² = 1`. -/
theorem fcFactor_hasSum_one (d : ℝ) : HasSum (fcFactor d) 1 := by
  sorry

/-- **Mean vibrational quantum number.** `Σ_{n′} n′ |⟨n′|0⟩|² = S`. -/
theorem fcFactor_mean (d : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * fcFactor d n) (huangRhys d) := by
  sorry

/-- **Variance.** `Σ_{n′} (n′ - S)² |⟨n′|0⟩|² = S`. -/
theorem fcFactor_variance (d : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) - huangRhys d) ^ 2 * fcFactor d n) (huangRhys d) := by
  sorry

/-- **The displaced ground state is a coherent state.** `fcAmplitude d` is annihilated by the
initial oscillator's lowering operator `b`. -/
theorem lowerLowering_fcAmplitude (d : ℝ) : lowerLowering d (fcAmplitude d) = 0 := by
  sorry

/-- **Franck–Condon principle for equal-frequency displaced oscillators.** Every normalized
ground state `ψ` of the initial oscillator (`b ψ = 0`, `Σ |⟨n′|ψ⟩|² = 1`) has Franck–Condon
factors `|⟨n′|ψ⟩|² = e^{-S} S^{n′}/n′!` with `S = d²/2`. -/
theorem franckCondon (d : ℝ) (ψ : FormalFock Unit ℂ) (hVac : lowerLowering d ψ = 0)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (n : ℕ) :
    ‖ψ.coeff (Finsupp.single () n)‖ ^ 2 =
      Real.exp (-huangRhys d) * huangRhys d ^ n / n.factorial := by
  sorry

end Coelestis.VibrationRotation
