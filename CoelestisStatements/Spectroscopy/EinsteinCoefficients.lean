import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# SP-04 · Einstein A and B coefficients (statement)

**Theory (Einstein, 1917).** Two levels of an atom exchange energy with thermal radiation by
absorption (rate `B₁₂ ρ N₁`), stimulated emission (rate `B₂₁ ρ N₂`) and spontaneous emission
(rate `A₂₁ N₂`). If the populations are Boltzmann populations and the radiation is Planck
radiation, and the balance `B₁₂ ρ N₁ = A₂₁ N₂ + B₂₁ ρ N₂` holds at every temperature with
coefficients that do not depend on the temperature, then

  `g₁ B₁₂ = g₂ B₂₁`  and  `A₂₁ = (8π h ν³ / c³) B₂₁`.

Conversely, these two relations make the balance hold at every temperature.

**Setting.** Two levels `E₁ < E₂` with `h ν = E₂ − E₁`; only `ν > 0` enters. Planck's constant
`h`, the speed of light `c`, Boltzmann's constant `k`, the frequency `ν` and the degeneracies
`g₁`, `g₂` are positive real parameters. The coefficients `A₂₁`, `B₁₂`, `B₂₁` are real numbers,
fixed independently of the temperature `T`. Populations are functions `N₁ N₂ : ℝ → ℝ` of `T`.
The converse theorem holds algebraically under weaker hypotheses than this physical setting; in
particular it does not require positivity of `c` or `g₂`. Such degenerate parameter values are
not physical interpretations of the result.

**Assumptions, all explicit hypotheses.**
* Boltzmann populations: for every `T > 0`, `N₂(T) = (g₂/g₁) e^{−hν/kT} N₁(T)` (the ratio of
  SM-01 for two levels with `E₂ − E₁ = hν`); only the ratio matters, the overall
  normalization is free. For the forward direction `N₁(T) > 0`.
* Planck radiation: the spectral energy density is `ρ(ν,T) = (8πhν³/c³)/(e^{hν/kT} − 1)`,
  taken as an input (`planckDensity`). It agrees with Stoodfast's
  `Stoodfast.Physics.StatMech.Planck.energyDensity` (checked in the test file).
* Detailed balance (`detailedBalance`): `B₁₂ ρ N₁ = A₂₁ N₂ + B₂₁ ρ N₂`, for every `T > 0` in the
  forward direction.

**Not covered here.** Line shapes, stimulated-emission cross sections, the quantum (QED)
derivation of `A₂₁`, and the Planck law itself.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/EinsteinCoefficients.lean` under the same names.
-/

namespace Coelestis.Spectroscopy

/-- Planck spectral energy density `ρ(ν,T) = (8πhν³/c³)/(e^{hν/kT} − 1)`, taken as an input. -/
noncomputable def planckDensity (h c k ν T : ℝ) : ℝ :=
  8 * Real.pi * h * ν ^ 3 / c ^ 3 / (Real.exp (h * ν / (k * T)) - 1)

/-- Einstein's detailed balance between absorption and emission for radiation density `ρ` and
populations `N₁`, `N₂`: `B₁₂ ρ N₁ = A₂₁ N₂ + B₂₁ ρ N₂`. -/
def detailedBalance (A₂₁ B₁₂ B₂₁ ρ N₁ N₂ : ℝ) : Prop :=
  B₁₂ * ρ * N₁ = A₂₁ * N₂ + B₂₁ * ρ * N₂

/-- **Einstein relations.** Detailed balance with Planck radiation and Boltzmann populations at
every temperature, with temperature-independent coefficients, forces `g₁ B₁₂ = g₂ B₂₁` and
`A₂₁ = (8πhν³/c³) B₂₁`. -/
theorem einstein_relations {h c k ν g₁ g₂ A₂₁ B₁₂ B₂₁ : ℝ} (N₁ N₂ : ℝ → ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hN₁ : ∀ T, 0 < T → 0 < N₁ T)
    (hBoltz : ∀ T, 0 < T → N₂ T = g₂ / g₁ * Real.exp (-(h * ν / (k * T))) * N₁ T)
    (hBal : ∀ T, 0 < T →
      detailedBalance A₂₁ B₁₂ B₂₁ (planckDensity h c k ν T) (N₁ T) (N₂ T)) :
    g₁ * B₁₂ = g₂ * B₂₁ ∧ A₂₁ = 8 * Real.pi * h * ν ^ 3 / c ^ 3 * B₂₁ := by
  sorry

/-- **Converse.** The Einstein relations give detailed balance with Planck radiation and
Boltzmann populations at every temperature. -/
theorem detailedBalance_of_einstein_relations {h c k ν g₁ g₂ A₂₁ B₁₂ B₂₁ : ℝ}
    (N₁ N₂ : ℝ → ℝ)
    (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hg₁ : 0 < g₁)
    (hBoltz : ∀ T, 0 < T → N₂ T = g₂ / g₁ * Real.exp (-(h * ν / (k * T))) * N₁ T)
    (hB : g₁ * B₁₂ = g₂ * B₂₁) (hA : A₂₁ = 8 * Real.pi * h * ν ^ 3 / c ^ 3 * B₂₁) :
    ∀ T, 0 < T → detailedBalance A₂₁ B₁₂ B₂₁ (planckDensity h c k ν T) (N₁ T) (N₂ T) := by
  sorry

end Coelestis.Spectroscopy
