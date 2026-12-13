import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

/-!
# AC-04 · Saha ionization equation (statement)

**Theory.** In local thermodynamic equilibrium the ionization step `A_i ⇌ A_{i+1} + e⁻` of a
classical ideal gas balances when `μ_i = μ_{i+1} + μ_e`. This is equivalent to the Saha equation
`nₑ n_{i+1} / n_i = (2 z_{i+1} / z_i) (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`, where `χ` is the ionization
energy (Saha 1920). For a pure hydrogen plasma of fixed total density `n = n_H + n_p` with
`nₑ = n_p`, the ionization fraction `x = n_p/n` solves `x²/(1 − x) = S(T)/n`, and
`x = (−s + √(s² + 4s))/2` with `s = S/n` is the unique solution in `(0, 1)`.

**Setting and assumptions.** The temperature appears only through `kT > 0` (Boltzmann's constant
times temperature), and `h > 0` is Planck's constant. Each species `s` is a classical ideal gas whose
chemical potential is *taken as the definition*
`μ_s = ε_s + kT log (n_s λ_s³ / z_s)`, with thermal wavelength `λ_s = h/√(2π m_s kT)`, number
density `n_s > 0` and internal partition function `z_s > 0`.

*Energy convention.* Each `z_s` is measured from that species' own ground state, and the
ground-state offset `ε_s` carries the energy scale: `ε_i = 0` for the lower stage, `ε_{i+1} = χ`
for the ion, whose ground state lies `χ` above the atom's ground state, and `ε_e = 0`, `z_e = 2`
(spin) for the electron. Equivalently one may measure `z_{i+1}` from the atom's ground state,
which absorbs the factor `e^{−χ/kT}`; this file does not use that convention.

The partition functions are general positive numbers. In the textbook form they are the ground-state
degeneracies, `z = g`, which gives the factor `2 g_{i+1}/g_i`. The masses of the two heavy species
are taken equal, `m_{i+1} = m_i`, as an explicit hypothesis. This is the usual approximation: the
electron mass is neglected, and the two heavy-particle thermal wavelengths then cancel.

For hydrogen, `nₑ = n_p = x n` and `n_H = (1 − x) n` are substituted directly, and `S` is any
positive number, typically `S(T) = g_p/g_H · 2 (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`. Monotonicity in
temperature assumes `χ ≥ 0` and temperature-independent partition functions.

**Not covered here.** The derivation of the chemical potential from the canonical ensemble
(SM-04); pressure ionization; divergence of the internal partition function and its cutoff;
non-ideal (Debye–Hückel) corrections; coupled equilibria of several ionization stages beyond a
single step; and departures from LTE.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Astrophysics/Saha.lean` under the same names.
-/

namespace Coelestis.Astrophysics

open Real Set

/-- Thermal de Broglie wavelength `λ = h/√(2π m kT)`. -/
noncomputable def thermalWavelength (h m kT : ℝ) : ℝ := h / √(2 * π * m * kT)

/-- Ideal-gas chemical potential `ε + kT log (n ℓ³ / z)` of a species with ground-state energy `ε`,
number density `n`, thermal wavelength `ℓ` and internal partition function `z`. -/
noncomputable def chemicalPotential (kT ε n ℓ z : ℝ) : ℝ := ε + kT * Real.log (n * ℓ ^ 3 / z)

/-- The electron factor `(2π mₑ kT/h²)^{3/2}`, which equals `λₑ⁻³`. -/
noncomputable def sahaFactor (h mₑ kT : ℝ) : ℝ := (2 * π * mₑ * kT / h ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

/-- Chemical equilibrium `μ_A = μ_I + μ_e` of `A ⇌ I + e⁻`. `A` has mass `mA`, density `nA`,
partition function `zA` and ground-state energy `0`. The ion `I` has mass `mI`, density `nI`,
partition function `zI` and ground-state energy `χ`. The electron has mass `mₑ`, density `nₑ`,
`z = 2` and ground-state energy `0`. -/
def ionizationEquilibrium (h kT χ mA mI mₑ nA nI nₑ zA zI : ℝ) : Prop :=
  chemicalPotential kT 0 nA (thermalWavelength h mA kT) zA =
    chemicalPotential kT χ nI (thermalWavelength h mI kT) zI +
      chemicalPotential kT 0 nₑ (thermalWavelength h mₑ kT) 2

/-- The hydrogen ionization fraction `(−s + √(s² + 4s))/2` as a function of `s = S/n`. -/
noncomputable def hydrogenIonizationFraction (s : ℝ) : ℝ := (-s + √(s ^ 2 + 4 * s)) / 2

/-- **Saha ionization equation.** For classical ideal gases of atoms (or ions) `A` in stage `i`,
ions `I` in stage `i + 1` and electrons, with equal heavy-particle masses, the chemical
equilibrium `μ_A = μ_I + μ_e` holds exactly when
`nₑ n_I / n_A = (2 z_I / z_A) (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`. -/
theorem saha_equation {h kT χ mA mI mₑ nA nI nₑ zA zI : ℝ} (hh : 0 < h) (hkT : 0 < kT)
    (hmA : 0 < mA) (hmₑ : 0 < mₑ) (hHeavyMass : mI = mA) (hnA : 0 < nA) (hnI : 0 < nI)
    (hnₑ : 0 < nₑ) (hzA : 0 < zA) (hzI : 0 < zI) :
    ionizationEquilibrium h kT χ mA mI mₑ nA nI nₑ zA zI ↔
      nₑ * nI / nA = 2 * zI / zA * sahaFactor h mₑ kT * Real.exp (-χ / kT) := by
  sorry

/-- **Pure hydrogen plasma.** With `nₑ = n_p = x n` and `n_H = (1 − x) n`, the Saha balance
`nₑ n_p / n_H = S` is `x²/(1 − x) = S/n`. -/
theorem hydrogen_saha_iff {n x S : ℝ} (hn : 0 < n) (hx1 : x < 1) :
    (x * n) * (x * n) / ((1 - x) * n) = S ↔ x ^ 2 / (1 - x) = S / n := by
  sorry

/-- **Hydrogen ionization fraction.** For `s = S/n > 0`, `x = (−s + √(s² + 4s))/2` lies in
`(0, 1)`, solves `x²/(1 − x) = s`, and is the only solution in `(0, 1)`. -/
theorem hydrogenIonizationFraction_unique {s : ℝ} (hs : 0 < s) :
    (0 < hydrogenIonizationFraction s ∧ hydrogenIonizationFraction s < 1 ∧
      hydrogenIonizationFraction s ^ 2 / (1 - hydrogenIonizationFraction s) = s) ∧
    ∀ x, 0 < x → x < 1 → x ^ 2 / (1 - x) = s → x = hydrogenIonizationFraction s := by
  sorry

/-- **Monotonicity in `S/n`.** The hydrogen ionization fraction is strictly increasing in
`s = S/n` on `s > 0`. -/
theorem hydrogenIonizationFraction_strictMonoOn :
    StrictMonoOn hydrogenIonizationFraction (Ioi 0) := by
  sorry

/-- **Monotonicity in temperature.** If `χ ≥ 0` and the partition-function ratio `c = 2 z_I/z_A`
is a positive constant independent of temperature, then `S(T) = c (2π mₑ kT/h²)^{3/2} e^{−χ/kT}`
is strictly increasing in `kT`, and at fixed `n` so is the hydrogen ionization fraction. -/
theorem hydrogenIonizationFraction_lt_of_temperature {h mₑ χ c n kT₁ kT₂ : ℝ} (hh : 0 < h)
    (hmₑ : 0 < mₑ) (hχ : 0 ≤ χ) (hc : 0 < c) (hn : 0 < n) (hkT₁ : 0 < kT₁) (hlt : kT₁ < kT₂) :
    hydrogenIonizationFraction (c * sahaFactor h mₑ kT₁ * Real.exp (-χ / kT₁) / n) <
      hydrogenIonizationFraction (c * sahaFactor h mₑ kT₂ * Real.exp (-χ / kT₂) / n) := by
  sorry

end Coelestis.Astrophysics
