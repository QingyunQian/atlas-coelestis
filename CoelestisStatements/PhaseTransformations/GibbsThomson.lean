import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# PT-01 · Gibbs–Thomson (Kelvin) relation (statement)

**Theory.** (Thomson (Kelvin) 1871; Gibbs 1874–78.) An atom in a small spherical particle of
radius `r` has a higher chemical potential than in the same phase with a flat interface. With
isotropic interfacial free energy `γ` per area and volume `Ω` per atom, the particle contains
`n(r) = (4/3)πr³/Ω` atoms and has surface free energy `G_surf(r) = 4πr²γ`. The chemical-potential
shift is the extra surface free energy per added atom,
`Δμ(r) = dG_surf/dn = (dG_surf/dr)/(dn/dr) = 8πγr · Ω/(4πr²) = 2γΩ/r`.
Here `Δμ` is **defined** as the derivative `deriv` of `n ↦ G_surf(R(n))`, with `R(n)` the radius of
an `n`-atom sphere, and the value `2γΩ/r` is **proved** by the inverse-function and chain rules.

For an ideal dilute solution (solute chemical potential `μ° + kT ln c`), equating the chemical
potential `μ∞ + Δμ(r)` of the particle with that of the solution, and `μ∞` with that of the
solution in equilibrium with a flat interface (`μ∞ = μ° + kT ln c∞`), gives the Gibbs–Thomson
solubility `ln(c(r)/c∞) = 2γΩ/(r kT)`, i.e. `c(r) = c∞ exp(2γΩ/(r kT))`. Then `c(r) > c∞`, `c(r)`
decreases strictly with `r`, `c(r) → c∞` as `r → ∞`, and
`|c(r) − c∞(1 + 2γΩ/(r kT))| ≤ c∞ (2γΩ/(r kT))²` whenever `2γΩ/(r kT) ≤ 1`. The same argument with
an ideal vapour (`μ° + RT ln p`) and molar volume `v_m` is the Kelvin equation
`p(r)/p∞ = exp(2γ v_m/(r R T))`.

**Setting.** Real numbers. `γ` is a constant independent of `r` (no Tolman correction), the
particle is a sphere of the bulk phase with constant atomic volume `Ω` (incompressible), and the
chemical-potential shift is purely the surface term `dG_surf/dn` (the Laplace-pressure form
`Δμ = Ω Δp` with `Δp = 2γ/r` is the same number but is not formalized separately). The
equilibrium conditions `μ∞ = μ° + kT ln c∞` and `μ∞ + Δμ(r) = μ° + kT ln c` are explicit
hypotheses; ideality of the solution (or vapour) is encoded by the `kT ln c` form in them. Signs
`Ω, r, kT, c, c∞ > 0` (and `γ > 0` where the direction of the shift matters) are explicit.

**Not covered here.** Non-spherical particles and the Wulff equilibrium shape; anisotropic or
size-dependent `γ` (Tolman length); elastic (coherency) energy; non-ideal solutions (activity
coefficients) and multicomponent particles; the dynamics of coarsening (Ostwald ripening, LSW
theory); the Laplace-pressure derivation; the second-order Taylor coefficient in `1/r`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/GibbsThomson.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology

/-- Surface free energy `4πr²γ` of a spherical particle of radius `r` with isotropic interfacial
free energy `γ` per area. -/
noncomputable def particleSurfaceEnergy (γ r : ℝ) : ℝ := 4 * π * r ^ 2 * γ

/-- Number of atoms `(4/3)πr³/Ω` in a spherical particle of radius `r`, each atom occupying
the volume `Ω`. -/
noncomputable def particleAtoms (Ω r : ℝ) : ℝ := 4 / 3 * π * r ^ 3 / Ω

/-- Radius `(3Ωn/(4π))^{1/3}` of a spherical particle of `n ≥ 0` atoms of volume `Ω`
(the inverse of `particleAtoms`). -/
noncomputable def radiusOfAtoms (Ω n : ℝ) : ℝ := (3 * Ω * n / (4 * π)) ^ (1 / 3 : ℝ)

/-- Surface free energy of a spherical particle as a function of its number of atoms `n`. -/
noncomputable def surfaceEnergyOfAtoms (γ Ω n : ℝ) : ℝ :=
  particleSurfaceEnergy γ (radiusOfAtoms Ω n)

/-- Chemical-potential shift `Δμ(r) = μ(r) − μ(∞)` of an atom in a particle of radius `r`,
**defined** as the derivative of the surface free energy with respect to the number of atoms,
`dG_surf/dn`, evaluated at `n = n(r)`. -/
noncomputable def chemicalPotentialShift (γ Ω r : ℝ) : ℝ :=
  deriv (surfaceEnergyOfAtoms γ Ω) (particleAtoms Ω r)

/-- Gibbs–Thomson solubility `c(r) = c∞ exp(2γΩ/(r kT))` of a particle of radius `r`, with `c∞`
the solubility at a flat interface and `kT` the thermal energy. -/
noncomputable def gibbsThomsonSolubility (cinf γ Ω kT r : ℝ) : ℝ :=
  cinf * exp (2 * γ * Ω / (r * kT))

/-- `dG_surf/dr = 8πγr`. -/
theorem hasDerivAt_particleSurfaceEnergy (γ r : ℝ) :
    HasDerivAt (particleSurfaceEnergy γ) (8 * π * γ * r) r := by
  sorry

/-- `dn/dr = 4πr²/Ω`. -/
theorem hasDerivAt_particleAtoms (Ω r : ℝ) :
    HasDerivAt (particleAtoms Ω) (4 * π * r ^ 2 / Ω) r := by
  sorry

/-- `radiusOfAtoms` inverts `particleAtoms` on radii `r ≥ 0`. -/
theorem radiusOfAtoms_particleAtoms {Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 ≤ r) :
    radiusOfAtoms Ω (particleAtoms Ω r) = r := by
  sorry

/-- **Gibbs–Thomson relation, derived.** For a sphere of radius `r > 0` made of atoms of volume
`Ω > 0`, the surface free energy `4πr²γ` regarded as a function of the number of atoms
`n = (4/3)πr³/Ω` has derivative `dG_surf/dn = 2γΩ/r` at `n(r)`. -/
theorem hasDerivAt_surfaceEnergyOfAtoms {γ Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 < r) :
    HasDerivAt (surfaceEnergyOfAtoms γ Ω) (2 * γ * Ω / r) (particleAtoms Ω r) := by
  sorry

/-- **Gibbs–Thomson chemical-potential shift.** `Δμ(r) = dG_surf/dn = 2γΩ/r` for `r > 0` and
`Ω > 0`. -/
theorem chemicalPotentialShift_eq {γ Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 < r) :
    chemicalPotentialShift γ Ω r = 2 * γ * Ω / r := by
  sorry

/-- **Gibbs–Thomson solubility, logarithmic form.** Let the solute in an ideal dilute solution
have chemical potential `μ° + kT ln c`. If the flat particle phase (chemical potential `μ∞`) is in
equilibrium with concentration `c∞`, `μ∞ = μ° + kT ln c∞`, and a particle of radius `r`
(chemical potential `μ∞ + Δμ(r)`) is in equilibrium with concentration `c`,
`μ∞ + Δμ(r) = μ° + kT ln c`, then `ln(c/c∞) = 2γΩ/(r kT)`. -/
theorem log_div_eq_of_chemicalPotential_eq {μinf μ0 kT c cinf γ Ω r : ℝ} (hkT : 0 < kT)
    (hc : 0 < c) (hcinf : 0 < cinf) (hΩ : 0 < Ω) (hr : 0 < r)
    (hflat : μinf = μ0 + kT * log cinf)
    (hcurved : μinf + chemicalPotentialShift γ Ω r = μ0 + kT * log c) :
    log (c / cinf) = 2 * γ * Ω / (r * kT) := by
  sorry

/-- **Gibbs–Thomson solubility.** Under the same equilibrium conditions,
`c = c∞ exp(2γΩ/(r kT))`. -/
theorem eq_gibbsThomsonSolubility_of_chemicalPotential_eq {μinf μ0 kT c cinf γ Ω r : ℝ}
    (hkT : 0 < kT) (hc : 0 < c) (hcinf : 0 < cinf) (hΩ : 0 < Ω) (hr : 0 < r)
    (hflat : μinf = μ0 + kT * log cinf)
    (hcurved : μinf + chemicalPotentialShift γ Ω r = μ0 + kT * log c) :
    c = gibbsThomsonSolubility cinf γ Ω kT r := by
  sorry

/-- `ln(c(r)/c∞) = 2γΩ/(r kT)` for the Gibbs–Thomson solubility, `c∞ ≠ 0`. -/
theorem log_div_gibbsThomsonSolubility {cinf γ Ω kT r : ℝ} (hcinf : cinf ≠ 0) :
    log (gibbsThomsonSolubility cinf γ Ω kT r / cinf) = 2 * γ * Ω / (r * kT) := by
  sorry

/-- **Small particles are more soluble.** `c(r) > c∞` for `c∞, γ, Ω, kT, r > 0`. -/
theorem lt_gibbsThomsonSolubility {cinf γ Ω kT r : ℝ} (hcinf : 0 < cinf) (hγ : 0 < γ)
    (hΩ : 0 < Ω) (hkT : 0 < kT) (hr : 0 < r) :
    cinf < gibbsThomsonSolubility cinf γ Ω kT r := by
  sorry

/-- **Monotonicity.** For `c∞, γ, Ω, kT > 0`, the solubility `c(r)` is strictly decreasing in
the radius on `r > 0`. -/
theorem gibbsThomsonSolubility_strictAntiOn {cinf γ Ω kT : ℝ} (hcinf : 0 < cinf) (hγ : 0 < γ)
    (hΩ : 0 < Ω) (hkT : 0 < kT) :
    StrictAntiOn (gibbsThomsonSolubility cinf γ Ω kT) (Set.Ioi 0) := by
  sorry

/-- **Flat-interface limit.** `c(r) → c∞` as `r → ∞`, for `kT > 0`. -/
theorem tendsto_gibbsThomsonSolubility_atTop {cinf γ Ω kT : ℝ} (hkT : 0 < kT) :
    Tendsto (gibbsThomsonSolubility cinf γ Ω kT) atTop (𝓝 cinf) := by
  sorry

/-- **Linearized Gibbs–Thomson relation with error bound.** If `x = 2γΩ/(r kT)` satisfies
`|x| ≤ 1`, then `|c(r) − c∞(1 + x)| ≤ |c∞| x²`. -/
theorem abs_gibbsThomsonSolubility_sub_linear_le {cinf γ Ω kT r : ℝ}
    (hsmall : |2 * γ * Ω / (r * kT)| ≤ 1) :
    |gibbsThomsonSolubility cinf γ Ω kT r - cinf * (1 + 2 * γ * Ω / (r * kT))| ≤
      |cinf| * (2 * γ * Ω / (r * kT)) ^ 2 := by
  sorry

/-- **Kelvin equation.** For an ideal vapour with chemical potential `μ° + RT ln p` over a droplet
or particle of molar volume `v_m` and interfacial energy `γ`: if the flat condensed phase
(chemical potential `μ∞`) is in equilibrium at pressure `p∞`, `μ∞ = μ° + RT ln p∞`, and a
particle of radius `r` (molar chemical potential `μ∞ + Δμ(r)`, with `Ω = v_m` per mole) is in
equilibrium at pressure `p`, then `p/p∞ = exp(2γ v_m/(r R T))`. -/
theorem kelvin_div_eq {μinf μ0 R T p pinf γ vm r : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hp : 0 < p) (hpinf : 0 < pinf) (hvm : 0 < vm) (hr : 0 < r)
    (hflat : μinf = μ0 + R * T * log pinf)
    (hcurved : μinf + chemicalPotentialShift γ vm r = μ0 + R * T * log p) :
    p / pinf = exp (2 * γ * vm / (r * (R * T))) := by
  sorry

/-- **Kelvin equation in the vendored Stoodfast form.** Under the hypotheses of `kelvin_div_eq`,
`p = p∞ exp(2γ v_m/(r R T))`, written with `Stoodfast.Physics.Thermo.kelvinPressure`. Stoodfast's
`kelvin_of_equilibrium` assumes the Laplace-pressure shift `RT ln(p/p∞) = v_m · 2γ/r`; here that
shift is supplied by the derived Gibbs–Thomson `Δμ(r)`. -/
theorem eq_kelvinPressure_of_chemicalPotential_eq {μinf μ0 R T p pinf γ vm r : ℝ} (hR : 0 < R)
    (hT : 0 < T) (hp : 0 < p) (hpinf : 0 < pinf) (hvm : 0 < vm) (hr : 0 < r)
    (hflat : μinf = μ0 + R * T * log pinf)
    (hcurved : μinf + chemicalPotentialShift γ vm r = μ0 + R * T * log p) :
    p = Stoodfast.Physics.Thermo.kelvinPressure pinf γ vm r R T := by
  sorry

end Coelestis.PhaseTransformations
