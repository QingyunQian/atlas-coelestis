import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MR-12 · Law of mass action for carriers (statement)

**Theory.** In a semiconductor in thermal equilibrium under non-degenerate statistics, the
product of the electron and hole densities, `n p = N_c N_v e^{−E_g/kT}` with gap
`E_g = E_c − E_v`, does not depend on the chemical potential (Fermi level) `μ`. The intrinsic
level `μ_i` is the unique `μ` with `n = p`, the intrinsic density `n_i` is the common value there,
and `n p = n_i² = N_c N_v e^{−E_g/kT}` (Sze and Ng, *Physics of Semiconductor Devices*).

**Setting.** Non-degenerate (Boltzmann) statistics: the chemical potential `μ` lies several `kT`
inside the gap, so the Fermi–Dirac occupation is replaced by its Boltzmann tail. Then
`n = N_c e^{−(E_c − μ)/kT}` and `p = N_v e^{−(μ − E_v)/kT}`, taken here as definitions, with
effective densities of states `N_c`, `N_v`, band edges `E_c`, `E_v` and thermal energy `kT`
(energies and densities in any consistent units, all in `ℝ`). The assumptions `N_c > 0`,
`N_v > 0`, `kT > 0` are explicit hypotheses where they are used; the product formula
`n p = N_c N_v e^{−E_g/kT}` is pure algebra of the exponential and needs none of them. Nothing
requires `E_c > E_v`. The intrinsic level `μ_i = (E_c + E_v)/2 + (kT/2) ln(N_v/N_c)` is a
definition, and `n_i` is defined as the electron density at `μ_i`; the theorems show that `μ_i`
is the unique `μ` with `n = p`, so `n_i` is also the hole density there.

**Not covered here.** The derivation of `N_c` and `N_v` (and of the Boltzmann forms of `n`, `p`)
from the band density of states, the temperature dependence of `N_c`, `N_v` and `E_g`, and
degenerate (Fermi–Dirac) statistics, where `n p = n_i²` fails. Doping and charge neutrality are
MR-13 (vendored Englib takes `n p = n_i²` as a hypothesis there).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/MassAction.lean` under the same names.
-/

namespace Coelestis.MaterialsResponse

/-- Non-degenerate (Boltzmann) electron density `n = N_c e^{−(E_c − μ)/kT}` in the conduction
band, for effective density of states `N_c`, band edge `E_c`, chemical potential `μ` and thermal
energy `kT`. -/
noncomputable def electronDensity (Nc Ec μ kT : ℝ) : ℝ :=
  Nc * Real.exp (-(Ec - μ) / kT)

/-- Non-degenerate (Boltzmann) hole density `p = N_v e^{−(μ − E_v)/kT}` in the valence band, for
effective density of states `N_v`, band edge `E_v`, chemical potential `μ` and thermal energy
`kT`. -/
noncomputable def holeDensity (Nv Ev μ kT : ℝ) : ℝ :=
  Nv * Real.exp (-(μ - Ev) / kT)

/-- Intrinsic level `μ_i = (E_c + E_v)/2 + (kT/2) ln(N_v/N_c)`. -/
noncomputable def intrinsicLevel (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  (Ec + Ev) / 2 + kT / 2 * Real.log (Nv / Nc)

/-- Intrinsic carrier density `n_i`: the electron density at the intrinsic level, where `n = p`
(see `electronDensity_eq_holeDensity_iff`). -/
noncomputable def intrinsicDensity (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  electronDensity Nc Ec (intrinsicLevel Nc Nv Ec Ev kT) kT

/-- **Law of mass action.** Under non-degenerate statistics `n p = N_c N_v e^{−E_g/kT}` with
`E_g = E_c − E_v`; the product does not depend on the chemical potential `μ`. -/
theorem electronDensity_mul_holeDensity (Nc Nv Ec Ev μ kT : ℝ) :
    electronDensity Nc Ec μ kT * holeDensity Nv Ev μ kT =
      Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  sorry

/-- **Intrinsic level.** For `N_c, N_v, kT > 0`, the intrinsic level `μ_i` is the unique
chemical potential at which `n = p`. -/
theorem electronDensity_eq_holeDensity_iff {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (Ec Ev μ : ℝ) :
    electronDensity Nc Ec μ kT = holeDensity Nv Ev μ kT ↔ μ = intrinsicLevel Nc Nv Ec Ev kT := by
  sorry

/-- **Intrinsic density.** For `N_c, N_v, kT > 0`, `n_i² = N_c N_v e^{−E_g/kT}` with
`E_g = E_c − E_v`. -/
theorem intrinsicDensity_sq {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv) (hkT : 0 < kT)
    (Ec Ev : ℝ) :
    intrinsicDensity Nc Nv Ec Ev kT ^ 2 = Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  sorry

/-- **Mass action in intrinsic form.** For `N_c, N_v, kT > 0` and any chemical potential `μ`,
`n p = n_i²`. -/
theorem electronDensity_mul_holeDensity_eq_sq {Nc Nv kT : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (Ec Ev μ : ℝ) :
    electronDensity Nc Ec μ kT * holeDensity Nv Ev μ kT = intrinsicDensity Nc Nv Ec Ev kT ^ 2 := by
  sorry

end Coelestis.MaterialsResponse
