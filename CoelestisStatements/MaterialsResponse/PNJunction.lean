import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-14 · Ideal p-n junction: built-in potential and Shockley diode law (statement)

**Theory.** For an abrupt p-n junction with acceptor density `N_A` on the p side and donor
density `N_D` on the n side, the built-in potential is `V_bi = (kT/q) ln(N_A N_D / n_i²)`, and
under Shockley's ideal-diode assumptions the current density at applied (forward) bias `V` is
`J = J_s (e^{qV/kT} − 1)` with `J_s = q n_i² (D_p/(L_p N_D) + D_n/(L_n N_A))` (Shockley 1949;
Sze and Ng, *Physics of Semiconductor Devices*).

**Setting and assumptions, part 1 (built-in potential).**
* Non-degenerate (Boltzmann) statistics, as in MR-12: `n = N_c e^{−(E_c − μ)/kT}`,
  `p = N_v e^{−(μ − E_v)/kT}`, and `n_i² = N_c N_v e^{−(E_c − E_v)/kT}`, all taken as
  definitions. `N_c, N_v, kT, q > 0` are explicit hypotheses.
* Full ionization and neutrality deep in each neutral region: the majority density equals the
  dopant density, `n = N_D` on the n side and `p = N_A` on the p side. These are hypotheses, and
  they fix the chemical potential of each side.
* Thermal equilibrium: the electrochemical potential (Fermi level) `μ` is the same on both sides.
  Electrostatics enters only through the step `V_bi` of the electrostatic potential from the p to
  the n side, which shifts the n-side band edges by `−q V_bi` relative to the p side
  (`builtInPotential_eq_of_equilibrium`). Equivalently, with the Fermi levels `μ_n`, `μ_p` of the
  two isolated sides, `q V_bi = μ_n − μ_p` (`builtInPotential_eq_of_fermiLevels`).
* The same band edges `E_c`, `E_v` and effective densities `N_c`, `N_v` on both sides
  (homojunction).

**Setting and assumptions, part 2 (Shockley law).** All are inputs, none is derived:
* Low injection: the injected minority densities stay far below the majority densities, so the
  majority densities keep their equilibrium values and minority transport is linear diffusion.
* The law of the junction is the boundary condition: the quasi-Fermi levels are taken flat across
  the depletion region, so at the n-side edge `p_n(edge) = p_{n0} e^{qV/kT}` and at the p-side
  edge `n_p(edge) = n_{p0} e^{qV/kT}`, with equilibrium minority densities `p_{n0} = n_i²/N_D`
  and `n_{p0} = n_i²/N_A`. It is not derived from the drift–diffusion–Poisson system.
* No generation or recombination in the depletion region, so the total current is the sum of the
  two minority diffusion currents evaluated at the depletion edges.
* Long neutral regions: the minority excess on each side obeys `D Δ″ = Δ/τ` with diffusion
  constant `D > 0`, lifetime `τ > 0` and diffusion length `L = √(D τ)`, and decays far from the
  junction. Each side uses its own coordinate `x ≥ 0` measured from its depletion edge into its
  neutral region. On the n side the hole current along `+x` is `−q D_p Δp′(0)`. On the p side
  the coordinate is mirrored, so the electron current along the junction axis `q D_n dΔn/dx_axis`
  becomes `−q D_n Δn′(0)`, and both currents have the same form (`minorityDiffusionCurrent_eq`).
* The profile `Δ(x) = Δ(0) e^{−x/L}` is shown to solve the diffusion equation (first and second
  derivatives as `HasDerivAt`), to take the boundary value `Δ(0)` and to decay at infinity.
  Uniqueness among bounded solutions is not stated.

**Not covered here.** Depletion-width electrostatics (Poisson's equation, the depletion
approximation), high injection, recombination–generation current in the depletion region (the
ideality factor `n = 2`), breakdown, series resistance, short-diode geometry, and the temperature
dependence of `n_i`, `D` and `τ`. The current–voltage function alone (a definition of
`J_s (e^{V/V_T} − 1)` with monotonicity) is in the vendored `Englib.Diode`; here it is derived
from minority diffusion.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/PNJunction.lean` under the same names.
-/

namespace Coelestis.MaterialsResponse

open Filter Topology

/-- Non-degenerate electron density `n = N_c e^{−(E_c − μ)/kT}` (same form as MR-12). -/
noncomputable def junctionElectronDensity (Nc Ec μ kT : ℝ) : ℝ :=
  Nc * Real.exp (-(Ec - μ) / kT)

/-- Non-degenerate hole density `p = N_v e^{−(μ − E_v)/kT}` (same form as MR-12). -/
noncomputable def junctionHoleDensity (Nv Ev μ kT : ℝ) : ℝ :=
  Nv * Real.exp (-(μ - Ev) / kT)

/-- Squared intrinsic density `n_i² = N_c N_v e^{−(E_c − E_v)/kT}`. -/
noncomputable def junctionIntrinsicDensitySq (Nc Nv Ec Ev kT : ℝ) : ℝ :=
  Nc * Nv * Real.exp (-(Ec - Ev) / kT)

/-- Built-in potential `(kT/q) ln(N_A N_D / n_i²)`, with `ni2` standing for `n_i²`. -/
noncomputable def builtInPotential (kT q NA ND ni2 : ℝ) : ℝ :=
  kT / q * Real.log (NA * ND / ni2)

/-- Minority-carrier excess `Δ(x) = Δ₀ e^{−x/L}` at distance `x` from the depletion edge. -/
noncomputable def minorityExcess (Δ₀ L x : ℝ) : ℝ :=
  Δ₀ * Real.exp (-x / L)

/-- Slope `Δ′(x) = −(Δ₀/L) e^{−x/L}` of the minority-carrier excess. -/
noncomputable def minorityExcessSlope (Δ₀ L x : ℝ) : ℝ :=
  -(Δ₀ / L) * Real.exp (-x / L)

/-- Ideal-diode saturation current density `J_s = q n_i² (D_p/(L_p N_D) + D_n/(L_n N_A))`. -/
noncomputable def idealDiodeSaturation (q ni2 Dp Lp ND Dn Ln NA : ℝ) : ℝ :=
  q * ni2 * (Dp / (Lp * ND) + Dn / (Ln * NA))

/-- Ideal-diode current density `J = J_s (e^{qV/kT} − 1)` at applied bias `V`. -/
noncomputable def idealDiodeCurrent (Js q V kT : ℝ) : ℝ :=
  Js * (Real.exp (q * V / kT) - 1)

/-- **Built-in potential, equilibrium form.** With a common Fermi level `μ`, p-side band edges
`E_c`, `E_v` and n-side band edges lowered by `q V_bi`, full ionization `n = N_D` on the n side
and `p = N_A` on the p side give `V_bi = (kT/q) ln(N_A N_D / n_i²)`. -/
theorem builtInPotential_eq_of_equilibrium {Nc Nv kT q : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (hq : 0 < q) (Ec Ev μ Vbi NA ND : ℝ)
    (hDonor : junctionElectronDensity Nc (Ec - q * Vbi) μ kT = ND)
    (hAcceptor : junctionHoleDensity Nv Ev μ kT = NA) :
    Vbi = builtInPotential kT q NA ND (junctionIntrinsicDensitySq Nc Nv Ec Ev kT) := by
  sorry

/-- **Built-in potential from the isolated Fermi levels.** If `μ_n` gives `n = N_D` and `μ_p`
gives `p = N_A` for the same bands, and `q V_bi = μ_n − μ_p`, then
`V_bi = (kT/q) ln(N_A N_D / n_i²)`. -/
theorem builtInPotential_eq_of_fermiLevels {Nc Nv kT q : ℝ} (hNc : 0 < Nc) (hNv : 0 < Nv)
    (hkT : 0 < kT) (hq : 0 < q) (Ec Ev μn μp Vbi NA ND : ℝ)
    (hDonor : junctionElectronDensity Nc Ec μn kT = ND)
    (hAcceptor : junctionHoleDensity Nv Ev μp kT = NA)
    (hStep : q * Vbi = μn - μp) :
    Vbi = builtInPotential kT q NA ND (junctionIntrinsicDensitySq Nc Nv Ec Ev kT) := by
  sorry

/-- **Boltzmann ratio across the junction.** The n-side electron density `N_D` over the p-side
electron density `n_i²/N_A` is `e^{q V_bi/kT}`. -/
theorem majority_div_minority_eq_exp {kT q NA ND ni2 : ℝ} (hkT : 0 < kT) (hq : 0 < q)
    (hNA : 0 < NA) (hND : 0 < ND) (hni2 : 0 < ni2) :
    ND / (ni2 / NA) = Real.exp (q * builtInPotential kT q NA ND ni2 / kT) := by
  sorry

/-- **Minority diffusion equation.** For `D, τ > 0` and `L = √(D τ)`, `Δ(x) = Δ₀ e^{−x/L}` has
derivative `minorityExcessSlope`, whose derivative is `Δ/L²`, and `D Δ″ = Δ/τ`. -/
theorem minorityExcess_diffusion {D τ L : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hL : L = Real.sqrt (D * τ)) (Δ₀ x : ℝ) :
    HasDerivAt (minorityExcess Δ₀ L) (minorityExcessSlope Δ₀ L x) x ∧
      HasDerivAt (minorityExcessSlope Δ₀ L) (minorityExcess Δ₀ L x / L ^ 2) x ∧
      D * (minorityExcess Δ₀ L x / L ^ 2) = minorityExcess Δ₀ L x / τ := by
  sorry

/-- **Boundary values.** `Δ(0) = Δ₀`, and for `L > 0` the excess decays as `x → ∞`. -/
theorem minorityExcess_boundary (Δ₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    minorityExcess Δ₀ L 0 = Δ₀ ∧ Tendsto (minorityExcess Δ₀ L) atTop (𝓝 0) := by
  sorry

/-- **Minority diffusion current at the depletion edge.** With the law of the junction
`p(edge) = p₀ e^{qV/kT}` and excess `Δ₀ = p(edge) − p₀`, the diffusion current
`−q D Δ′(0)` equals `(q D p₀ / L)(e^{qV/kT} − 1)`. -/
theorem minorityDiffusionCurrent_eq (q D L p₀ V kT pEdge Δ₀ : ℝ)
    (hLaw : pEdge = p₀ * Real.exp (q * V / kT)) (hExcess : Δ₀ = pEdge - p₀) :
    -q * D * minorityExcessSlope Δ₀ L 0 = q * D * p₀ / L * (Real.exp (q * V / kT) - 1) := by
  sorry

/-- **Shockley diode law.** With equilibrium minority densities `p_{n0} = n_i²/N_D` and
`n_{p0} = n_i²/N_A`, the law of the junction at both depletion edges, and total current equal to
the sum of the two minority diffusion currents there (no depletion-region recombination),
`J = J_s (e^{qV/kT} − 1)` with `J_s = q n_i² (D_p/(L_p N_D) + D_n/(L_n N_A))`. -/
theorem shockley_diode_law (q kT V ni2 NA ND Dp Lp Dn Ln pn0 np0 pEdge nEdge Δp Δn J : ℝ)
    (hpn0 : pn0 = ni2 / ND) (hnp0 : np0 = ni2 / NA)
    (hLawP : pEdge = pn0 * Real.exp (q * V / kT)) (hLawN : nEdge = np0 * Real.exp (q * V / kT))
    (hExcessP : Δp = pEdge - pn0) (hExcessN : Δn = nEdge - np0)
    (hCurrent : J = -q * Dp * minorityExcessSlope Δp Lp 0 + -q * Dn * minorityExcessSlope Δn Ln 0) :
    J = idealDiodeCurrent (idealDiodeSaturation q ni2 Dp Lp ND Dn Ln NA) q V kT := by
  sorry

/-- The saturation current density is positive when every parameter is. -/
theorem idealDiodeSaturation_pos {q ni2 Dp Lp ND Dn Ln NA : ℝ} (hq : 0 < q) (hni2 : 0 < ni2)
    (hDp : 0 < Dp) (hLp : 0 < Lp) (hND : 0 < ND) (hDn : 0 < Dn) (hLn : 0 < Ln) (hNA : 0 < NA) :
    0 < idealDiodeSaturation q ni2 Dp Lp ND Dn Ln NA := by
  sorry

/-- No current at zero bias. -/
theorem idealDiodeCurrent_zero (Js q kT : ℝ) : idealDiodeCurrent Js q 0 kT = 0 := by
  sorry

/-- For `J_s, q, kT > 0` the current density is strictly increasing in the bias. -/
theorem idealDiodeCurrent_strictMono {Js q kT : ℝ} (hJs : 0 < Js) (hq : 0 < q) (hkT : 0 < kT) :
    StrictMono fun V => idealDiodeCurrent Js q V kT := by
  sorry

/-- For `q, kT > 0` the current density tends to `−J_s` at large reverse bias. -/
theorem tendsto_idealDiodeCurrent_atBot (Js : ℝ) {q kT : ℝ} (hq : 0 < q) (hkT : 0 < kT) :
    Tendsto (fun V => idealDiodeCurrent Js q V kT) atBot (𝓝 (-Js)) := by
  sorry

end Coelestis.MaterialsResponse
