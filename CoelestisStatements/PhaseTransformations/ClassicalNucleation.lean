import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# PT-03 · Classical nucleation: critical radius and barrier (statement)

**Theory.** In classical (Volmer–Weber) nucleation theory, a spherical nucleus of radius `r` of
a new phase costs surface free energy `4πr²γ` and gains bulk free energy `(4/3)πr³Δg_v`, so its
formation free energy is
`ΔG(r) = 4πr²γ − (4/3)πr³Δg_v`.
For `γ > 0` and `Δg_v > 0`, its only critical point on `r > 0` is `r* = 2γ/Δg_v`, the barrier there is
`ΔG(r*) = 16πγ³/(3Δg_v²)`, and `r*` is the global maximum of `ΔG` on `r ≥ 0`.

**Setting.** Real numbers. `γ` is the interfacial free energy per area and `Δg_v` the driving
force per volume, taken positive (bulk free energy of the parent phase minus that of the new
phase). `0 < Δg_v` is an explicit hypothesis of every theorem and `0 < γ` of the barrier and
maximum theorems (the critical-point characterization does not need it); neither is built into
the definitions, which are plain polynomials and quotients. The surface energy `γ` is a
constant, independent of `r`.

**Not covered here.** Kinetics and the nucleation rate (Becker–Döring with the Zeldovich factor,
PT-06); non-spherical or faceted nuclei and anisotropic `γ`; heterogeneous nucleation on a
substrate (PT-08); curvature dependence of `γ` (Tolman length); the undersaturated case
`Δg_v ≤ 0`, where `ΔG` has no positive critical point if `γ > 0`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/ClassicalNucleation.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real

/-- Free energy of formation of a spherical nucleus of radius `r`, with interfacial free energy
`γ` per area and driving force `Δg` per volume: `4πr²γ − (4/3)πr³Δg`. -/
noncomputable def nucleationFreeEnergy (γ Δg r : ℝ) : ℝ :=
  4 * π * r ^ 2 * γ - 4 / 3 * π * r ^ 3 * Δg

/-- Critical radius `r* = 2γ/Δg`. -/
noncomputable def criticalRadius (γ Δg : ℝ) : ℝ := 2 * γ / Δg

/-- Nucleation barrier `16πγ³/(3Δg²)`. -/
noncomputable def nucleationBarrier (γ Δg : ℝ) : ℝ := 16 * π * γ ^ 3 / (3 * Δg ^ 2)

/-- **Critical radius.** On `r > 0`, the derivative of `ΔG` vanishes at `r` exactly when
`r = 2γ/Δg`: the critical radius is the unique positive critical point. The sign of `γ` is not
needed here; when `γ ≤ 0` there is simply no positive critical point. -/
theorem hasDerivAt_nucleationFreeEnergy_zero_iff {γ Δg r : ℝ} (hΔg : 0 < Δg) (hr : 0 < r) :
    HasDerivAt (nucleationFreeEnergy γ Δg) 0 r ↔ r = criticalRadius γ Δg := by
  sorry

/-- **Barrier.** The free energy at the critical radius is `16πγ³/(3Δg²)`. -/
theorem nucleationFreeEnergy_criticalRadius {γ Δg : ℝ} (hγ : 0 < γ) (hΔg : 0 < Δg) :
    nucleationFreeEnergy γ Δg (criticalRadius γ Δg) = nucleationBarrier γ Δg := by
  sorry

/-- **Maximum.** The critical radius is a global maximum of `ΔG` on `r ≥ 0`. -/
theorem nucleationFreeEnergy_le_criticalRadius {γ Δg r : ℝ} (hγ : 0 < γ) (hΔg : 0 < Δg)
    (hr : 0 ≤ r) :
    nucleationFreeEnergy γ Δg r ≤ nucleationFreeEnergy γ Δg (criticalRadius γ Δg) := by
  sorry

end Coelestis.PhaseTransformations
