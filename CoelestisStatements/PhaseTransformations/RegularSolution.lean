import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# PT-09 · Miscibility gap of the regular solution (statement)

**Theory.** (Hildebrand 1929; the regular-solution / Bragg–Williams model.) A binary mixture
A₁₋c B_c with random mixing has free energy of mixing per site
`f(c) = Ω c(1 − c) + kT [c ln c + (1 − c) ln(1 − c)]`, `0 < c < 1`, with interaction parameter
`Ω` and thermal energy `kT`. Then
* `f(1 − c) = f(c)` (symmetry under exchange of the components);
* `f'(c) = Ω(1 − 2c) + kT(ln c − ln(1 − c))` and `f''(c) = −2Ω + kT/(c(1 − c))`;
* for `Ω > 0` the spinodal `f''(c) = 0` is `c(1 − c) = kT/(2Ω)`; spinodal points exist iff
  `kT ≤ Ω/2`; for `kT < Ω/2` they are exactly `c_s` and `1 − c_s` with
  `c_s = (1 − √(1 − 2kT/Ω))/2 ∈ (0, 1/2)`; at `kT = Ω/2` they merge into the double root `c = 1/2`
  (the critical point);
* the critical temperature `kT_c = Ω/2` is the highest temperature with a spinodal point;
* `f` is convex on `(0, 1)` iff `kT ≥ Ω/2` (no miscibility gap above `T_c`);
* `f'(c) = 0` iff `ln((1 − c)/c) = Ω(1 − 2c)/kT`; for `kT < Ω/2` there is a binodal composition
  `c_b ∈ (0, 1/2)` with `f'(c_b) = f'(1 − c_b) = 0`, `f(c_b) = f(1 − c_b)` and `f(c_b) ≤ f(c)` on
  `(0, 1)`: the horizontal common tangent touches `f` at `c_b` and `1 − c_b` and lies below the
  whole curve, so the two symmetric phases coexist (common-tangent construction, PT-02).

**Setting.** Real numbers, energies per site. `Ω > 0`, `kT > 0` and `c ∈ (0, 1)` are explicit
hypotheses where used. `f''` is `deriv (deriv f)` (Mathlib's derivative). The binary model is
defined here: FormalChem's `Conjectures.PhaseEqThermo.RegularSolution` treats the ternary regular
solution in units `kT = 1` and keeps its binary-edge lemmas private, so no definition is shared.

**Not covered here.** Uniqueness of the binodal composition in `(0, 1/2)` and the ordering
`c_b < c_s` (binodal outside the spinodal); asymmetric (sub-regular) models, temperature-dependent
`Ω`, quasi-chemical corrections; the derivation of `f` from a lattice model; ternary and
multicomponent gaps; kinetics of spinodal decomposition (Cahn–Hilliard).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/RegularSolution.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real Set

/-- Regular-solution (Bragg–Williams, Hildebrand) free energy of mixing per site, in energy units:
`f(c) = Ω c(1 − c) + kT [c ln c + (1 − c) ln(1 − c)]`, with `Ω` the interaction parameter and
`kT` the thermal energy. Meaningful for `0 < c < 1`. -/
noncomputable def regularSolutionFreeEnergy (Ω kT c : ℝ) : ℝ :=
  Ω * c * (1 - c) + kT * (c * log c + (1 - c) * log (1 - c))

/-- The smaller spinodal composition `(1 − √(1 − 2kT/Ω))/2`, root of `c(1 − c) = kT/(2Ω)`. -/
noncomputable def spinodalComposition (Ω kT : ℝ) : ℝ := (1 - √(1 - 2 * kT / Ω)) / 2

/-- Symmetry of the regular-solution free energy under exchange of the two components. -/
theorem regularSolutionFreeEnergy_one_sub (Ω kT c : ℝ) :
    regularSolutionFreeEnergy Ω kT (1 - c) = regularSolutionFreeEnergy Ω kT c := by
  sorry

/-- First derivative: `f'(c) = Ω(1 − 2c) + kT(ln c − ln(1 − c))` on `(0, 1)`. -/
theorem hasDerivAt_regularSolutionFreeEnergy (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (regularSolutionFreeEnergy Ω kT)
      (Ω * (1 - 2 * c) + kT * (log c - log (1 - c))) c := by
  sorry

/-- Second derivative: `f''(c) = −2Ω + kT/(c(1 − c))` on `(0, 1)`. -/
theorem deriv_deriv_regularSolutionFreeEnergy (Ω kT : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = -2 * Ω + kT / (c * (1 - c)) := by
  sorry

/-- Spinodal condition: for `Ω > 0`, `f''(c) = 0` iff `c(1 − c) = kT/(2Ω)`. -/
theorem regularSolution_spinodal_iff {Ω kT c : ℝ} (hΩ : 0 < Ω) (hc : c ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0 ↔ c * (1 - c) = kT / (2 * Ω) := by
  sorry

/-- The smaller spinodal composition lies in `(0, 1/2)` when `0 < kT < Ω/2`. -/
theorem spinodalComposition_mem {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) (hlt : kT < Ω / 2) :
    spinodalComposition Ω kT ∈ Ioo (0 : ℝ) (1 / 2) := by
  sorry

/-- Spinodal points exist iff `kT ≤ Ω/2`. -/
theorem regularSolution_exists_spinodal_iff {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) :
    (∃ c ∈ Ioo (0 : ℝ) 1, deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0) ↔
      kT ≤ Ω / 2 := by
  sorry

/-- Below the critical temperature (`0 < kT < Ω/2`) the spinodal points are exactly the two
distinct compositions `c_s` and `1 − c_s`, with `c_s = spinodalComposition Ω kT`. -/
theorem regularSolution_spinodal_set_of_lt {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hlt : kT < Ω / 2) :
    {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0} =
      {spinodalComposition Ω kT, 1 - spinodalComposition Ω kT} := by
  sorry

/-- At the critical temperature `kT = Ω/2` the two spinodal points merge into the double root
`c = 1/2`: the critical point. -/
theorem regularSolution_spinodal_set_critical {Ω : ℝ} (hΩ : 0 < Ω) :
    {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy Ω (Ω / 2))) c = 0} =
      {1 / 2} := by
  sorry

/-- The critical temperature `kT_c = Ω/2` is the highest temperature at which a spinodal point
exists. -/
theorem regularSolution_isGreatest_spinodal_temperature {Ω : ℝ} (hΩ : 0 < Ω) :
    IsGreatest {kT | 0 < kT ∧ ∃ c ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (regularSolutionFreeEnergy Ω kT)) c = 0} (Ω / 2) := by
  sorry

/-- `f` is convex on `(0, 1)` iff `kT ≥ Ω/2`: above the critical temperature there is no
miscibility gap. -/
theorem regularSolution_convexOn_iff {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy Ω kT) ↔ Ω / 2 ≤ kT := by
  sorry

/-- Binodal (common-tangent) condition: for `kT > 0` and `c ∈ (0, 1)`, `f'(c) = 0` iff
`ln((1 − c)/c) = Ω(1 − 2c)/kT`. -/
theorem regularSolution_binodal_iff {Ω kT c : ℝ} (hkT : 0 < kT) (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 c ↔
      log ((1 - c) / c) = Ω * (1 - 2 * c) / kT := by
  sorry

/-- Below the critical temperature (`0 < kT < Ω/2`) there is a binodal composition
`c_b ∈ (0, 1/2)`: `f'(c_b) = f'(1 − c_b) = 0`, `f(c_b) = f(1 − c_b)`, so the horizontal line at
height `f(c_b)` is a common tangent touching `f` at `c_b` and `1 − c_b`; `c_b` solves
`ln((1 − c)/c) = Ω(1 − 2c)/kT`; and `f(c_b) ≤ f(c)` for every `c ∈ (0, 1)`, so the tangent lies
below the whole curve (the two coexisting phases are the global equilibrium). -/
theorem regularSolution_exists_binodal {Ω kT : ℝ} (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hlt : kT < Ω / 2) :
    ∃ cb ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 cb ∧
      HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 (1 - cb) ∧
      regularSolutionFreeEnergy Ω kT (1 - cb) = regularSolutionFreeEnergy Ω kT cb ∧
      log ((1 - cb) / cb) = Ω * (1 - 2 * cb) / kT ∧
      ∀ c ∈ Ioo (0 : ℝ) 1,
        regularSolutionFreeEnergy Ω kT cb ≤ regularSolutionFreeEnergy Ω kT c := by
  sorry

end Coelestis.PhaseTransformations
