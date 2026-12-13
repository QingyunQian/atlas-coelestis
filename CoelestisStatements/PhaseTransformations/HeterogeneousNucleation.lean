import CoelestisStatements.PhaseTransformations.ClassicalNucleation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# PT-08 · Heterogeneous nucleation on a flat substrate (statement)

**Theory.** (Volmer 1929; Turnbull 1950.) A nucleus forming on a flat, inert substrate takes the
shape of a spherical cap of radius `r` meeting the substrate at the contact angle `θ`, fixed by
Young's equation `γ_sv = γ_ls + γ_lv cos θ`. Its formation free energy
`ΔG_het(r) = −V Δg_v + γ_lv A_cap + (γ_ls − γ_sv) A_base`
equals `f(θ) ΔG_hom(r)` for every `r`, with Volmer's shape factor
`f(θ) = (2 + cos θ)(1 − cos θ)²/4` and `ΔG_hom` the spherical free energy of PT-03. Hence the
critical radius is unchanged, `r* = 2γ_lv/Δg_v`, and the barrier is reduced to
`ΔG*_het = f(θ) ΔG*_hom`. For `0 < θ < π`, `0 < f(θ) < 1`; `f` increases strictly on `[0, π]`
from `f(0) = 0` (complete wetting: no barrier, `f → 0` as `θ → 0`) through `f(π/2) = 1/2` to
`f(π) = 1` (no wetting: the homogeneous barrier).

**Setting.** Real numbers. `γ_lv` is the nucleus–parent interfacial energy (the `γ` of PT-03),
`γ_ls` the nucleus–substrate and `γ_sv` the parent–substrate interfacial energy, `Δg_v` the
driving force per volume. Young's equation is an explicit hypothesis `hYoung`; it is not derived
from a minimization over contact angles. `0 < θ < π`, `0 < Δg_v` and `0 < γ_lv` are explicit
hypotheses where used. The cap geometry is **defined** by the standard formulas
`V = (πr³/3)(2 + cos θ)(1 − cos θ)²`, `A_cap = 2πr²(1 − cos θ)`, `A_base = πr² sin²θ`; these
are not derived here by integration (the tests check the full-sphere case `θ = π`).

Definitions reused from PT-03 (`Coelestis.PhaseTransformations.ClassicalNucleation`):
`nucleationFreeEnergy`, `criticalRadius`, `nucleationBarrier`.

**Not covered here.** Derivation of the cap volume and areas by integration; derivation of
Young's equation; line tension; curved or rough substrates, pores and wedges; anisotropic `γ`;
nucleation rates (PT-06); the limiting angles `θ = 0, π` in the critical-radius and maximum
theorems (at `θ = 0` the barrier vanishes identically).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/HeterogeneousNucleation.lean` under the same
names.
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology

/-- Volume of a spherical cap of radius `r` with contact angle `θ` on a flat substrate:
`(πr³/3)(2 + cos θ)(1 − cos θ)²`. -/
noncomputable def capVolume (r θ : ℝ) : ℝ :=
  π * r ^ 3 / 3 * ((2 + cos θ) * (1 - cos θ) ^ 2)

/-- Area of the curved (nucleus–parent) surface of the cap: `2πr²(1 − cos θ)`. -/
noncomputable def capArea (r θ : ℝ) : ℝ := 2 * π * r ^ 2 * (1 - cos θ)

/-- Area of the flat (nucleus–substrate) base of the cap: `πr² sin²θ`. -/
noncomputable def capBaseArea (r θ : ℝ) : ℝ := π * r ^ 2 * sin θ ^ 2

/-- Free energy of formation of a spherical-cap nucleus on a flat substrate:
`−V Δg_v + γ_lv A_cap + (γ_ls − γ_sv) A_base`. Here `γ_lv` is the nucleus–parent interfacial
energy (the `γ` of PT-03), `γ_ls` the nucleus–substrate and `γ_sv` the parent–substrate energy. -/
noncomputable def hetNucleationFreeEnergy (γlv γls γsv Δg θ r : ℝ) : ℝ :=
  -(capVolume r θ * Δg) + γlv * capArea r θ + (γls - γsv) * capBaseArea r θ

/-- Volmer's shape factor `f(θ) = (2 + cos θ)(1 − cos θ)²/4`. -/
noncomputable def shapeFactor (θ : ℝ) : ℝ := (2 + cos θ) * (1 - cos θ) ^ 2 / 4

/-- **Reduction to homogeneous nucleation.** Under Young's equation
`γ_sv = γ_ls + γ_lv cos θ`, the spherical-cap free energy is `f(θ)` times the homogeneous
free energy of PT-03, for every radius `r`. -/
theorem hetNucleationFreeEnergy_eq {γlv γls γsv Δg θ : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (r : ℝ) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ r = shapeFactor θ * nucleationFreeEnergy γlv Δg r := by
  sorry

/-- The shape factor is strictly between `0` and `1` for a contact angle `0 < θ < π`. -/
theorem shapeFactor_pos_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    0 < shapeFactor θ ∧ shapeFactor θ < 1 := by
  sorry

/-- **Critical radius.** For `0 < θ < π` the heterogeneous critical radius equals the
homogeneous one: on `r > 0` the derivative of `ΔG_het` vanishes exactly at `r = 2γ_lv/Δg_v`. -/
theorem hasDerivAt_hetNucleationFreeEnergy_zero_iff {γlv γls γsv Δg θ r : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hθ0 : 0 < θ) (hθπ : θ < π) (hΔg : 0 < Δg) (hr : 0 < r) :
    HasDerivAt (hetNucleationFreeEnergy γlv γls γsv Δg θ) 0 r ↔ r = criticalRadius γlv Δg := by
  sorry

/-- **Barrier.** The heterogeneous barrier at the critical radius is `f(θ)` times the
homogeneous barrier `16πγ_lv³/(3Δg_v²)`. -/
theorem hetNucleationFreeEnergy_criticalRadius {γlv γls γsv Δg θ : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hγ : 0 < γlv) (hΔg : 0 < Δg) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ (criticalRadius γlv Δg) =
      shapeFactor θ * nucleationBarrier γlv Δg := by
  sorry

/-- **Maximum.** For `0 < θ < π` the critical radius is a global maximum of `ΔG_het` on `r ≥ 0`. -/
theorem hetNucleationFreeEnergy_le_criticalRadius {γlv γls γsv Δg θ r : ℝ}
    (hYoung : γsv = γls + γlv * cos θ) (hθ0 : 0 < θ) (hθπ : θ < π) (hγ : 0 < γlv)
    (hΔg : 0 < Δg) (hr : 0 ≤ r) :
    hetNucleationFreeEnergy γlv γls γsv Δg θ r ≤
      hetNucleationFreeEnergy γlv γls γsv Δg θ (criticalRadius γlv Δg) := by
  sorry

/-- **Complete wetting limit.** `f(θ) → 0` as `θ → 0`. -/
theorem tendsto_shapeFactor_zero : Tendsto shapeFactor (𝓝 0) (𝓝 0) := by
  sorry

/-- At a right contact angle the barrier is halved: `f(π/2) = 1/2`. -/
theorem shapeFactor_pi_div_two : shapeFactor (π / 2) = 1 / 2 := by
  sorry

/-- With no wetting (`θ = π`) the homogeneous barrier is recovered: `f(π) = 1`. -/
theorem shapeFactor_pi : shapeFactor π = 1 := by
  sorry

/-- **Monotonicity.** `f` is strictly increasing on `[0, π]`. -/
theorem shapeFactor_strictMonoOn : StrictMonoOn shapeFactor (Set.Icc 0 π) := by
  sorry

end Coelestis.PhaseTransformations
