import Stoodfast.Physics.StatMech.Paramagnet
import Mathlib.Analysis.Real.Sqrt

/-!
# Spin-only effective moment and weak-field Curie coefficient (IC-07)

An isolated ion occupies one degenerate spin multiplet at zero field. Its orbital moment is
quenched. The Zeeman ladder is the input model, with (n = 2 S) (so the chemical identification
of (n) with the unpaired-electron count assumes aligned spins). Orbital response, exchange,
zero-field splitting and Van Vleck level mixing are outside this model.

The effective moment comes from three times the zero-field mean square of the longitudinal
moment. Use the finite sum of squared projections to evaluate it and compose the vendored
Brillouin weak-field limit with the Zeeman field scale to obtain the Curie coefficient.
-/

noncomputable section

namespace Coelestis.Inorganic

open Filter Topology
open Stoodfast.Physics.StatMech.Paramagnet

/-- The effective moment is the square root of three times the uniform longitudinal mean square. -/
def spinEffectiveMoment (n : ℕ) (g μB : ℝ) : ℝ :=
  Real.sqrt (3 * (∑ i : Fin (n + 1), (g * μB * mval n i) ^ 2) / (n + 1))

/-- An isolated multiplet of spin `S` has effective moment `g μB √(S(S+1))`. -/
theorem spin_effective_moment (n : ℕ) {S g μB : ℝ}
    (hSpin : 2 * S = n) (hg : 0 ≤ g) (hμB : 0 ≤ μB) :
    spinEffectiveMoment n g μB = g * μB * Real.sqrt (S * (S + 1)) := by
  sorry

/-- With `n` aligned unpaired electrons and the idealized value `g = 2`, the effective
moment is `√(n(n+2)) μB`. -/
theorem spin_only_effective_moment (n : ℕ) {g μB : ℝ} (hLandé : g = 2) (hμB : 0 ≤ μB) :
    spinEffectiveMoment n g μB = Real.sqrt ((n : ℝ) * (n + 2)) * μB := by
  sorry

/-- For independent identical ions at number density `ρ`, the weak-field slope of
`M(B) = ρ ⟨μ_z⟩_B` with respect to the applied induction `B` is
`ρ μ_eff² / (3 kB T)`. The Curie coefficient in this convention is `ρ μ_eff² / (3 kB)`.
The algebraic theorem allows any real `ρ`; a physical number density is nonnegative. -/
theorem spin_curie_weak_field (n : ℕ) (ρ : ℝ) {g μB kB T : ℝ} (hkB : 0 < kB)
    (hT : 0 < T) (hCoupling : g * μB ≠ 0) :
    Tendsto (fun B => ρ * meanMoment n g μB B (1 / (kB * T)) / B)
      (𝓝[≠] 0) (𝓝 (ρ * spinEffectiveMoment n g μB ^ 2 / (3 * kB * T))) := by
  sorry

end Coelestis.Inorganic
