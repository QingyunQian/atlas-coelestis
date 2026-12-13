import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# RT-04 · Lindemann–Hinshelwood unimolecular mechanism (statement)

**Theory.** The mechanism `A + M ⇌ A* + M` (forward `k₁`, reverse `k₋₁`), `A* → P` (`k₂`)
with the steady-state approximation for the activated species `A*` gives the unimolecular
rate `k₂[A*] = k_uni [A]` with `k_uni = k₁ k₂ [M] / (k₋₁ [M] + k₂)`.

**Setting.** Concentrations and rate constants are real numbers. The bath-gas
concentration `[M]` is a constant parameter. The mass-action net production rate of `A*`,
`k₁[A][M] − k₋₁[A*][M] − k₂[A*]`, is a definition; setting it to zero *is* the
steady-state approximation, which is assumed, not derived. Positivity of the rate constants
and of `[M]` are explicit hypotheses, used only where a theorem needs them.

**Results.**
* `activatedNetRate_eq_zero_iff`: the steady-state value `k₁[A][M]/(k₋₁[M]+k₂)` is the unique
  zero of the net production rate of `A*`.
* `steadyState_rate`: at the steady state, `k₂[A*] = k_uni [A]`.
* `kUni_tendsto_atTop`: high-pressure limit `k_uni → k_∞ = k₁k₂/k₋₁` as `[M] → ∞`.
* `kUni_div_tendsto_zero`: low-pressure limit `k_uni/[M] → k₁` as `[M] → 0⁺`.
* `inv_kUni`: the Lindemann fall-off form `1/k_uni = 1/k_∞ + 1/(k₁[M])`.
* `kUni_strictMonoOn`: `k_uni` is strictly increasing in `[M] > 0`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/RateTheory/Lindemann.lean` under the same names.

**Proof sketch.** The net rate is affine in `[A*]` with slope `−(k₋₁[M]+k₂) ≠ 0`; the
remaining statements are field identities and limits of rational functions of `[M]`
(`k_uni = k₁k₂/(k₋₁ + k₂/[M])` for the high-pressure limit, continuity of
`k₁k₂/(k₋₁[M]+k₂)` at `0` for the low-pressure one).

**Not covered.** RRK/RRKM energy dependence of `k₁` and `k₂` (RT-07), strong-collision or
broadening corrections to the fall-off curve, and the validity of the steady-state
approximation itself (time-scale separation, cf. KN-08).
-/

namespace Coelestis.RateTheory

open Filter Topology Set

/-- Mass-action net production rate of the activated species `A*` with concentration `X`,
for `[A] = A` and bath concentration `[M] = M`: `k₁[A][M] − k₋₁[A*][M] − k₂[A*]`. -/
def activatedNetRate (k₁ km₁ k₂ A M X : ℝ) : ℝ :=
  k₁ * A * M - km₁ * X * M - k₂ * X

/-- Steady-state concentration of `A*`: `k₁[A][M] / (k₋₁[M] + k₂)`. -/
noncomputable def steadyActivated (k₁ km₁ k₂ A M : ℝ) : ℝ :=
  k₁ * A * M / (km₁ * M + k₂)

/-- Lindemann unimolecular rate constant `k_uni = k₁ k₂ [M] / (k₋₁ [M] + k₂)`. -/
noncomputable def kUni (k₁ km₁ k₂ M : ℝ) : ℝ :=
  k₁ * k₂ * M / (km₁ * M + k₂)

/-- High-pressure rate constant `k_∞ = k₁ k₂ / k₋₁`. -/
noncomputable def kInf (k₁ km₁ k₂ : ℝ) : ℝ :=
  k₁ * k₂ / km₁

/-- **Steady state.** For `k₋₁, k₂, [M] > 0` the steady-state value is the unique zero of the
net production rate of `A*`. -/
theorem activatedNetRate_eq_zero_iff (k₁ km₁ k₂ A M X : ℝ) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (hM : 0 < M) :
    activatedNetRate k₁ km₁ k₂ A M X = 0 ↔ X = steadyActivated k₁ km₁ k₂ A M := by
  sorry

/-- **Unimolecular rate law.** At the steady state, the product formation rate `k₂[A*]`
equals `k_uni [A]`. -/
theorem steadyState_rate (k₁ km₁ k₂ A M : ℝ) :
    k₂ * steadyActivated k₁ km₁ k₂ A M = kUni k₁ km₁ k₂ M * A := by
  sorry

/-- **High-pressure limit.** `k_uni → k₁k₂/k₋₁` as `[M] → ∞`. -/
theorem kUni_tendsto_atTop (k₁ km₁ k₂ : ℝ) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    Tendsto (kUni k₁ km₁ k₂) atTop (𝓝 (kInf k₁ km₁ k₂)) := by
  sorry

/-- **Low-pressure limit.** `k_uni / [M] → k₁` as `[M] → 0⁺`, i.e. `k_uni ≈ k₁[M]`. -/
theorem kUni_div_tendsto_zero (k₁ km₁ k₂ : ℝ) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    Tendsto (fun M => kUni k₁ km₁ k₂ M / M) (𝓝[>] 0) (𝓝 k₁) := by
  sorry

/-- **Lindemann fall-off form.** `1/k_uni = 1/k_∞ + 1/(k₁[M])`. -/
theorem inv_kUni (k₁ km₁ k₂ M : ℝ) (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (hM : 0 < M) :
    1 / kUni k₁ km₁ k₂ M = 1 / kInf k₁ km₁ k₂ + 1 / (k₁ * M) := by
  sorry

/-- **Monotonicity.** `k_uni` is strictly increasing in the bath concentration `[M] > 0`. -/
theorem kUni_strictMonoOn (k₁ km₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    StrictMonoOn (kUni k₁ km₁ k₂) (Ioi 0) := by
  sorry

end Coelestis.RateTheory
