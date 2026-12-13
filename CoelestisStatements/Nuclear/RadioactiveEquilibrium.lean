import ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-!
# NR-03 · Secular and transient radioactive equilibrium (statement)

A two-member chain parent → daughter → (stable). The parent decays with constant `λ₁`, the
daughter with constant `λ₂`, `λ₁ ≠ λ₂`, and no daughter is present at `t = 0`. Physically,
both decay constants are positive and the initial parent population is nonnegative; individual
algebraic theorems below may use weaker hypotheses. The populations
are FormalChem's Bateman solutions (KN-11, `ChemPaperLib.NuclearAndRadiochemistry.DecayChains`):

  `N₁(t) = N₁(0) e^{−λ₁t}` (`batemanN1`),
  `N₂(t) = N₁(0) λ₁/(λ₂ − λ₁) (e^{−λ₁t} − e^{−λ₂t})` (`batemanN2 λ₁ λ₂ N₁(0) 0`),

which solve `dN₁/dt = −λ₁N₁`, `dN₂/dt = λ₁N₁ − λ₂N₂` (FormalChem `hasDerivAt_batemanN1`,
`hasDerivAt_batemanN2`). Activities are `A₁ = λ₁N₁` and `A₂ = λ₂N₂`.

Results stated here (the transient limits `N₂/N₁ → λ₁/(λ₂−λ₁)`, `A₂/A₁ → λ₂/(λ₂−λ₁)` and the
divergence of `A₂/A₁` when `λ₁ > λ₂` are already proved in FormalChem and are imported):

* exact activity ratio `A₂/A₁ = λ₂/(λ₂ − λ₁) (1 − e^{−(λ₂−λ₁)t})` for every `t`;
* transient equilibrium (`0 < λ₁ < λ₂`): the daughter activity eventually exceeds the parent's;
* secular equilibrium as an explicit bound valid for all `t`:
  `|A₂/A₁ − 1| ≤ λ₁/(λ₂−λ₁) + λ₂/(λ₂−λ₁) e^{−(λ₂−λ₁)t}`, so `A₂ ≈ A₁` once `λ₁ ≪ λ₂` and
  `(λ₂ − λ₁)t ≫ 1`;
* no equilibrium (`0 < λ₂ < λ₁` and `N₁(0) > 0`): `N₁/N₂ → 0`, and `A₂(t) e^{λ₂t} → N₁(0) λ₁λ₂/(λ₁ − λ₂)`, i.e. the
  daughter eventually decays with its own constant;
* the daughter activity has zero derivative exactly at
  `t_max = ln(λ₂/λ₁)/(λ₂ − λ₁)` (FormalChem `daughterPeakTime`), is strictly largest there, and
  equals the parent activity at that instant.

Proof sketch: factor `e^{−λ₁t}` out of `N₂`; the ratio is an affine function of
`e^{−(λ₂−λ₁)t}`; limits of exponentials; monotonicity of `N₂` on each side of `t_max` from
FormalChem.

Not covered: chains longer than two radioactive members, branching decay, an initially
present daughter (`N₂(0) ≠ 0`) in the equilibrium statements, and the degenerate case
`λ₁ = λ₂` (FormalChem `resonantN2` treats its solution separately). Catalogue id NR-03.
-/

namespace Coelestis.Nuclear

open Filter Topology
open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Exact activity ratio of daughter to parent for an initially absent daughter:
`λ₂N₂(t) / (λ₁N₁(t)) = λ₂/(λ₂ − λ₁) · (1 − e^{−(λ₂−λ₁)t})`. -/
theorem activityRatio_eq {l1 l2 N10 : ℝ} (hl1 : l1 ≠ 0) (hne : l1 ≠ l2) (hN : N10 ≠ 0)
    (t : ℝ) :
    l2 * batemanN2 l1 l2 N10 0 t / (l1 * batemanN1 l1 N10 t) =
      l2 / (l2 - l1) * (1 - Real.exp (-(l2 - l1) * t)) := by
  sorry

/-- **Transient equilibrium.** For `0 < λ₁ < λ₂` and a positive initial parent population,
the daughter activity eventually exceeds the parent activity (their ratio tends to
`λ₂/(λ₂ − λ₁) > 1`). -/
theorem eventually_parentActivity_lt_daughterActivity {l1 l2 N10 : ℝ} (hl1 : 0 < l1)
    (hlt : l1 < l2) (hN : 0 < N10) :
    ∀ᶠ t in atTop, l1 * batemanN1 l1 N10 t < l2 * batemanN2 l1 l2 N10 0 t := by
  sorry

/-- **Secular equilibrium, quantitative form.** For `0 < λ₁ < λ₂` and every time `t`,
`|A₂/A₁ − 1| ≤ λ₁/(λ₂ − λ₁) + λ₂/(λ₂ − λ₁) e^{−(λ₂−λ₁)t}`. -/
theorem abs_activityRatio_sub_one_le {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hlt : l1 < l2)
    (hN : N10 ≠ 0) (t : ℝ) :
    |l2 * batemanN2 l1 l2 N10 0 t / (l1 * batemanN1 l1 N10 t) - 1| ≤
      l1 / (l2 - l1) + l2 / (l2 - l1) * Real.exp (-(l2 - l1) * t) := by
  sorry

/-- **No equilibrium.** For `λ₂ < λ₁` (daughter longer-lived) and a positive initial parent
population, the parent-to-daughter population ratio tends to zero. -/
theorem tendsto_parent_div_daughter_of_gt {l1 l2 N10 : ℝ} (hl2 : 0 < l2) (hlt : l2 < l1)
    (hN : 0 < N10) :
    Tendsto (fun t => batemanN1 l1 N10 t / batemanN2 l1 l2 N10 0 t) atTop (𝓝 0) := by
  sorry

/-- **Weighted daughter activity.** The algebraic limit requires only `λ₂ < λ₁`.
Its radioactive-decay interpretation uses positive decay constants and nonnegative population.
`λ₂N₂(t) e^{λ₂t} → N₁(0) λ₁λ₂/(λ₁ − λ₂)`. -/
theorem tendsto_daughterActivity_mul_exp_of_gt {l1 l2 : ℝ} (hlt : l2 < l1) (N10 : ℝ) :
    Tendsto (fun t => l2 * batemanN2 l1 l2 N10 0 t * Real.exp (l2 * t)) atTop
      (𝓝 (N10 * l1 * l2 / (l1 - l2))) := by
  sorry

/-- The daughter activity `λ₂N₂` has zero derivative exactly at
`t_max = ln(λ₂/λ₁)/(λ₂ − λ₁)`. -/
theorem daughterActivity_deriv_eq_zero_iff {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (hN : 0 < N10) (t : ℝ) :
    deriv (fun s => l2 * batemanN2 l1 l2 N10 0 s) t = 0 ↔
      t = Real.log (l2 / l1) / (l2 - l1) := by
  sorry

/-- The daughter activity is strictly largest at `t_max`: for every other real time it is
smaller. -/
theorem daughterActivity_lt_peak {l1 l2 N10 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (hN : 0 < N10) {t : ℝ} (ht : t ≠ Real.log (l2 / l1) / (l2 - l1)) :
    l2 * batemanN2 l1 l2 N10 0 t <
      l2 * batemanN2 l1 l2 N10 0 (Real.log (l2 / l1) / (l2 - l1)) := by
  sorry

/-- At `t_max` the daughter and parent activities are equal: `λ₂N₂(t_max) = λ₁N₁(t_max)`. -/
theorem daughterActivity_eq_parentActivity_at_peak {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (N10 : ℝ) :
    l2 * batemanN2 l1 l2 N10 0 (Real.log (l2 / l1) / (l2 - l1)) =
      l1 * batemanN1 l1 N10 (Real.log (l2 / l1) / (l2 - l1)) := by
  sorry

end Coelestis.Nuclear
