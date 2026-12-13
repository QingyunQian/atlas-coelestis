import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

/-!
# NE-10 · Kolmogorov criterion for finite Markov jump processes (statement)

**Theory.** A Markov jump process on finitely many states with rates `k i j` admits a strictly
positive distribution `π` in detailed balance, `πᵢ kᵢⱼ = πⱼ kⱼᵢ` for every pair of states (that is,
the process is reversible with respect to `π`), exactly when for every closed path
`i₀ → i₁ → ⋯ → i_m = i₀` the product of rates around the cycle equals the product around the
reversed cycle: `kᵢ₀ᵢ₁ kᵢ₁ᵢ₂ ⋯ kᵢₘ₋₁ᵢₘ = kᵢₘᵢₘ₋₁ ⋯ kᵢ₂ᵢ₁ kᵢ₁ᵢ₀` (Kolmogorov, Math. Ann. 1937).

**Setting.** States `Fin n`. Rates `k i j ≥ 0` from `i` to `j` (the diagonal is irrelevant: it
cancels in every cycle product and in detailed balance). A path is a sequence `c : ℕ → Fin n` of
which only `c 0, …, c m` are used; it is closed when `c m = c 0`. Microscopic reversibility,
`k i j = 0 ↔ k j i = 0`, is an explicit hypothesis of the converse: without it the cycle condition
can hold while detailed balance fails (two states with a one-way rate: every cycle crosses the
edge in both directions, so both products are `0`). Detailed balance with `π > 0` implies
microscopic reversibility, so the hypothesis costs nothing for the forward direction, which is
stated with no hypothesis on `k` at all.

**Construction of `π`.** Fix a base state `r`. For a path `r = c 0 → ⋯ → c m = i` of allowed
transitions, set `π(i) = (∏ forward rates) / (∏ backward rates)`. The cycle condition makes this
independent of the path (`pathForward_mul_pathBackward_eq_of_cycleCondition`, stated in
cross-multiplied form, which needs no positivity), and the resulting `π` is positive, normalized by
`π(r) = 1` and in detailed balance (`exists_detailedBalance_of_cycleCondition`, assuming every
state is reachable from `r` through allowed transitions, i.e. irreducibility).
The equivalence `kolmogorov_criterion` needs no irreducibility: each connected component of the
allowed-transition graph is treated separately.

**Not covered here.** That detailed balance makes `π` stationary (in vendored Ripple,
`QMatrix.DetailedBalance.isStationary`, NE-08), the time-reversal (path-measure) formulation of
reversibility, uniqueness of `π` up to a factor on each component, the discrete-time chain version
(the same algebra with transition probabilities in place of rates), the reduction to a cycle basis
(fundamental cycles of a spanning tree), and countable state spaces. The reaction-network analogue
(Wegscheider conditions) is in vendored `crnt-lean` (`CRNT.Equilibria.WegscheiderConverse`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/KolmogorovCriterion.lean` under the same names.
-/

namespace Coelestis.Nonequilibrium

open Finset

/-- Product of the forward rates along the path `c 0 → c 1 → ⋯ → c m`. -/
noncomputable def pathForward {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : ℝ :=
  ∏ t ∈ range m, k (c t) (c (t + 1))

/-- Product of the rates of the reversed steps along the path `c 0 → c 1 → ⋯ → c m`, that is the
forward product of the reversed path `c m → ⋯ → c 1 → c 0`. -/
noncomputable def pathBackward {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : ℝ :=
  ∏ t ∈ range m, k (c (t + 1)) (c t)

/-- **Kolmogorov cycle condition.** For every closed path `c 0 → c 1 → ⋯ → c m = c 0`, the product
of the rates around the cycle equals the product of the rates around the reversed cycle. -/
def KolmogorovCycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ) : Prop :=
  ∀ (m : ℕ) (c : ℕ → Fin n), c m = c 0 → pathForward k c m = pathBackward k c m

/-- The path `c 0 → ⋯ → c m` uses only allowed transitions (every step has positive rate). -/
def IsPositivePath {n : ℕ} (k : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (m : ℕ) : Prop :=
  ∀ t < m, 0 < k (c t) (c (t + 1))

/-- **Kolmogorov, necessity.** Detailed balance at a strictly positive `π` implies the cycle
condition. No sign or reversibility assumption on the rates is needed. -/
theorem cycleCondition_of_detailedBalance {n : ℕ} (k : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * k i j = π j * k j i) :
    KolmogorovCycleCondition k := by
  sorry

/-- **Well-definedness of the path-product weight.** Under the cycle condition, any two paths with
the same start and the same end have the same ratio of forward to backward rate products, written
cross-multiplied: `F₁ · B₂ = B₁ · F₂`. -/
theorem pathForward_mul_pathBackward_eq_of_cycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hcyc : KolmogorovCycleCondition k) (c₁ c₂ : ℕ → Fin n) (m₁ m₂ : ℕ)
    (hstart : c₁ 0 = c₂ 0) (hend : c₁ m₁ = c₂ m₂) :
    pathForward k c₁ m₁ * pathBackward k c₂ m₂ = pathBackward k c₁ m₁ * pathForward k c₂ m₂ := by
  sorry

/-- **Kolmogorov, sufficiency with the explicit construction.** For an irreducible chain (every
state reachable from the base state `r` through allowed transitions) with nonnegative,
microscopically reversible rates satisfying the cycle condition, there is a strictly positive `π`
with `π r = 1` in detailed balance, and it is the path-product weight:
`π(c m) · ∏ backward = ∏ forward` along every allowed path from `r`. -/
theorem exists_detailedBalance_of_cycleCondition {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0)
    (hcyc : KolmogorovCycleCondition k) (r : Fin n)
    (hirr : ∀ i, Relation.ReflTransGen (fun a b => 0 < k a b) r i) :
    ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ π r = 1 ∧ (∀ i j, π i * k i j = π j * k j i) ∧
      ∀ (c : ℕ → Fin n) (m : ℕ), c 0 = r → IsPositivePath k c m →
        π (c m) * pathBackward k c m = pathForward k c m := by
  sorry

/-- **Kolmogorov criterion.** For nonnegative, microscopically reversible rates on finitely many
states, a strictly positive distribution in detailed balance exists if and only if the cycle
condition holds. No irreducibility is assumed. -/
theorem kolmogorov_criterion {n : ℕ} (k : Fin n → Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) :
    (∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, π i * k i j = π j * k j i) ↔
      KolmogorovCycleCondition k := by
  sorry

end Coelestis.Nonequilibrium
