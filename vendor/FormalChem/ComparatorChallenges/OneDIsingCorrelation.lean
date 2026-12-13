import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Exact two-point correlations in the open one-dimensional Ising chain

Consider a finite open Ising chain with `N + 1` sites, nearest-neighbour coupling `J`, no external
field, and inverse temperature `beta > 0`. The Gibbs two-point correlation function satisfies the
exact identity

`<sigma_i sigma_j> = tanh (beta * J) ^ (j - i)` for all sites `i ≤ j`,

so correlations decay exponentially with separation, the correlation length is finite at every
positive temperature, and there is no long-range order in one dimension.

Scope. While the two-site bond identity `<sigma_0 sigma_1> = tanh (beta * J)` is elementary, the
content of this challenge is strictly stronger and is what is stated below: the identity holds for **arbitrary interior
site pairs** `(i, j)` with `i ≤ j` on a finite chain of arbitrary length `N + 1`, with free
(open) boundary conditions on both ends. Endpoint-only identities do not by themselves produce
this statement, because interior pairs require the composition of the transfer-matrix recursion
across `j - i` bonds and the cancellation of all spectator spins in the finite Gibbs average.
-/

namespace ComparatorChallenges.OneDIsingCorrelation

open scoped BigOperators

noncomputable section

/-- Ising spin, `true ↦ +1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Nearest-neighbour energy of an open chain with `N + 1` sites: no external field, free
boundary conditions at both ends. -/
def energy {N : ℕ} (J : ℝ) (σ : Fin (N + 1) → Bool) : ℝ :=
  ∑ i : Fin N, J * spin (σ i.castSucc) * spin (σ i.succ)

/-- Boltzmann weight at inverse temperature `β`. -/
def weight {N : ℕ} (J β : ℝ) (σ : Fin (N + 1) → Bool) : ℝ :=
  Real.exp (β * energy J σ)

/-- Gibbs two-point correlation function of an open Ising chain. -/
def corr {N : ℕ} (J β : ℝ) (i j : Fin (N + 1)) : ℝ :=
  (∑ σ : Fin (N + 1) → Bool, weight J β σ * spin (σ i) * spin (σ j)) /
    (∑ σ : Fin (N + 1) → Bool, weight J β σ)

/-- Model assumptions of the finite open Ising chain: a chain with at least one bond, a finite
positive inverse temperature, no external field and free boundary conditions. The last two are
built into `energy` rather than carried as separate fields. -/
structure ModelAssumptions {N : ℕ} (J β : ℝ) : Prop where
  /-- The chain has at least one bond, so the model is non-trivial. -/
  chainLength_pos : 0 < N
  /-- The inverse temperature is finite and positive. -/
  inverseTemperature_pos : 0 < β

/-- **Exact correlation decay in the one-dimensional Ising model.** On a finite open chain the
Gibbs correlation of any two sites at distance `j - i` is exactly `tanh (β * J) ^ (j - i)`. -/
def CorrelationDecay : Prop :=
  ∀ (N : ℕ) (J β : ℝ), ModelAssumptions (N := N) J β → ∀ i j : Fin (N + 1), i ≤ j →
    corr J β i j = Real.tanh (β * J) ^ (j.val - i.val)

/-! ## Non-vacuity witness: a two-site chain at unit coupling and unit temperature -/

/-- **Non-vacuity witness.** The two-site chain at unit coupling and unit inverse temperature
satisfies every model assumption, and its partition function is a sum of strictly positive
Boltzmann weights, so the Gibbs average defining `corr` is well defined. -/
theorem correlationDecay_witness :
    ModelAssumptions (N := 1) 1 1 ∧
      0 < ∑ σ : Fin (1 + 1) → Bool, weight (N := 1) 1 1 σ := by
  refine ⟨⟨Nat.one_pos, zero_lt_one⟩, ?_⟩
  apply Finset.sum_pos
  · intro σ _
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

end

end ComparatorChallenges.OneDIsingCorrelation
