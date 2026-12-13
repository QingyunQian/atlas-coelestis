import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# NE-14 · Schnakenberg entropy production of a master equation (statement)

**Theory.** For a Markov jump process on finitely many states, Schnakenberg's entropy production
`σ = ½ Σᵢⱼ (pᵢ kᵢⱼ − pⱼ kⱼᵢ) log (pᵢ kᵢⱼ / (pⱼ kⱼᵢ))` is nonnegative, and it vanishes exactly when
the distribution `p` satisfies detailed balance, `pᵢ kᵢⱼ = pⱼ kⱼᵢ` for every pair of states.

**Setting.** States `Fin n`. Transition rates `k i j ≥ 0` from `i` to `j`. Microscopic
reversibility is an explicit hypothesis: `k i j = 0` exactly when `k j i = 0`, so every allowed
transition has an allowed reverse. The weights `p` are strictly positive; the mathematical
result does not require normalization or stationarity. For the usual instantaneous entropy
production of a Markov process, `p` is a normalized probability distribution; its physical
interpretation further depends on the model and its thermodynamic assumptions.
A pair with no transition in either direction contributes `0 · log 0 = 0`.

**Not covered here.** The cycle decomposition of `σ` into affinities and cycle fluxes, the
Kolmogorov cycle criterion (NE-10), and infinite or continuous state spaces. The same
nonnegativity for chemical reaction networks is in the vendored `crnt-lean`
(`CRNT.Equilibria.DetailedBalanceEntropy`) and FormalChem (`OpenThermodynamics`); this entry is
the master-equation form.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/Schnakenberg.lean` under the same names.
-/

namespace Coelestis.Nonequilibrium

/-- Schnakenberg expression for positive weights `p` and rates `k`. -/
noncomputable def entropyProduction {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (p i * k i j - p j * k j i) * Real.log (p i * k i j / (p j * k j i))

/-- **Schnakenberg, second law.** The entropy production is nonnegative. -/
theorem entropyProduction_nonneg {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (hp : ∀ i, 0 < p i) :
    0 ≤ entropyProduction k p := by
  sorry

/-- **Schnakenberg, equilibrium.** The entropy production vanishes exactly when `p` satisfies
detailed balance for every pair of states. -/
theorem entropyProduction_eq_zero_iff {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (hp : ∀ i, 0 < p i) :
    entropyProduction k p = 0 ↔ ∀ i j, p i * k i j = p j * k j i := by
  sorry

end Coelestis.Nonequilibrium
