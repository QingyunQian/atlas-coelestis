import Ripple.CTMC.CTMC
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# SM-11 · Discrete H-theorem for master equations (statement)

**Theory.** For a Markov jump process on finitely many states with a stationary distribution
`π > 0`, the relative entropy (Kullback–Leibler divergence) `D(p(t) ‖ π) = Σᵢ pᵢ log (pᵢ / πᵢ)` of the
time-dependent distribution never increases. Its time derivative is
`dD/dt = Σᵢⱼ pᵢ qᵢⱼ log ((pⱼ/πⱼ) / (pᵢ/πᵢ)) ≤ 0`; no detailed balance is needed (the argument is
`log y ≤ y − 1` plus stationarity of `π`). The derivative vanishes exactly when `p/π` is equal across
every allowed transition, which for an irreducible chain and a normalized `p` means `p = π`. Under
detailed balance `πᵢ qᵢⱼ = πⱼ qⱼᵢ` it takes the symmetric form
`dD/dt = −½ Σᵢⱼ πᵢ qᵢⱼ (xᵢ − xⱼ)(log xᵢ − log xⱼ)` with `xᵢ = pᵢ/πᵢ`.

**Setting and conventions.** Finite state type `S`. The generator is a Ripple
`Ripple.CTMC.QMatrix` (the type used by NE-08's `QMatrix.kolmogorov_forward`): **row convention**,
`Q.rate i j ≥ 0` is the rate of jumps `i → j` for `i ≠ j`, and every row sums to zero. The master
equation is the Kolmogorov forward equation `ṗⱼ = Σᵢ pᵢ qᵢⱼ` (in column convention `ṗ = W p` with
`W = Qᵀ`). The stationary distribution is a Ripple `Distribution` with `QMatrix.IsStationary`
(`Σᵢ πᵢ qᵢⱼ = 0`), strict positivity `π > 0` is an explicit hypothesis, irreducibility is Ripple's
`QMatrix.Irreducible` (`P(t)(s,u) > 0` for some `t > 0`) and detailed balance is Ripple's
`QMatrix.DetailedBalance`.

The H-theorem is stated in two forms:
* for an arbitrary trajectory `p : ℝ → S → ℝ` that satisfies the forward equation and **stays
  strictly positive** on the time interval (positivity is a hypothesis there, because `log` needs it);
* for the actual solution `p(t) = p₀ exp(tQ)` (Ripple's `transitionProb`) from a strictly positive
  initial vector `p₀`, for all `t ≥ 0`; here positivity of `p(t)` is proved, not assumed.
The vectors `p` need not be normalized except in the "zero iff `p = π`" statement.

**Not covered here.** Strict decrease and convergence `p(t) → π` as `t → ∞`; infinite or continuous
state spaces; time-dependent rates; Boltzmann's H-theorem for the nonlinear Boltzmann equation
(this entry is the linear master-equation analogue). Mathlib's measure-theoretic `klDiv` is not
used: on a finite set the explicit sum is the same quantity for probability vectors.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/StatMech/MasterEquationHTheorem.lean` under the same names.
-/

namespace Coelestis.StatMech

open Finset Ripple.CTMC

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Relative entropy `D(p ‖ π) = Σᵢ pᵢ log (pᵢ / πᵢ)`. -/
noncomputable def relEntropy (p π : S → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / π i)

/-- Rate of change of `D(p ‖ π)` under the master equation:
`Σᵢⱼ pᵢ qᵢⱼ log ((pⱼ/πⱼ) / (pᵢ/πᵢ))` (the diagonal terms vanish). -/
noncomputable def relEntropyRate (Q : QMatrix S) (π p : S → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * Q.rate i j * Real.log ((p j / π j) / (p i / π i))

/-- **Entropy-production identity.** Along a strictly positive solution of the master equation
`ṗⱼ = Σᵢ pᵢ qᵢⱼ`, `d/dt D(p(t) ‖ π) = relEntropyRate Q π (p t)`. -/
theorem hasDerivAt_relEntropy (Q : QMatrix S) (π : Distribution S) (p : ℝ → S → ℝ) (t : ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hp : ∀ i, 0 < p t i)
    (hfwd : ∀ j, HasDerivAt (fun s => p s j) (∑ i, p t i * Q.rate i j) t) :
    HasDerivAt (fun s => relEntropy (p s) π.prob) (relEntropyRate Q π.prob (p t)) t := by
  sorry

/-- **H-theorem, sign.** For a stationary `π > 0` and any `p > 0`, the rate is `≤ 0`
(no detailed balance assumed). -/
theorem relEntropyRate_nonpos (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p ≤ 0 := by
  sorry

/-- **Equality case.** The rate vanishes exactly when `p/π` takes the same value at both ends of
every allowed transition. -/
theorem relEntropyRate_eq_zero_iff (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p = 0 ↔
      ∀ i j, i ≠ j → 0 < Q.rate i j → p j / π.prob j = p i / π.prob i := by
  sorry

/-- **Equality case, irreducible chain.** For an irreducible chain and a normalized `p > 0`, the
rate vanishes exactly at `p = π`. -/
theorem relEntropyRate_eq_zero_iff_of_irreducible (Q : QMatrix S) (π : Distribution S)
    (p : S → ℝ) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hirr : Q.Irreducible)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    relEntropyRate Q π.prob p = 0 ↔ p = π.prob := by
  sorry

/-- **H-theorem, monotonicity.** On any interval (convex set) of times on which the trajectory
solves the master equation and stays strictly positive, `D(p(t) ‖ π)` is non-increasing. -/
theorem relEntropy_antitoneOn (Q : QMatrix S) (π : Distribution S) (p : ℝ → S → ℝ)
    {D : Set ℝ} (hD : Convex ℝ D) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π)
    (hp : ∀ t ∈ D, ∀ i, 0 < p t i)
    (hfwd : ∀ t ∈ D, ∀ j, HasDerivAt (fun s => p s j) (∑ i, p t i * Q.rate i j) t) :
    AntitoneOn (fun t => relEntropy (p t) π.prob) D := by
  sorry

/-- **H-theorem for the solution `p(t) = p₀ exp(tQ)`.** From any strictly positive initial vector,
`D(p(t) ‖ π)` is non-increasing for `t ≥ 0`; positivity of `p(t)` is proved, not assumed. -/
theorem relEntropy_transitionProb_antitoneOn (Q : QMatrix S) (π : Distribution S)
    (p₀ : S → ℝ) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp₀ : ∀ i, 0 < p₀ i) :
    AntitoneOn (fun t => relEntropy (fun u => ∑ s, p₀ s * Q.transitionProb t s u) π.prob)
      (Set.Ici 0) := by
  sorry

/-- **Detailed balance form.** If `πᵢ qᵢⱼ = πⱼ qⱼᵢ`, the rate equals
`−½ Σᵢⱼ πᵢ qᵢⱼ (xᵢ − xⱼ)(log xᵢ − log xⱼ)` with `xᵢ = pᵢ/πᵢ`, a manifestly nonpositive sum. -/
theorem relEntropyRate_of_detailedBalance (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hdb : Q.DetailedBalance π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p = -(1 / 2) * ∑ i, ∑ j, π.prob i * Q.rate i j *
      (p i / π.prob i - p j / π.prob j) *
      (Real.log (p i / π.prob i) - Real.log (p j / π.prob j)) := by
  sorry

end Coelestis.StatMech
