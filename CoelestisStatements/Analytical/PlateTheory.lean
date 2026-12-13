import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# AN-05 · Plate theory of chromatography: a finite-step transfer model (statement)

**Theory.** Martin and Synge (1941) introduced the theoretical-plate picture for partition
chromatography. This file defines a finite-step transfer model on tubes `0, 1, 2, …`: at each
step a fraction `q` of the solute in tube `r` moves to tube `r + 1`, while the fraction
`p = 1 − q` stays. The recursion and its binomial consequences are explicit here; their exact
correspondence to a specific historical discrete-plate model is not established.
Starting with all solute in tube `0`, after `n` transfers the fraction in tube `r` is the binomial
term `C(n, r) qʳ pⁿ⁻ʳ`; the band has mean position `n q`, variance `n q p`, plate number
`N = mean² / variance = n q / p`, and its peak (mode) at tube `⌊(n + 1) q⌋`.

**Setting and assumptions.** The transfer fraction `q` is an input. For a linear (ideal)
isotherm with instantaneous equilibrium in every plate it is the share of the solute held by the
mobile phase, `q = V_m / (V_m + K V_s)` with `K = c_s / c_m` the stationary-to-mobile partition
coefficient and `V_m`, `V_s` the phase volumes per plate (equivalently `q = K' V_m / (K' V_m + V_s)`
with `K' = c_m / c_s`). Fractions are of the total solute (amounts, not concentrations); the tube
count is unbounded (the band never runs off the end). The dynamics `plateFraction q n r` is
defined by the recursion of the model, not by the binomial formula; AN-05.1 derives the formula.
The algebraic identities AN-05.1 to AN-05.6 hold for every real `q`; nonnegativity needs
`0 ≤ q ≤ 1` and the mode statement `0 ≤ q < 1` (at `q = 1` all solute sits in tube `n`, while
`⌊(n + 1) q⌋ = n + 1`). The variance is the central second moment about the mean, and
`plateNumber_eq` uses Lean's `x / 0 = 0` convention, so it is a literal identity also when
`q ∈ {0, 1}` or `n = 0`.

**Proof sketch.** Induction on `n` with Pascal's rule gives the binomial form. The sum, mean and
variance are the evaluations at `q` of Mathlib's Bernstein-polynomial identities
`bernsteinPolynomial.sum`, `sum_smul` and `variance` (Mathlib has no moment results for its
measure-theoretic binomial distribution at this version). The mode follows from the ratio
`f(r+1) (r+1) p = f(r) (n−r) q` (`Nat.choose_succ_right_eq`): the fractions rise while
`r + 1 ≤ (n+1) q` and fall afterwards.

**Not covered here.** The continuous Martin–Synge limit (Gaussian or Poisson elution profile,
retention volume `V_R = V_m + K V_s`); kinetic band broadening (finite mass transfer, diffusion,
the van Deemter plate height, which FormalChem treats separately under AN-03); nonlinear
isotherms and overloading; uniqueness of the mode (when `(n+1) q` is an integer there are two
equal peaks, at `(n+1) q − 1` and `(n+1) q`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Analytical/PlateTheory.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
Catalogue id AN-05 (propositions AN-05.1 to AN-05.7).
-/

namespace Coelestis.Analytical

open Finset

/-- **Finite-step plate transfer dynamics.** `plateFraction q n r` is the fraction of the solute in tube
(plate) `r` after `n` transfers: initially everything is in tube `0`; at each transfer tube `0`
keeps the fraction `1 − q` of its content, and tube `r + 1` keeps `1 − q` of its own content and
receives `q` of the content of tube `r`. -/
noncomputable def plateFraction (q : ℝ) : ℕ → ℕ → ℝ
  | 0, r => if r = 0 then 1 else 0
  | n + 1, 0 => (1 - q) * plateFraction q n 0
  | n + 1, r + 1 => (1 - q) * plateFraction q n (r + 1) + q * plateFraction q n r

/-- Mean tube index `Σ r f(r)` of the band after `n` transfers (tubes beyond `n` hold nothing,
see `plateFraction_eq_zero_of_lt`). -/
noncomputable def plateMean (q : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), (r : ℝ) * plateFraction q n r

/-- Variance `Σ (r − mean)² f(r)` of the tube index of the band after `n` transfers. -/
noncomputable def plateVariance (q : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), ((r : ℝ) - plateMean q n) ^ 2 * plateFraction q n r

/-- AN-05.1 · **Binomial distribution over the plates**, derived from the recursion: after `n`
transfers tube `r` holds the fraction `C(n, r) qʳ (1 − q)ⁿ⁻ʳ`. -/
theorem plateFraction_eq_binomial (q : ℝ) (n r : ℕ) :
    plateFraction q n r = (n.choose r : ℝ) * q ^ r * (1 - q) ^ (n - r) := by
  sorry

/-- AN-05.2 · Tubes beyond `n` are still empty after `n` transfers. -/
theorem plateFraction_eq_zero_of_lt (q : ℝ) {n r : ℕ} (h : n < r) : plateFraction q n r = 0 := by
  sorry

/-- The fractions are nonnegative for a physical transfer fraction `0 ≤ q ≤ 1`. -/
theorem plateFraction_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n r : ℕ) :
    0 ≤ plateFraction q n r := by
  sorry

/-- AN-05.3 · **Mass balance**: after `n` transfers the fractions in tubes `0, …, n` add up
to `1`. -/
theorem sum_plateFraction (q : ℝ) (n : ℕ) :
    ∑ r ∈ range (n + 1), plateFraction q n r = 1 := by
  sorry

/-- AN-05.4 · **Mean band position** `n q`: the band moves on average `q` tubes per transfer. -/
theorem plateMean_eq (q : ℝ) (n : ℕ) : plateMean q n = n * q := by
  sorry

/-- AN-05.5 · **Band variance** `n q (1 − q)`. -/
theorem plateVariance_eq (q : ℝ) (n : ℕ) : plateVariance q n = n * q * (1 - q) := by
  sorry

/-- AN-05.6 · **Plate number of the model**: `N = mean² / variance = n q / (1 − q)`. -/
theorem plateNumber_eq (q : ℝ) (n : ℕ) :
    plateMean q n ^ 2 / plateVariance q n = n * q / (1 - q) := by
  sorry

/-- Ratio of neighbouring fractions: `f(r+1) (r+1) (1 − q) = f(r) (n − r) q` for `r < n`. -/
theorem plateFraction_succ_ratio (q : ℝ) {n r : ℕ} (h : r < n) :
    plateFraction q n (r + 1) * (((r : ℝ) + 1) * (1 - q)) =
      plateFraction q n r * (((n : ℝ) - r) * q) := by
  sorry

/-- AN-05.7 · **Peak position**: for `0 ≤ q < 1`, the largest fraction after `n` transfers is
in tube `⌊(n + 1) q⌋`. -/
theorem plateFraction_mode {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n r : ℕ) :
    plateFraction q n r ≤ plateFraction q n ⌊((n : ℝ) + 1) * q⌋₊ := by
  sorry

end Coelestis.Analytical
