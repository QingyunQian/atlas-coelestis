import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# AN-05 · Plate theory of chromatography: a finite-step transfer model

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

The statements are reviewed in `CoelestisStatements/Analytical/PlateTheory.lean`; this file proves
them under the same names.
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
  induction n generalizing r with
  | zero => cases r <;> simp [plateFraction]
  | succ n ih =>
    cases r with
    | zero => simp [plateFraction, ih, pow_succ]; ring
    | succ r =>
      simp only [plateFraction, ih]
      rcases lt_trichotomy r n with h | rfl | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        have e1 : r + k + 1 - (r + 1) = k := by omega
        have e2 : r + k + 1 - r = k + 1 := by omega
        have e3 : r + k + 1 + 1 - (r + 1) = k + 1 := by omega
        rw [e1, e2, e3, Nat.choose_succ_succ' (r + k + 1) r]
        push_cast
        ring
      · simp [Nat.choose_succ_self, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < r + 1),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < r + 1)]
        simp

/-- AN-05.2 · Tubes beyond `n` are still empty after `n` transfers. -/
theorem plateFraction_eq_zero_of_lt (q : ℝ) {n r : ℕ} (h : n < r) : plateFraction q n r = 0 := by
  rw [plateFraction_eq_binomial, Nat.choose_eq_zero_of_lt h]
  simp

/-- The fractions are nonnegative for a physical transfer fraction `0 ≤ q ≤ 1`. -/
theorem plateFraction_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n r : ℕ) :
    0 ≤ plateFraction q n r := by
  rw [plateFraction_eq_binomial]
  have : 0 ≤ 1 - q := by linarith
  positivity

/-- Bridge to Mathlib's Bernstein polynomials: `f(r) = b_{n,r}(q)`. -/
private lemma plateFraction_eq_bernstein (q : ℝ) (n r : ℕ) :
    plateFraction q n r = (bernsteinPolynomial ℝ n r).eval q := by
  rw [plateFraction_eq_binomial]
  simp [bernsteinPolynomial]

/-- AN-05.3 · **Mass balance**: after `n` transfers the fractions in tubes `0, …, n` add up
to `1`. -/
theorem sum_plateFraction (q : ℝ) (n : ℕ) :
    ∑ r ∈ range (n + 1), plateFraction q n r = 1 := by
  simp_rw [plateFraction_eq_bernstein, ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum,
    Polynomial.eval_one]

/-- AN-05.4 · **Mean band position** `n q`: the band moves on average `q` tubes per transfer. -/
theorem plateMean_eq (q : ℝ) (n : ℕ) : plateMean q n = n * q := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_smul (R := ℝ) n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X] at h
  simp_rw [plateMean, plateFraction_eq_bernstein]
  exact h

/-- AN-05.5 · **Band variance** `n q (1 − q)`. -/
theorem plateVariance_eq (q : ℝ) (n : ℕ) : plateVariance q n = n * q * (1 - q) := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.variance (R := ℝ) n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one] at h
  simp_rw [plateVariance, plateMean_eq, plateFraction_eq_bernstein]
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- AN-05.6 · **Plate number of the model**: `N = mean² / variance = n q / (1 − q)`. -/
theorem plateNumber_eq (q : ℝ) (n : ℕ) :
    plateMean q n ^ 2 / plateVariance q n = n * q / (1 - q) := by
  rw [plateMean_eq, plateVariance_eq]
  rcases eq_or_ne ((n : ℝ) * q) 0 with h | h
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

/-- Ratio of neighbouring fractions: `f(r+1) (r+1) (1 − q) = f(r) (n − r) q` for `r < n`. -/
theorem plateFraction_succ_ratio (q : ℝ) {n r : ℕ} (h : r < n) :
    plateFraction q n (r + 1) * (((r : ℝ) + 1) * (1 - q)) =
      plateFraction q n r * (((n : ℝ) - r) * q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hc := Nat.choose_succ_right_eq (r + k + 1) r
  have e1 : r + k + 1 - r = k + 1 := by omega
  rw [e1] at hc
  have hc' : ((r + k + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      ((r + k + 1).choose r : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hc
  rw [plateFraction_eq_binomial, plateFraction_eq_binomial]
  have e2 : r + k + 1 - (r + 1) = k := by omega
  rw [e1, e2]
  push_cast
  have e3 : ((r : ℝ) + k + 1 - r) = k + 1 := by ring
  rw [e3]
  linear_combination q ^ (r + 1) * (1 - q) ^ (k + 1) * hc'

/-- AN-05.7 · **Peak position**: for `0 ≤ q < 1`, the largest fraction after `n` transfers is
in tube `⌊(n + 1) q⌋`. -/
theorem plateFraction_mode {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n r : ℕ) :
    plateFraction q n r ≤ plateFraction q n ⌊((n : ℝ) + 1) * q⌋₊ := by
  set m := ⌊((n : ℝ) + 1) * q⌋₊ with hm
  have hpos : 0 < 1 - q := by linarith
  have hnn : 0 ≤ ((n : ℝ) + 1) * q := by positivity
  have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * q := Nat.floor_le hnn
  have hm_lt : ((n : ℝ) + 1) * q < m + 1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    have : (m : ℝ) < n + 1 := by nlinarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hf := plateFraction_nonneg hq0 hq1.le n
  -- increasing step below the mode
  have up : ∀ r : ℕ, r < n → ((r : ℝ) + 1) ≤ ((n : ℝ) + 1) * q →
      plateFraction q n r ≤ plateFraction q n (r + 1) := by
    intro r hr hle
    have key := plateFraction_succ_ratio q hr
    have hr1 : (0 : ℝ) < ((r : ℝ) + 1) * (1 - q) := by positivity
    have : ((r : ℝ) + 1) * (1 - q) ≤ ((n : ℝ) - r) * q := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left this (hf r)
    exact le_of_mul_le_mul_right (by linarith) hr1
  -- decreasing step above the mode
  have down : ∀ r : ℕ, ((n : ℝ) + 1) * q < (r : ℝ) + 1 →
      plateFraction q n (r + 1) ≤ plateFraction q n r := by
    intro r hlt
    rcases lt_or_ge r n with hr | hr
    · have key := plateFraction_succ_ratio q hr
      have hr1 : (0 : ℝ) < ((r : ℝ) + 1) * (1 - q) := by positivity
      have : ((n : ℝ) - r) * q ≤ ((r : ℝ) + 1) * (1 - q) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left this (hf r)
      exact le_of_mul_le_mul_right (by linarith) hr1
    · rw [plateFraction_eq_zero_of_lt q (by omega : n < r + 1)]
      exact hf r
  have below : ∀ d, d ≤ m → plateFraction q n (m - d) ≤ plateFraction q n m := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hs : m - (d + 1) + 1 = m - d := by omega
      have h1 := up (m - (d + 1)) (by omega) (by
        have : ((m - (d + 1) : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : m - (d + 1) + 1 ≤ m)
        linarith)
      rw [hs] at h1
      exact h1.trans (ih (by omega))
  have above : ∀ d, plateFraction q n (m + d) ≤ plateFraction q n m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := down (m + d) (by
        have : (m : ℝ) + 1 ≤ ((m + d : ℕ) : ℝ) + 1 := by
          push_cast; linarith [(d.cast_nonneg : (0:ℝ) ≤ d)]
        linarith)
      exact h1.trans ih
  rcases le_or_gt r m with hr | hr
  · have := below (m - r) (by omega)
    rwa [Nat.sub_sub_self hr] at this
  · have := above (r - m)
    rwa [Nat.add_sub_cancel' hr.le] at this

end Coelestis.Analytical
