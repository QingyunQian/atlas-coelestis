import Ripple.CTMC.CTMC
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# SM-11 · Discrete H-theorem for master equations (proof)

Proofs of the statements in `CoelestisStatements/StatMech/MasterEquationHTheorem.lean`, under the
same names. Catalogue id SM-11.

**Proof sketch.** Write `xᵢ = pᵢ / πᵢ`.
* *Derivative.* `d/dt Σ pᵢ log xᵢ = Σ ṗᵢ log xᵢ + Σ ṗᵢ`; the second sum is `0` because every row of
  the generator sums to zero. Inserting `ṗⱼ = Σᵢ pᵢ qᵢⱼ` and subtracting `Σᵢ pᵢ log xᵢ Σⱼ qᵢⱼ = 0`
  gives `Σᵢⱼ pᵢ qᵢⱼ log (xⱼ / xᵢ)`.
* *Sign.* `log y ≤ y − 1` gives, term by term, `pᵢ qᵢⱼ log (xⱼ/xᵢ) ≤ pᵢ qᵢⱼ (xⱼ/xᵢ − 1)
  = πᵢ qᵢⱼ xⱼ − pᵢ qᵢⱼ` (for `i = j` both sides vanish), and the right-hand side sums to
  `Σⱼ xⱼ (Σᵢ πᵢ qᵢⱼ) − Σᵢ pᵢ (Σⱼ qᵢⱼ) = 0` by stationarity and zero row sums.
* *Equality.* The rate is minus a sum of nonnegative slacks, so it vanishes exactly when every slack
  does; since `log y < y − 1` for `y ≠ 1`, this means `xⱼ = xᵢ` across every allowed transition.
  Then `Q x = 0`, so `P(t) x = x` (Kolmogorov forward equation, Ripple), and at a state where `x`
  is largest the stochastic row `P(t)(s, ·)` forces `x` to equal its maximum wherever `P(t)(s,u) > 0`;
  irreducibility reaches every state. Equal masses then give `p = π`.
* *Monotonicity.* Mean value theorem (`antitoneOn_of_deriv_nonpos`).
* *Detailed balance.* Symmetrize the double sum by `i ↔ j` and use `πᵢ qᵢⱼ = πⱼ qⱼᵢ`.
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

/-- The rate rewritten as `Σⱼ ṗⱼ log xⱼ` with `ṗⱼ = Σᵢ pᵢ qᵢⱼ`. -/
private theorem rate_eq_sum (Q : QMatrix S) (π p : S → ℝ) (hπ : ∀ i, 0 < π i)
    (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π p = ∑ j, (∑ i, p i * Q.rate i j) * Real.log (p j / π j) := by
  have hx : ∀ i, 0 < p i / π i := fun i => div_pos (hp i) (hπ i)
  unfold relEntropyRate
  have h1 : ∀ i j, p i * Q.rate i j * Real.log ((p j / π j) / (p i / π i)) =
      p i * Q.rate i j * Real.log (p j / π j) - p i * Real.log (p i / π i) * Q.rate i j := by
    intro i j
    rw [Real.log_div (hx j).ne' (hx i).ne']; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.row_sum_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, Finset.sum_mul]
  exact Finset.sum_comm

theorem hasDerivAt_relEntropy (Q : QMatrix S) (π : Distribution S) (p : ℝ → S → ℝ) (t : ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hp : ∀ i, 0 < p t i)
    (hfwd : ∀ j, HasDerivAt (fun s => p s j) (∑ i, p t i * Q.rate i j) t) :
    HasDerivAt (fun s => relEntropy (p s) π.prob) (relEntropyRate Q π.prob (p t)) t := by
  have hterm : ∀ j, HasDerivAt (fun s => p s j * Real.log (p s j / π.prob j))
      ((∑ i, p t i * Q.rate i j) * Real.log (p t j / π.prob j) + (∑ i, p t i * Q.rate i j)) t := by
    intro j
    have hlog := ((hfwd j).div_const (π.prob j)).log (div_pos (hp j) (hπ j)).ne'
    convert (hfwd j).mul hlog using 1
    field_simp [(hp j).ne', (hπ j).ne']
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ => hterm j
  unfold relEntropy
  convert hsum using 1
  · ext s; simp
  rw [rate_eq_sum Q π.prob (p t) hπ hp, Finset.sum_add_distrib]
  have hzero : ∑ j, ∑ i, p t i * Q.rate i j = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Q.row_sum_zero, mul_zero, Finset.sum_const_zero]
  rw [hzero, add_zero]

/-- The slack in `log y ≤ y − 1` for one transition `i → j`, weighted by the flux `pᵢ qᵢⱼ`. -/
private noncomputable def slack (Q : QMatrix S) (π p : S → ℝ) (i j : S) : ℝ :=
  p i * Q.rate i j * (((p j / π j) / (p i / π i) - 1) - Real.log ((p j / π j) / (p i / π i)))

private theorem rate_eq_neg_slack (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p = -∑ i, ∑ j, slack Q π.prob p i j := by
  have hlin : ∑ i, ∑ j, p i * Q.rate i j * ((p j / π.prob j) / (p i / π.prob i) - 1) = 0 := by
    have h1 : ∀ i j, p i * Q.rate i j * ((p j / π.prob j) / (p i / π.prob i) - 1) =
        π.prob i * Q.rate i j * (p j / π.prob j) - p i * Q.rate i j := by
      intro i j
      field_simp [(hp i).ne', (hπ i).ne', (hπ j).ne']
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => π.prob i * Q.rate i j * (p j / π.prob j))]
    have hA : ∀ j, ∑ i, π.prob i * Q.rate i j * (p j / π.prob j) = 0 := by
      intro j; rw [← Finset.sum_mul, hstat j, zero_mul]
    have hB : ∀ i, ∑ j, p i * Q.rate i j = 0 := by
      intro i; rw [← Finset.mul_sum, Q.row_sum_zero, mul_zero]
    simp only [hA, hB, Finset.sum_const_zero, sub_zero]
  have h2 : ∀ i j, p i * Q.rate i j * Real.log ((p j / π.prob j) / (p i / π.prob i)) =
      p i * Q.rate i j * ((p j / π.prob j) / (p i / π.prob i) - 1) - slack Q π.prob p i j := by
    intro i j; unfold slack; ring
  unfold relEntropyRate
  simp_rw [h2, Finset.sum_sub_distrib, hlin, zero_sub]

private theorem slack_nonneg (Q : QMatrix S) (π p : S → ℝ) (hπ : ∀ i, 0 < π i)
    (hp : ∀ i, 0 < p i) (i j : S) :
    0 ≤ slack Q π p i j ∧ (slack Q π p i j = 0 ↔ (i ≠ j → 0 < Q.rate i j →
      p j / π j = p i / π i)) := by
  have hx : ∀ i, 0 < p i / π i := fun i => div_pos (hp i) (hπ i)
  have hy : 0 < (p j / π j) / (p i / π i) := div_pos (hx j) (hx i)
  unfold slack
  by_cases hij : i = j
  · subst hij
    simp [div_self (hx i).ne']
  have hq : 0 ≤ Q.rate i j := Q.rate_nonneg i j hij
  have hb := Real.log_le_sub_one_of_pos hy
  refine ⟨mul_nonneg (mul_nonneg (hp i).le hq) (by linarith), ?_⟩
  constructor
  · intro h _ hqpos
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_pos (hp i) hqpos).ne'
    · by_contra hne
      have hne' : (p j / π j) / (p i / π i) ≠ 1 := by
        intro h1; exact hne ((div_eq_one_iff_eq (hx i).ne').mp h1)
      linarith [Real.log_lt_sub_one_of_pos hy hne']
  · intro h
    rcases hq.eq_or_lt with hq0 | hq0
    · rw [← hq0]; ring
    · rw [h hij hq0, div_self (hx i).ne']; simp

theorem relEntropyRate_nonpos (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p ≤ 0 := by
  rw [rate_eq_neg_slack Q π p hπ hstat hp, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (slack_nonneg Q π.prob p hπ hp i j).1

theorem relEntropyRate_eq_zero_iff (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p = 0 ↔
      ∀ i j, i ≠ j → 0 < Q.rate i j → p j / π.prob j = p i / π.prob i := by
  rw [rate_eq_neg_slack Q π p hπ hstat hp, neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (slack_nonneg Q π.prob p hπ hp i j).1]
  constructor
  · intro h i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      (slack_nonneg Q π.prob p hπ hp i j).1).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact (slack_nonneg Q π.prob p hπ hp i j).2.mp hi
  · intro h i _
    exact Finset.sum_eq_zero fun j _ => (slack_nonneg Q π.prob p hπ hp i j).2.mpr (h i j)

/-- A function constant across every allowed transition is constant on an irreducible chain. -/
private theorem const_of_irreducible (Q : QMatrix S) (hirr : Q.Irreducible) (x : S → ℝ)
    (hx : ∀ i j, i ≠ j → 0 < Q.rate i j → x j = x i) (s u : S) : x u = x s := by
  have : Nonempty S := ⟨s⟩
  -- `Q x = 0`
  have hQx : ∀ v, ∑ w, Q.rate v w * x w = 0 := by
    intro v
    have : ∀ w, Q.rate v w * x w = Q.rate v w * x v := by
      intro w
      by_cases hvw : v = w
      · rw [hvw]
      rcases (Q.rate_nonneg v w hvw).eq_or_lt with h0 | hpos
      · rw [← h0]; ring
      · rw [hx v w hvw hpos]
    simp_rw [this, ← Finset.sum_mul, Q.row_sum_zero, zero_mul]
  -- `P(t) x = x`
  have hPx : ∀ r t, ∑ w, Q.transitionProb t r w * x w = x r := by
    intro r
    have hd : ∀ t, HasDerivAt (fun t => ∑ w, Q.transitionProb t r w * x w) 0 t := by
      intro t
      have hsum := HasDerivAt.sum (u := Finset.univ) fun w _ =>
        (Q.kolmogorov_forward' r w t).mul_const (x w)
      convert hsum using 1
      · ext t; simp
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hQx, mul_zero, Finset.sum_const_zero]
    intro t
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    rw [hc]
    simp [Q.transitionProb_zero]
  -- maximum principle
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hall : ∀ w, x w = x m := by
    intro w
    obtain ⟨t, ht, hpos⟩ := hirr m w
    have hrow := Q.transitionProb_row_sum m t
    have hzero : ∑ v, Q.transitionProb t m v * (x m - x v) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul, hPx m t, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg
      (Q.transitionProb_nonneg m v ht.le) (sub_nonneg.mpr (hm v (Finset.mem_univ v)))).mp
      hzero w (Finset.mem_univ w)
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h hpos.ne'
    · linarith
  rw [hall u, hall s]

theorem relEntropyRate_eq_zero_iff_of_irreducible (Q : QMatrix S) (π : Distribution S)
    (p : S → ℝ) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hirr : Q.Irreducible)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    relEntropyRate Q π.prob p = 0 ↔ p = π.prob := by
  rw [relEntropyRate_eq_zero_iff Q π p hπ hstat hp]
  constructor
  · intro h
    by_cases hS : IsEmpty S
    · ext i; exact isEmptyElim i
    obtain ⟨s⟩ := not_isEmpty_iff.mp hS
    set c := p s / π.prob s
    have hc : ∀ u, p u = c * π.prob u := by
      intro u
      have := const_of_irreducible Q hirr (fun i => p i / π.prob i) h s u
      have hu := (div_eq_iff (hπ u).ne').mp this
      exact hu
    have hc1 : c = 1 := by
      have : ∑ u, p u = c * ∑ u, π.prob u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hc u
      rw [hsum, π.sum_one, mul_one] at this
      exact this.symm
    ext u; rw [hc u, hc1, one_mul]
  · rintro rfl i j _ _
    rw [div_self (hπ j).ne', div_self (hπ i).ne']

theorem relEntropy_antitoneOn (Q : QMatrix S) (π : Distribution S) (p : ℝ → S → ℝ)
    {D : Set ℝ} (hD : Convex ℝ D) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π)
    (hp : ∀ t ∈ D, ∀ i, 0 < p t i)
    (hfwd : ∀ t ∈ D, ∀ j, HasDerivAt (fun s => p s j) (∑ i, p t i * Q.rate i j) t) :
    AntitoneOn (fun t => relEntropy (p t) π.prob) D := by
  have hd : ∀ t ∈ D, HasDerivAt (fun s => relEntropy (p s) π.prob)
      (relEntropyRate Q π.prob (p t)) t :=
    fun t ht => hasDerivAt_relEntropy Q π p t hπ (hp t ht) (hfwd t ht)
  refine antitoneOn_of_deriv_nonpos hD (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_)
  rw [(hd t (interior_subset ht)).deriv]
  exact relEntropyRate_nonpos Q π (p t) hπ hstat (hp t (interior_subset ht))

theorem relEntropy_transitionProb_antitoneOn (Q : QMatrix S) (π : Distribution S)
    (p₀ : S → ℝ) (hπ : ∀ i, 0 < π.prob i) (hstat : Q.IsStationary π) (hp₀ : ∀ i, 0 < p₀ i) :
    AntitoneOn (fun t => relEntropy (fun u => ∑ s, p₀ s * Q.transitionProb t s u) π.prob)
      (Set.Ici 0) := by
  refine relEntropy_antitoneOn Q π (fun t u => ∑ s, p₀ s * Q.transitionProb t s u)
    (convex_Ici 0) hπ hstat ?_ ?_
  · intro t ht u
    have : Nonempty S := ⟨u⟩
    calc 0 < p₀ u * Q.transitionProb t u u :=
          mul_pos (hp₀ u) (Q.transitionProb_diag_pos u ht)
      _ ≤ ∑ s, p₀ s * Q.transitionProb t s u :=
          Finset.single_le_sum (f := fun s => p₀ s * Q.transitionProb t s u)
            (fun s _ => mul_nonneg (hp₀ s).le (Q.transitionProb_nonneg s u ht))
            (Finset.mem_univ u)
  · intro t _ j
    have hsum := HasDerivAt.sum (u := Finset.univ) fun s _ =>
      (Q.kolmogorov_forward' s j t).const_mul (p₀ s)
    convert hsum using 1
    · ext t; simp
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

theorem relEntropyRate_of_detailedBalance (Q : QMatrix S) (π : Distribution S) (p : S → ℝ)
    (hπ : ∀ i, 0 < π.prob i) (hdb : Q.DetailedBalance π) (hp : ∀ i, 0 < p i) :
    relEntropyRate Q π.prob p = -(1 / 2) * ∑ i, ∑ j, π.prob i * Q.rate i j *
      (p i / π.prob i - p j / π.prob j) *
      (Real.log (p i / π.prob i) - Real.log (p j / π.prob j)) := by
  set x := fun i => p i / π.prob i with hxdef
  have hx : ∀ i, 0 < x i := fun i => div_pos (hp i) (hπ i)
  have hdb' : ∀ i j, π.prob i * Q.rate i j = π.prob j * Q.rate j i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · exact hdb i j hij
  -- the rate as `A = Σ πᵢ qᵢⱼ xᵢ (log xⱼ − log xᵢ)`
  have hA : relEntropyRate Q π.prob p =
      ∑ i, ∑ j, π.prob i * Q.rate i j * (x i * (Real.log (x j) - Real.log (x i))) := by
    unfold relEntropyRate
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_div (hx j).ne' (hx i).ne']
    simp only [hxdef]
    field_simp [(hπ i).ne']
  -- swapping `i ↔ j` and detailed balance
  have hB : ∑ i, ∑ j, π.prob i * Q.rate i j * (x i * (Real.log (x j) - Real.log (x i))) =
      ∑ i, ∑ j, π.prob i * Q.rate i j * (x j * (Real.log (x i) - Real.log (x j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdb' j i]
  rw [hA]
  have key : ∀ i j, π.prob i * Q.rate i j * (x i - x j) * (Real.log (x i) - Real.log (x j)) =
      -(π.prob i * Q.rate i j * (x i * (Real.log (x j) - Real.log (x i))) +
        π.prob i * Q.rate i j * (x j * (Real.log (x i) - Real.log (x j)))) := by
    intro i j; ring
  rw [show (∑ i, ∑ j, π.prob i * Q.rate i j * (p i / π.prob i - p j / π.prob j) *
      (Real.log (p i / π.prob i) - Real.log (p j / π.prob j))) =
      ∑ i, ∑ j, π.prob i * Q.rate i j * (x i - x j) * (Real.log (x i) - Real.log (x j)) from rfl]
  simp_rw [key, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [← hB]
  ring

end Coelestis.StatMech
