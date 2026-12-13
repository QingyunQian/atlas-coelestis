import Coelestis.StatMech.MasterEquationHTheorem

/-!
# Tests for SM-11 · Discrete H-theorem for master equations

1. **The hypotheses can hold together** (the statements are not vacuous): the symmetric two-state
   chain with unit rates `0 ⇄ 1` has the uniform distribution `π = (½, ½)` as a strictly positive
   stationary distribution; it is irreducible and satisfies detailed balance.
2. **Known answers**: `D(π ‖ π) = 0`, and for `p = (⅔, ⅓)` the entropy-production rate is
   `⅔ log ½ + ⅓ log 2 = −⅓ log 2 < 0`.
-/

namespace Coelestis.StatMech.Test

open Ripple.CTMC

/-- Two states, unit rate in each direction. -/
noncomputable def Q2 : QMatrix (Fin 2) where
  rate i j := if i = j then -1 else 1
  rate_nonneg i j h := by simp [h]
  rate_diag i := by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_two]

/-- The uniform distribution on two states. -/
noncomputable def π2 : Distribution (Fin 2) where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by simp

theorem π2_pos : ∀ i, 0 < π2.prob i := fun _ => by simp [π2]

theorem π2_stationary : Q2.IsStationary π2 := by
  intro j; fin_cases j <;> simp [Q2, π2, Fin.sum_univ_two]

theorem Q2_irreducible : Q2.Irreducible :=
  Q2.irreducible_of_all_rates_pos fun s u h => by simp [Q2, h]

theorem Q2_detailedBalance : Q2.DetailedBalance π2 := by
  intro s t h; simp [Q2, π2, h, Ne.symm h]

/-- Test 1: the hypotheses of the SM-11 theorems are satisfiable together. -/
example : ∃ (Q : QMatrix (Fin 2)) (π : Distribution (Fin 2)),
    (∀ i, 0 < π.prob i) ∧ Q.IsStationary π ∧ Q.Irreducible ∧ Q.DetailedBalance π :=
  ⟨Q2, π2, π2_pos, π2_stationary, Q2_irreducible, Q2_detailedBalance⟩

/-- Test 2a: `D(π ‖ π) = 0`. -/
example : relEntropy π2.prob π2.prob = 0 := by
  simp [relEntropy, π2]

/-- Test 2b: for `p = (⅔, ⅓)` the rate is `−⅓ log 2`. -/
theorem rate_known : relEntropyRate Q2 π2.prob ![2 / 3, 1 / 3] = -(1 / 3) * Real.log 2 := by
  simp only [relEntropyRate, Fin.sum_univ_two, Q2, π2]
  norm_num
  rw [one_div, Real.log_inv]
  ring

/-- Test 2c: it is strictly negative, consistent with `relEntropyRate_nonpos`. -/
example : relEntropyRate Q2 π2.prob ![2 / 3, 1 / 3] < 0 := by
  rw [rate_known]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith

/-- Test 2d: the general theorem applies to this chain. -/
example : relEntropyRate Q2 π2.prob ![2 / 3, 1 / 3] ≤ 0 :=
  relEntropyRate_nonpos Q2 π2 _ π2_pos π2_stationary (fun i => by fin_cases i <;> norm_num)

end Coelestis.StatMech.Test
