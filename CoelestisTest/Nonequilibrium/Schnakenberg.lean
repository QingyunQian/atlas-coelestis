import Coelestis.Nonequilibrium.Schnakenberg

/-!
# Tests for NE-14 · Schnakenberg entropy production

1. **The hypotheses can hold together**: two states with rates `k₀₁ = 2`, `k₁₀ = 1` and uniform
   positive weights `(1, 1)` satisfy nonnegativity, microscopic reversibility and positivity.
2. **Known answer**: for those rates `σ = ½[(2 − 1) log 2 + (1 − 2) log ½] = log 2 > 0`, and the
   weights are not in detailed balance. The normalized distribution `(1/2, 1/2)` gives `log 2 / 2`.
3. **Known answer**: the stationary distribution `p = (1/3, 2/3)` of the same rates is in detailed
   balance, so `σ = 0`.
-/

namespace Coelestis.Nonequilibrium.Test

/-- Two states, rate `2` from `0` to `1` and rate `1` back; no self-transitions. -/
def k₂ : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![1, 0]]

theorem k₂_nonneg : ∀ i j, 0 ≤ k₂ i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [k₂]

theorem k₂_rev : ∀ i j, k₂ i j = 0 ↔ k₂ j i = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [k₂]

/-- Test 1: the hypotheses of `entropyProduction_nonneg` hold together. -/
example : (∀ i j, 0 ≤ k₂ i j) ∧ (∀ i j, k₂ i j = 0 ↔ k₂ j i = 0) ∧
    ∀ i, (0 : ℝ) < (fun _ : Fin 2 => 1) i :=
  ⟨k₂_nonneg, k₂_rev, fun _ => one_pos⟩

/-- Test 2: uniform weights `(1, 1)` have entropy production `log 2`. -/
theorem uniform_entropyProduction : entropyProduction k₂ (fun _ => 1) = Real.log 2 := by
  simp [entropyProduction, Fin.sum_univ_two, k₂, Real.log_inv]
  ring

/-- The normalized uniform probability distribution gives half that value. -/
example : entropyProduction k₂ (fun _ => (1 : ℝ) / 2) = Real.log 2 / 2 := by
  simp [entropyProduction, Fin.sum_univ_two, k₂, Real.log_inv]
  ring

example : 0 < entropyProduction k₂ (fun _ => 1) := by
  rw [uniform_entropyProduction]; exact Real.log_pos one_lt_two

/-- Test 2 checked against the theorem: positive entropy production means no detailed balance. -/
example : ¬ ∀ i j, (fun _ : Fin 2 => (1 : ℝ)) i * k₂ i j = (fun _ : Fin 2 => (1 : ℝ)) j * k₂ j i := by
  rw [← entropyProduction_eq_zero_iff k₂ _ k₂_nonneg k₂_rev fun _ => one_pos,
    uniform_entropyProduction]
  exact (Real.log_pos one_lt_two).ne'

/-- Test 3: the stationary distribution `(1/3, 2/3)` is in detailed balance, so `σ = 0`. -/
example : entropyProduction k₂ ![1 / 3, 2 / 3] = 0 := by
  have hp : ∀ i, (0 : ℝ) < ![1 / 3, 2 / 3] i := by intro i; fin_cases i <;> norm_num
  rw [entropyProduction_eq_zero_iff k₂ _ k₂_nonneg k₂_rev hp]
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [k₂]

end Coelestis.Nonequilibrium.Test
