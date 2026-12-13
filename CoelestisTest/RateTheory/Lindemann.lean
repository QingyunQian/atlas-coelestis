import Coelestis.RateTheory.Lindemann

/-!
# RT-04 · Lindemann–Hinshelwood mechanism tests

With `k₁ = 2`, `k₋₁ = 1`, `k₂ = 3`, `[M] = 3` and `[A] = 1` all hypotheses hold together.
Known answers: the steady-state `[A*]` is `2·1·3/(1·3+3) = 1`, and the net production rate
of `A*` vanishes there (`6 − 3 − 3 = 0`); `k_uni = 2·3·3/6 = 3`, `k_∞ = 6`, and the fall-off
form reads `1/3 = 1/6 + 1/6`. The main theorems are then applied to these numbers.
-/

namespace Coelestis.RateTheory.Test

open Filter Topology Set

/-- The hypotheses are jointly satisfiable. -/
example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 3 := by norm_num

example : steadyActivated 2 1 3 1 3 = 1 := by norm_num [steadyActivated]

example : activatedNetRate 2 1 3 1 3 1 = 0 := by norm_num [activatedNetRate]

example : kUni 2 1 3 3 = 3 := by norm_num [kUni]

example : kInf 2 1 3 = 6 := by norm_num [kInf]

example : 1 / kUni 2 1 3 3 = 1 / 6 + 1 / 6 := by norm_num [kUni]

/-- The uniqueness theorem recovers the computed steady state. -/
example : activatedNetRate 2 1 3 1 3 1 = 0 ↔ (1 : ℝ) = steadyActivated 2 1 3 1 3 :=
  activatedNetRate_eq_zero_iff 2 1 3 1 3 1 (by norm_num) (by norm_num) (by norm_num)

/-- The fall-off theorem at the test point agrees with the hand computation. -/
example : 1 / kUni 2 1 3 3 = 1 / kInf 2 1 3 + 1 / (2 * 3) :=
  inv_kUni 2 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (kUni 2 1 3) atTop (𝓝 6) := by
  have h := kUni_tendsto_atTop 2 1 3 (by norm_num) (by norm_num)
  norm_num [kInf] at h
  exact h

example : Tendsto (fun M => kUni 2 1 3 M / M) (𝓝[>] 0) (𝓝 2) :=
  kUni_div_tendsto_zero 2 1 3 (by norm_num) (by norm_num)

example : kUni 2 1 3 1 < kUni 2 1 3 3 :=
  kUni_strictMonoOn 2 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (3 : ℝ) ∈ Ioi 0) (by norm_num)

end Coelestis.RateTheory.Test
