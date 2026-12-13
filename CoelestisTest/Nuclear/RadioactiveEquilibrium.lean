import Coelestis.Nuclear.RadioactiveEquilibrium

/-!
# NR-03 · Radioactive equilibrium tests

Known answers for the chain with `λ₁ = 1`, `λ₂ = 2`, `N₁(0) = 1` (transient regime):
`N₂(t) = e^{−t} − e^{−2t}`, `t_max = ln 2`, the daughter population at `t_max` is `1/4`, and the
two activities are both `1/2` there, so the exact activity-ratio formula gives `1`.
For `λ₁ = 2`, `λ₂ = 1` (no equilibrium) the daughter's asymptotic activity amplitude is
`N₁(0) · 2 · 1 / (2 − 1) = 2 N₁(0)`. The witnesses show the hypotheses of every regime can hold.
-/

namespace Coelestis.Nuclear.Test

open Filter Topology
open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Non-vacuity: transient/secular regime `0 < λ₁ < λ₂`, `N₁(0) > 0`. -/
example : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 := by norm_num

/-- Non-vacuity: no-equilibrium regime `0 < λ₂ < λ₁`. -/
example : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 := by norm_num

/-- Explicit daughter population for `λ₁ = 1`, `λ₂ = 2`, `N₁(0) = 1`. -/
theorem daughter_one_two (t : ℝ) :
    batemanN2 1 2 1 0 t = Real.exp (-t) - Real.exp (-2 * t) := by
  simp [batemanN2]; norm_num

/-- `t_max = ln 2` for `λ₁ = 1`, `λ₂ = 2`. -/
theorem tmax_one_two : Real.log (2 / 1) / (2 - 1) = Real.log 2 := by norm_num

/-- Known answer: the daughter population at `t_max = ln 2` is `1/4`. -/
theorem daughter_at_peak_one_two : batemanN2 1 2 1 0 (Real.log 2) = 1 / 4 := by
  rw [daughter_one_two]
  have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(2 * Real.log 2) by ring, Real.exp_neg, ← Real.log_rpow (by norm_num),
      Real.exp_log (by norm_num)]; norm_num
  rw [h1, h2]; norm_num

/-- Known answer via the theorem: both activities equal `1/2` at `t_max`. -/
example : 2 * batemanN2 1 2 1 0 (Real.log 2) = 1 / 2 ∧
    1 * batemanN1 1 1 (Real.log 2) = 1 / 2 := by
  have h := daughterActivity_eq_parentActivity_at_peak (l1 := 1) (l2 := 2) one_pos two_pos
    (by norm_num) 1
  rw [tmax_one_two] at h
  refine ⟨by rw [daughter_at_peak_one_two]; norm_num, ?_⟩
  rw [← h, daughter_at_peak_one_two]; norm_num

/-- Known answer via the exact ratio: `A₂/A₁ = 1` at `t = ln 2`. -/
example : 2 * batemanN2 1 2 1 0 (Real.log 2) / (1 * batemanN1 1 1 (Real.log 2)) = 1 := by
  rw [activityRatio_eq one_ne_zero (by norm_num) one_ne_zero]
  rw [show -((2 : ℝ) - 1) * Real.log 2 = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-- The peak is strict: at `t = 0` the daughter activity is below its value at `ln 2`. -/
example : 2 * batemanN2 1 2 1 0 0 < 2 * batemanN2 1 2 1 0 (Real.log 2) := by
  have h := daughterActivity_lt_peak (l1 := 1) (l2 := 2) (N10 := 1) one_pos two_pos (by norm_num)
    one_pos (t := 0) (by rw [tmax_one_two]; exact (Real.log_pos (by norm_num)).ne)
  rwa [tmax_one_two] at h

/-- Secular bound at `t = 0` with `λ₁ = 1`, `λ₂ = 2`: `|A₂/A₁ − 1| ≤ 1 + 2`. -/
example : |2 * batemanN2 1 2 1 0 0 / (1 * batemanN1 1 1 0) - 1| ≤ 3 := by
  have h := abs_activityRatio_sub_one_le (l1 := 1) (l2 := 2) (N10 := 1) one_pos (by norm_num)
    one_ne_zero 0
  norm_num at h ⊢
  linarith

/-- No equilibrium with `λ₁ = 2`, `λ₂ = 1`: `A₂(t) e^{t} → 2 N₁(0)`. -/
example (N10 : ℝ) :
    Tendsto (fun t => 1 * batemanN2 2 1 N10 0 t * Real.exp (1 * t)) atTop (𝓝 (2 * N10)) := by
  have h := tendsto_daughterActivity_mul_exp_of_gt (l1 := 2) (l2 := 1) (by norm_num) N10
  convert h using 2; ring

/-- Transient equilibrium instance: eventually `A₁ < A₂` for `λ₁ = 1`, `λ₂ = 2`. -/
example : ∀ᶠ t in atTop, 1 * batemanN1 1 1 t < 2 * batemanN2 1 2 1 0 t :=
  eventually_parentActivity_lt_daughterActivity one_pos (by norm_num) one_pos

end Coelestis.Nuclear.Test
