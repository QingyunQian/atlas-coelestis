import Coelestis.Surface.LangmuirHinshelwood
import ChemPaperLib.SurfaceAndCatalysis.CompetitiveLangmuir

/-!
# Tests for SF-06 · Langmuir–Hinshelwood and Eley–Rideal rate laws

1. **The hypotheses can hold together**: `k = K_A = K_B = p_A = p_B = 1` are all positive, and
   `p_A = 1` differs from the optimum `(1 + K_B p_B)/K_A = 2`.
2. **Known answer**: with all parameters `1`, `θ_A = θ_B = 1/3`, `r_LH = 1/9` and `r_ER = 1/2`.
3. **Known answer**: at the optimum `p_A = 2` the LH rate is
   `2/16 = 1/8 = k K_B p_B/(4(1 + K_B p_B))`, larger than `1/9`.
4. **Agreement with SF-02**: the coverages here are FormalChem's `coverage1` and `coverage2`
   (`FormalChem:M4-W3-CompetitiveLangmuir`).
-/

namespace Coelestis.Surface.Test

open Coelestis.Surface

/-- Test 1: the hypotheses of `lhRate_lt_optimum` hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
    (1 : ℝ) ≠ (1 + 1 * 1) / 1 := by
  norm_num

/-- Test 1 applied: at `p_A = 1` the LH rate is strictly below its optimum. -/
example : lhRate 1 1 1 1 1 < lhRate 1 1 1 ((1 + 1 * 1) / 1) 1 :=
  lhRate_lt_optimum 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos (by norm_num)

/-- Test 2: coverages and rates with every parameter equal to `1`. -/
example : coverageA 1 1 1 1 = 1 / 3 ∧ coverageB 1 1 1 1 = 1 / 3 := by
  norm_num [coverageA, coverageB]

example : lhRate 1 1 1 1 1 = 1 / 9 := by
  norm_num [lhRate, coverageA, coverageB]

example : erRate 1 1 1 1 = 1 / 2 := by
  norm_num [erRate, erCoverage]

/-- Test 3: the optimum value at `p_A = 2`, both from the definition and from the theorem. -/
example : lhRate 1 1 1 2 1 = 1 / 8 := by
  norm_num [lhRate, coverageA, coverageB]

example : lhRate 1 1 1 ((1 + 1 * 1) / 1) 1 = 1 * 1 * 1 / (4 * (1 + 1 * 1)) :=
  lhRate_optimum_value 1 1 1 1 one_pos one_pos one_pos

/-- Test 3: the closed-form LH rate law reproduces the definition at `K_A = 2, K_B = 3,
p_A = 1, p_B = 1, k = 6`: `6·2·3/(1 + 2 + 3)² = 1`. -/
example : lhRate 6 2 3 1 1 = 1 := by
  rw [lhRate_eq 6 2 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Test 4: the coverages agree with FormalChem's SF-02 competitive Langmuir coverages. -/
example (KA KB pA pB : ℝ) :
    coverageA KA KB pA pB =
      ChemPaperLib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1 KA KB pA pB ∧
    coverageB KA KB pA pB =
      ChemPaperLib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2 KA KB pA pB :=
  ⟨rfl, rfl⟩

end Coelestis.Surface.Test
