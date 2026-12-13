import Coelestis.Elasticity.GriffithCriterion

/-!
# Tests for EA-06 · Griffith criterion

Units chosen so that `γ = 1`, `E = π`, `σ = 1`; then `U(a) = 4a − a²`.

1. **The hypotheses can hold together**: `E = π > 0`, `σ = 1 > 0`, `a = 3 > 0`, and `ν = 1/2`
   satisfies `ν² < 1`.
2. **Known answer**: `a_c = 2`, the energy barrier `U(2) = 4`, `G(a = 2) = 2 = 2γ`, and the
   fracture stress of the critical crack is `σ_f(2) = 1 = σ`.
3. **Known answer**: at `a = 3 > a_c`, `dU/da = −2 < 0`, and the Griffith criterion then gives
   `σ_f(3) < 1`.
4. **Known answer**: plane strain with `E = 1`, `ν = 1/2` gives `E' = 4/3`.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Real

theorem hyp_witness : 0 < π ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (1 / 2 : ℝ) ^ 2 < 1 :=
  ⟨pi_pos, one_pos, by norm_num, by norm_num⟩

theorem criticalHalfLength_example : criticalHalfLength 1 π 1 = 2 := by
  unfold criticalHalfLength; field_simp

theorem griffithEnergy_example (a : ℝ) : griffithEnergy 1 π 1 a = 4 * a - a ^ 2 := by
  unfold griffithEnergy; field_simp

theorem energy_barrier_example : griffithEnergy 1 π 1 2 = 4 := by
  rw [griffithEnergy_example]; norm_num

theorem energyReleaseRate_example : energyReleaseRate π 1 2 = 2 * 1 := by
  unfold energyReleaseRate; field_simp

theorem fractureStress_example : fractureStress 1 π 2 = 1 := by
  have h := fractureStress_criticalHalfLength (γ := 1) (E := π) (σ := 1) one_pos pi_pos one_pos
  rwa [criticalHalfLength_example] at h

theorem deriv_example : deriv (griffithEnergy 1 π 1) 3 = -2 := by
  rw [deriv_griffithEnergy]; unfold energyReleaseRate; field_simp; norm_num

theorem fractureStress_three_lt_one : fractureStress 1 π 3 < 1 :=
  ((griffith_criterion pi_pos one_pos (by norm_num : (0 : ℝ) < 3)).2.1).1
    (by rw [deriv_example]; norm_num)

theorem planeStrainModulus_example : planeStrainModulus 1 (1 / 2) = 4 / 3 := by
  unfold planeStrainModulus; norm_num

end Coelestis.Elasticity.Test
