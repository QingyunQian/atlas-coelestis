import Coelestis.Microstructure.HerringBalance

/-!
# Tests for MK-05 · Herring triple-junction balance

1. **The hypotheses can hold together** (the statements are not vacuous): the explicit
   3-4-5 configuration `γ = (5, 3, 4)`, `t₁ = (−3/5, −4/5)`, `t₂ = (1, 0)`, `t₃ = (0, 1)` consists of
   unit vectors in balance, and equal tensions `γ = (1, 1, 1)` are realised by some balanced
   configuration.
2. **Known answers**: equal tensions give 120° (`2π/3`) angles; in the 3-4-5 case the angle
   opposite the largest tension is a right angle, and Lami's common ratio is `5`.
-/

namespace Coelestis.Microstructure.Test

open InnerProductGeometry Real

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The 3-4-5 configuration. -/
noncomputable def t₁ : E² := !₂[-3 / 5, -4 / 5]
noncomputable def t₂ : E² := !₂[1, 0]
noncomputable def t₃ : E² := !₂[0, 1]

theorem norm_t₁ : ‖t₁‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [t₁, Fin.sum_univ_two]; norm_num

theorem norm_t₂ : ‖t₂‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [t₂, Fin.sum_univ_two]

theorem norm_t₃ : ‖t₃‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [t₃, Fin.sum_univ_two]

theorem balance_345 : (5 : ℝ) • t₁ + (3 : ℝ) • t₂ + (4 : ℝ) • t₃ = 0 := by
  ext i; fin_cases i <;> simp [t₁, t₂, t₃] <;> norm_num

/-- Test 1a: the hypotheses of `herring_lami` hold for the 3-4-5 configuration. -/
theorem nondeg_345 : 0 < sin (angle t₂ t₃) :=
  (sin_dihedral_pos_iff 5 3 4 t₁ t₂ t₃ (by norm_num) (by norm_num) (by norm_num) norm_t₁ norm_t₂
    norm_t₃ balance_345).2 ⟨by norm_num, by norm_num, by norm_num⟩

/-- Test 1b: equal tensions are realised by a balanced, non-degenerate configuration. -/
example : ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧
    (1 : ℝ) • t₁ + (1 : ℝ) • t₂ + (1 : ℝ) • t₃ = 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hbal, -⟩ :=
    exists_balanced_of_triangle 1 1 1 one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨a, b, c, ha, hb, hc, hbal⟩

/-- Test 2a: the 3-4-5 case has a right angle opposite the tension 5. -/
theorem right_angle_345 : angle t₂ t₃ = π / 2 := by
  have h := cos_dihedral_eq_of_balance 5 3 4 t₁ t₂ t₃ (by norm_num) (by norm_num) norm_t₁ norm_t₂
    norm_t₃ balance_345
  norm_num at h
  exact InnerProductGeometry.cos_eq_zero_iff_angle_eq_pi_div_two.1 h

/-- Test 2b: Lami's common ratio in the 3-4-5 case is `5` (`sin θ₁ = 1`). -/
example : (5 : ℝ) / sin (angle t₂ t₃) = 5 := by
  rw [right_angle_345, sin_pi_div_two, div_one]

/-- Test 2c: equal tensions meet at 120°, using the configuration of test 1b. -/
example : ∃ t₁ t₂ t₃ : E², angle t₂ t₃ = 2 * π / 3 ∧ angle t₃ t₁ = 2 * π / 3 ∧
    angle t₁ t₂ = 2 * π / 3 := by
  obtain ⟨a, b, c, ha, hb, hc, hbal, -⟩ :=
    exists_balanced_of_triangle 1 1 1 one_pos one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨a, b, c, isotropic_junction_angles 1 a b c one_pos ha hb hc hbal⟩

/-- Test 2d: tension 3 is beyond the wetting limit of tensions 1 and 1. -/
example : ¬ ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧
    (3 : ℝ) • t₁ + (1 : ℝ) • t₂ + (1 : ℝ) • t₃ = 0 :=
  not_balanced_of_wetting 3 1 1 (by norm_num) one_pos one_pos (by norm_num)

end Coelestis.Microstructure.Test
