import Coelestis.NuclearPhysics.ReactionThreshold

/-!
# Tests for NP-14 · Reaction Q-value and nonrelativistic threshold energy

Collinear kinematics, `V = ℝ`, in units where masses and energies are pure numbers.

1. **Known answer for `Q`**: masses `m_a = 2`, `m_A = 2`, `m_b = 1`, `m_B = 3` give `Q = 0`; and
   `m_a = 2`, `m_A = 2`, `m_b = 1`, `m_B = 2`, `c = 1` give `Q = 1`.
2. **Endothermic kinetic model at threshold (non-vacuity and known answer)**: `m_a = 2`, `m_b = 1`,
   `m_B = 3`, `Q = −1/2`. The exact threshold is `T_th = (1/2)·4/2 = 1`; with `m_A = 2` (masses
   equal on both sides) the textbook form gives `(1/2)(1 + 2/2) = 1` too. A projectile with
   `p_a = 2` has `T_a = 4/4 = 1 = T_th`, and the products `p_b = 1/2`, `p_B = 3/2` conserve
   momentum and energy (`1/8 + 3/8 = 1 − 1/2`): both move with velocity `1/2 = p_a/4`.
   Here `Q` is an independent kinetic-model input, not `qValue` of the rounded masses in test 1;
   equal kinetic mass sums with nonzero `Q` are an approximation, not exact rest-mass balance.
3. **Below threshold**: `p_a = 1` gives `T_a = 1/4 < 1`, so no product momenta exist.
4. **Exothermic reaction from rest (non-vacuity)**: `m_a = m_b = m_B = 1`, `Q = 1`, `p_a = 0`; the
   products `p_b = 1`, `p_B = −1` carry the released energy `1/2 + 1/2 = 1`.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics

/-- Known answer: equal total masses give `Q = 0`. -/
example : qValue 2 2 1 3 1 = 0 := by norm_num [qValue]

/-- Known answer: a mass loss of `1` (with `c = 1`) gives `Q = 1`. -/
example : qValue 2 2 1 2 1 = 1 := by norm_num [qValue]

/-- Known answer: exact threshold `T_th = 1`. -/
example : thresholdEnergy 2 1 3 (-1 / 2) = 1 := by norm_num [thresholdEnergy]

/-- Known answer: the textbook form `−Q(1 + m_a/m_A)` with `m_A = 2` also gives `1`. -/
example : thresholdEnergy 2 1 3 (-1 / 2) = 1 := by
  rw [thresholdEnergy_of_mass_conservation (mA := 2) (by norm_num) (by norm_num)]; norm_num

/-- Projectile kinetic energy at `p_a = 2`, `m_a = 2`. -/
theorem kineticEnergy_two : kineticEnergy 2 (2 : ℝ) = 1 := by norm_num [kineticEnergy]

/-- Non-vacuity at threshold: an explicit solution with both products at velocity `1/2`. -/
theorem threshold_solution : IsReactionSolution 2 1 3 (-1 / 2) (2 : ℝ) (1 / 2) (3 / 2) := by
  refine ⟨by norm_num, ?_⟩
  norm_num [kineticEnergy, abs_of_pos]

/-- The threshold theorem returns the known common velocity `1/2`. -/
example : (1 : ℝ)⁻¹ • (1 / 2 : ℝ) = (1 + 3 : ℝ)⁻¹ • (2 : ℝ) ∧
    (3 : ℝ)⁻¹ • (3 / 2 : ℝ) = (1 + 3 : ℝ)⁻¹ • (2 : ℝ) :=
  velocity_at_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) threshold_solution
    (by rw [kineticEnergy_two]; norm_num [thresholdEnergy])

/-- Below threshold (`T_a = 1/4 < 1`) no momentum- and energy-conserving products exist. -/
example : ¬ ∃ pb pB : ℝ, IsReactionSolution 2 1 3 (-1 / 2) (1 : ℝ) pb pB := by
  rw [reaction_solution_exists_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [kineticEnergy, thresholdEnergy]

/-- Non-vacuity of the exothermic case: a solution from a projectile at rest. -/
example : IsReactionSolution 1 1 1 1 (0 : ℝ) 1 (-1) := by
  refine ⟨by norm_num, ?_⟩
  norm_num [kineticEnergy]

/-- The exothermic theorem applies to the same data. -/
example : ∃ pb pB : ℝ, IsReactionSolution 1 1 1 1 (0 : ℝ) pb pB :=
  exothermic_solution_exists (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 0

end Coelestis.NuclearPhysics.Test
