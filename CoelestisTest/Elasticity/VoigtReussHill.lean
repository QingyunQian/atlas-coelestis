import Coelestis.Elasticity.VoigtReussHill
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# EA-04 · Voigt–Reuss–Hill checks

Two equally weighted grains have stiffness matrices I and 4I. All hypotheses hold and
the exact Reuss, Hill, and Voigt matrices are (8/5)I, (41/20)I, and (5/2)I.
-/

namespace Coelestis.Elasticity.Test

open Matrix
open scoped BigOperators MatrixOrder

private noncomputable def weights (_ : Fin 2) : ℝ := 1 / 2

private noncomputable def stiffnesses (i : Fin 2) : Matrix (Fin 6) (Fin 6) ℝ :=
  if i = 0 then 1 else (4 : ℝ) • 1

example : reussStiffness weights stiffnesses ≤ hillStiffness weights stiffnesses ∧
    hillStiffness weights stiffnesses ≤ voigtStiffness weights stiffnesses := by
  apply reuss_le_hill_le_voigt
  · intro i
    norm_num [weights]
  · norm_num [weights, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · exact Matrix.PosDef.one
    · exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)

private theorem inv_scaled_identity (a : ℝ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ = a⁻¹ • 1 := by
  let := invertibleOfNonzero ha
  rw [Matrix.inv_smul (A := (1 : Matrix (Fin 6) (Fin 6) ℝ)) a (by simp), invOf_eq_inv]
  simp

private theorem voigt_known :
    voigtStiffness weights stiffnesses = (5 / 2 : ℝ) • 1 := by
  norm_num [voigtStiffness, weights, stiffnesses, Fin.sum_univ_two]
  module

private theorem reuss_known :
    reussStiffness weights stiffnesses = (8 / 5 : ℝ) • 1 := by
  norm_num [reussStiffness, weights, stiffnesses, Fin.sum_univ_two,
    inv_scaled_identity (4 : ℝ) (by norm_num)]
  have h : (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) +
      (1 / 2 : ℝ) • ((1 / 4 : ℝ) • 1) = (5 / 8 : ℝ) • 1 := by module
  rw [h, inv_scaled_identity _ (by norm_num)]
  norm_num

example : hillStiffness weights stiffnesses = (41 / 20 : ℝ) • 1 := by
  rw [hillStiffness, reuss_known, voigt_known]
  module

/-- Known-answer projections check the scalar conventions independently of the ordering theorems. -/
example : planeShearStiffness (reussStiffness weights stiffnesses) 0 = 8 / 5 ∧
    planeShearStiffness (voigtStiffness weights stiffnesses) 0 = 5 / 2 := by
  rw [reuss_known, voigt_known]
  norm_num [planeShearStiffness]

example : volumetricStiffness (reussStiffness weights stiffnesses) = 8 / 15 ∧
    volumetricStiffness (voigtStiffness weights stiffnesses) = 5 / 6 := by
  rw [reuss_known, voigt_known]
  norm_num [volumetricStiffness, dotProduct, mulVec, Fin.sum_univ_succ]

end Coelestis.Elasticity.Test
