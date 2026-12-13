import Coelestis.PhaseTransformations.BallJames
import Mathlib.Algebra.Order.Star.Real

/-! An explicit compatible nonidentity stretch with one contracting and one expanding axis. -/

set_option autoImplicit false

namespace CoelestisTest.PhaseTransformations

open Matrix
open Coelestis.PhaseTransformations

private noncomputable def stretch : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 1, 1 / 2]

private lemma stretch_posDef : stretch.PosDef := by
  apply posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private lemma stretch_ne_one : stretch ≠ 1 := by
  intro heq
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) heq
  norm_num [stretch] at h

private noncomputable def rotation : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 / 5, 0, -3 / 5; 0, 1, 0; 3 / 5, 0, 4 / 5]

private lemma rotation_mem : rotation ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', det_fin_three]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_three, one_apply]
  · norm_num [rotation]

private lemma explicit_connection :
    rotation * stretch - 1 = vecMulVec ![3 / 5, 0, 6 / 5] ![1, 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, stretch, Matrix.mul_diagonal, vecMul_diagonal, one_apply, vecMulVec]

example : stretch.PosDef ∧ stretch ≠ 1 := ⟨stretch_posDef, stretch_ne_one⟩

example : stretch_posDef.isHermitian.eigenvalues₀ 1 = 1 :=
  (ballJames_compatibility_iff stretch stretch_posDef stretch_ne_one).mp
    ⟨rotation, rotation_mem, _, _, explicit_connection, by
      intro hZero
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hZero
      norm_num [vecMulVec] at h⟩

end CoelestisTest.PhaseTransformations
