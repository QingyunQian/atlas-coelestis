import Coelestis.DefectsDiffusion.Vineyard
import Mathlib.Algebra.Order.Star.Real

/-! Non-vacuity and known-answer tests for the finite-dimensional Vineyard model (DD-14). -/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Matrix

private def minimumHessian : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![4, 9]

private def stableSaddleHessian : Matrix (Fin 1) (Fin 1) ℝ :=
  diagonal ![4]

private theorem minimumHessian_posDef : minimumHessian.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem stableSaddleHessian_posDef : stableSaddleHessian.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i
  norm_num

-- The curvatures 4 and 9 at the minimum, and 4 at the saddle, give a prefactor 3/(2π).
example :
    harmonicTSTRate minimumHessian_posDef.isHermitian stableSaddleHessian_posDef.isHermitian 1 2 =
      (3 / (2 * Real.pi)) * Real.exp (-2) := by
  rw [vineyardRate_eq_determinantRatio minimumHessian_posDef stableSaddleHessian_posDef 1 2
    (by norm_num)]
  simp [minimumHessian, stableSaddleHessian, det_diagonal, Fin.prod_univ_two,
    Real.sqrt_eq_iff_mul_self_eq]
  norm_num

-- At inverse thermal energy 1 and curvature 4, the unnormalized one-mode weight is π.
example : harmonicModeWeight 1 4 = Real.pi := by
  rw [harmonicModeWeight_eq 1 4 (by norm_num) (by norm_num)]
  have hfour : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [hfour]
  have hpi := Real.pi_pos
  field_simp

end Coelestis.DefectsDiffusion
