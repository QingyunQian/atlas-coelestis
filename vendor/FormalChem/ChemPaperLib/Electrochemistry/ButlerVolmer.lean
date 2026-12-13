import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

namespace ChemPaperLib.Electrochemistry

noncomputable section

theorem hasDerivAt_real_exp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x :=
  Real.hasDerivAt_exp x

def bvForward (k0 alpha f eta : ℝ) := k0 * Real.exp (alpha * f * eta)

def bvReverse (k0 alpha f eta : ℝ) := k0 * Real.exp (-(1 - alpha) * f * eta)

theorem bvForward_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvForward k0 alpha f eta := mul_pos hk (Real.exp_pos _)

theorem bvReverse_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvReverse k0 alpha f eta := mul_pos hk (Real.exp_pos _)

theorem bv_ratio (kp km alpha f eta : ℝ) :
    bvForward kp alpha f eta / bvReverse km alpha f eta = (kp / km) * Real.exp (f * eta) := by
  unfold bvForward bvReverse
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

end
end ChemPaperLib.Electrochemistry
