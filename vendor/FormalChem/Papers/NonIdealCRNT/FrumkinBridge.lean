import Papers.NonIdealCRNT.Defs
import Papers.FrumkinMultistationarity.Defs
import Papers.FrumkinMultistationarity.Monostability
import Mathlib.Tactic.NormNum

namespace Papers.NonIdealCRNT.FrumkinBridge

open Papers.FrumkinMultistationarity Papers.FrumkinMultistationarity.Monostability

open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

/-- A positive semidefinite coupling matrix satisfies the Frumkin monostability
criterion. The converse fails for `twoIntermG 1`, which satisfies the threshold but
has a negative first diagonal entry. For `a > 4` the model admits a bistable window
with three equilibria (two stable nodes and one saddle). -/
theorem frumkinMonostableMatrix_of_psd (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v)) :
    FrumkinMonostableMatrix G := by
  intro v
  have h1 : 0 ≤ v ⬝ᵥ (G *ᵥ v) := hG v
  have h2 : 0 ≤ (frumkinL1 v) ^ 2 := sq_nonneg _
  linarith

open ChemPaperLib.SurfaceAndCatalysis

theorem curvature_twoInterm_dir (a : ℝ) :
    curvature (twoIntermG a) ![1/2, 1/4] ![2, -1] = 16 - 4 * a := by
  norm_num [curvature, Fintype.sum_option, liftDir, withVacancy, vacancy,
    Fin.sum_univ_two, twoIntermG, dotProduct, Matrix.mulVec]
  ring

theorem curvature_twoInterm_dir_neg_iff (a : ℝ) :
    curvature (twoIntermG a) ![1/2, 1/4] ![2, -1] < 0 ↔ 4 < a := by
  rw [curvature_twoInterm_dir]
  constructor <;> intro h <;> linarith

end
end Papers.NonIdealCRNT.FrumkinBridge
