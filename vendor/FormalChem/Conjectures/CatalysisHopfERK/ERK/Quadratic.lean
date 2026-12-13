import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace CatalysisHopfERK.ERK.Quadratic
noncomputable section

def score (K J E t : ℝ) := -J*t^2+(K+J+E)*t-K
def disc (K J E : ℝ) := (K+E-J)^2+4*J*E
def smallRoot (K J E : ℝ) := 2*K / (K+J+E+Real.sqrt (disc K J E))

theorem smallRoot_spec {K J E : ℝ} (hk : 0 ≤ K) (hj : 0 ≤ J) (he : 0 < E) :
    0 ≤ smallRoot K J E ∧ smallRoot K J E < 1 ∧
    score K J E (smallRoot K J E) = 0 ∧
    (∀ t, 0 < score K J E t → smallRoot K J E < t) := by
  let D := Real.sqrt (disc K J E)
  have hdisc : 0 ≤ disc K J E := by unfold disc; positivity
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have hd2 : D^2 = (K+E-J)^2+4*J*E := Real.sq_sqrt hdisc
  have hb : K+E-J ≤ D := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < K+E-J+D by linarith),mul_nonneg hj he.le]
  have hden : 0 < K+J+E+D := by linarith
  let t := smallRoot K J E
  have heq : t*(K+J+E+D) = 2*K := div_mul_cancel₀ _ hden.ne'
  have hder : 2*J*t = K+J+E-D := by
    apply (mul_right_cancel₀ hden.ne')
    linear_combination 2*J*heq+hd2
  have hzero : score K J E t = 0 := by
    unfold score
    linear_combination (heq - t*hder)/2
  refine ⟨div_nonneg (by positivity) hden.le, (div_lt_one hden).2 (by linarith), hzero, ?_⟩
  intro v hv
  by_contra! h
  have hfac : 0 ≤ K+J+E-J*(t+v) := by nlinarith [mul_nonneg hj (sub_nonneg.mpr h)]
  unfold score at hv hzero
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]

end
end CatalysisHopfERK.ERK.Quadratic
