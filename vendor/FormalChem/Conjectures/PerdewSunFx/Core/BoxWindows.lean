import Conjectures.PerdewSunFx.Core.RadialKnots

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Certificate
open MeasureTheory Set
open scoped Interval
noncomputable section

def si (x : ℝ) := sincPrim 1 x

theorem rescale_si (k x : ℝ) (hk : 0 < k) : k * sincPrim k x = si (k*x) := by
  unfold sincPrim si
  simp only [sincPrim, one_mul]
  rw [intervalIntegral.integral_comp_mul_left Real.sinc hk.ne']
  simp [smul_eq_mul, hk.ne']

theorem weighted_window_eq {k c a b : ℝ} (hk : 0 < k) (hba : b ≤ a) :
    k * windowDelta c k a b = if a < b / c then si (k*(b/c)) - si (k*a) else 0 := by
  rw [windowDelta_eq_sincPrim, max_eq_left hba, min_eq_right hba]
  split_ifs <;> simp only [mul_sub, rescale_si _ _ hk, mul_zero]

def leftThird (a : ℝ) := -(39/100)*si (33/4*a)
def rightThird (b : ℝ) := (39/100)*si (99/4*b)
def leftAll (a : ℝ) := leftThird a - (11/25)*si (39/4*a) - (17/50)*si (16*a)
def rightAll (b : ℝ) := rightThird b + (11/25)*si (39/2*b) + (17/50)*si (32*b)

theorem correction_sectors {a b : ℝ} (hab : b ≤ a) (hb : 0 < b) :
    correction a b =
      if a < 2*b then leftAll a + rightAll b
      else if a < 3*b then leftThird a + rightThird b else 0 := by
  unfold correction
  simp [Fin.sum_univ_succ, weights, windows, frequencies, Matrix.cons_val_fin_one]
  have e (k c w : ℝ) (hk : 0 < k) : (w*k)*windowDelta c k a b =
      w * (if a < b/c then si (k*(b/c))-si (k*a) else 0) := by
    rw [mul_assoc, weighted_window_eq hk hab]
  have h₁ := e (39/4) (1/2) (11/25) (by norm_num)
  have h₂ := e 16 (1/2) (17/50) (by norm_num)
  have h₃ := e (33/4) (1/3) (39/100) (by norm_num)
  norm_num at h₁ h₂ h₃
  unfold leftAll rightAll leftThird rightThird
  split_ifs with h2 h3
  · have h3 : a < 3*b := by linarith
    simp [show a < b*2 by linarith, show a < b*3 by linarith] at *
    linear_combination (norm := ring_nf) h₁ + h₂ + h₃
  · simp [show ¬a < b*2 by linarith, show a < b*3 by linarith] at *
    rw [h₁,h₂]
    linear_combination (norm := ring_nf) h₃
  · simp [show ¬a < b*2 by linarith, show ¬a < b*3 by linarith] at *
    simp [h₁,h₂,h₃]

theorem window_le_tail {a b c k : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : b ≤ a) :
    windowDelta c k a b ≤ 2 / (k^2*a) := by
  unfold windowDelta
  rw [max_eq_left hab, min_eq_right hab]
  split_ifs with h
  · exact (le_abs_self _).trans (sincPrim_tail_bound hk ha h.le)
  · positivity

theorem correction_le_tail {a b : ℝ} (ha : 0 < a) (hba : b ≤ a) :
    correction a b ≤ (7801/34320) / a := by
  unfold correction
  simp [Fin.sum_univ_succ, weights, windows, frequencies, Matrix.cons_val_fin_one]
  calc
    _ ≤ 429/100 * (2/((39/4)^2*a)) +
        (136/25 * (2/(16^2*a)) + 1287/400 * (2/((33/4)^2*a))) := by
      gcongr <;> exact window_le_tail (by norm_num) ha hba
    _ = _ := by ring

theorem envelope_outside {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : 2 ≤ a) :
    a^3*b^3*(1-a-b+correction a b) ≤ radial a + radial b := by
  have hp := correction_le_tail (hb.trans_le hab) hab
  have ht : (7801/34320 : ℝ) / a ≤ 1 := (div_le_iff₀ (hb.trans_le hab)).2 (by linarith)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
    (add_nonneg (radial_nonneg _) (radial_nonneg _))

end
end PerdewSunFx.Certificate
