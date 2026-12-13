import Conjectures.ZZUnimodality.ShiftedUnimodality.RootedTreeHardCore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum

namespace ZZUnimodalityProof
noncomputable section

abbrev c : ℝ := 7/10
abbrev h : ℝ := 4/5
def B (A t : ℝ) := A - 1/(1+t) - c*(1-h)^2
def ell (x : ℝ) := -Real.log (1-x)

theorem log_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 10/13) :
    x ≤ ell x ∧ ell x ≤ 2*x := by
  have hx' : 0 < 1-x := by linarith
  refine ⟨by unfold ell; linarith [Real.log_le_sub_one_of_pos hx'], ?_⟩
  have h₀ := Real.sum_le_exp_of_nonneg (x := (20:ℝ)/13) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₀
  have hlog : -(20/13 : ℝ) ≤ Real.log (3/13) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by norm_num : 0 < (3:ℝ)/13), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  let a := 13*x/10
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ 1-a := by dsimp [a]; linarith
  have e := strictConcaveOn_log_Ioi.concaveOn.2
    (show (3/13:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring : a+(1-a)=1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at e
  have eq : a*(3/13)+(1-a) = 1-x := by dsimp [a]; ring
  rw [eq] at e
  unfold ell
  nlinarith [mul_le_mul_of_nonneg_left hlog ha, show a=13*x/10 from rfl]

def Q (s u : ℝ) := s*(1-u)^2 + c*(1-h-u)^2
def D (s : ℝ) := s+c
def m (s : ℝ) := 1-c*h/D s
def dbar (r x W : ℝ) := h+r/(r+x*W)*(1-h-h*W)
def H (s z r x W : ℝ) := 1-(D s*z/c)*(r*x*W)/(r+x*W)
def G (A B₀ s z r k x W : ℝ) := A-B₀-s*c*h^2/D s+z*B₀/r+k*B₀*W+
  c*z*(1-h-h*W)^2/(r+x*W)

def ScalarCriterion (A B₀ s z r k x W : ℝ) : Prop :=
  0 < H s z r x W ∧ 0 ≤ G A B₀ s z r k x W ∧
    D s*(m s-z*dbar r x W)^2 ≤ G A B₀ s z r k x W * H s z r x W

def SingleChild (A B₀ s z r k W d : ℝ) : Prop :=
  Q s (z*d) ≤ A-B₀+(z/r)*(B₀+c*(d-h)^2)+k*B₀*W+
    (k*c/W)*(d-(1-h*W))^2

private theorem center_Q {s u : ℝ} (hs : 0 < s) :
    Q s u = D s*(m s-u)^2+s*c*h^2/D s := by
  have hD : D s ≠ 0 := by unfold D c; positivity
  unfold Q m; field_simp; unfold D; ring

private theorem complete {J D₀ z m₀ d₀ d : ℝ} (hJ : 0 < J)
    (hh : 0 < 1-D₀*z^2/J) :
    -D₀*(m₀-z*d₀)^2/(1-D₀*z^2/J) ≤ J*(d-d₀)^2-D₀*(m₀-z*d)^2 := by
  apply (div_le_iff₀ hh).2
  have e : (J*(d-d₀)^2-D₀*(m₀-z*d)^2)*(1-D₀*z^2/J) + D₀*(m₀-z*d₀)^2 =
      J*((1-D₀*z^2/J)*(d-d₀)+D₀*z/J*(m₀-z*d₀))^2 := by field_simp; ring
  linarith [mul_nonneg hJ.le (sq_nonneg ((1-D₀*z^2/J)*(d-d₀)+D₀*z/J*(m₀-z*d₀)))]

theorem scalar_implies_single {A B₀ s x r k W d : ℝ}
    (hs : 0 < s) (hx : 0 < x) (hr : 0 < r) (hk : 0 < k) (hW : 0 ≤ W)
    (hd : W = 0 → d = 1) (crit : ScalarCriterion A B₀ s (k*x) r k x W) :
    SingleChild A B₀ s (k*x) r k W d := by
  obtain ⟨hH, _, hGH⟩ := crit
  unfold SingleChild
  rw [center_Q hs]
  rcases hW.eq_or_lt with e | hp
  · subst W; rw [hd rfl] at *
    simp [H, G, dbar, hr.ne'] at hGH
    simp
    linear_combination (norm := (ring_nf; norm_num)) hGH
  · let z := k*x
    let J := c*z/r+k*c/W
    have hJ : 0 < J := by dsimp [J,z,c]; positivity
    have den : 0 < r+x*W := by positivity
    have he : H s z r x W = 1-D s*z^2/J := by
      dsimp [H,J,z]; field_simp; ring
    have ce := complete (z := z) (m₀ := m s) (d₀ := dbar r x W) (d := d)
      hJ (he ▸ hH)
    rw [← he] at ce
    have g := (div_le_iff₀ hH).2 hGH
    have comb : c*z/r*(d-h)^2+k*c/W*(d-(1-h*W))^2 =
        J*(d-dbar r x W)^2+c*z*(1-h-h*W)^2/(r+x*W) := by
      dsimp [J,z,dbar]; field_simp; ring
    change D s*(m s-z*d)^2+s*c*h^2/D s ≤ A-B₀+z/r*(B₀+c*(d-h)^2)+k*B₀*W+
      k*c/W*(d-(1-h*W))^2
    change D s*(m s-z*dbar r x W)^2/H s z r x W ≤ G A B₀ s z r k x W at g
    unfold G at g
    rw [neg_mul, neg_div] at ce
    linear_combination (norm := (ring_nf; norm_num)) ce + g - comb

end
end ZZUnimodalityProof
