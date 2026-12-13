import Conjectures.ZZUnimodality.ShiftedUnimodality.CenteredScalar

namespace ZZUnimodalityProof
noncomputable section

/-- A uniform envelope for the two centered squares. -/
private theorem envelope {s z d : ℝ} (hs' : s ≤ 1) (hz : 0 ≤ z) :
    Q s (z*d) ≤ 2*(1+c)*((1+z)^2+z^2*(d-h)^2) := by
  unfold Q
  have ha : (1-z*h)^2 ≤ (1+z)^2 := by
    unfold h; linarith only [hz, sq_nonneg z]
  have hb : (1-h-z*h)^2 ≤ (1+z)^2 := by
    unfold h; linarith only [hz, sq_nonneg z]
  have e₁ := sq_nonneg ((1-z*h)+z*(d-h))
  have e₂ := sq_nonneg ((1-h-z*h)+z*(d-h))
  have f := mul_le_mul_of_nonneg_right hs' (sq_nonneg (1-z*d))
  unfold c h at *
  linarith only [ha,hb,e₁,e₂,f]

private theorem expTen : 2000 < Real.exp 10 := by
  have e := Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  linarith

theorem large_L_single {t A B₀ L z k W d : ℝ} (ht : 0 < t) (htu : t ≤ 10/3)
    (hB : 1/12 ≤ B₀) (hAB : B₀ ≤ A) (hL : 10 ≤ L) (hz : L/2 ≤ z)
    (hzu : z ≤ L) (hk : 0 ≤ k) (hw : 0 ≤ W) :
    let r := t*Real.exp (-L)
    SingleChild A B₀ (1/(1+r)) z r k W d := by
  dsimp only
  let r := t*Real.exp (-L)
  have hr : 0 < r := mul_pos ht (Real.exp_pos _)
  have hz' : 5 ≤ z := by linarith
  have hsu : 1/(1+r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have ee : 2000*(1+(L-10)) ≤ Real.exp L := calc
    _ ≤ Real.exp 10 * Real.exp (L-10) := mul_le_mul expTen.le
      (by linarith [Real.add_one_le_exp (L-10)]) (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have r₀ : r*Real.exp L = t := by dsimp [r]; rw [Real.exp_neg]; field_simp
  have epos := Real.exp_pos L
  have pay₁ : 2*(1+c)*r*(L+3) ≤ B₀ := by
    apply (mul_le_mul_iff_left₀ epos).mp
    calc
      _ = 2*(1+c)*t*(L+3) := by rw [← r₀]; ring
      _ ≤ (1/12)*Real.exp L := by unfold c; linarith only [ee,hL,mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ L+3 by linarith)]
      _ ≤ _ := by gcongr
  have pay₂ : 2*(1+c)*r*z ≤ c := by
    apply (mul_le_mul_iff_left₀ epos).mp
    calc
      _ = 2*(1+c)*t*z := by rw [← r₀]; ring
      _ ≤ _ := by unfold c; linarith only [ee,hL,hzu,mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ z by linarith)]
  have sq : (1+z)^2 ≤ z*(L+3) := by linarith only [hz',mul_nonneg (by linarith : 0 ≤ z) (sub_nonneg.mpr hzu)]
  have a₁ : r*(2*(1+c)*(1+z)^2) ≤ z*B₀ := calc
    _ ≤ r*(2*(1+c)*(z*(L+3))) := by gcongr
    _ = z*(2*(1+c)*r*(L+3)) := by ring
    _ ≤ _ := by gcongr
  have a₂ := mul_le_mul_of_nonneg_right pay₂ (show 0 ≤ z*(d-h)^2 by positivity)
  have pay : Q (1/(1+r)) (z*d) ≤ z/r*(B₀+c*(d-h)^2) := by
    calc
      _ ≤ _ := envelope hsu (by linarith)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        linarith only [a₁,a₂]
  unfold SingleChild
  exact le_trans pay (by
    have hb : 0 ≤ B₀ := by linarith
    linarith [mul_nonneg (mul_nonneg hk hb) hw,
      mul_nonneg (div_nonneg (mul_nonneg hk (by norm_num [c] : 0 ≤ c)) hw) (sq_nonneg (d-(1-h*W)))])

private theorem sparse {g t : ℝ} (hg : 512 ≤ g) (htu : t ≤ 10/3) :
    t*Real.exp (-g)*g < 1/10000 := by
  have h₀ : 0 ≤ g := by linarith
  have e := Real.pow_div_factorial_le_exp g h₀ 4
  norm_num [Nat.factorial] at e
  have power : (512:ℝ)^3 ≤ g^3 := by gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [e,hg,mul_le_mul_of_nonneg_right power h₀, mul_le_mul_of_nonneg_right htu h₀]

theorem large_g_scalar {g t L A B₀ x z r k W : ℝ}
    (hg : 512 ≤ g) (ht : 0 < t) (htu : t ≤ 10/3)
    (hL : L ≤ 10) (hz : z ≤ L) (hx : 0 < x) (hxu : x ≤ t*Real.exp (-g))
    (hr : 0 < r) (hk : 1 ≤ k) (hzk : z = k*x)
    (hw : g/2 ≤ W) (hwu : W ≤ g) (hB : 1/12 ≤ B₀) (hAB : B₀ ≤ A) :
    ScalarCriterion A B₀ (1/(1+r)) z r k x W := by
  let s := 1/(1+r)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := by dsimp [s]; rw [div_le_one (by positivity)]; linarith
  have hD : 0 < D s := by unfold D c; positivity
  have hDu : D s ≤ 1+c := by unfold D; linarith
  have hc : 0 < c := by norm_num [c]
  have hw' : 256 ≤ W := by linarith
  have hw₀ : 0 ≤ W := by linarith
  have hz₀ : 0 ≤ z := by rw [hzk]; positivity
  have hzx : z ≤ 10 := hz.trans hL
  have hk₀ : 0 ≤ k := by linarith
  have hB₀ : 0 ≤ B₀ := by linarith
  have hden : 0 < r+x*W := by positivity
  have small : x*W ≤ 1/10000 :=
    (mul_le_mul hxu hwu hw₀ (by positivity)).trans (sparse hg htu).le
  have hm : 0 ≤ m s ∧ m s ≤ 1 := by
    unfold m
    constructor
    · have : c*h/D s ≤ 1 := (div_le_one hD).2 (by unfold D c h; linarith)
      linarith
    · have : 0 ≤ c*h/D s := by unfold c h; positivity
      linarith
  have rho : 0 ≤ r/(r+x*W) ∧ r/(r+x*W) ≤ 1 :=
    ⟨by positivity, (div_le_one hden).2 (by linarith [mul_nonneg hx.le hw₀])⟩
  have db : -(1+W) ≤ dbar r x W ∧ dbar r x W ≤ 1+W := by
    have e₁ := mul_le_mul_of_nonpos_right rho.2 (show 1-h-h*W ≤ 0 by unfold h; linarith)
    have e₂ := mul_nonpos_of_nonneg_of_nonpos rho.1 (show 1-h-h*W ≤ 0 by unfold h; linarith)
    unfold dbar h at *
    constructor <;> linarith
  have HH : 1/2 ≤ H s z r x W := by
    have hm₁ : r*x*W/(r+x*W) ≤ x*W := (div_le_iff₀ hden).2 (by linarith only [sq_nonneg (x*W)])
    have h : D s*z/c * (r*x*W/(r+x*W)) ≤ ((1+c)*10/c)*(1/10000) := by
      apply mul_le_mul (by gcongr) (hm₁.trans small) (by positivity) (by positivity)
    unfold H
    rw [mul_div_assoc]
    norm_num [c] at h ⊢
    linarith
  have G₀ : k*B₀*W-1 ≤ G A B₀ s z r k x W := by
    have off : s*c*h^2/D s ≤ 1 := (div_le_one hD).2 (by unfold D c h; linarith)
    unfold G
    linarith [div_nonneg (mul_nonneg hz₀ hB₀) hr.le,
      div_nonneg (mul_nonneg (mul_nonneg hc.le hz₀) (sq_nonneg (1-h-h*W))) hden.le]
  have scale : (1:ℝ)* (1/12)*256 ≤ k*B₀*W :=
    mul_le_mul (mul_le_mul hk hB (by norm_num) hk₀) hw' (by norm_num) (mul_nonneg hk₀ hB₀)
  have Gpos : 0 ≤ G A B₀ s z r k x W := by linarith
  refine ⟨by linarith, Gpos, ?_⟩
  have prod := mul_le_mul HH G₀ (by linarith) (by linarith : 0 ≤ H s z r x W)
  have dp : (dbar r x W)^2 ≤ (1+W)^2 := by
    linarith only [mul_nonneg (by linarith only [db.1] : 0 ≤ 1+W+dbar r x W) (sub_nonneg.mpr db.2)]
  have mp : (m s)^2 ≤ 1 := by linarith only [mul_nonneg (sub_nonneg.mpr hm.2) (by linarith only [hm.1] : 0 ≤ 1+m s)]
  have ub : D s*(m s-z*dbar r x W)^2 ≤ 2*(1+c)*(1+z^2*(1+W)^2) := calc
    _ ≤ (1+c)*((m s-z*dbar r x W)^2) := by gcongr
    _ ≤ _ := by
      have e := mul_le_mul_of_nonneg_left dp (sq_nonneg z)
      unfold c; linarith only [e,mp,sq_nonneg (m s+z*dbar r x W)]
  have ws : (1+W)^2 ≤ 4*W^2 := by linarith only [mul_nonneg (by linarith : 0 ≤ W-1) (by linarith : 0 ≤ 3*W+1)]
  have p₁ : 8*(1+c)*z*(x*W) ≤ B₀/4 := by
    have := mul_le_mul hzx small (mul_nonneg hx.le hw₀) (by norm_num : (0:ℝ) ≤ 10)
    unfold c; linarith
  have p₂ := mul_le_mul_of_nonneg_right p₁ (mul_nonneg hk₀ hw₀)
  have p₃ := mul_le_mul_of_nonneg_left ws (show 0 ≤ 2*(1+c)*z^2 by positivity)
  have eq : z*(x*W)*(k*W) = z^2*W^2 := by rw [hzk]; ring
  have pay : 2*(1+c)*z^2*(1+W)^2 ≤ k*B₀*W/4 := by
    linear_combination (norm := (ring_nf; norm_num)) p₃ + p₂ - 8*(1+c)*eq
  apply ub.trans
  change _ ≤ G A B₀ s z r k x W * H s z r x W
  unfold c at *
  linarith only [prod,scale,pay]

end
end ZZUnimodalityProof
