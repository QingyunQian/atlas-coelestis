import Mathlib
import Math.Lorentz.Spinor
import Math.Lorentz.Minkowski
import Math.Lorentz.MatrixAnalysis
import Math.Lorentz.MatrixExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Math.Lorentz.Polar.HermitianJordan

open Complex Matrix Geometry Geometry.SpinorTopology Geometry.MatrixAnalysis
open scoped Matrix ComplexOrder

lemma det_interp (a0 d0 a1 d1 a d β0 β1 β s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha0 : 0 < a0) (hd0 : 0 < d0) (ha1 : 0 < a1) (hd1 : 0 < d1)
    (ha : (1 - s) * a0 + s * a1 ≤ a) (hd : (1 - s) * d0 + s * d1 ≤ d)
    (hβ : β ≤ (1 - s) * β0 + s * β1) (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1) (hβn : 0 ≤ β)
    (hdet0 : β0 ^ 2 < a0 * d0) (hdet1 : β1 ^ 2 < a1 * d1) :
    β ^ 2 < a * d := by
  have hp : 0 ≤ 1 - s := by linarith
  have hA : 0 < (1 - s) * a0 + s * a1 := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using ha0
    · nlinarith [mul_nonneg hp ha0.le, mul_pos h ha1]
  have hD : 0 < (1 - s) * d0 + s * d1 := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using hd0
    · nlinarith [mul_nonneg hp hd0.le, mul_pos h hd1]
  have h1 : ((1 - s) * a0 + s * a1) * ((1 - s) * d0 + s * d1) ≤ a * d :=
    mul_le_mul ha hd hD.le (hA.le.trans ha)
  set m0 := Real.sqrt (a0 * d0) with hm0
  set m1 := Real.sqrt (a1 * d1) with hm1
  have hm0sq : m0 ^ 2 = a0 * d0 := Real.sq_sqrt (by positivity)
  have hm1sq : m1 ^ 2 = a1 * d1 := Real.sq_sqrt (by positivity)
  have hm0p : 0 ≤ m0 := Real.sqrt_nonneg _
  have hm1p : 0 ≤ m1 := Real.sqrt_nonneg _
  have hb0 : β0 < m0 := by nlinarith
  have hb1 : β1 < m1 := by nlinarith
  have hamgm : 2 * m0 * m1 ≤ a0 * d1 + a1 * d0 := by
    have hsq : (2 * m0 * m1) ^ 2 ≤ (a0 * d1 + a1 * d0) ^ 2 := by
      have : (2 * m0 * m1) ^ 2 = 4 * (a0 * d0) * (a1 * d1) := by
        have : (2 * m0 * m1) ^ 2 = 4 * m0 ^ 2 * m1 ^ 2 := by ring
        rw [this, hm0sq, hm1sq]
      rw [this]
      nlinarith [sq_nonneg (a0 * d1 - a1 * d0)]
    by_contra hcon
    push Not at hcon
    have hpos : 0 ≤ a0 * d1 + a1 * d0 := by positivity
    have := pow_lt_pow_left₀ hcon hpos (two_ne_zero)
    linarith
  have h2 : ((1 - s) * m0 + s * m1) ^ 2 ≤ ((1 - s) * a0 + s * a1) * ((1 - s) * d0 + s * d1) := by
    have key : ((1 - s) * a0 + s * a1) * ((1 - s) * d0 + s * d1) - ((1 - s) * m0 + s * m1) ^ 2 =
        s * (1 - s) * (a0 * d1 + a1 * d0 - 2 * m0 * m1) := by
      linear_combination (-(1 - s) ^ 2) * hm0sq + (-(s ^ 2)) * hm1sq
    have : 0 ≤ s * (1 - s) * (a0 * d1 + a1 * d0 - 2 * m0 * m1) :=
      mul_nonneg (mul_nonneg hs0 hp) (by linarith)
    linarith
  have h3 : (1 - s) * β0 + s * β1 < (1 - s) * m0 + s * m1 := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using hb0
    · nlinarith [mul_nonneg hp (sub_nonneg.mpr hb0.le), mul_pos h (sub_pos.mpr hb1)]
  have h4 : β ^ 2 < ((1 - s) * m0 + s * m1) ^ 2 := by
    have : β < (1 - s) * m0 + s * m1 := lt_of_le_of_lt hβ h3
    nlinarith
  linarith

lemma diag_posdef_core (θ τ s : ℝ) (hθ : |θ| ≤ Real.pi) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (Y0 Y1 X0 X1 : ℝ) (y x : ℂ)
    (hY0 : 0 < Y0) (hYd : ‖y‖ ^ 2 < Y0 * Y1)
    (hA1 : 0 < Y0 * Real.cos θ + X0 * Real.sin θ)
    (hdet1 : ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖ ^ 2 <
      (Y0 * Real.cos θ + X0 * Real.sin θ) * (Y1 * Real.cos θ + (-X1) * Real.sin θ)) :
    0 < Y0 * Real.cos (s * θ) + X0 * Real.sin (s * θ) ∧
    ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ ^ 2 <
      (Y0 * Real.cos (s * θ) + X0 * Real.sin (s * θ)) *
        (Y1 * Real.cos (s * θ) + (-X1) * Real.sin (s * θ)) := by
  have hY1 : 0 < Y1 := by
    have : 0 ≤ ‖y‖ ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have hD1 : 0 < Y1 * Real.cos θ + (-X1) * Real.sin θ := by
    have : 0 ≤ ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖ ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have ha := sinusoid_concave Y0 X0 θ s hθ hY0 hA1 hs0 hs1
  have hd := sinusoid_concave Y1 (-X1) θ s hθ hY1 hD1 hs0 hs1
  have hb := cosh_sinh_norm_le τ s hs0 hs1 y x
  have hp : 0 ≤ 1 - s := by linarith
  have hapos : 0 < (1 - s) * Y0 + s * (Y0 * Real.cos θ + X0 * Real.sin θ) := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using hY0
    · nlinarith [mul_nonneg hp hY0.le, mul_pos h hA1]
  refine ⟨lt_of_lt_of_le hapos ha, ?_⟩
  have key := det_interp Y0 Y1
    (Y0 * Real.cos θ + X0 * Real.sin θ)
    (Y1 * Real.cos θ + (-X1) * Real.sin θ)
    (Y0 * Real.cos (s * θ) + X0 * Real.sin (s * θ))
    (Y1 * Real.cos (s * θ) + (-X1) * Real.sin (s * θ))
    ‖y‖ ‖(Real.cosh τ : ℂ) * y - I * (Real.sinh τ : ℂ) * x‖
    ‖(Real.cosh (s * τ) : ℂ) * y - I * (Real.sinh (s * τ) : ℂ) * x‖ s hs0 hs1
    hY0 hY1 hA1 hD1 ha hd hb (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYd hdet1
  exact key

lemma herm_det_re_Y (Y : Matrix (Fin 2) (Fin 2) ℂ) (hy : Yᴴ = Y)
    (h_det : 0 < (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0).re) :
    0 < (Y 0 0).re * (Y 1 1).re - Complex.normSq (Y 0 1) := by
  have h_Y10 : Y 1 0 = star (Y 0 1) := Eq.symm (congr_fun (congr_fun hy 1) 0)
  have h0 := herm_diag_im_zero Y hy 0
  have h1 := herm_diag_im_zero Y hy 1
  rw [h_Y10, Complex.sub_re, Complex.mul_re, h0, h1] at h_det
  have hb : (Y 0 1 * star (Y 0 1)).re = Complex.normSq (Y 0 1) := by
    rw [show Y 0 1 * star (Y 0 1) = (Complex.normSq (Y 0 1) : ℂ) from Complex.mul_conj _]
    exact Complex.ofReal_re _
  rw [hb] at h_det
  linarith

lemma tube_F_diag_c_re00 (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : ℝ) :
    tube_F_diag_c c X Y s 0 0 = (((Y 0 0).re * Real.cos (s * (2 * (Complex.log c).im)) +
      (X 0 0).re * Real.sin (s * (2 * (Complex.log c).im)) : ℝ) : ℂ) := by
  have hx := herm_diag_im_zero X hX 0
  have hy := herm_diag_im_zero Y hY 0
  have e : 2 * s * (Complex.log c).im = s * (2 * (Complex.log c).im) := by ring
  change (Real.cos (2 * s * (Complex.log c).im) : ℂ) * Y 0 0 +
    (Real.sin (2 * s * (Complex.log c).im) : ℂ) * X 0 0 = _
  rw [e]
  generalize Real.cos (s * (2 * (Complex.log c).im)) = A
  generalize Real.sin (s * (2 * (Complex.log c).im)) = B
  apply Complex.ext
  · simp [hx, hy]; ring
  · simp [hx, hy]

lemma tube_F_diag_c_re11 (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : ℝ) :
    tube_F_diag_c c X Y s 1 1 = (((Y 1 1).re * Real.cos (s * (2 * (Complex.log c).im)) +
      (-(X 1 1).re) * Real.sin (s * (2 * (Complex.log c).im)) : ℝ) : ℂ) := by
  have hx := herm_diag_im_zero X hX 1
  have hy := herm_diag_im_zero Y hY 1
  have e : 2 * s * (Complex.log c).im = s * (2 * (Complex.log c).im) := by ring
  change (Real.cos (2 * s * (Complex.log c).im) : ℂ) * Y 1 1 -
    (Real.sin (2 * s * (Complex.log c).im) : ℂ) * X 1 1 = _
  rw [e]
  generalize Real.cos (s * (2 * (Complex.log c).im)) = A
  generalize Real.sin (s * (2 * (Complex.log c).im)) = B
  apply Complex.ext
  · simp [hx, hy]; ring
  · simp [hx, hy]

lemma tube_F_diag_c_01 (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    tube_F_diag_c c X Y s 0 1 = (Real.cosh (s * (2 * (Complex.log c).re)) : ℂ) * Y 0 1 -
      I * (Real.sinh (s * (2 * (Complex.log c).re)) : ℂ) * X 0 1 := by
  have e : 2 * s * (Complex.log c).re = s * (2 * (Complex.log c).re) := by ring
  change (Real.cosh (2 * s * (Complex.log c).re) : ℂ) * Y 0 1 -
    I * (Real.sinh (2 * s * (Complex.log c).re) : ℂ) * X 0 1 = _
  rw [e]

lemma tube_F_diag_c_10 (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : ℝ) :
    tube_F_diag_c c X Y s 1 0 = star (tube_F_diag_c c X Y s 0 1) := by
  have hx : X 1 0 = star (X 0 1) := Eq.symm (congr_fun (congr_fun hX 1) 0)
  have hy : Y 1 0 = star (Y 0 1) := Eq.symm (congr_fun (congr_fun hY 1) 0)
  have e : 2 * s * (Complex.log c).re = s * (2 * (Complex.log c).re) := by ring
  rw [tube_F_diag_c_01]
  change (Real.cosh (2 * s * (Complex.log c).re) : ℂ) * Y 1 0 +
    I * (Real.sinh (2 * s * (Complex.log c).re) : ℂ) * X 1 0 = _
  rw [e, hx, hy]
  generalize Real.cosh (s * (2 * (Complex.log c).re)) = A
  generalize Real.sinh (s * (2 * (Complex.log c).re)) = B
  simp

lemma tube_F_diag_c_herm (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : ℝ) :
    (tube_F_diag_c c X Y s).IsHermitian := by
  apply isHermitian_of_fin_two
  · rw [tube_F_diag_c_re00 c X Y hX hY]; exact Complex.conj_ofReal _
  · rw [tube_F_diag_c_re11 c X Y hX hY]; exact Complex.conj_ofReal _
  · rw [tube_F_diag_c_10 c X Y hX hY]; rfl

lemma tube_F_diag_c_det_re (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : ℝ) :
    (tube_F_diag_c c X Y s 0 0 * tube_F_diag_c c X Y s 1 1 -
      tube_F_diag_c c X Y s 0 1 * tube_F_diag_c c X Y s 1 0).re =
    ((Y 0 0).re * Real.cos (s * (2 * (Complex.log c).im)) +
      (X 0 0).re * Real.sin (s * (2 * (Complex.log c).im))) *
    ((Y 1 1).re * Real.cos (s * (2 * (Complex.log c).im)) +
      (-(X 1 1).re) * Real.sin (s * (2 * (Complex.log c).im))) -
    ‖(Real.cosh (s * (2 * (Complex.log c).re)) : ℂ) * Y 0 1 -
      I * (Real.sinh (s * (2 * (Complex.log c).re)) : ℂ) * X 0 1‖ ^ 2 := by
  have h : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  rw [tube_F_diag_c_10 c X Y hX hY, Complex.sub_re, h, tube_F_diag_c_01,
    tube_F_diag_c_re00 c X Y hX hY, tube_F_diag_c_re11 c X Y hX hY]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma tube_F_diag_c_posdef (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (hY : Y.PosDef)
    (hF1 : (tube_F_diag_c c X Y 1).PosDef)
    (hv : |(Complex.log c).im| ≤ Real.pi / 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (tube_F_diag_c c X Y s).PosDef := by
  have hy_herm : Yᴴ = Y := hY.1
  have hx_herm : Xᴴ = X := hX
  rw [posdef_2x2_iff _ (tube_F_diag_c_herm c X Y hx_herm hy_herm s)]
  have hθ : |2 * (Complex.log c).im| ≤ Real.pi := by
    rw [abs_mul]; simp only [abs_two]; linarith
  obtain ⟨hY0, hYdet⟩ := (posdef_2x2_iff Y hy_herm).mp hY
  have hYd := herm_det_re_Y Y hy_herm hYdet
  have hYd' : ‖Y 0 1‖ ^ 2 < (Y 0 0).re * (Y 1 1).re := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  obtain ⟨hF1a, hF1det⟩ := (posdef_2x2_iff _ hF1.1).mp hF1
  rw [tube_F_diag_c_det_re c X Y hx_herm hy_herm 1] at hF1det
  rw [tube_F_diag_c_re00 c X Y hx_herm hy_herm, Complex.ofReal_re, one_mul] at hF1a
  simp only [one_mul] at hF1det
  have hcore := diag_posdef_core (2 * (Complex.log c).im) (2 * (Complex.log c).re) s hθ hs0 hs1
    (Y 0 0).re (Y 1 1).re (X 0 0).re (X 1 1).re (Y 0 1) (X 0 1) hY0 hYd' hF1a (by linarith)
  constructor
  · rw [tube_F_diag_c_re00 c X Y hx_herm hy_herm, Complex.ofReal_re]
    exact hcore.1
  · rw [tube_F_diag_c_det_re c X Y hx_herm hy_herm s]
    linarith [hcore.2]

lemma concave_pos_of_le_zero (C0 C1 C2 s : ℝ) (hC2 : C2 ≤ 0)
    (h0 : 0 < C0) (h1 : 0 < C0 + C1 + C2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < C0 + C1 * s + C2 * s^2 := by
  have h_eq : C0 + C1 * s + C2 * s^2 = (1 - s) * C0 + s * (C0 + C1 + C2) + C2 * (s^2 - s) := by ring
  rw [h_eq]
  have h_s_sq : s^2 - s ≤ 0 := by
    calc s^2 - s = s * (s - 1) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
  have h_C2_mul : 0 ≤ C2 * (s^2 - s) := mul_nonneg_of_nonpos_of_nonpos hC2 h_s_sq
  have h_C0_mul : 0 ≤ (1 - s) * C0 := mul_nonneg (by linarith) (le_of_lt h0)
  have h_s_mul : 0 ≤ s * (C0 + C1 + C2) := mul_nonneg hs0 (le_of_lt h1)
  have h_pos : 0 < (1 - s) * C0 + s * (C0 + C1 + C2) := by
    rcases eq_or_lt_of_le hs1 with hs1_eq | hs1_lt
    · rw [hs1_eq]; linarith
    · have h_pos_left : 0 < (1 - s) * C0 := mul_pos (by linarith) h0
      linarith
  linarith

lemma jordan_c_conj_entry00 (b x01 y00 y11 : ℂ) (s : ℝ)
    (h00 : (starRingEnd ℂ) y00 = y00) (h11 : (starRingEnd ℂ) y11 = y11) :
    (starRingEnd ℂ) (y00 - 2 * s * (star b * x01).im - s^2 * ‖b‖^2 * y11) =
      y00 - 2 * s * (star b * x01).im - s^2 * ‖b‖^2 * y11 := by
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, h00, h11, h2]

lemma jordan_c_conj_entry01 (b y01 y10 x11 : ℂ) (s : ℝ)
    (h01 : (starRingEnd ℂ) y01 = y10) (hx : (starRingEnd ℂ) x11 = x11) :
    (starRingEnd ℂ) (y01 - I * (s * b) * x11) = y10 + I * (s * star b) * x11 := by
  simp only [map_sub, map_mul, Complex.conj_ofReal, h01, hx, Complex.star_def, Complex.conj_I]
  ring

lemma tube_F_jordan_c_isHermitian (b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (tube_F_jordan_c b X Y s).IsHermitian := by
  have hy_herm : Yᴴ = Y := hY
  have hx_herm : Xᴴ = X := hX
  have hy00 : (starRingEnd ℂ) (Y 0 0) = Y 0 0 := by exact congr_fun (congr_fun hy_herm 0) 0
  have hy11 : (starRingEnd ℂ) (Y 1 1) = Y 1 1 := by exact congr_fun (congr_fun hy_herm 1) 1
  have hy01 : (starRingEnd ℂ) (Y 0 1) = Y 1 0 := by exact congr_fun (congr_fun hy_herm 1) 0
  have hx11 : (starRingEnd ℂ) (X 1 1) = X 1 1 := by exact congr_fun (congr_fun hx_herm 1) 1
  apply isHermitian_of_fin_two
  · exact jordan_c_conj_entry00 b (X 0 1) (Y 0 0) (Y 1 1) s hy00 hy11
  · exact hy11
  · exact jordan_c_conj_entry01 b (Y 0 1) (Y 1 0) (X 1 1) s hy01 hx11

lemma jordan_c_det_alg (p q ξ s : ℝ) (y b : ℂ) :
    (((p:ℂ) * q - (y - I * (s * b) * ξ) * (star y + I * (s * star b) * ξ))).re =
      p * q - Complex.normSq y - s^2 * ‖b‖^2 * ξ^2 + 2 * s * ξ * (y * star b).im := by
  have : ‖b‖^2 = Complex.normSq b := by rw [Complex.normSq_eq_norm_sq]
  rw [this]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma jordan_c_det_entries (b x01 y01 : ℂ) (p q ξ s : ℝ) :
    ((((p:ℂ) - 2 * s * (star b * x01).im - s^2 * ‖b‖^2 * q) * q -
      (y01 - I * (s * b) * ξ) * (star y01 + I * (s * star b) * ξ))).re =
    (p * q - Complex.normSq y01) +
      (-2 * q * (star b * x01).im + 2 * ξ * (y01 * star b).im) * s +
      (-(‖b‖^2 * (q^2 + ξ^2))) * s^2 := by
  have h := jordan_c_det_alg (p - 2 * s * (star b * x01).im - s^2 * ‖b‖^2 * q) q ξ s y01 b
  push_cast at h
  rw [h]
  ring

lemma tube_F_jordan_c_det_eq_poly (b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((tube_F_jordan_c b X Y s 0 0) * (tube_F_jordan_c b X Y s 1 1) -
      (tube_F_jordan_c b X Y s 0 1) * (tube_F_jordan_c b X Y s 1 0)).re =
    ((Y 0 0).re * (Y 1 1).re - Complex.normSq (Y 0 1)) +
      (-2 * (Y 1 1).re * (star b * X 0 1).im + 2 * (X 1 1).re * (Y 0 1 * star b).im) * s +
      (-(‖b‖^2 * ((Y 1 1).re^2 + (X 1 1).re^2))) * s^2 := by
  have hy_herm : Yᴴ = Y := hY
  have hx_herm : Xᴴ = X := hX
  have hy00 : (starRingEnd ℂ) (Y 0 0) = Y 0 0 := by exact congr_fun (congr_fun hy_herm 0) 0
  have hy11 : (starRingEnd ℂ) (Y 1 1) = Y 1 1 := by exact congr_fun (congr_fun hy_herm 1) 1
  have hy01 : (starRingEnd ℂ) (Y 0 1) = Y 1 0 := by exact congr_fun (congr_fun hy_herm 1) 0
  have hx11 : (starRingEnd ℂ) (X 1 1) = X 1 1 := by exact congr_fun (congr_fun hx_herm 1) 1
  have e00 : Y 0 0 = ((Y 0 0).re : ℂ) := (Complex.conj_eq_iff_re.mp hy00).symm
  have e11 : Y 1 1 = ((Y 1 1).re : ℂ) := (Complex.conj_eq_iff_re.mp hy11).symm
  have ex : X 1 1 = ((X 1 1).re : ℂ) := (Complex.conj_eq_iff_re.mp hx11).symm
  have e10 : Y 1 0 = star (Y 0 1) := by rw [← hy01]; rfl
  have key := jordan_c_det_entries b (X 0 1) (Y 0 1) (Y 0 0).re (Y 1 1).re (X 1 1).re s
  rw [← e00, ← e11, ← ex, ← e10] at key
  simpa [tube_F_jordan_c] using key

lemma im_zero_of_conj_eq (z : ℂ) (h : (starRingEnd ℂ) z = z) : z.im = 0 := by
  have h2 := congrArg Complex.im h
  rw [Complex.conj_im] at h2
  linarith

lemma norm_sq_cast_eq_mul_star (a : ℂ) : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
  have h := Complex.mul_conj a
  rw [Complex.normSq_eq_norm_sq] at h
  push_cast at h
  rw [Complex.star_def]
  exact h.symm

lemma jordan_c_Y11_re_pos (Y : Matrix (Fin 2) (Fin 2) ℂ) (hY : Y.PosDef) :
    0 < (Y 1 1).re := by
  have hy_herm : Yᴴ = Y := hY.1
  have h_iff := (posdef_2x2_iff Y hy_herm).mp hY
  have h_det := herm_det_re_Y Y hy_herm h_iff.2
  have h_nn : 0 ≤ (normSq (Y 0 1) : ℝ) := normSq_nonneg _
  have h_mul : 0 < (Y 0 0).re * (Y 1 1).re := by linarith
  exact pos_of_mul_pos_right h_mul (le_of_lt h_iff.1)

lemma pos_re00_of_det_pos (F : Matrix (Fin 2) (Fin 2) ℂ) (hF : Fᴴ = F)
    (h11 : 0 < (F 1 1).re) (hdet : 0 < (F 0 0 * F 1 1 - F 0 1 * F 1 0).re) :
    0 < (F 0 0).re := by
  have h := herm_det_re_Y F hF hdet
  have h_nn : 0 ≤ (normSq (F 0 1) : ℝ) := normSq_nonneg _
  have h_mul : 0 < (F 1 1).re * (F 0 0).re := by
    rw [mul_comm]; linarith
  exact pos_of_mul_pos_right h_mul (le_of_lt h11)

lemma jordan_c_det_poly_pos (b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (hY : Y.PosDef)
    (hF1 : (tube_F_jordan_c b X Y 1).PosDef)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (tube_F_jordan_c b X Y s 0 0 * tube_F_jordan_c b X Y s 1 1 -
      tube_F_jordan_c b X Y s 0 1 * tube_F_jordan_c b X Y s 1 0).re := by
  have hy_herm : Yᴴ = Y := hY.1
  have h_herm_1 : (tube_F_jordan_c b X Y 1).IsHermitian :=
    tube_F_jordan_c_isHermitian b X Y 1 hX hy_herm
  have h0 := herm_det_re_Y Y hy_herm ((posdef_2x2_iff Y hy_herm).mp hY).2
  have h_det_1 := ((posdef_2x2_iff _ h_herm_1).mp hF1).2
  rw [tube_F_jordan_c_det_eq_poly b X Y 1 hX hy_herm] at h_det_1
  rw [tube_F_jordan_c_det_eq_poly b X Y s hX hy_herm]
  have hC2 : -(‖b‖^2 * ((Y 1 1).re^2 + (X 1 1).re^2)) ≤ 0 :=
    neg_nonpos.mpr (by positivity)
  exact concave_pos_of_le_zero _ _ _ s hC2 h0 (by linarith) hs0 hs1

lemma tube_F_jordan_c_posdef (b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) (hY : Y.PosDef)
    (hF1 : (tube_F_jordan_c b X Y 1).PosDef)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (tube_F_jordan_c b X Y s).PosDef := by
  have hy_herm : Yᴴ = Y := hY.1
  have h_herm_s : (tube_F_jordan_c b X Y s).IsHermitian :=
    tube_F_jordan_c_isHermitian b X Y s hX hy_herm
  have h_det_s := jordan_c_det_poly_pos b X Y hX hY hF1 s hs0 hs1
  apply (posdef_2x2_iff _ h_herm_s).mpr
  constructor
  · exact pos_re00_of_det_pos _ h_herm_s (jordan_c_Y11_re_pos Y hY) h_det_s
  · exact h_det_s

lemma posdef_congruence_inv (M P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.det ≠ 0)
    (hM : (P * M * Pᴴ).PosDef) : M.PosDef := by
  have h_det : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have h_det_conj : IsUnit Pᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hP)
  have h_herm : M.IsHermitian := by
    dsimp [Matrix.IsHermitian]
    have h4 : P * M * Pᴴ = (P * M * Pᴴ)ᴴ := hM.1.symm
    rw [conjTranspose_mul_triple M P] at h4
    have h5 : P⁻¹ * (P * M * Pᴴ) = P⁻¹ * (P * Mᴴ * Pᴴ) := by rw [h4]
    have hm1 : P * M * Pᴴ = P * (M * Pᴴ) := Matrix.mul_assoc P M Pᴴ
    have hm2 : P * Mᴴ * Pᴴ = P * (Mᴴ * Pᴴ) := Matrix.mul_assoc P Mᴴ Pᴴ
    rw [hm1, hm2] at h5
    rw [← Matrix.mul_assoc P⁻¹ P (M * Pᴴ), ← Matrix.mul_assoc P⁻¹ P (Mᴴ * Pᴴ)] at h5
    rw [nonsing_inv_mul _ h_det, Matrix.one_mul, Matrix.one_mul] at h5
    have h6 : (M * Pᴴ) * (Pᴴ)⁻¹ = (Mᴴ * Pᴴ) * (Pᴴ)⁻¹ := by rw [h5]
    rw [Matrix.mul_assoc M Pᴴ (Pᴴ)⁻¹, Matrix.mul_assoc Mᴴ Pᴴ (Pᴴ)⁻¹] at h6
    rw [mul_nonsing_inv _ h_det_conj, Matrix.mul_one, Matrix.mul_one] at h6
    exact h6.symm
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · exact h_herm
  · intro x hx
    have hM_dot := posDef_iff_dotProduct_mulVec.mp hM
    let y := (Pᴴ)⁻¹ *ᵥ x
    have hy : y ≠ 0 := by
      intro h_zero
      have hx_zero : Pᴴ *ᵥ y = Pᴴ *ᵥ 0 := by rw [h_zero]
      rw [Matrix.mulVec_zero] at hx_zero
      have hx_zero2 : Pᴴ *ᵥ y = (Pᴴ * (Pᴴ)⁻¹) *ᵥ x := by
        dsimp [y]
        rw [← Matrix.mulVec_mulVec x Pᴴ (Pᴴ)⁻¹]
      rw [mul_nonsing_inv _ h_det_conj, one_mulVec] at hx_zero2
      rw [hx_zero2] at hx_zero
      exact hx hx_zero
    have h2 : star y ⬝ᵥ ((P * M * Pᴴ) *ᵥ y) > 0 := hM_dot.2 hy
    rw [dot_mulVec_assoc M P y] at h2
    have hyx : Pᴴ *ᵥ y = x := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec x Pᴴ (Pᴴ)⁻¹, mul_nonsing_inv _ h_det_conj, one_mulVec]
    rw [hyx] at h2
    exact h2

def RealLorentzLieAlgebra : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := { M | Mᵀ * minkowskiMetricReal + minkowskiMetricReal * M = 0 }
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * minkowskiMetricReal + minkowskiMetricReal * (A + B) = 0
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add]
    have h1 : Aᵀ * minkowskiMetricReal + minkowskiMetricReal * A = 0 := hA
    have h2 : Bᵀ * minkowskiMetricReal + minkowskiMetricReal * B = 0 := hB
    rw [add_add_add_comm, h1, h2, add_zero]
  zero_mem' := by
    change (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * minkowskiMetricReal + minkowskiMetricReal * 0 = 0
    simp
  smul_mem' c A hA := by
    change (c • A)ᵀ * minkowskiMetricReal + minkowskiMetricReal * (c • A) = 0
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ←smul_add]
    have h1 : Aᵀ * minkowskiMetricReal + minkowskiMetricReal * A = 0 := hA
    rw [h1, smul_zero]

def real_matrix_to_complex (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  M.map (fun x => (x : ℂ))

@[simp] lemma rmc_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    real_matrix_to_complex (A * B) = real_matrix_to_complex A * real_matrix_to_complex B := by
  ext i j; simp [real_matrix_to_complex, Matrix.mul_apply]

@[simp] lemma rmc_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    real_matrix_to_complex (A + B) = real_matrix_to_complex A + real_matrix_to_complex B := by
  ext i j; simp [real_matrix_to_complex]

@[simp] lemma rmc_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (real_matrix_to_complex A)ᵀ = real_matrix_to_complex Aᵀ := by
  ext i j; simp [real_matrix_to_complex]

@[simp] lemma rmc_zero : real_matrix_to_complex 0 = 0 := by
  ext i j; simp [real_matrix_to_complex]

@[simp] lemma rmc_metric : real_matrix_to_complex minkowskiMetricReal = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;> {
    simp [real_matrix_to_complex, minkowskiMetric, minkowskiMetricReal]
  }

noncomputable def lorentz_exp (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp M

lemma commute_I_neg_I (M : Matrix (Fin 4) (Fin 4) ℂ) : Commute (I • M) ((-I) • M) := by
  dsimp [Commute, SemiconjBy]
  rw [smul_mul_smul, smul_mul_smul, mul_neg, neg_mul]

lemma lorentz_exp_add_cancel (M : Matrix (Fin 4) (Fin 4) ℂ) :
    lorentz_exp (I • M) * lorentz_exp ((-I) • M) = 1 := by
  dsimp [lorentz_exp]
  rw [← Matrix.exp_add_of_commute _ _ (commute_I_neg_I M)]
  have h_add : I • M + (-I) • M = 0 := by
    rw [← add_smul, add_neg_cancel, zero_smul]
  rw [h_add, NormedSpace.exp_zero]

lemma lorentz_exp_add_cancel_rev (M : Matrix (Fin 4) (Fin 4) ℂ) :
    lorentz_exp ((-I) • M) * lorentz_exp (I • M) = 1 := by
  dsimp [lorentz_exp]
  rw [← Matrix.exp_add_of_commute _ _ (commute_I_neg_I M).symm]
  have h_add : (-I) • M + I • M = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  rw [h_add, NormedSpace.exp_zero]

lemma minkowskiMetric_sq : minkowskiMetric * minkowskiMetric = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> {
    simp [minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  }

lemma isUnit_metric : IsUnit minkowskiMetric := by
  have h_mul := minkowskiMetric_sq
  exact ⟨⟨minkowskiMetric, minkowskiMetric, h_mul, h_mul⟩, rfl⟩

lemma metric_inv_eq : minkowskiMetric⁻¹ = minkowskiMetric := by
  apply Matrix.inv_eq_right_inv
  exact minkowskiMetric_sq

lemma exp_iM_prop1 (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : Mᵀ * minkowskiMetricReal + minkowskiMetricReal * M = 0) :
    (lorentz_exp (I • real_matrix_to_complex M))ᵀ * minkowskiMetric *
      lorentz_exp (I • real_matrix_to_complex M) = minkowskiMetric := by
  have hM_c : (real_matrix_to_complex M)ᵀ * minkowskiMetric +
      minkowskiMetric * real_matrix_to_complex M = 0 := by
    have h1 : real_matrix_to_complex (Mᵀ * minkowskiMetricReal + minkowskiMetricReal * M) = 0 := by
      rw [hM, rmc_zero]
    simp only [rmc_add, rmc_mul, rmc_metric] at h1
    exact h1
  have h_transpose : (I • real_matrix_to_complex M)ᵀ = I • (real_matrix_to_complex M)ᵀ := by
    ext i j; simp [real_matrix_to_complex]
  dsimp [lorentz_exp]
  rw [← Matrix.exp_transpose, h_transpose]
  have h_sub : (real_matrix_to_complex M)ᵀ =
      - minkowskiMetric * real_matrix_to_complex M * minkowskiMetric := by
    have h_metric_sq : minkowskiMetric * minkowskiMetric = 1 := minkowskiMetric_sq
    calc (real_matrix_to_complex M)ᵀ = (real_matrix_to_complex M)ᵀ * 1 := by rw [Matrix.mul_one]
      _ = (real_matrix_to_complex M)ᵀ * (minkowskiMetric * minkowskiMetric) := by rw [h_metric_sq]
      _ = ((real_matrix_to_complex M)ᵀ * minkowskiMetric) * minkowskiMetric := by
        rw [← Matrix.mul_assoc]
      _ = (- (minkowskiMetric * real_matrix_to_complex M)) * minkowskiMetric := by
        rw [eq_neg_of_add_eq_zero_left hM_c]
      _ = - minkowskiMetric * real_matrix_to_complex M * minkowskiMetric := by
        simp [neg_mul, Matrix.mul_assoc]
  have h_smul : I • (real_matrix_to_complex M)ᵀ =
      minkowskiMetric * ((-I) • real_matrix_to_complex M) * minkowskiMetric⁻¹ := by
    rw [h_sub, metric_inv_eq]
    rw [Matrix.neg_mul, Matrix.neg_mul, smul_neg, ← neg_smul,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [h_smul]
  rw [Matrix.exp_conj _ _ isUnit_metric]
  have h_mul : minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M) *
      minkowskiMetric⁻¹ * minkowskiMetric * NormedSpace.exp (I • real_matrix_to_complex M) =
      minkowskiMetric := by
    rw [metric_inv_eq]
    have h_metric_sq : minkowskiMetric * minkowskiMetric = 1 := minkowskiMetric_sq
    calc minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M) *
            minkowskiMetric * minkowskiMetric * NormedSpace.exp (I • real_matrix_to_complex M)
      _ = minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M) *
            (minkowskiMetric * minkowskiMetric) *
            NormedSpace.exp (I • real_matrix_to_complex M) := by
        rw [Matrix.mul_assoc (minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M))
          minkowskiMetric minkowskiMetric]
      _ = minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M) * 1 *
            NormedSpace.exp (I • real_matrix_to_complex M) := by rw [h_metric_sq]
      _ = minkowskiMetric * NormedSpace.exp ((-I) • real_matrix_to_complex M) *
            NormedSpace.exp (I • real_matrix_to_complex M) := by rw [Matrix.mul_one]
      _ = minkowskiMetric * (NormedSpace.exp ((-I) • real_matrix_to_complex M) *
            NormedSpace.exp (I • real_matrix_to_complex M)) := by rw [Matrix.mul_assoc]
      _ = minkowskiMetric * 1 := by
        have h_cancel := lorentz_exp_add_cancel_rev (real_matrix_to_complex M)
        dsimp [lorentz_exp] at h_cancel
        rw [h_cancel]
      _ = minkowskiMetric := Matrix.mul_one _
  exact h_mul

lemma det_sq_eq_one_test (Y : Matrix (Fin 4) (Fin 4) ℂ)
    (hY : Yᵀ * minkowskiMetric * Y = minkowskiMetric) :
    Y.det ^ 2 = 1 := by
  have h_det : (Yᵀ * minkowskiMetric * Y).det = minkowskiMetric.det := by rw [hY]
  rw [det_mul, det_mul, det_transpose] at h_det
  have h_metric_det : minkowskiMetric.det = -1 := by
    dsimp [minkowskiMetric]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  rw [h_metric_det] at h_det
  calc Y.det ^ 2 = - (Y.det * -1 * Y.det) := by ring
    _ = - (-1) := by rw [h_det]
    _ = 1 := by ring

lemma exp_iM_det_eq_one (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : Mᵀ * minkowskiMetricReal + minkowskiMetricReal * M = 0) :
    (lorentz_exp (I • real_matrix_to_complex M)).det = 1 := by
  have hM_half :
      ((2 : ℝ)⁻¹ • M)ᵀ * minkowskiMetricReal + minkowskiMetricReal * ((2 : ℝ)⁻¹ • M) = 0 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hM, smul_zero]
  have hY := exp_iM_prop1 ((2 : ℝ)⁻¹ • M) hM_half
  have h_rewrite :
      I • real_matrix_to_complex ((2 : ℝ)⁻¹ • M) = (2 : ℂ)⁻¹ • I • real_matrix_to_complex M := by
    ext i j; simp [real_matrix_to_complex]; ring
  rw [h_rewrite] at hY
  have h_comm :
      Commute ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M)
        ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M) := rfl
  have h_add : (2 : ℂ)⁻¹ • I • real_matrix_to_complex M +
      (2 : ℂ)⁻¹ • I • real_matrix_to_complex M = I • real_matrix_to_complex M := by
    rw [← add_smul]
    have h2 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [h2, one_smul]
  have hX : lorentz_exp (I • real_matrix_to_complex M) =
      lorentz_exp ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M) *
        lorentz_exp ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M) := by
    dsimp [lorentz_exp]
    rw [← Matrix.exp_add_of_commute _ _ h_comm, h_add]
  rw [hX, det_mul]
  have h1 := det_sq_eq_one_test _ hY
  calc (lorentz_exp ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M)).det *
        (lorentz_exp ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M)).det
      = (lorentz_exp ((2 : ℂ)⁻¹ • I • real_matrix_to_complex M)).det ^ 2 := by ring
    _ = 1 := h1

noncomputable def exp_iM (M : RealLorentzLieAlgebra) : SpecialSpecialComplexLorentzGroup :=
  ⟨⟨lorentz_exp (I • real_matrix_to_complex M.val),
    lorentz_exp ((-I) • real_matrix_to_complex M.val),
    lorentz_exp_add_cancel (real_matrix_to_complex M.val),
    lorentz_exp_add_cancel_rev (real_matrix_to_complex M.val)⟩,
   by
     constructor
     · exact exp_iM_prop1 M.val M.property
     · exact exp_iM_det_eq_one M.val M.property⟩
lemma h00 (a b c d : ℂ) : !![a, b; c, d] 0 0 = a := rfl
lemma h01 (a b c d : ℂ) : !![a, b; c, d] 0 1 = b := rfl
lemma h10 (a b c d : ℂ) : !![a, b; c, d] 1 0 = c := rfl
lemma h11 (a b c d : ℂ) : !![a, b; c, d] 1 1 = d := rfl

lemma sl2c_jordan_case1 (x y z w : ℂ) (h_det : x * w - y * z = 1)
  (delta : ℂ) (h_delta : delta ^ 2 = (x + w) ^ 2 - 4)
  (lam1 lam2 : ℂ) (h_lam1 : lam1 = (x + w + delta) / 2) (h_lam2 : lam2 = (x + w - delta) / 2) :
  !![x, y; z, w] * !![lam1 - w, lam2 - w; z, z] =
      !![lam1 - w, lam2 - w; z, z] * !![lam1, 0; 0, lam2] := by
  have e1 : 2 * lam1 = x + w + delta := by
    calc 2 * lam1 = 2 * ((x + w + delta) / 2) := by rw [h_lam1]
      _ = x + w + delta := by ring
  have e2 : 2 * lam2 = x + w - delta := by
    calc 2 * lam2 = 2 * ((x + w - delta) / 2) := by rw [h_lam2]
      _ = x + w - delta := by ring
  have e_sum : lam1 + lam2 = x + w := by
    calc lam1 + lam2 = (x + w + delta) / 2 + (x + w - delta) / 2 := by rw [h_lam1, h_lam2]
      _ = x + w := by ring
  have e_prod : lam1 * lam2 = 1 := by
    calc lam1 * lam2 = (x + w + delta) * (x + w - delta) / 4 := by rw [h_lam1, h_lam2]; ring
      _ = ((x + w)^2 - delta^2) / 4 := by ring
      _ = ((x + w)^2 - ((x + w)^2 - 4)) / 4 := by rw [h_delta]
      _ = 1 := by ring
  have h00 (a b c d : ℂ) : !![a, b; c, d] 0 0 = a := rfl
  have h01 (a b c d : ℂ) : !![a, b; c, d] 0 1 = b := rfl
  have h10 (a b c d : ℂ) : !![a, b; c, d] 1 0 = c := rfl
  have h11 (a b c d : ℂ) : !![a, b; c, d] 1 1 = d := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * (lam1 - w) + y * z = x * lam1 - x * w + y * z := by ring
      _ = x * lam1 - (x * w - y * z) := by ring
      _ = x * lam1 - 1 := by rw [h_det]
      _ = x * lam1 - lam1 * lam2 := by rw [e_prod]
      _ = lam1 * (x - lam2) := by ring
      _ = lam1 * (x - ((x + w) - lam1)) := by rw [← e_sum]; ring
      _ = lam1 * (lam1 - w) := by ring
      _ = (lam1 - w) * lam1 + (lam2 - w) * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * (lam2 - w) + y * z = x * lam2 - x * w + y * z := by ring
      _ = x * lam2 - (x * w - y * z) := by ring
      _ = x * lam2 - 1 := by rw [h_det]
      _ = x * lam2 - lam1 * lam2 := by rw [e_prod]
      _ = lam2 * (x - lam1) := by ring
      _ = lam2 * (x - ((x + w) - lam2)) := by rw [← e_sum]; ring
      _ = lam2 * (lam2 - w) := by ring
      _ = (lam1 - w) * 0 + (lam2 - w) * lam2 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc z * (lam1 - w) + w * z = z * lam1 - z * w + w * z := by ring
      _ = z * lam1 + z * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc z * (lam2 - w) + w * z = z * lam2 - z * w + w * z := by ring
      _ = z * 0 + z * lam2 := by ring

lemma sl2c_jordan_case2 (x y w : ℂ) (_ : x * w = 1) :
  !![x, y; 0, w] * !![1, y; 0, w - x] = !![1, y; 0, w - x] * !![x, 0; 0, w] := by
  have h00 (a b c d : ℂ) : !![a, b; c, d] 0 0 = a := rfl
  have h01 (a b c d : ℂ) : !![a, b; c, d] 0 1 = b := rfl
  have h10 (a b c d : ℂ) : !![a, b; c, d] 1 0 = c := rfl
  have h11 (a b c d : ℂ) : !![a, b; c, d] 1 1 = d := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * 1 + y * 0 = x := by ring
      _ = 1 * x + y * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * y + y * (w - x) = y * w := by ring
      _ = 1 * 0 + y * w := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc 0 * 1 + w * 0 = 0 := by ring
      _ = 0 * x + (w - x) * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc 0 * y + w * (w - x) = (w - x) * w := by ring
      _ = 0 * 0 + (w - x) * w := by ring

lemma sl2c_jordan_case3 (x y z w c : ℂ) (h_det : x * w - y * z = 1)
  (h_delta : (x + w) ^ 2 = 4) (h_c : 2 * c = x + w) :
  !![x, y; z, w] * !![c - w, 1; z, 0] = !![c - w, 1; z, 0] * !![c, 1; 0, c] := by
  have h_c2 : c ^ 2 = 1 := by
    calc c ^ 2 = (2 * c) ^ 2 / 4 := by ring
      _ = (x + w) ^ 2 / 4 := by rw [h_c]
      _ = 4 / 4 := by rw [h_delta]
      _ = 1 := by ring
  have h_w : w = 2 * c - x := by
    calc w = (x + w) - x := by ring
      _ = 2 * c - x := by rw [← h_c]
  have h00 (a b c d : ℂ) : !![a, b; c, d] 0 0 = a := rfl
  have h01 (a b c d : ℂ) : !![a, b; c, d] 0 1 = b := rfl
  have h10 (a b c d : ℂ) : !![a, b; c, d] 1 0 = c := rfl
  have h11 (a b c d : ℂ) : !![a, b; c, d] 1 1 = d := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * (c - w) + y * z = x * c - x * w + y * z := by ring
      _ = x * c - (x * w - y * z) := by ring
      _ = x * c - 1 := by rw [h_det]
      _ = x * c - c ^ 2 := by rw [h_c2]
      _ = c * (x - c) := by ring
      _ = c * (x - (2 * c - c)) := by ring
      _ = c * (x - (x + w - c)) := by rw [← h_c]
      _ = c * (c - w) := by ring
      _ = (c - w) * c + 1 * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc x * 1 + y * 0 = x := by ring
      _ = (x + w) - w := by ring
      _ = 2 * c - w := by rw [← h_c]
      _ = (c - w) * 1 + 1 * c := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc z * (c - w) + w * z = z * c - z * w + w * z := by ring
      _ = z * c + 0 * 0 := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc z * 1 + w * 0 = z := by ring
      _ = z * 1 + 0 * c := by ring

lemma P_c_trick (P V D : Matrix (Fin 2) (Fin 2) ℂ) (h : P * V = V * D) (c : ℂ) :
  P * (c • V) = (c • V) * D := by
  calc P * (c • V) = c • (P * V) := by exact Matrix.mul_smul P c V
    _ = c • (V * D) := by rw [h]
    _ = (c • V) * D := by exact Eq.symm (Matrix.smul_mul c V D)

lemma P_c_inv_trick (P P_c D : Matrix (Fin 2) (Fin 2) ℂ)
    (h : P * P_c = P_c * D) (h_inv : P_c * P_c⁻¹ = 1) :
  P = P_c * D * P_c⁻¹ := by
  calc P = P * 1 := by rw [Matrix.mul_one]
    _ = P * (P_c * P_c⁻¹) := by rw [← h_inv]
    _ = (P * P_c) * P_c⁻¹ := by rw [Matrix.mul_assoc]
    _ = (P_c * D) * P_c⁻¹ := by rw [h]
    _ = P_c * D * P_c⁻¹ := by rw [Matrix.mul_assoc]

lemma sl2c_jordan_decomp_proof_case1 (x y z w : ℂ) (h_det : x * w - y * z = 1)
    (hz : z ≠ 0) (h_tr : (x + w) ^ 2 ≠ 4) :
    ∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0),
      !![x, y; z, w] = P_c.val * (diag_matrix c hc).val * P_c.val⁻¹ := by
  obtain ⟨delta, h_delta2⟩ : ∃ delta : ℂ, delta ^ 2 = (x + w) ^ 2 - 4 :=
    IsAlgClosed.exists_pow_nat_eq ((x + w) ^ 2 - 4) (by decide : 0 < 2)
  have h_delta_ne_0 : delta ≠ 0 := by
    intro h
    have h1 : delta ^ 2 = 0 := by
      calc delta ^ 2 = 0 ^ 2 := by rw [h]
        _ = 0 := by ring
    rw [h1] at h_delta2
    have h2 : (x + w) ^ 2 = 4 := by
      calc (x + w) ^ 2 = (x + w) ^ 2 - 4 + 4 := by ring
        _ = 0 + 4 := by rw [← h_delta2]
        _ = 4 := by ring
    exact h_tr h2
  let lam1 := (x + w + delta) / 2
  let lam2 := (x + w - delta) / 2
  have h_comm : !![x, y; z, w] * !![lam1 - w, lam2 - w; z, z] =
      !![lam1 - w, lam2 - w; z, z] * !![lam1, 0; 0, lam2] :=
    sl2c_jordan_case1 x y z w h_det delta h_delta2 lam1 lam2 rfl rfl
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![lam1 - w, lam2 - w; z, z]
  have h_det_V : V.det = z * delta := by
    calc V.det = (lam1 - w) * z - (lam2 - w) * z := by simp [V, Matrix.det_fin_two]
      _ = z * (lam1 - lam2) := by ring
      _ = z * (((x + w + delta) / 2) - ((x + w - delta) / 2)) := rfl
      _ = z * delta := by ring
  have h_det_V_ne_0 : V.det ≠ 0 := by
    rw [h_det_V]
    intro h
    cases mul_eq_zero.mp h with
    | inl h2 => exact hz h2
    | inr h3 => exact h_delta_ne_0 h3
  obtain ⟨sq, h_sq2⟩ : ∃ sq : ℂ, sq ^ 2 = V.det ⁻¹ :=
    IsAlgClosed.exists_pow_nat_eq (V.det ⁻¹) (by decide : 0 < 2)
  let P_c_val := sq • V
  have h_det_Pc : P_c_val.det = 1 := by
    calc P_c_val.det = sq ^ 2 * V.det := by
          have hd2 : (sq • V).det = sq ^ (Fintype.card (Fin 2)) * V.det := Matrix.det_smul V sq
          have hcard : Fintype.card (Fin 2) = 2 := rfl
          rwa [hcard] at hd2
      _ = V.det ⁻¹ * V.det := by rw [h_sq2]
      _ = 1 := by exact inv_mul_cancel₀ h_det_V_ne_0
  let P_c : SpecialLinearGroup (Fin 2) ℂ := ⟨P_c_val, h_det_Pc⟩
  let c := lam1
  have hc : c ≠ 0 := by
    intro h
    have h2 : x + w + delta = 0 := by
      calc x + w + delta = ((x + w + delta) / 2) * 2 := by ring
        _ = c * 2 := rfl
        _ = 0 * 2 := by rw [h]
        _ = 0 := by ring
    have h3 : delta = -(x + w) := by
      calc delta = x + w + delta - (x + w) := by ring
        _ = 0 - (x + w) := by rw [h2]
        _ = -(x + w) := by ring
    have h4 : delta ^ 2 = (x + w) ^ 2 := by
      calc delta ^ 2 = (-(x + w)) ^ 2 := by rw [h3]
        _ = (x + w) ^ 2 := by ring
    have h5 : (x + w) ^ 2 = (x + w) ^ 2 - 4 := by
      calc (x + w) ^ 2 = delta ^ 2 := by rw [h4]
        _ = (x + w) ^ 2 - 4 := h_delta2
    have h6 : (x + w) ^ 2 - (x + w) ^ 2 = (x + w) ^ 2 - 4 - (x + w) ^ 2 :=
      congrArg (fun u => u - (x + w) ^ 2) h5
    have h7 : (0 : ℂ) = -4 := by
      calc (0 : ℂ) = (x + w) ^ 2 - (x + w) ^ 2 := by ring
        _ = (x + w) ^ 2 - 4 - (x + w) ^ 2 := h6
        _ = -4 := by ring
    exact absurd h7 (by norm_num)
  use P_c, c, hc
  have hc_inv : c⁻¹ = lam2 := by
    have hc2 : c * lam2 = 1 := by
      calc c * lam2 = ((x + w + delta) / 2) * ((x + w - delta) / 2) := rfl
        _ = ((x + w) ^ 2 - delta ^ 2) / 4 := by ring
        _ = ((x + w) ^ 2 - ((x + w) ^ 2 - 4)) / 4 := by rw [h_delta2]
        _ = 4 / 4 := by ring
        _ = 1 := by norm_num
    calc c⁻¹ = c⁻¹ * 1 := by ring
      _ = c⁻¹ * (c * lam2) := by rw [← hc2]
      _ = (c⁻¹ * c) * lam2 := by rw [mul_assoc]
      _ = 1 * lam2 := by rw [inv_mul_cancel₀ hc]
      _ = lam2 := by ring
  have h_diag_eq : (diag_matrix c hc).val = !![lam1, 0; 0, lam2] := by
    have h_diag : (diag_matrix c hc).val = !![c, 0; 0, c⁻¹] := rfl
    calc (diag_matrix c hc).val = !![c, 0; 0, c⁻¹] := h_diag
      _ = !![lam1, 0; 0, lam2] := by rw [hc_inv]
  have h_comm_smul : !![x, y; z, w] * P_c_val = P_c_val * !![lam1, 0; 0, lam2] :=
    P_c_trick !![x, y; z, w] V !![lam1, 0; 0, lam2] h_comm sq
  rw [h_diag_eq]
  have h_inv : P_c_val * P_c_val⁻¹ = 1 := by
    have hd_ne : P_c_val.det ≠ 0 := by rw [h_det_Pc]; exact one_ne_zero
    have hd_unit : IsUnit P_c_val.det := isUnit_iff_ne_zero.mpr hd_ne
    exact Matrix.mul_nonsing_inv P_c_val hd_unit
  exact P_c_inv_trick !![x, y; z, w] P_c_val !![lam1, 0; 0, lam2] h_comm_smul h_inv

lemma sl2c_jordan_decomp_proof_case2 (x y w : ℂ) (h_det : x * w = 1) (h_eq : x ≠ w) :
    ∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0),
      !![x, y; 0, w] = P_c.val * (diag_matrix c hc).val * P_c.val⁻¹ := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![1, y; 0, w - x]
  have h_comm : !![x, y; 0, w] * V = V * !![x, 0; 0, w] := sl2c_jordan_case2 x y w h_det
  obtain ⟨sq, h_sq2⟩ : ∃ sq : ℂ, sq ^ 2 = (w - x) ⁻¹ :=
    IsAlgClosed.exists_pow_nat_eq ((w - x) ⁻¹) (by decide : 0 < 2)
  let P_c_val := sq • V
  have h_det_V : V.det = w - x := by
    simp [V, Matrix.det_fin_two]
  have h_det_Pc : P_c_val.det = 1 := by
    calc P_c_val.det = sq ^ 2 * V.det := by
          have hd : P_c_val.det = sq ^ 2 * V.det := by
            have hd2 : (sq • V).det = sq ^ (Fintype.card (Fin 2)) * V.det := Matrix.det_smul V sq
            have hcard : Fintype.card (Fin 2) = 2 := rfl
            rwa [hcard] at hd2
          exact hd
      _ = (w - x) ⁻¹ * (w - x) := by rw [h_sq2, h_det_V]
      _ = 1 := by exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h_eq))
  let P_c : SpecialLinearGroup (Fin 2) ℂ := ⟨P_c_val, h_det_Pc⟩
  use P_c, x
  have hx_ne_0 : x ≠ 0 := by
    intro h
    rw [h, zero_mul] at h_det
    exact zero_ne_one h_det
  use hx_ne_0
  have h_diag : (diag_matrix x hx_ne_0).val = !![x, 0; 0, x⁻¹] := rfl
  have h_w_inv : w = x⁻¹ := by
    calc w = 1 * w := by ring
      _ = (x⁻¹ * x) * w := by rw [inv_mul_cancel₀ hx_ne_0]
      _ = x⁻¹ * (x * w) := by ring
      _ = x⁻¹ * 1 := by rw [h_det]
      _ = x⁻¹ := by ring
  have h_diag_eq : (diag_matrix x hx_ne_0).val = !![x, 0; 0, w] := by
    rw [h_diag, h_w_inv]
  have h_comm_smul : !![x, y; 0, w] * P_c_val = P_c_val * !![x, 0; 0, w] :=
    P_c_trick !![x, y; 0, w] V !![x, 0; 0, w] h_comm sq
  rw [h_diag_eq]
  have h_inv : P_c_val * P_c_val⁻¹ = 1 := by
    have hd_ne : P_c_val.det ≠ 0 := by rw [h_det_Pc]; exact one_ne_zero
    have hd_unit : IsUnit P_c_val.det := isUnit_iff_ne_zero.mpr hd_ne
    exact Matrix.mul_nonsing_inv P_c_val hd_unit
  exact P_c_inv_trick !![x, y; 0, w] P_c_val !![x, 0; 0, w] h_comm_smul h_inv

lemma sl2c_jordan_decomp_proof_case3 (x y z w : ℂ) (h_det : x * w - y * z = 1) (hz : z ≠ 0)
    (h_tr : (x + w) ^ 2 = 4) :
    ∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (s_a : ℂ) (_ : s_a = 1 ∨ s_a = -1),
      !![x, y; z, w] = P_c.val * !![s_a, a; 0, s_a] * P_c.val⁻¹ := by
  have hs : (x + w) / 2 = 1 ∨ (x + w) / 2 = -1 := by
    have h1 : ((x + w) / 2) ^ 2 = 1 := by
      calc ((x + w) / 2) ^ 2 = (x + w) ^ 2 / 4 := by ring
        _ = 4 / 4 := by rw [h_tr]
        _ = 1 := by norm_num
    have h2 : (((x + w) / 2) - 1) * (((x + w) / 2) + 1) = 0 := by
      calc (((x + w) / 2) - 1) * (((x + w) / 2) + 1) = ((x + w) / 2) ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := by ring
    cases mul_eq_zero.mp h2 with
    | inl h3 => left; exact sub_eq_zero.mp h3
    | inr h4 => right; exact eq_neg_iff_add_eq_zero.mpr h4
  rcases hs with h1 | h2
  · let s_a : ℂ := 1
    have h_s : s_a = 1 ∨ s_a = -1 := Or.inl rfl
    have h_trace : 2 * s_a = x + w := by
      calc 2 * s_a = 2 * 1 := rfl
        _ = 2 * ((x + w) / 2) := by rw [h1]
        _ = x + w := by ring
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![s_a - w, 1; z, 0]
    have h_comm : !![x, y; z, w] * V = V * !![s_a, 1; 0, s_a] :=
      sl2c_jordan_case3 x y z w s_a h_det h_tr h_trace
    obtain ⟨sq, h_sq2⟩ : ∃ sq : ℂ, sq ^ 2 = (-z) ⁻¹ :=
      IsAlgClosed.exists_pow_nat_eq ((-z) ⁻¹) (by decide : 0 < 2)
    let P_c_val := sq • V
    have h_det_V : V.det = -z := by
      simp [V, Matrix.det_fin_two]
    have h_det_Pc : P_c_val.det = 1 := by
      calc P_c_val.det = sq ^ 2 * V.det := by
            have hd2 : (sq • V).det = sq ^ (Fintype.card (Fin 2)) * V.det := Matrix.det_smul V sq
            have hcard : Fintype.card (Fin 2) = 2 := rfl
            rwa [hcard] at hd2
        _ = (-z) ⁻¹ * (-z) := by rw [h_sq2, h_det_V]
        _ = 1 := by exact inv_mul_cancel₀ (neg_ne_zero.mpr hz)
    let P_c : SpecialLinearGroup (Fin 2) ℂ := ⟨P_c_val, h_det_Pc⟩
    use P_c, 1, s_a, h_s
    have h_comm_smul : !![x, y; z, w] * P_c_val = P_c_val * !![s_a, 1; 0, s_a] :=
      P_c_trick !![x, y; z, w] V !![s_a, 1; 0, s_a] h_comm sq
    have h_inv : P_c_val * P_c_val⁻¹ = 1 := by
      have hd_ne : P_c_val.det ≠ 0 := by rw [h_det_Pc]; exact one_ne_zero
      have hd_unit : IsUnit P_c_val.det := isUnit_iff_ne_zero.mpr hd_ne
      exact Matrix.mul_nonsing_inv P_c_val hd_unit
    exact P_c_inv_trick !![x, y; z, w] P_c_val !![s_a, 1; 0, s_a] h_comm_smul h_inv
  · let s_a : ℂ := -1
    have h_s : s_a = 1 ∨ s_a = -1 := Or.inr rfl
    have h_trace : 2 * s_a = x + w := by
      calc 2 * s_a = 2 * (-1) := rfl
        _ = 2 * ((x + w) / 2) := by rw [h2]
        _ = x + w := by ring
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![s_a - w, 1; z, 0]
    have h_comm : !![x, y; z, w] * V = V * !![s_a, 1; 0, s_a] :=
      sl2c_jordan_case3 x y z w s_a h_det h_tr h_trace
    obtain ⟨sq, h_sq2⟩ : ∃ sq : ℂ, sq ^ 2 = (-z) ⁻¹ :=
      IsAlgClosed.exists_pow_nat_eq ((-z) ⁻¹) (by decide : 0 < 2)
    let P_c_val := sq • V
    have h_det_V : V.det = -z := by
      simp [V, Matrix.det_fin_two]
    have h_det_Pc : P_c_val.det = 1 := by
      calc P_c_val.det = sq ^ 2 * V.det := by
            have hd2 : (sq • V).det = sq ^ (Fintype.card (Fin 2)) * V.det := Matrix.det_smul V sq
            have hcard : Fintype.card (Fin 2) = 2 := rfl
            rwa [hcard] at hd2
        _ = (-z) ⁻¹ * (-z) := by rw [h_sq2, h_det_V]
        _ = 1 := by exact inv_mul_cancel₀ (neg_ne_zero.mpr hz)
    let P_c : SpecialLinearGroup (Fin 2) ℂ := ⟨P_c_val, h_det_Pc⟩
    use P_c, 1, s_a, h_s
    have h_comm_smul : !![x, y; z, w] * P_c_val = P_c_val * !![s_a, 1; 0, s_a] :=
      P_c_trick !![x, y; z, w] V !![s_a, 1; 0, s_a] h_comm sq
    have h_inv : P_c_val * P_c_val⁻¹ = 1 := by
      have hd_ne : P_c_val.det ≠ 0 := by rw [h_det_Pc]; exact one_ne_zero
      have hd_unit : IsUnit P_c_val.det := isUnit_iff_ne_zero.mpr hd_ne
      exact Matrix.mul_nonsing_inv P_c_val hd_unit
    exact P_c_inv_trick !![x, y; z, w] P_c_val !![s_a, 1; 0, s_a] h_comm_smul h_inv

lemma sl2c_jordan_decomp (P : SpecialLinearGroup (Fin 2) ℂ) :
    (∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0),
      P.val = P_c.val * (diag_matrix c hc).val * P_c.val⁻¹) ∨
    (∃ (P_c : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (s_a : ℂ) (_ : s_a = 1 ∨ s_a = -1),
      P.val = P_c.val * !![s_a, a; 0, s_a] * P_c.val⁻¹) := by
  set x := P.val 0 0
  set y := P.val 0 1
  set z := P.val 1 0
  set w := P.val 1 1
  have h_P_val : P.val = !![x, y; z, w] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h_det : x * w - y * z = 1 := by
    have h := P.property
    rw [h_P_val] at h
    have h_det_val : (!![x, y; z, w] : Matrix (Fin 2) (Fin 2) ℂ).det = x * w - y * z := by
      calc (!![x, y; z, w] : Matrix (Fin 2) (Fin 2) ℂ).det =
          !![x, y; z, w] 0 0 * !![x, y; z, w] 1 1 - !![x, y; z, w] 0 1 * !![x, y; z, w] 1 0 := by
            simp [Matrix.det_fin_two]
        _ = x * w - y * z := by rw [h00, h01, h10, h11]
    rwa [h_det_val] at h
  by_cases hz : z = 0
  · by_cases h_eq : x = w
    · right
      have hx2 : x ^ 2 = 1 := by
        calc x ^ 2 = x * x := by ring
          _ = x * w := by rw [← h_eq]
          _ = x * w - y * 0 := by ring
          _ = x * w - y * z := by rw [hz]
          _ = 1 := h_det
      have hs : x = 1 ∨ x = -1 := by
        have h1 : x ^ 2 - 1 = 0 := by rw [hx2, sub_self]
        have h2 : (x - 1) * (x + 1) = 0 := by
          calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
            _ = 0 := h1
        cases mul_eq_zero.mp h2 with
        | inl h3 => left; exact sub_eq_zero.mp h3
        | inr h4 => right; exact eq_neg_iff_add_eq_zero.mpr h4
      use 1, y, x, hs
      have hone : (1 : SpecialLinearGroup (Fin 2) ℂ).val = 1 := rfl
      have hinv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by simp
      rw [h_P_val, hz, h_eq, hone, hinv, Matrix.mul_one, Matrix.one_mul]
    · left
      have hd : x * w = 1 := by
        calc x * w = x * w - y * 0 := by ring
          _ = x * w - y * z := by rw [hz]
          _ = 1 := h_det
      obtain ⟨P_c, c, hc, h_decomp⟩ := sl2c_jordan_decomp_proof_case2 x y w hd h_eq
      use P_c, c, hc
      rw [h_P_val, hz]
      exact h_decomp
  · by_cases h_tr : (x + w) ^ 2 = 4
    · right
      obtain ⟨P_c, a, s_a, h_s, h_decomp⟩ := sl2c_jordan_decomp_proof_case3 x y z w h_det hz h_tr
      use P_c, a, s_a, h_s
      rw [h_P_val]
      exact h_decomp
    · left
      obtain ⟨P_c, c, hc, h_decomp⟩ := sl2c_jordan_decomp_proof_case1 x y z w h_det hz h_tr
      use P_c, c, hc
      rw [h_P_val]
      exact h_decomp

lemma M_eq_explicit_diag (P P_c : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hP_eq : P = P_c * (diag_matrix c hc) * P_c⁻¹)
    (L L_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : (spinorPhi (P_c, sl2c_conj P_c)).val.val = Matrix.map L (fun x => (x : ℂ)))
    (hL_inv : (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val = Matrix.map L_inv (fun x => (x : ℂ))) :
    ∃ M : RealLorentzLieAlgebra,
      spinorPhi (P, (sl2c_conj P)⁻¹) = exp_iM M ∧
      M.val = 2 • (L * M_D c * L_inv) := by
  have h_exp_d : (spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val =
      NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ))) := by
    ext i j
    fin_cases i <;> fin_cases j
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 0 0 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 0 0
      exact spinorPhi_S_matrix_to_M_diag_eq_0_0 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 0 1 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 0 1
      exact spinorPhi_S_matrix_to_M_diag_eq_0_1 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 0 2 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 0 2
      exact spinorPhi_S_matrix_to_M_diag_eq_0_2 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 0 3 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 0 3
      exact spinorPhi_S_matrix_to_M_diag_eq_0_3 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 1 0 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 1 0
      exact spinorPhi_S_matrix_to_M_diag_eq_1_0 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 1 1 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 1 1
      exact spinorPhi_S_matrix_to_M_diag_eq_1_1 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 1 2 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 1 2
      exact spinorPhi_S_matrix_to_M_diag_eq_1_2 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 1 3 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 1 3
      exact spinorPhi_S_matrix_to_M_diag_eq_1_3 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 2 0 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 2 0
      exact spinorPhi_S_matrix_to_M_diag_eq_2_0 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 2 1 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 2 1
      exact spinorPhi_S_matrix_to_M_diag_eq_2_1 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 2 2 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 2 2
      exact spinorPhi_S_matrix_to_M_diag_eq_2_2 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 2 3 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 2 3
      exact spinorPhi_S_matrix_to_M_diag_eq_2_3 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 3 0 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 3 0
      exact spinorPhi_S_matrix_to_M_diag_eq_3_0 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 3 1 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 3 1
      exact spinorPhi_S_matrix_to_M_diag_eq_3_1 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 3 2 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 3 2
      exact spinorPhi_S_matrix_to_M_diag_eq_3_2 c hc
    · change ((spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val) 3 3 =
          (NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ)))) 3 3
      exact spinorPhi_S_matrix_to_M_diag_eq_3_3 c hc
  have h_lorentz := M_D_lorentz c
  have h_L_inv_eq := spinorPhi_S_matrix_to_M_aux_c P_c L hL L_inv hL_inv
  have hL_lorentz := spinorPhi_S_matrix_to_M_aux_b P_c L hL
  have hM_lorentz :=
    spinorPhi_S_matrix_to_M_aux_d (M_D c) L L_inv
      hL_lorentz h_L_inv_eq.1 h_L_inv_eq.2 h_lorentz
  have hM_lorentz2 : (2 • (L * M_D c * L_inv))ᵀ * minkowskiMetricReal +
      minkowskiMetricReal * (2 • (L * M_D c * L_inv)) = 0 := by
    rw [Matrix.transpose_smul]
    have h1 : (2 • (L * M_D c * L_inv)ᵀ) * minkowskiMetricReal =
        2 • ((L * M_D c * L_inv)ᵀ * minkowskiMetricReal) := Matrix.smul_mul 2 _ _
    have h2 : minkowskiMetricReal * (2 • (L * M_D c * L_inv)) =
        2 • (minkowskiMetricReal * (L * M_D c * L_inv)) := Matrix.mul_smul _ 2 _
    rw [h1, h2, ← smul_add, hM_lorentz, smul_zero]
  let M : RealLorentzLieAlgebra := ⟨2 • (L * M_D c * L_inv), hM_lorentz2⟩
  use M
  constructor
  · have h_e := spinorPhi_S_matrix_to_M_aux_e P P_c (diag_matrix c hc) hP_eq
    ext i j
    have h_val : ((exp_iM M).val.val) =
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_D c * L_inv) (fun x => (x : ℂ)))) := by
      change NormedSpace.exp (I • real_matrix_to_complex M.val) = _
      have hM_val : M.val = 2 • (L * M_D c * L_inv) := rfl
      rw [hM_val]
      have h_eq : I • real_matrix_to_complex (2 • (L * M_D c * L_inv)) =
          ((2 * Complex.I) : ℂ) • Matrix.map (L * M_D c * L_inv) (fun x => (x : ℂ)) := by
        ext k l
        simp only [real_matrix_to_complex, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        push_cast
        ring
      rw [h_eq]
    have h_val_ij : ((exp_iM M).val.val) i j =
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_D c * L_inv) (fun x => (x : ℂ)))) i j := by
      rw [h_val]
    rw [h_val_ij]
    have h_symm := exp_conj_complex L (M_D c) L_inv h_L_inv_eq.1 h_L_inv_eq.2
    have h_symm_val :
        (NormedSpace.exp (((2 * Complex.I) : ℂ) •
          Matrix.map (L * M_D c * L_inv) (fun x => (x : ℂ)))) i j =
        (Matrix.map L (fun x => (x : ℂ)) *
          NormedSpace.exp (((2 * Complex.I) : ℂ) • Matrix.map (M_D c) (fun x => (x : ℂ))) *
          Matrix.map L_inv (fun x => (x : ℂ))) i j := by
      rw [h_symm]
    rw [h_symm_val]
    have h_e_val : ((spinorPhi (P, (sl2c_conj P)⁻¹)).val.val) i j =
        ((spinorPhi (P_c, sl2c_conj P_c)).val.val *
          (spinorPhi (diag_matrix c hc, (sl2c_conj (diag_matrix c hc))⁻¹)).val.val *
          (spinorPhi (P_c⁻¹, sl2c_conj P_c⁻¹)).val.val) i j := by rw [h_e]
    rw [h_e_val, hL, hL_inv, h_exp_d]
  · rfl

