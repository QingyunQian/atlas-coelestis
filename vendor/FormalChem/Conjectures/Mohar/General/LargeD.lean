import Conjectures.Mohar.General.Integrality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Polynomial
open Classical

namespace MoharGeneral
namespace LargeD

noncomputable section

private def r : ℝ := 11 / 10
private def k : ℝ := 50 / 121
private def ρ : ℝ := 18 / 5
private def δ : ℝ := 1 / 2000

private def D (s : ℝ) : ℝ := s ^ 2 - s + 1
private def Y (s : ℝ) : ℝ := s ^ 2 + 3 * s + 1
private def V (s : ℝ) : ℝ := D s * Y s
private def K (s : ℝ) : ℝ := k * s
private def T (s : ℝ) : ℝ := ρ / D s ^ 2
private def e (s : ℝ) : ℝ := (K s - T s) / V s
private def w (s : ℝ) : ℝ := r / Real.sqrt s
private def B (s : ℝ) : ℝ := 1 / (2 * s) + 4 * e s * r ^ 2
private def S (s : ℝ) : ℝ := 4 * K s * s + 16 * e s * s ^ 3 - B s
private def g (s : ℝ) : ℝ := S s - 1 / (2 * s)
private def A (s : ℝ) : ℝ := Real.log (2 * r * Real.sqrt s) - 1 / 2 + δ
private def U (s : ℝ) : ℝ := Real.log (2 * s / g s) - 1

-- The argument of q is the translated variable x - s.
private def q (s z : ℝ) : ℝ := A s + B s * z + K s * z ^ 2 - e s * z ^ 3 * (4 * s + z)
private def jump (s : ℝ) : ℝ := q s (-2 * s) - U s
private def φ (s x : ℝ) : ℝ := q s (x - s) - (if x < -s then jump s else 0)

private theorem r_pos : 0 < r := by norm_num [r]
private theorem k_pos : 0 < k := by norm_num [k]
private theorem ρ_pos : 0 < ρ := by norm_num [ρ]
private theorem δ_pos : 0 < δ := by norm_num [δ]

private structure Bounds (s : ℝ) : Prop where
  s_pos : 0 < s
  D_min : 30 ≤ D s
  D_scale : 12 * s ≤ 5 * D s
  Y_pos : 0 < Y s
  V_min : s ^ 4 ≤ V s
  K_min : 2 ≤ K s
  T_pos : 0 < T s
  T_max : T s ≤ 1 / 250
  e_pos : 0 < e s
  e_scale : e s * s ^ 3 ≤ k
  e_max : e s ≤ 1 / 500
  w_pos : 0 < w s
  w_max : w s ≤ 11 / 24
  B_pos : 0 < B s
  B_max : B s ≤ 1 / 10
  g_min : 2 * s < g s
  A_min : δ ≤ A s
  eV : e s * V s = K s - T s
  w_sq : s * w s ^ 2 = r ^ 2

private theorem bounds {s : ℝ} (hs : 6 ≤ s) : Bounds s := by
  have hs₀ : 0 < s := by linarith
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [sq_nonneg (s - 6), hs]
  have hs₃ : 216 ≤ s ^ 3 := by
    nlinarith only [mul_le_mul hs₂ hs (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg s)]
  have hD : 30 ≤ D s := by unfold D; nlinarith only [hs, sq_nonneg (s - 6)]
  have hD₀ : 0 < D s := by linarith
  have hDY : 12 * s ≤ 5 * D s := by unfold D; nlinarith only [hs, sq_nonneg (s - 6)]
  have hY : 0 < Y s := by unfold Y; positivity
  have hV₀ : 0 < V s := mul_pos hD₀ hY
  have hV : s ^ 4 ≤ V s := by
    unfold V D Y
    have heq : (s ^ 2 - s + 1) * (s ^ 2 + 3 * s + 1) - s ^ 4 =
        2 * s ^ 2 * (s - 1) + s ^ 2 + 2 * s + 1 := by ring
    have hsub : 0 ≤ s - 1 := by linarith
    have := mul_nonneg (show 0 ≤ 2 * s ^ 2 by positivity) hsub
    linarith only [heq, this, sq_nonneg s, hs₀]
  have hK : 2 ≤ K s := by unfold K k; linarith
  have hT₀ : 0 < T s := div_pos ρ_pos (pow_pos hD₀ _)
  have hT : T s ≤ 1 / 250 := by
    unfold T
    apply (div_le_iff₀ (pow_pos hD₀ _)).mpr
    unfold ρ
    nlinarith only [hD, sq_nonneg (D s - 30)]
  have he₀ : 0 < e s := div_pos (by linarith) hV₀
  have heV : e s * V s = K s - T s := div_mul_cancel₀ _ hV₀.ne'
  have heprod := mul_le_mul_of_nonneg_left hV he₀.le
  have heks : e s * s ^ 4 ≤ k * s := by
    rw [heV] at heprod
    exact heprod.trans (sub_le_self _ hT₀.le)
  have hek : e s * s ^ 3 ≤ k := by
    apply le_of_mul_le_mul_right _ hs₀
    calc
      e s * s ^ 3 * s = e s * s ^ 4 := by ring
      _ ≤ _ := heks
  have he : e s ≤ 1 / 500 := by
    have hm := mul_le_mul_of_nonneg_left hs₃ he₀.le
    unfold k at hek
    linarith
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.2 hs₀
  have hroot₂ := Real.sq_sqrt hs₀.le
  have hroot_lb : 12 / 5 ≤ Real.sqrt s := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt s + 12 / 5 by positivity)
    nlinarith only [this, hs, hroot₂]
  have hw₀ : 0 < w s := div_pos r_pos hroot
  have hw : w s ≤ 11 / 24 := by
    unfold w r
    apply (div_le_iff₀ hroot).mpr
    linarith
  have hws : s * w s ^ 2 = r ^ 2 := by
    rw [w, div_pow, hroot₂, mul_div_cancel₀ _ hs₀.ne']
  have hinv : 1 / (2 * s) ≤ 1 / 12 := by
    apply (div_le_iff₀ (show 0 < 2 * s by positivity)).mpr
    linarith
  have hB₀ : 0 < B s := by unfold B; positivity
  have hB : B s ≤ 1 / 10 := by unfold B r; linarith only [hinv, he]
  have hg : 2 * s < g s := by
    unfold g S
    have h1 := mul_le_mul_of_nonneg_right hK hs₀.le
    have h2 : 0 ≤ 16 * e s * s ^ 3 := by positivity
    linarith only [hs, h1, h2, hB, hinv]
  have hA : δ ≤ A s := by
    have hl : Real.log 2 ≤ Real.log (2 * r * Real.sqrt s) := by
      apply Real.log_le_log (by norm_num)
      unfold r
      linarith
    have hlog := Real.log_two_gt_d9
    unfold A
    linarith only [hl, hlog]
  exact ⟨hs₀, hD, hDY, hY, hV, hK, hT₀, hT, he₀, hek, he, hw₀, hw,
    hB₀, hB, hg, hA, heV, hws⟩

private theorem q_factor {s : ℝ} (b : Bounds s) (z : ℝ) :
    q s z = A s + B s * z + T s * z ^ 2 + e s * z ^ 2 * (D s - z) * (Y s + z) := by
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hK : K s = T s + e s * (D s * Y s) := by
    have := b.eV
    unfold V at this
    linarith
  unfold q
  rw [hK]
  conv_rhs => rw [hY]
  conv_lhs => rw [hY]
  ring

private theorem q_neg_root {s : ℝ} (hs : 6 ≤ s) : A s ≤ q s (-2 * s) := by
  have b := bounds hs
  have h₁ : 0 ≤ 2 * K s * s - B s := by
    have := mul_le_mul_of_nonneg_right b.K_min b.s_pos.le
    linarith only [this, hs, b.B_max]
  unfold q
  have := mul_nonneg (show 0 ≤ 2 * s by positivity) h₁
  have : 0 ≤ 16 * e s * s ^ 4 := by have := b.e_pos; positivity
  linarith

private theorem jump_pos {s : ℝ} (hs : 6 ≤ s) : 0 < jump s := by
  have b := bounds hs
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hu : U s < 0 := by
    unfold U
    have h := Real.log_nonpos (div_nonneg (by positivity) hg.le)
      ((div_le_one hg).mpr b.g_min.le)
    linarith
  unfold jump
  linarith only [hu, q_neg_root hs, b.A_min, δ_pos]

-- The two logarithmic tangents used above the negative threshold.
private theorem log_central {s z y : ℝ} (b : Bounds s) (hz : -2 * s < z)
    (hy : 0 < y) (hab : |z| = w s * y) :
    Real.log ((s + z) ^ 2 - s ^ 2) ≤
      Real.log (2 * r * Real.sqrt s) + y - 1 + z / (2 * s) := by
  have hs := b.s_pos
  have hroot := Real.sqrt_pos.2 hs
  have hf : 0 < 1 + z / (2 * s) := by
    have h := (lt_div_iff₀ (show 0 < 2 * s by positivity)).2
      (show -1 * (2 * s) < z by linarith)
    linarith
  have hsw : 2 * s * w s = 2 * r * Real.sqrt s := by
    unfold w
    field_simp
    rw [Real.sq_sqrt hs.le, mul_comm]
  have hfac : |(s + z) ^ 2 - s ^ 2| = (2 * r * Real.sqrt s) * y * (1 + z / (2 * s)) := by
    rw [show (s + z) ^ 2 - s ^ 2 = z * (2 * s + z) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < 2 * s + z), hab, ← hsw]
    field_simp
  rw [← Real.log_abs, hfac, Real.log_mul (by have := r_pos; positivity) hf.ne',
    Real.log_mul (by have := r_pos; positivity) hy.ne']
  linarith only [Real.log_le_sub_one_of_pos hy, Real.log_le_sub_one_of_pos hf]

private theorem quadratic_eq {s z y : ℝ} (b : Bounds s) (hab : |z| = w s * y) :
    K s * z ^ 2 = y ^ 2 / 2 := by
  calc
    K s * z ^ 2 = k * s * |z| ^ 2 := by rw [sq_abs, K]
    _ = (k * (s * w s ^ 2)) * y ^ 2 := by rw [hab]; ring
    _ = _ := by rw [b.w_sq]; norm_num [k, r]; ring

private theorem central_difference {s z y : ℝ} (b : Bounds s) (hab : |z| = w s * y) :
    q s z - (Real.log (2 * r * Real.sqrt s) + y - 1 + z / (2 * s)) =
      δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  unfold q A B
  rw [quadratic_eq b hab]
  have hs := b.s_pos
  field_simp
  ring

private theorem near_root {s z y : ℝ} (b : Bounds s) (hy : 0 ≤ y) (hy₂ : y ≤ 2)
    (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have he := b.e_pos
  have hw := b.w_pos
  have hz₂ : z ^ 2 = w s ^ 2 * y ^ 2 := by
    rw [← sq_abs, hab, mul_pow]
  have hz₄ : z ^ 4 = w s ^ 4 * y ^ 4 := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = _ := by rw [hz₂]; ring
  have hfactor : z ^ 2 - w s ^ 2 = w s ^ 2 * (y + 1) * (y - 1) := by rw [hz₂]; ring
  have hcross :
      |4 * e s * s * z * (z ^ 2 - w s ^ 2)| =
        4 * e s * r ^ 2 * w s * (y * (y + 1)) * |y - 1| := by
    have hs := b.s_pos
    rw [hfactor]
    simp only [abs_mul, abs_of_pos he, abs_of_pos hs, abs_of_nonneg (sq_nonneg (w s)),
      abs_of_nonneg (show 0 ≤ y + 1 by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hab]
    calc
      _ = 4 * e s * (s * w s ^ 2) * w s * (y * (y + 1)) * |y - 1| := by ring
      _ = _ := by rw [b.w_sq]
  have hy6 : y * (y + 1) ≤ 6 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ y + 3 by positivity)]
  have hcross_le : 4 * e s * s * z * (z ^ 2 - w s ^ 2) ≤
      24 * e s * r ^ 2 * w s * |y - 1| := by
    refine (le_abs_self _).trans (hcross ▸ ?_)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy6 (show 0 ≤ 4 * e s * r ^ 2 * w s by positivity))
      (abs_nonneg (y - 1))
    linarith only [hh]
  have hy4 : y ^ 4 ≤ 1 + 15 * |y - 1| := by
    by_cases hy₁ : y ≤ 1
    · have hh : y ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hy hy₁ 4
      linarith only [hh, abs_nonneg (y - 1)]
    · have hy1 : 0 ≤ y - 1 := by linarith
      have hy_sq : y ^ 2 ≤ 4 := by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hy hy₂ 2
      have hh := mul_le_mul (show y + 1 ≤ 3 by linarith) (show y ^ 2 + 1 ≤ 5 by linarith)
        (show 0 ≤ y ^ 2 + 1 by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      rw [abs_of_nonneg hy1]
      nlinarith only [mul_le_mul_of_nonneg_right hh hy1]
  have hf := mul_le_mul_of_nonneg_left hy4 (show 0 ≤ e s * w s ^ 4 by positivity)
  have hw4 := pow_le_pow_left₀ hw.le b.w_max 4
  have hew4 := mul_le_mul b.e_max hw4 (by positivity : 0 ≤ w s ^ 4) (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hew := mul_le_mul b.e_max b.w_max hw.le (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hconstant : e s * w s ^ 4 ≤ 1 / 10000 := by
    linarith only [hew4]
  have hlinear : 24 * e s * r ^ 2 * w s + 15 * e s * w s ^ 4 ≤ 7 / 250 := by
    unfold r
    linarith only [hew, hew4]
  have hlin := mul_le_mul_of_nonneg_right hlinear (abs_nonneg (y - 1))
  have hsq := sq_nonneg (|y - 1| - 7 / 250)
  have hsq_eq := sq_abs (y - 1)
  have hrew :
      4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) =
        -(4 * e s * s * z * (z ^ 2 - w s ^ 2)) - e s * z ^ 4 := by
    rw [← b.w_sq]
    ring
  unfold δ at *
  nlinarith only [hrew, hz₄, congrArg (e s * ·) hz₄, hcross_le, hf, hconstant, hlin, hsq, hsq_eq]

private theorem central_left {s z y : ℝ} (b : Bounds s) (hz : -2 * s < z)
    (hz₀ : z < 0) (hy : 2 ≤ y) (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have he := b.e_pos
  have hw := b.w_pos
  have hsz := b.s_pos
  have hew := mul_le_mul b.e_max b.w_max hw.le (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hsmall : 4 * e s * r ^ 2 * w s ≤ 1 / 4 := by unfold r; linarith only [hew]
  have hlin := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ y by linarith)
  have hneg : -z = w s * y := by rwa [abs_of_neg hz₀] at hab
  have hz3 : z ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz₀.le
  have hquart : e s * z ^ 3 * (4 * s + z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he.le hz3) (by linarith)
  have hh := mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ 2 * y - 1 by linarith)
  have hl : 4 * e s * r ^ 2 * z = -(4 * e s * r ^ 2 * w s * y) := by
    calc
      _ = -(4 * e s * r ^ 2 * (-z)) := by ring
      _ = _ := by rw [hneg]; ring
  rw [hl]
  nlinarith only [hlin, hquart, hh, δ_pos]

private theorem central_right {s z y : ℝ} (b : Bounds s) (hz : 0 ≤ z)
    (hzD : z ≤ D s / 3) (hy : 2 ≤ y) (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have hs := b.s_pos
  have he := b.e_pos
  have hD : 0 < D s := by linarith only [b.D_min]
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hz_mul := mul_le_mul hzD (show 4 * s + z ≤ 4 * s + D s / 3 by linarith)
    (show 0 ≤ 4 * s + z by positivity) (by positivity : 0 ≤ D s / 3)
  have hD_mul := mul_nonneg hD.le (show 0 ≤ 5 * D s - 12 * s by linarith only [b.D_scale])
  have hcomp : z * (4 * s + z) ≤ V s / 4 := by
    unfold V
    rw [hY]
    nlinarith only [hz_mul, hD_mul]
  have hbnd := mul_le_mul_of_nonneg_left hcomp he.le
  have heK : e s * z * (4 * s + z) ≤ K s / 4 := by
    nlinarith only [hbnd, b.eV, b.T_pos]
  have hquart := mul_le_mul_of_nonneg_right heK (sq_nonneg z)
  have hlin : 0 ≤ 4 * e s * r ^ 2 * z := by positivity
  have hh := mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ 3 * y - 2 by linarith)
  nlinarith only [hquart, quadratic_eq b hab, hlin, hh, δ_pos]

private theorem log_endpoint {s : ℝ} (hs : 6 ≤ s) :
    Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) < A s + D s / (2 * s) + ρ := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [hs, sq_nonneg (s - 6)]
  have hs₄ : 1296 ≤ s ^ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₂) (show 0 ≤ s ^ 2 + 36 by positivity)]
  have h1 : (s ^ 2 + 1) ^ 2 - s ^ 2 ≤ s ^ 4 * (1 + 1 / 36 + 1 / 1296) := by
    nlinarith only [hs₄, mul_le_mul_of_nonneg_right hs₂ (sq_nonneg s)]
  have h2 : Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) ≤ 4 * Real.log s + (1 / 36 + 1 / 1296) := by
    have h := Real.log_le_log (by nlinarith only [hs₂, hs₄] :
      0 < (s ^ 2 + 1) ^ 2 - s ^ 2) h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 36 + 1 / 1296)
    linarith only [h, hh]
  have h3 : (7 / 2 : ℝ) * Real.log s - s / 2 ≤ 7 / 2 * Real.log 7 - 7 / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 7 by positivity)
    rw [Real.log_div hs₀.ne' (by norm_num)] at h
    linarith only [h]
  have h7 : Real.log 7 ≤ 3 * Real.log 2 - 1 / 8 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
    rw [show (7 : ℝ) = 2 ^ 3 * (7 / 8) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]
    linarith only [h]
  have hr : Real.log 2 + 1 / 11 ≤ Real.log (2 * r) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 11)
    have heq : Real.log 2 = Real.log (2 * r) + Real.log (10 / 11) := by
      rw [← Real.log_mul (by have := r_pos; positivity) (by norm_num)]
      congr 1
      norm_num [r]
    linarith only [h, heq]
  have hA : A s = Real.log (2 * r) + Real.log s / 2 - 1 / 2 + δ := by
    rw [A, Real.log_mul (by have := r_pos; positivity) (Real.sqrt_ne_zero'.2 hs₀),
      Real.log_sqrt hs₀.le]
  have hD : s / 2 - 1 / 2 ≤ D s / (2 * s) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * s)).mpr
    unfold D
    nlinarith only []
  rw [hA]
  unfold δ ρ
  linarith only [h2, h3, h7, hr, hD, Real.log_two_lt_d9]

private theorem far_right {s z : ℝ} (hs : 6 ≤ s) (hz : D s / 3 ≤ z)
    (hzD : z ≤ D s) : Real.log ((s + z) ^ 2 - s ^ 2) < q s z := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hD : 0 < D s := by linarith only [b.D_min]
  have hz₀ : 0 < z := by linarith
  have he := b.e_pos
  have hY := b.Y_pos
  have hT := b.T_pos
  have hprod : e s * V s = K s - T s := b.eV
  unfold V at hprod
  have hz_sq := pow_le_pow_left₀ (by positivity : 0 ≤ D s / 3) hz 2
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul hz_sq (show Y s ≤ Y s + z by linarith) hY.le (sq_nonneg z)) he.le
  have hr := mul_le_mul_of_nonneg_left (show D s + z ≤ 2 * D s by linarith) hT.le
  have hKD := mul_le_mul (show 1 ≤ K s - 19 * T s by linarith only [b.K_min, b.T_max])
    b.D_min (by norm_num : (0 : ℝ) ≤ 30) (by linarith only [b.K_min, b.T_max])
  have hbracket : 0 ≤ e s * z ^ 2 * (Y s + z) - B s - T s * (D s + z) := by
    nlinarith only [hl, hr, hKD, b.B_max, congrArg (· * D s) hprod]
  have hq : q s (D s) ≤ q s z := by
    rw [q_factor b, q_factor b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzD) hbracket]
  have hTD : T s * D s ^ 2 = ρ := div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')
  have hqD : A s + D s / (2 * s) + ρ ≤ q s (D s) := by
    rw [q_factor b, hTD, sub_self, mul_zero, zero_mul, add_zero]
    have hh : 1 / (2 * s) ≤ B s := by
      unfold B
      have : 0 ≤ 4 * e s * r ^ 2 := by positivity
      linarith
    have hh' := mul_le_mul_of_nonneg_right hh hD.le
    simp only [div_eq_mul_inv, one_mul] at hh' ⊢
    linarith only [hh']
  have hlog : Real.log ((s + z) ^ 2 - s ^ 2) ≤ Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) := by
    apply Real.log_le_log
    · nlinarith only [mul_pos hz₀ (show 0 < 2 * s + z by positivity)]
    · have hb' : s + z ≤ s ^ 2 + 1 := by unfold D at hzD; linarith
      exact sub_le_sub_right (pow_le_pow_left₀ (by positivity) hb' 2) _
  exact hlog.trans_lt ((log_endpoint hs).trans_le (hqD.trans hq))

private theorem left_tail {s v : ℝ} (b : Bounds s) (hv : 0 < v) (hvD : v ≤ D s) :
    Real.log ((-s - v) ^ 2 - s ^ 2) < q s (-2 * s - v) - jump s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hy := b.Y_pos
  have ht := b.T_pos
  have he := b.e_pos
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hK : K s = T s + e s * (D s * Y s) := by
    have := b.eV
    unfold V at this
    linarith
  have hq : q s (-2 * s - v) - jump s =
      U s + S s * v + v ^ 2 * (T s + e s * (D s - v) * (Y s + v)) := by
    unfold jump q S
    rw [hK, hY]
    ring
  have hpart : 0 < T s + e s * (D s - v) * (Y s + v) := by
    have := sub_nonneg.mpr hvD
    positivity
  have hlog_arg : (-s - v) ^ 2 - s ^ 2 = (2 * s / g s) * (g s * v) * (1 + v / (2 * s)) := by
    field_simp
    ring
  rw [hq, hlog_arg, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h₁ := Real.log_le_sub_one_of_pos (mul_pos hg hv)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + v / (2 * s) by positivity)
  have heq : g s * v + v / (2 * s) = S s * v := by unfold g; ring
  unfold U
  linarith only [h₁, h₂, heq, mul_pos (pow_pos hv 2) hpart]

private theorem φ_pos_root {s : ℝ} (hs : 6 ≤ s) : 0 < φ s s := by
  have b := bounds hs
  have h : ¬ s < -s := by linarith only [b.s_pos]
  simpa [φ, q, h] using δ_pos.trans_le b.A_min

private theorem φ_neg_root {s : ℝ} (hs : 6 ≤ s) : 0 < φ s (-s) := by
  rw [φ, ite_eq_right (lt_irrefl _), sub_zero, show -s - s = -2 * s by ring]
  exact δ_pos.trans_le ((bounds hs).A_min.trans (q_neg_root hs))

private theorem pointwise {s x : ℝ} (hs : 6 ≤ s) (hx : |x| ≤ s ^ 2 + 1) :
    Real.log (x ^ 2 - s ^ 2) ≤ φ s x := by
  have b := bounds hs
  have hs₀ := b.s_pos
  rcases lt_trichotomy x (-s) with ht | rfl | ht
  · let v := -s - x
    have hv : 0 < v := by dsimp [v]; linarith
    have hvD : v ≤ D s := by dsimp [v, D]; linarith [(abs_le.mp hx).1]
    have hxv : -s - v = x := by dsimp [v]; ring
    have hzv : -2 * s - v = x - s := by dsimp [v]; ring
    have h := left_tail b hv hvD
    rw [hxv, hzv] at h
    simpa only [φ, ite_eq_left ht] using h.le
  · simpa only [neg_sq, sub_self, Real.log_zero] using (φ_neg_root hs).le
  · by_cases heq : x = s
    · subst x
      simpa only [sub_self, Real.log_zero] using (φ_pos_root hs).le
    rw [φ, ite_eq_right ht.not_gt, sub_zero]
    let z := x - s
    let y := |z| / w s
    have hxz : x = s + z := by dsimp [z]; ring
    have hz : -2 * s < z := by dsimp [z]; linarith
    have hz₀ : z ≠ 0 := sub_ne_zero.mpr heq
    have hy : 0 < y := div_pos (abs_pos.mpr hz₀) b.w_pos
    have hab : |z| = w s * y := (mul_div_cancel₀ _ b.w_pos.ne').symm
    have hzD : z ≤ D s := by dsimp [z, D]; linarith [(abs_le.mp hx).2]
    change Real.log (x ^ 2 - s ^ 2) ≤ q s z
    rw [hxz]
    by_cases hf : D s / 3 ≤ z
    · exact (far_right hs hf hzD).le
    have hc := log_central b hz hy hab
    have hd := central_difference b hab
    have hp : 0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
      by_cases hy₂ : y ≤ 2
      · exact near_root b hy.le hy₂ hab
      by_cases hn : z < 0
      · exact central_left b hz hn (le_of_not_ge hy₂) hab
      · exact central_right b (le_of_not_gt hn) (le_of_not_ge hf) (le_of_not_ge hy₂) hab
    linarith only [hc, hd, hp]

private def a (s : ℝ) : ℝ := A s - B s * s + K s * s ^ 2 + 3 * e s * s ^ 4
private def b₁ (s : ℝ) : ℝ := B s - 2 * K s * s - 8 * e s * s ^ 3
private def c (s : ℝ) : ℝ := K s + e s * (2 * s ^ 2 - 3)
private def H (s : ℝ) : ℝ := s ^ 4 - 3 * s ^ 2 + 1
private def F (s : ℝ) : ℝ := s ^ 4 + s ^ 3 + s ^ 2
private def J (s : ℝ) : ℝ := D s ^ 3 * Y s

private theorem q_moments (s x : ℝ) :
    q s (x - s) = a s + b₁ s * x + c s * x ^ 2 + e s * ((4 * (s ^ 2 + 1) - 1) * x ^ 2 - x ^ 4) := by
  unfold q a b₁ c
  ring

private def objective (s : ℝ) : ℝ :=
  a s + (s ^ 2 + 1) * c s + 2 * (s ^ 2 + 1) ^ 2 * e s - jump s / 2

private def R (s : ℝ) : ℝ := 2 * k * F s / V s + ρ * H s / J s
private def E (s : ℝ) : ℝ :=
  (3 / 4) * Real.log s - (1 / 2) * Real.log (g s) + (1 / 2) * Real.log (4 * r) -
    3 / 4 + δ / 2 + R s

private theorem V_pos {s : ℝ} (b : Bounds s) : 0 < V s :=
  (pow_pos b.s_pos 4).trans_le b.V_min

private theorem J_pos {s : ℝ} (b : Bounds s) : 0 < J s := by
  exact mul_pos (pow_pos (by linarith only [b.D_min]) 3) b.Y_pos

private theorem R_eq {s : ℝ} (b : Bounds s) : R s = K s - e s * H s := by
  have hd : 0 < D s := by linarith only [b.D_min]
  have hy := b.Y_pos
  unfold R e T K J V
  field_simp
  unfold F H D Y
  ring

private theorem objective_eq {s : ℝ} (b : Bounds s) : objective s = E s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hr := r_pos
  have hlog : Real.log (2 * r) + Real.log 2 = Real.log (4 * r) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hA : A s = Real.log (2 * r) + Real.log s / 2 - 1 / 2 + δ := by
    rw [A, Real.log_mul (by positivity) (Real.sqrt_ne_zero'.2 hs), Real.log_sqrt hs.le]
  have hU : U s = Real.log 2 + Real.log s - Real.log (g s) - 1 := by
    rw [U, Real.log_div (by positivity) hg.ne', Real.log_mul (by norm_num) hs.ne']
  unfold objective a c jump q E
  rw [R_eq b, hA, hU, ← hlog]
  unfold H
  ring

private theorem E_log_quotient {s : ℝ} (b : Bounds s) :
    E s = Real.log (16 * r ^ 2 * s ^ 3 / g s ^ 2) / 4 - 3 / 4 + δ / 2 + R s := by
  have hs := b.s_pos
  have hr := r_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  rw [show 16 * r ^ 2 = (4 * r) ^ 2 by ring, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, E]
  push_cast
  ring

private theorem E_base : E (156 / 25) < -1 / 2000 := by
  rw [E_log_quotient (bounds (by norm_num : (6 : ℝ) ≤ 156 / 25))]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 16 * r ^ 2 * (156 / 25) ^ 3 / g (156 / 25) ^ 2 by
      norm_num [r, g, S, B, K, k, e, T, ρ, V, D, Y])
  rw [show (-1 / 2000 : ℝ) = -δ by norm_num [δ]]
  have hbase : (16 * r ^ 2 * (156 / 25) ^ 3 / g (156 / 25) ^ 2 - 1) / 4 -
      3 / 4 + δ / 2 + R (156 / 25) < -δ := by
    norm_num [R, F, H, J, r, g, S, B, K, k, e, T, ρ, V, D, Y, δ]
  linarith only [h, hbase]

private def D' (s : ℝ) : ℝ := 2 * s - 1
private def Y' (s : ℝ) : ℝ := 2 * s + 3
private def V' (s : ℝ) : ℝ := D' s * Y s + D s * Y' s
private def J' (s : ℝ) : ℝ := 3 * D s ^ 2 * D' s * Y s + D s ^ 3 * Y' s
private def F' (s : ℝ) : ℝ := 4 * s ^ 3 + 3 * s ^ 2 + 2 * s
private def H' (s : ℝ) : ℝ := 4 * s ^ 3 - 6 * s

private theorem derivD (s : ℝ) : HasDerivAt D (D' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 2).sub hi).add_const 1 using 1
  all_goals first | rfl | (unfold D'; push_cast; ring)

private theorem derivY (s : ℝ) : HasDerivAt Y (Y' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 2).add (hi.const_mul 3)).add_const 1 using 1
  all_goals first | rfl | (unfold Y'; push_cast; ring)

private theorem derivV (s : ℝ) : HasDerivAt V (V' s) s :=
  (derivD s).mul (derivY s)

private theorem derivJ (s : ℝ) : HasDerivAt J (J' s) s := by
  convert ((derivD s).pow 3).mul (derivY s) using 1
  all_goals rfl

private theorem derivF (s : ℝ) : HasDerivAt F (F' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 4).add (hi.pow 3)).add (hi.pow 2) using 1
  all_goals first | rfl | (unfold F'; push_cast; ring)

private theorem derivH (s : ℝ) : HasDerivAt H (H' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 4).sub ((hi.pow 2).const_mul 3)).add_const 1 using 1
  all_goals first | rfl | (unfold H'; push_cast; ring)

private theorem J_deriv_bound {s : ℝ} (hs : 6 ≤ s) : 6 * J s ≤ s * J' s := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hy := b.Y_pos
  have hd : 0 < D s := by linarith only [b.D_min]
  have hY' : 0 < Y' s := by unfold Y'; positivity
  have hd' : 0 ≤ s * D' s - 2 * D s := by unfold D' D; nlinarith only [hs]
  have heq : s * J' s - 6 * J s =
      3 * D s ^ 2 * Y s * (s * D' s - 2 * D s) + s * D s ^ 3 * Y' s := by
    unfold J' J
    ring
  have : 0 ≤ 3 * D s ^ 2 * Y s * (s * D' s - 2 * D s) + s * D s ^ 3 * Y' s := by positivity
  linarith only [heq, this]

private def Q (s : ℝ) : ℝ := k * s ^ 4 / V s - ρ * s ^ 3 / J s
private def Q' (s : ℝ) : ℝ :=
  (k * (4 * s ^ 3) * V s - k * s ^ 4 * V' s) / V s ^ 2 -
    (ρ * (3 * s ^ 2) * J s - ρ * s ^ 3 * J' s) / J s ^ 2

private theorem Q_eq {s : ℝ} (b : Bounds s) : Q s = e s * s ^ 3 := by
  have hd : 0 < D s := by linarith only [b.D_min]
  have hy := b.Y_pos
  unfold Q e K T J V
  field_simp

private theorem derivQ {s : ℝ} (b : Bounds s) : HasDerivAt Q (Q' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert (((hi.pow 4).const_mul k).div (derivV s) (V_pos b).ne').sub
    (((hi.pow 3).const_mul ρ).div (derivJ s) (J_pos b).ne') using 1
  all_goals first | rfl | (unfold Q'; norm_num)

private theorem Q'_nonneg {s : ℝ} (hs : 6 ≤ s) : 0 ≤ Q' s := by
  have b := bounds hs
  have hp : 0 ≤ 4 * V s - s * V' s := by
    have heq : 4 * V s - s * V' s = 2 * (s - 1) * s ^ 2 + 6 * s + 4 := by
      unfold V V' D D' Y Y'
      ring
    rw [heq]
    have := b.s_pos
    have : 0 ≤ s - 1 := by linarith
    positivity
  have hJ := J_deriv_bound hs
  have hJ₀ := J_pos b
  have h1 : 0 ≤ k * (4 * s ^ 3) * V s - k * s ^ 4 * V' s := by
    have h := mul_nonneg (show 0 ≤ k * s ^ 3 by have := k_pos; have := b.s_pos; positivity) hp
    nlinarith only [h]
  have h2 : ρ * (3 * s ^ 2) * J s - ρ * s ^ 3 * J' s ≤ 0 := by
    have h := mul_nonneg (show 0 ≤ ρ * s ^ 2 by have := ρ_pos; positivity)
      (show 0 ≤ s * J' s - 3 * J s by linarith)
    nlinarith only [h]
  exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)).trans
    (div_nonneg h1 (sq_nonneg _)))

private def g' (s : ℝ) : ℝ :=
  8 * k * s + (16 - 4 * r ^ 2 / s ^ 3) * Q' s +
    (12 * r ^ 2 / s ^ 4) * Q s + 1 / s ^ 2

private theorem derivg {s : ℝ} (b : Bounds s) : HasDerivAt g (g' s) s := by
  have hi := hasDerivAt_id' (x := s)
  have hs := b.s_pos
  have h1 : HasDerivAt (fun x : ℝ => 16 - 4 * r ^ 2 / x ^ 3) (12 * r ^ 2 / s ^ 4) s := by
    convert HasDerivAt.const_sub (16 : ℝ)
      ((hasDerivAt_const s (4 * r ^ 2)).div (hi.pow 3) (pow_ne_zero 3 hs.ne')) using 1
    norm_num
    field_simp
    ring
  have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / s ^ 2)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).div hi hs.ne' using 1
    ring
  have hd : HasDerivAt
      (fun x => 4 * k * x ^ 2 + (16 - 4 * r ^ 2 / x ^ 3) * Q x - 1 / x) (g' s) s := by
    convert (((hi.pow 2).const_mul (4 * k)).add (h1.mul (derivQ b))).sub h2 using 1
    unfold g'
    push_cast
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with x hx
  have hD : 0 < D x := by unfold D; nlinarith only [sq_nonneg (x - 1 / 2)]
  have hY : 0 < Y x := by unfold Y; positivity
  unfold g S B Q e K T J V
  field_simp
  ring

private theorem g'_bound {s : ℝ} (hs : 6 ≤ s) : 9 * g s ≤ 5 * s * g' s := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have he := b.e_pos
  have hk := k_pos
  have hQ : 0 ≤ Q s := by rw [Q_eq b]; positivity
  have h' := Q'_nonneg hs
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [hs, sq_nonneg (s - 6)]
  have hs₃ : 216 ≤ s ^ 3 := by
    nlinarith only [mul_le_mul hs₂ hs (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg s)]
  have hf : 0 ≤ 16 - 4 * r ^ 2 / s ^ 3 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos hs₀ 3)).mpr
    unfold r
    linarith only [hs₃]
  have hg' : 8 * k * s ≤ g' s := by
    unfold g'
    have : 0 ≤ (16 - 4 * r ^ 2 / s ^ 3) * Q' s + (12 * r ^ 2 / s ^ 4) * Q s + 1 / s ^ 2 := by
      positivity
    linarith
  have hg : g s ≤ 4 * k * (s ^ 2 + 4) := by
    unfold g S B K
    have h1 : 0 ≤ 4 * e s * r ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (2 * s) := by positivity
    nlinarith only [b.e_scale, h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 5 * s by positivity)
  have hsq := mul_nonneg hk.le (sub_nonneg.mpr hs₂)
  nlinarith only [hg, hmul, hsq]


private def R' (s : ℝ) : ℝ :=
  2 * k * (F' s * V s - F s * V' s) / V s ^ 2 +
    ρ * (H' s * J s - H s * J' s) / J s ^ 2

private theorem derivR {s : ℝ} (b : Bounds s) : HasDerivAt R (R' s) s := by
  convert (((derivF s).const_mul (2 * k)).div (derivV s) (V_pos b).ne').add
    (((derivH s).const_mul ρ).div (derivJ s) (J_pos b).ne') using 1
  all_goals first | rfl | (unfold R'; ring)

private theorem polynomial_bound {s : ℝ} (hs : 6 ≤ s) :
    0 ≤ 121 * V s ^ 2 - 1000 * s * (F' s * V s - F s * V' s) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ s = 6 + t :=
    ⟨s - 6, sub_nonneg.mpr hs, by ring⟩
  have heq : 121 * V (6 + t) ^ 2 -
      1000 * (6 + t) * (F' (6 + t) * V (6 + t) - F (6 + t) * V' (6 + t)) =
      223590025 + 274608700 * t + 148262010 * t ^ 2 + 46364800 * t ^ 3 +
      9270171 * t ^ 4 + 1223232 * t ^ 5 + 104538 * t ^ 6 + 5292 * t ^ 7 + 121 * t ^ 8 := by
    unfold F F' V V' D D' Y Y'
    ring
  rw [heq]
  positivity

private theorem R'_bound {s : ℝ} (hs : 6 ≤ s) : R' s ≤ 1 / (10 * s) := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hJ := J_pos b
  have hJ' := J_deriv_bound hs
  have hpoly : 0 ≤ H s ∧ s * H' s ≤ 5 * H s := by
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ s = 6 + t :=
      ⟨s - 6, sub_nonneg.mpr hs, by ring⟩
    have h1 : H (6 + t) = 1189 + 828 * t + 213 * t ^ 2 + 24 * t ^ 3 + t ^ 4 := by
      unfold H
      ring
    have h2 : 5 * H (6 + t) - (6 + t) * H' (6 + t) =
        977 + 756 * t + 207 * t ^ 2 + 24 * t ^ 3 + t ^ 4 := by
      unfold H H'
      ring
    refine ⟨?_, sub_nonneg.mp ?_⟩
    · rw [h1]; positivity
    · rw [h2]; positivity
  have hJ'' : 5 * J s ≤ s * J' s := by linarith only [hJ, hJ']
  have h1 := mul_le_mul_of_nonneg_right hpoly.2 hJ.le
  have h2 := mul_le_mul_of_nonneg_left hJ'' hpoly.1
  have hnum : H' s * J s - H s * J' s ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hs₀
    nlinarith only [h1, h2]
  have hfrac : ρ * (H' s * J s - H s * J' s) / J s ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ρ_pos.le hnum) (sq_nonneg _)
  have hbound : 2 * k * (F' s * V s - F s * V' s) / V s ^ 2 ≤ 1 / (10 * s) := by
    apply (div_le_div_iff₀ (pow_pos (V_pos b) 2) (show 0 < 10 * s by positivity)).2
    unfold k
    nlinarith only [polynomial_bound hs]
  unfold R'
  linarith only [hfrac, hbound]

private theorem derivE {s : ℝ} (b : Bounds s) :
    HasDerivAt E (3 / (4 * s) - g' s / (2 * g s) + R' s) s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hlog := (Real.hasDerivAt_log hs.ne').const_mul (3 / 4)
  have hlogg := ((derivg b).log hg.ne').const_mul (1 / 2)
  have h := ((hlog.sub hlogg).add_const (1 / 2 * Real.log (4 * r))).sub_const (3 / 4)
  convert (h.add_const (δ / 2)).add (derivR b) using 1
  all_goals first | rfl | field_simp

private theorem E_antitone : AntitoneOn E (Set.Ici 6) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun s hs => (derivE (bounds hs)).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : 6 ≤ s := interior_subset hs
    exact (derivE (bounds hs')).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' : 6 ≤ s := interior_subset hs
    have b := bounds hs'
    have hp := b.s_pos
    have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
    have hquot : 9 / (10 * s) ≤ g' s / (2 * g s) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [g'_bound hs']
    have heq : 3 / (4 * s) - 9 / (10 * s) + 1 / (10 * s) = -(1 / (20 * s)) := by
      field_simp
      ring
    rw [(derivE b).deriv]
    have hneg : 0 < 1 / (20 * s) := by positivity
    linarith only [hquot, R'_bound hs', heq, hneg]

private theorem objective_neg {s : ℝ} (hs : 156 / 25 ≤ s) : objective s < 0 := by
  have h6 : 6 ≤ s := by linarith
  rw [objective_eq (bounds h6)]
  exact (E_antitone (by norm_num) h6 hs).trans_lt (E_base.trans (by norm_num))

section Graph

open Matrix Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem square_charpoly :
    ((G.adjMatrix ℤ ^ 2).charpoly.map (Int.castRingHom ℝ)) =
      ∏ i, (X - C (eigenvalue G i ^ 2)) := by
  have hmap : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [Matrix.map_apply, h]
  rw [← Matrix.charpoly_map, Matrix.map_pow, hmap]
  let hA := adjHermitian G
  let U := hA.eigenvectorUnitary
  let Λ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : ι → ℝ)
  have hd : G.adjMatrix ℝ = conjStarAlgAut ℝ _ U Λ := hA.spectral_theorem
  rw [hd, ← map_pow, conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Λ, Matrix.diagonal_pow, Matrix.charpoly_diagonal, eigenvalue]

-- The linear factor is stripped with all its multiplicity by sum_logs_nonneg.
-- Its discarded roots contribute log 0 = 0 to the displayed sum.
private theorem square_logs_nonneg (m : ℤ) :
    0 ≤ ∑ i, Real.log (eigenvalue G i ^ 2 - (m : ℝ)) := by
  let f := (G.adjMatrix ℤ ^ 2).charpoly
  let p : Fin 1 → ℤ[X] := fun _ => X - C m
  have hp : ∀ i, (p i).Monic := fun _ => monic_X_sub_C _
  have hi : ∀ i, Irreducible ((p i).map (Int.castRingHom ℚ)) := fun _ => by
    simpa [p] using (irreducible_X_sub_C (m : ℚ))
  have hd : ∀ i, 0 < (p i).natDegree := fun _ => by simp only [p, natDegree_X_sub_C, Nat.zero_lt_one]
  have hχ : f.map (Int.castRingHom ℝ) = ∏ i, (X - C (eigenvalue G i ^ 2)) :=
    square_charpoly G
  have hsplit : (f.map (Int.castRingHom ℝ)).Splits := by
    rw [hχ]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  have hroots : (f.map (Int.castRingHom ℝ)).roots =
      Finset.univ.val.map (fun i => eigenvalue G i ^ 2) := by
    rw [hχ, roots_prod]
    · simp only [roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have h := sum_logs_nonneg p hp hi hd 0 f (Matrix.charpoly_monic _) hsplit
  rw [hroots, Multiset.map_map] at h
  simpa [p, Function.comp_def] using h

end Graph
end
end LargeD

open Classical in
/-- For every maximum degree bound at least forty, the strict negative tail
contains fewer than half of the adjacency eigenvalues, with multiplicity. -/
theorem mohar_large_d_neg_tail_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 40 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    2 * Fintype.card {v : V // (adjHermitian G).eigenvalues v < -Real.sqrt (d - 1)} <
      Fintype.card V := by
  let s := Real.sqrt ((d : ℝ) - 1)
  have hd₄₀ : (40 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 156 / 25 ≤ s := by
    by_contra! h
    have := pow_le_pow_left₀ hs₀ h.le 2
    nlinarith only [this, hs_sq, hd₄₀]
  have h6 : 6 ≤ s := by linarith
  have b := LargeD.bounds h6
  have hd_eq : s ^ 2 + 1 = (d : ℝ) := by linarith
  have hlog : 0 ≤ ∑ v, Real.log (eigenvalue G v ^ 2 - s ^ 2) := by
    simpa only [hs_sq, Int.cast_sub, Int.cast_natCast, Int.cast_one] using
      LargeD.square_logs_nonneg G ((d : ℤ) - 1)
  have hsum : 0 ≤ ∑ v, LargeD.φ s (eigenvalue G v) :=
    hlog.trans (Finset.sum_le_sum fun v _ => LargeD.pointwise h6 (hd_eq ▸ abs_eigenvalue_le G hdeg v))
  change 2 * Fintype.card {v : V // eigenvalue G v < -s} < Fintype.card V
  by_contra! h
  have hcard : (Fintype.card V : ℝ) ≤ 2 * (Fintype.card {v : V // eigenvalue G v < -s} : ℝ) := by
    exact_mod_cast h
  have hpenalty :
      (∑ v : V, if eigenvalue G v < -s then LargeD.jump s else 0) =
        LargeD.jump s * (Fintype.card {v : V // eigenvalue G v < -s} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  simp only [LargeD.φ, LargeD.q_moments, hd_eq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_eigenvalue, mul_zero, add_zero] at hsum
  rw [hpenalty] at hsum
  have hc : 0 ≤ LargeD.c s := by
    have hk : 0 ≤ LargeD.K s := by linarith only [b.K_min]
    have ht : 0 ≤ 2 * s ^ 2 - 3 := by nlinarith only [h6, sq_nonneg (s - 6)]
    have he := b.e_pos
    unfold LargeD.c
    positivity
  have htwo := mul_le_mul_of_nonneg_left (sum_eigenvalue_sq_le G hdeg) hc
  have hfour := mul_le_mul_of_nonneg_left (sum_eigenvalue_moment_bound G d) b.e_pos.le
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfour
  have htail := mul_le_mul_of_nonneg_left hcard (LargeD.jump_pos h6).le
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hobj := mul_neg_of_neg_of_pos (LargeD.objective_neg hs) hn
  rw [LargeD.objective, hd_eq] at hobj
  nlinarith only [hsum, htwo, hfour, htail, hobj]

/-- The lower median of the adjacency spectrum is at least the negative threshold. -/
theorem mohar_large_d_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 40 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    -Real.sqrt (d - 1) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
  lower_median_of_neg_tail_lt G _ (mohar_large_d_neg_tail_lt hd G hdeg)

end MoharGeneral
