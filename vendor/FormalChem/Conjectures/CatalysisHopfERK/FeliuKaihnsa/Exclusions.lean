
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Complex.Basic


namespace CatalysisHopfCertificates

/-- The real and imaginary parts of a cubic at a nonzero imaginary root. -/
theorem cubic_imaginary (a b c w : ℝ) (hw : 0 < w)
    (h : ((w : ℂ) * Complex.I)^3 + a * ((w : ℂ) * Complex.I)^2 +
      b * ((w : ℂ) * Complex.I) + c = 0) : a*b = c := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
  have hbw : (b-w^2)*w = 0 := by linarith only [hi, show (b-w^2)*w = b*w-w*w*w by ring]
  have hb := (mul_eq_zero.mp hbw).resolve_right (ne_of_gt hw)
  nlinarith [show a*(b-w^2)=0 by rw [hb, mul_zero] ]

/-- The five-reaction full-rank example, after absorbing the through flux into h. -/
theorem rank_three_deleted (x b y : ℝ) (hx : 0<x) (hb : 0<b) (hy : 0<y) :
    0 < (b+y)*(3*x*b)-2*x*b*y := by
  have h : (b+y)*(3*x*b)-2*x*b*y = x*b*(3*b+y) := by ring
  rw [h]
  positivity

/-- Product of the two stoichiometric eigenvalues when their sum vanishes. -/
theorem rank_two_deleted (x b y : ℝ) (hx : 0<x) (hb : 0<b) (htrace : x+b-y=0) :
    x*b-x*y-3*b*y < 0 := by
  have hy : y=x+b := by linarith
  rw [hy]
  have h : x*b-x*(x+b)-3*b*(x+b) = -(x^2+3*x*b+3*b^2) := by ring
  rw [h]
  have hp : 0 < x^2+3*x*b+3*b^2 := by positivity
  linarith

/-- Restoring a strictly positive backward flux in the Lotka–Volterra motif. -/
theorem lv_full (x b y t : ℝ) (hx : 0<x) (hb : 0<b) (ht : 0<t) :
    0 < (t*b+(1+t)*y)*(x*b)-(1+t)*y*x*b := by
  have h : (t*b+(1+t)*y)*(x*b)-(1+t)*y*x*b = t*x*b^2 := by ring
  rw [h]
  positivity

theorem lv_deleted (x b y : ℝ) : y*(x*b)-y*x*b=0 := by ring

theorem quadratic_imaginary (a b w : ℝ) (hw : 0 < w)
    (h : ((w : ℂ)*Complex.I)^2 + a*((w : ℂ)*Complex.I) + b = 0) :
    a = 0 ∧ 0 < b := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
  constructor
  · exact hi.resolve_right (ne_of_gt hw)
  · nlinarith [mul_self_pos.mpr (ne_of_gt hw)]

theorem rank_three_no_pair (x b y w : ℝ) (hx : 0<x) (hb : 0<b)
    (hy : 0<y) (hw : 0<w) :
    let z := (w : ℂ)*Complex.I
    z^3 + ((b+y : ℝ) : ℂ)*z^2 + ((3*x*b : ℝ) : ℂ)*z +
        ((2*x*b*y : ℝ) : ℂ) ≠ 0 := by
  dsimp
  intro hz
  have he := cubic_imaginary (b+y) (3*x*b) (2*x*b*y) w hw hz
  linarith only [he, rank_three_deleted x b y hx hb hy]

theorem lv_no_pair (x b y t w : ℝ) (hx : 0<x) (hb : 0<b)
    (ht : 0<t) (hw : 0<w) :
    let z := (w : ℂ)*Complex.I
    z^3 + ((t*b+(1+t)*y : ℝ) : ℂ)*z^2 + ((x*b : ℝ) : ℂ)*z +
        (((1+t)*y*x*b : ℝ) : ℂ) ≠ 0 := by
  dsimp
  intro hz
  have he := cubic_imaginary (t*b+(1+t)*y) (x*b) ((1+t)*y*x*b) w hw hz
  linarith only [he, lv_full x b y t hx hb ht]

theorem rank_two_no_pair (x b y w : ℝ) (hx : 0<x) (hb : 0<b) (hw : 0<w) :
    let z := (w : ℂ)*Complex.I
    z^2 + ((y-x-b : ℝ) : ℂ)*z + ((x*b-x*y-3*b*y : ℝ) : ℂ) ≠ 0 := by
  dsimp
  intro hz
  obtain ⟨ht, hp⟩ := quadratic_imaginary (y-x-b) (x*b-x*y-3*b*y) w hw hz
  have hn := rank_two_deleted x b y hx hb (by linarith only [ht])
  exact (lt_asymm hn hp)

end CatalysisHopfCertificates
