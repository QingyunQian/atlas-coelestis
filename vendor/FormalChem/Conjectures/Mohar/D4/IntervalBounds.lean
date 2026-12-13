import Conjectures.Mohar.D4.Polynomials

open Polynomial
open scoped BigOperators

namespace MoharD4

structure Quartic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Quartic

def eval (s : Quartic) (x : ℝ) : ℝ :=
  s.a + s.b * x + s.c * x ^ 2 + s.d * x ^ 3 + s.e * x ^ 4

def variation (s : Quartic) (x : ℝ) : ℝ :=
  s.b * x + s.c * x ^ 2 + s.d * x ^ 3 + s.e * x ^ 4

def shift (s : Quartic) (m : ℝ) : Quartic :=
  ⟨s.eval m, s.b + 2 * s.c * m + 3 * s.d * m ^ 2 + 4 * s.e * m ^ 3,
    s.c + 3 * s.d * m + 6 * s.e * m ^ 2, s.d + 4 * s.e * m, s.e⟩

def width (s : Quartic) (r : ℝ) : ℝ :=
  |s.b| * r + |s.c| * r ^ 2 + |s.d| * r ^ 3 + |s.e| * r ^ 4

theorem eval_sub_eval (s : Quartic) (x m : ℝ) :
    s.eval x - s.eval m = (s.shift m).variation (x - m) := by
  simp only [eval, shift, variation]
  ring

theorem variation_abs_le (s : Quartic) {x r : ℝ} (hx : |x| ≤ r) :
    |s.variation x| ≤ s.width r := by
  have hm (y : ℝ) (n : ℕ) : |y * x ^ n| ≤ |y| * r ^ n := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (by simpa using hm s.b 1) (hm s.c 2))) (hm s.d 3)))
    (hm s.e 4))

theorem eval_abs_le (s : Quartic) {x m r : ℝ} (hx : |x - m| ≤ r) :
    |s.eval x| ≤ |s.eval m| + (s.shift m).width r :=
  calc
    |s.eval x| = |s.eval m + (s.eval x - s.eval m)| := by ring_nf
    _ ≤ |s.eval m| + |s.eval x - s.eval m| := abs_add_le _ _
    _ ≤ _ := by rw [s.eval_sub_eval]; exact add_le_add_right ((s.shift m).variation_abs_le hx) _

theorem eval_ne_zero (s : Quartic) {x m r : ℝ} (hx : |x - m| ≤ r)
    (hs : (s.shift m).width r < |s.eval m|) : s.eval x ≠ 0 := by
  intro hz
  have hh := (s.shift m).variation_abs_le hx
  rw [← s.eval_sub_eval, hz, zero_sub, abs_neg] at hh
  exact (not_lt_of_ge hh) hs

end Quartic

def qForm : Quartic := ⟨3.070117, -3.764198, 1.439690, 0, -0.032562⟩

def pForm : Fin 5 → Quartic :=
  ![⟨-3, 0, 1, 0, 0⟩, ⟨2, 1, 0, 0, 0⟩, ⟨-1, -2, 1, 1, 0⟩, ⟨-5, -1, 1, 0, 0⟩,
    ⟨7, -1, -6, 0, 1⟩]

theorem qForm_eval (x : ℝ) : qForm.eval x = q x := by
  norm_num [qForm, Quartic.eval, q]
  ring

theorem pForm_eval (i : Fin 5) (x : ℝ) : (pForm i).eval x = (pR i).eval x := by
  fin_cases i <;> norm_num [pForm, pR, auxPoly, Quartic.eval] <;> ring

noncomputable def combinedShift (m : ℝ) : Quartic :=
  let base := qForm.shift m
  let f := fun i : Fin 5 => (pForm i).shift m
  let w := fun i => weight i / (f i).a
  ⟨0, base.b - ∑ i, w i * (f i).b, base.c - ∑ i, w i * (f i).c,
    base.d - ∑ i, w i * (f i).d, base.e - ∑ i, w i * (f i).e⟩

theorem combinedShift_variation (m x : ℝ) :
    (combinedShift m).variation (x - m) = q x - q m -
      ∑ i, weight i * (((pForm i).eval x - (pForm i).eval m) / (pForm i).eval m) := by
  rw [← qForm_eval x, ← qForm_eval m, Quartic.eval_sub_eval]
  simp_rw [show ∀ i : Fin 5, (pForm i).eval x - (pForm i).eval m =
    ((pForm i).shift m).variation (x - m) from fun i => (pForm i).eval_sub_eval x m]
  have distribute (s : Quartic) (w a z : ℝ) :
      w * (s.variation z / a) =
        w / a * s.b * z + w / a * s.c * z ^ 2 + w / a * s.d * z ^ 3 + w / a * s.e * z ^ 4 := by
    simp only [Quartic.variation, div_eq_mul_inv]
    ring
  simp_rw [distribute]
  simp only [combinedShift, Quartic.variation, sub_mul, Finset.sum_add_distrib, Finset.sum_mul]
  simp only [show ∀ i : Fin 5, ((pForm i).shift m).a = (pForm i).eval m from fun _ => rfl]
  abel

theorem log_center_bound {s : Quartic} {x m r : ℝ} (hx : |x - m| ≤ r)
    (hs : (s.shift m).width r < |s.eval m|) :
    Real.log (s.eval x) ≤ Real.log |s.eval m| + (s.eval x - s.eval m) / s.eval m := by
  have h := ((s.shift m).variation_abs_le hx).trans_lt hs
  rw [← s.eval_sub_eval] at h
  have hm : s.eval m ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h)
  have hx0 := s.eval_ne_zero hx hs
  have hratio : 0 < s.eval x / s.eval m := by
    have h' : |(s.eval x - s.eval m) / s.eval m| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr hm)]
      exact h
    rw [sub_div, div_self hm, abs_lt] at h'
    linarith
  have hb := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div hx0 hm] at hb
  rw [Real.log_abs, sub_div, div_self hm]
  linarith

theorem log_box_bound {s : Quartic} {x m r u : ℝ} (hx : |x - m| ≤ r)
    (hne : s.eval x ≠ 0) (hu : Real.log (|s.eval m| + (s.shift m).width r) ≤ u) :
    Real.log (s.eval x) ≤ u := by
  rw [← Real.log_abs (s.eval x)]
  exact (Real.log_le_log (abs_pos.mpr hne) (s.eval_abs_le hx)).trans hu

theorem q_box_bound {x m r : ℝ} (hx : |x - m| ≤ r) :
    q m - (qForm.shift m).width r ≤ q x := by
  have h := (qForm.shift m).variation_abs_le hx
  rw [← qForm.eval_sub_eval, qForm_eval, qForm_eval] at h
  linarith [(abs_le.mp h).1]

theorem interval_crude (m r off : ℝ) (u : Fin 5 → ℝ) {x : ℝ}
    (hx : |x - m| ≤ r) (hoff : q x + off ≤ phi x) (hn : ∀ i, (pR i).eval x ≠ 0)
    (hlog : ∀ i, Real.log (|(pForm i).eval m| + ((pForm i).shift m).width r) ≤ u i)
    (hcheck : (∑ i, weight i * u i) ≤ q m + off - (qForm.shift m).width r) :
    0 ≤ net x := by
  have hlogs : ∑ i, weight i * Real.log ((pR i).eval x) ≤ ∑ i, weight i * u i := by
    apply Finset.sum_le_sum
    intro i _
    rw [← pForm_eval]
    exact mul_le_mul_of_nonneg_left (log_box_bound hx (by rw [pForm_eval]; exact hn i) (hlog i)) (weight_nonneg i)
  unfold net
  linarith [q_box_bound hx]

theorem interval_tangent (m r off : ℝ) (u : Fin 5 → ℝ) {x : ℝ}
    (hx : |x - m| ≤ r) (hoff : q x + off ≤ phi x)
    (hwidth : ∀ i, ((pForm i).shift m).width r < |(pForm i).eval m|)
    (hlog : ∀ i, Real.log |(pForm i).eval m| ≤ u i)
    (hcheck : (∑ i, weight i * u i) ≤ q m + off - (combinedShift m).width r) :
    0 ≤ net x := by
  have hlogs : ∑ i, weight i * Real.log ((pR i).eval x) ≤
      ∑ i, weight i * (u i + ((pForm i).eval x - (pForm i).eval m) / (pForm i).eval m) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← pForm_eval]
    exact mul_le_mul_of_nonneg_left
      ((log_center_bound hx (hwidth i)).trans (add_le_add_left (hlog i) _)) (weight_nonneg i)
  simp only [mul_add, Finset.sum_add_distrib] at hlogs
  have hv := (abs_le.mp ((combinedShift m).variation_abs_le hx)).1
  rw [combinedShift_variation] at hv
  unfold net
  linarith

theorem interval_packet (i : Fin 5) (m r off : ℝ) (u : Fin 5 → ℝ) {x : ℝ}
    (hx : |x - m| ≤ r) (hoff : q x + off ≤ phi x) (hz : (pR i).eval x = 0)
    (hwidth : ∀ j, j ≠ i → ((pForm j).shift m).width r < |(pForm j).eval m|)
    (hlog : ∀ j, j ≠ i → Real.log (|(pForm j).eval m| + ((pForm j).shift m).width r) ≤ u j)
    (hui : u i = 0) :
    q m + off - (qForm.shift m).width r - ∑ j, weight j * u j ≤ net x := by
  have hlogs : ∑ j, weight j * Real.log ((pR j).eval x) ≤ ∑ j, weight j * u j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases he : j = i
    · subst j
      rw [hz, hui, Real.log_zero]
    · rw [← pForm_eval]
      exact mul_le_mul_of_nonneg_left (log_box_bound hx
        ((pForm j).eval_ne_zero hx (hwidth j he)) (hlog j he)) (weight_nonneg j)
  unfold net
  linarith [q_box_bound hx]

/-- Taylor lower bound at one sixteenth of the logarithm bound. -/
noncomputable def expLower (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 8, t ^ j / (j.factorial : ℝ)) - |t| ^ 8 * (9 / (40320 * 8))

theorem log_le_numeric {r u : ℝ} (a : ℝ)
    (hr : 0 < r) (hu : |u / 16| ≤ 1) (ha : 0 ≤ a)
    (happrox : a ≤ expLower (u / 16)) (hpow : r ≤ a ^ 16) :
    Real.log r ≤ u := by
  apply (Real.log_le_iff_le_exp hr).mpr
  have h := Real.exp_bound hu (n := 8) (by decide)
  have hb := (abs_le.mp h).1
  norm_num [Nat.factorial] at hb
  have he : expLower (u / 16) ≤ Real.exp (u / 16) := by
    dsimp [expLower]
    linarith
  have hmul : (16 : ℕ) * (u / 16) = u := by push_cast; ring
  rw [← hmul, Real.exp_nat_mul]
  exact hpow.trans (pow_le_pow_left₀ ha (happrox.trans he) _)

theorem split_bound : -Real.sqrt 3 < (-1.7320508 : ℝ) := by
  have h := Real.sqrt_nonneg (3 : ℝ)
  have h' := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

theorem phi_lower_left (x : ℝ) : q x - tailPenalty ≤ phi x := by
  unfold phi
  split <;> norm_num [tailPenalty]

theorem phi_lower_right {x : ℝ} (h : -Real.sqrt 3 ≤ x) : q x ≤ phi x := by
  rw [phi, ite_eq_right (not_lt.mpr h), sub_zero]

theorem abs_sub_le_of_mem {x l u m r : ℝ} (hx : x ∈ Set.Icc l u)
    (hl : m - r ≤ l) (hu : u ≤ m + r) : |x - m| ≤ r := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

theorem join_intervals {l m u : ℝ} {P : ℝ → Prop}
    (hl : ∀ x ∈ Set.Icc l m, P x) (hr : ∀ x ∈ Set.Icc m u, P x) :
    ∀ x ∈ Set.Icc l u, P x := by
  intro x hx
  exact (le_total x m).elim (fun h => hl x ⟨hx.1, h⟩) (fun h => hr x ⟨h, hx.2⟩)

end MoharD4
