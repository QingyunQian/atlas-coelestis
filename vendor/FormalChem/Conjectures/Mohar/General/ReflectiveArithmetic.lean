import Conjectures.Mohar.General.Integrality
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace MoharGeneral.Reflective

def eval {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | a :: as => a + x * eval x as

def add {R : Type*} [Add R] : List R → List R → List R
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: add xs ys

def shift {R : Type*} [CommSemiring R] (m : R) : List R → List R
  | [] => []
  | a :: as =>
    let t := shift m as
    add (a :: t) (t.map (m * ·))

def width {R : Type*} [Ring R] [LinearOrder R] (r : R) (as : List R) : R :=
  r * eval r (as.tail.map abs)

theorem eval_scale {R : Type*} [CommSemiring R] (x c : R) (as : List R) :
    eval x (as.map (c * ·)) = c * eval x as := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp only [List.map_cons, eval, ih]; ring

theorem eval_add {R : Type*} [Semiring R] (x : R) (as bs : List R) :
    eval x (add as bs) = eval x as + eval x bs := by
  induction as generalizing bs with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, eval]
    | cons b bs => simp only [add, eval, ih, mul_add]; abel

theorem eval_shift {R : Type*} [CommSemiring R] (m z : R) (as : List R) :
    eval z (shift m as) = eval (m + z) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [shift, eval_add, eval_scale, eval, ih]
    ring

theorem eval_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : R) (as : List R) :
    eval (f x) (as.map f) = f (eval x as) := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp [eval, ih]

theorem map_add_series {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (as bs : List R) :
    (add as bs).map f = add (as.map f) (bs.map f) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih => cases bs <;> simp [add, ih]

theorem map_shift {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (m : R) (as : List R) :
    (shift m as).map f = shift (f m) (as.map f) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [shift, List.map_cons, map_add_series, List.map_map, Function.comp_def, map_mul]
    rw [ih]
    congr 1
    exact (List.map_map.symm.trans (congrArg (List.map (f m * ·)) ih))

theorem cast_width (r : ℚ) (as : List ℚ) :
    ((width r as : ℚ) : ℝ) = width (r : ℝ) (as.map (Rat.castHom ℝ)) := by
  unfold width
  have h := eval_map (Rat.castHom ℝ) r (as.tail.map abs)
  change eval (r : ℝ) ((as.tail.map abs).map (Rat.castHom ℝ)) =
    ((eval r (as.tail.map abs) : ℚ) : ℝ) at h
  rw [Rat.cast_mul, ← h]
  congr 1
  cases as <;> simp [List.map_map, Function.comp_def, Rat.cast_abs]

theorem eval_abs_le {z r : ℝ} (hz : |z| ≤ r) (as : List ℝ) :
    |eval z as| ≤ eval r (as.map abs) := by
  induction as with
  | nil => simp [eval]
  | cons a as ih =>
    simp only [List.map_cons, eval]
    have h : |z * eval z as| ≤ r * eval r (as.map abs) := by
      rw [abs_mul]
      exact mul_le_mul hz ih (abs_nonneg _) ((abs_nonneg _).trans hz)
    exact (abs_add_le _ _).trans (add_le_add_right h _)

theorem eval_tail (z : ℝ) (as : List ℝ) :
    eval z as - eval 0 as = z * eval z as.tail := by
  cases as <;> simp [eval]

theorem variation_le {z r : ℝ} (hz : |z| ≤ r) (as : List ℝ) :
    |eval z as - eval 0 as| ≤ width r as := by
  rw [eval_tail, abs_mul, width]
  exact mul_le_mul hz (eval_abs_le hz _) (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem shift_variation_le {x m r : ℝ} (hx : |x - m| ≤ r) (as : List ℝ) :
    |eval x as - eval m as| ≤ width r (shift m as) := by
  simpa only [eval_shift, add_zero, add_sub_cancel] using variation_le hx (shift m as)

structure LogWitness where
  upperNumerator : ℤ
  baseNumerator : ℕ

private def upperScale : ℤ := 2 ^ 24
private def baseScale : ℤ := 2 ^ 40
private def argumentScale : ℤ := 64 * upperScale

def LogWitness.upper (w : LogWitness) : ℚ := (w.upperNumerator : ℚ) / (upperScale : ℚ)

/-- Taylor lower bound for the exponential on `[-1, 1]`. -/
private noncomputable def expLower (t : ℝ) : ℝ :=
  eval t [1, 1, 1/2, 1/6, 1/24, 1/120, 1/720, 1/5040] -
    |t| ^ 8 * (9 / (40320 * 8))

private def expDenominator : ℤ := (40320 * 8) * argumentScale ^ 8

/-- The Taylor bound with its common denominator cleared. -/
private def expNumerator (u : ℤ) : ℤ :=
  let s := argumentScale
  eval u [322560 * s ^ 8, 322560 * s ^ 7, 161280 * s ^ 6, 53760 * s ^ 5,
    13440 * s ^ 4, 2688 * s ^ 3, 448 * s ^ 2, 64 * s, -9]

private theorem expNumerator_cast (u : ℤ) :
    (expNumerator u : ℝ) = expLower ((u : ℝ) / argumentScale) * (expDenominator : ℝ) := by
  unfold expLower
  rw [← abs_pow, abs_of_nonneg (by positivity)]
  norm_num [expNumerator, eval, expDenominator, argumentScale, upperScale]
  ring

/-- Compare the fixed-point witnesses by integer cross multiplication. -/
def checkLog (r : ℚ) (w : LogWitness) : Bool :=
  decide (|w.upperNumerator| ≤ argumentScale) &&
    decide ((w.baseNumerator : ℤ) * expDenominator ≤ expNumerator w.upperNumerator * baseScale) &&
    decide (r.num * baseScale ^ 64 ≤ (w.baseNumerator : ℤ) ^ 64 * r.den)

theorem checkLog_sound {r : ℚ} {w : LogWitness} (hr : 0 < (r : ℝ))
    (h : checkLog r w = true) : Real.log (r : ℝ) ≤ (w.upper : ℝ) := by
  simp only [checkLog, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hu, hl⟩, hp⟩ := h
  let a : ℝ := (w.baseNumerator : ℝ) / (baseScale : ℝ)
  have hs : (0 : ℝ) < (baseScale : ℝ) := by norm_num [baseScale]
  have ht : (0 : ℝ) < (argumentScale : ℝ) := by norm_num [argumentScale, upperScale]
  have ht' : (w.upper : ℝ) / 64 = (w.upperNumerator : ℝ) / (argumentScale : ℝ) := by
    norm_num [LogWitness.upper, argumentScale, upperScale]
    ring
  have hu' : |(w.upper : ℝ) / 64| ≤ 1 := by
    rw [ht', abs_div, abs_of_pos ht, div_le_one ht]
    exact_mod_cast hu
  have ha' : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hs.le
  have hp' : (r : ℝ) ≤ a ^ 64 := by
    have hd : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    dsimp only [a]
    rw [Rat.cast_def, div_pow, div_le_div_iff₀ hd (pow_pos hs _)]
    exact_mod_cast hp
  have hl' : a ≤ expLower ((w.upper : ℝ) / 64) := by
    have hd : (0 : ℝ) < (expDenominator : ℝ) := by
      norm_num [expDenominator, argumentScale, upperScale]
    have hc :
        (w.baseNumerator : ℝ) * (expDenominator : ℝ) ≤
          (expNumerator w.upperNumerator : ℝ) * (baseScale : ℝ) := by exact_mod_cast hl
    rw [expNumerator_cast, ← ht'] at hc
    apply (div_le_iff₀ hs).mpr
    exact le_of_mul_le_mul_right (by simpa only [mul_right_comm _ (baseScale : ℝ)] using hc) hd
  have he := Real.exp_bound hu' (n := 8) (by decide)
  have hlow := (abs_le.mp he).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlow
  have he' : expLower ((w.upper : ℝ) / 64) ≤ Real.exp ((w.upper : ℝ) / 64) := by
    simp only [expLower, eval]
    linarith
  apply (Real.log_le_iff_le_exp hr).mpr
  rw [← show (64 : ℕ) * ((w.upper : ℝ) / 64) = (w.upper : ℝ) by push_cast; ring,
    Real.exp_nat_mul]
  exact hp'.trans (pow_le_pow_left₀ ha' (hl'.trans he') _)

def allFin (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem allFin_true {n : ℕ} {f : Fin n → Bool} :
    allFin n f = true ↔ ∀ i, f i = true := by
  simp [allFin, List.all_eq_true]

def sumFin {R : Type*} [AddMonoid R] (n : ℕ) (f : Fin n → R) : R :=
  (List.ofFn f).sum

theorem sumFin_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) :
    sumFin n f = ∑ i, f i := List.sum_ofFn

end MoharGeneral.Reflective
