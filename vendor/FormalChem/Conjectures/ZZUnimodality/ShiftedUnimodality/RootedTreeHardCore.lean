import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

inductive RTree where
  | node (children : List RTree)

abbrev RForest := List RTree

def order : RTree → ℕ | .node cs => (cs.map order).sum+1
def forestOrder (F : RForest) := (F.map order).sum

/-- Total and root-vacant generating polynomials. -/
def treePair : RTree → ℕ[X] × ℕ[X]
  | .node cs =>
    let parts := cs.map treePair
    let vacant := (parts.map Prod.fst).prod
    (vacant + X * (parts.map Prod.snd).prod, vacant)

def indepPoly (T : RTree) := (treePair T).1
def deletedPoly (T : RTree) := (treePair T).2
def forestPoly (F : RForest) := (F.map indepPoly).prod
def blockedPoly (F : RForest) := (F.map deletedPoly).prod

theorem root_polynomials (F : RForest) :
    indepPoly (.node F) = forestPoly F + X * blockedPoly F ∧
    deletedPoly (.node F) = forestPoly F := by
  simp [forestPoly, blockedPoly, indepPoly, deletedPoly, treePair, List.map_map, Function.comp_def]
  exact ⟨rfl, rfl⟩

/-- Apply the Euler operator once and twice to obtain the unnormalized raw moments. -/
def Z (t : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) t
def first (t : ℝ) (P : ℕ[X]) := t * Z t (derivative P)
def second (t : ℝ) (P : ℕ[X]) := first t P + t^2 * Z t (derivative (derivative P))
def mean (t : ℝ) (P : ℕ[X]) := first t P / Z t P
def variance (t : ℝ) (P : ℕ[X]) := second t P / Z t P - (mean t P)^2
def reserve (t A : ℝ) (P : ℕ[X]) := A * mean t P - variance t P

@[simp] private theorem Z_X (t : ℝ) : Z t X = t := by simp [Z]

private theorem first_add (t : ℝ) (P Q : ℕ[X]) : first t (P+Q) = first t P + first t Q := by
  simp [first, mul_add]
private theorem second_add (t : ℝ) (P Q : ℕ[X]) : second t (P+Q) = second t P + second t Q := by
  simp [second, first_add, mul_add]; ring
private theorem first_mul (t : ℝ) (P Q : ℕ[X]) :
    first t (P*Q) = first t P * Z t Q + Z t P * first t Q := by
  simp [first, derivative_mul]; ring
private theorem second_mul (t : ℝ) (P Q : ℕ[X]) :
    second t (P*Q) = second t P * Z t Q + 2*first t P*first t Q + Z t P*second t Q := by
  simp [second, first, derivative_mul]; ring

theorem mean_mul {t : ℝ} {P Q : ℕ[X]} (hp : Z t P ≠ 0) (hq : Z t Q ≠ 0) :
    mean t (P*Q) = mean t P + mean t Q := by
  rw [mean, first_mul, map_mul]; unfold mean; field_simp

theorem variance_mul {t : ℝ} {P Q : ℕ[X]} (hp : Z t P ≠ 0) (hq : Z t Q ≠ 0) :
    variance t (P*Q) = variance t P + variance t Q := by
  simp only [variance, second_mul, map_mul, mean, first_mul]; field_simp; ring

private theorem mean_mix {t : ℝ} {P Q : ℕ[X]} (hp : 0 < Z t P) (hq : 0 < Z t Q) :
    let p := Z t Q / Z t (P+Q)
    mean t (P+Q) = (1-p)*mean t P + p*mean t Q := by
  dsimp only
  simp only [mean, first_add, map_add]
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne']; ring

private theorem variance_mix {t : ℝ} {P Q : ℕ[X]} (hp : 0 < Z t P) (hq : 0 < Z t Q) :
    let p := Z t Q / Z t (P+Q)
    variance t (P+Q) = (1-p)*variance t P + p*variance t Q +
      p*(1-p)*(mean t Q - mean t P)^2 := by
  dsimp only
  simp only [variance, mean_mix hp hq, second_add, map_add]
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne']; ring

private theorem mean_X {t : ℝ} (ht : 0 < t) : mean t X = 1 := by simp [mean, first, ht.ne']
private theorem variance_X {t : ℝ} (ht : 0 < t) : variance t X = 0 := by
  simp [variance, second, first, mean_X ht, ht.ne']

private theorem z_prod_pos {t : ℝ} {α : Type} {f : α → ℕ[X]} {l : List α}
    (h : ∀ a ∈ l, 0 < Z t (f a)) : 0 < Z t (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact mul_pos (h _ List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem partition_pos {t : ℝ} (ht : 0 < t) (T : RTree) :
    0 < Z t (indepPoly T) ∧ 0 < Z t (deletedPoly T) := by
  match T with
  | .node cs =>
    have h₁ := z_prod_pos (t := t) (f := indepPoly) (l := cs)
      (fun a _ => (partition_pos ht a).1)
    have h₂ := z_prod_pos (t := t) (f := deletedPoly) (l := cs)
      (fun a _ => (partition_pos ht a).2)
    rw [(root_polynomials cs).1, (root_polynomials cs).2, map_add, map_mul, Z_X]
    exact ⟨add_pos h₁ (mul_pos ht h₂), h₁⟩
termination_by sizeOf T
decreasing_by all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by simp_wf)

private theorem components {t : ℝ} {α : Type} (f : α → ℕ[X]) (l : List α)
    (h : ∀ a ∈ l, 0 < Z t (f a)) :
    mean t (l.map f).prod = (l.map (fun a => mean t (f a))).sum ∧
    variance t (l.map f).prod = (l.map (fun a => variance t (f a))).sum := by
  induction l with
  | nil => simp [mean, variance, first, second]
  | cons a l ih =>
    have hl := fun b hb => h b (List.mem_cons_of_mem a hb)
    have h₁ := (h a List.mem_cons_self).ne'
    have h₂ := (z_prod_pos hl).ne'
    simp [mean_mul h₁ h₂, variance_mul h₁ h₂, (ih hl).1, (ih hl).2]

private theorem sum_sub_smul {α : Type} (l : List α) (A : ℝ) (f g : α → ℝ) :
    A*(l.map f).sum - (l.map g).sum = (l.map (fun a => A*f a-g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ← ih]; ring

theorem forest_moments {t : ℝ} (ht : 0 < t) (F : RForest) :
    mean t (forestPoly F) = (F.map (fun T => mean t (indepPoly T))).sum ∧
    variance t (forestPoly F) = (F.map (fun T => variance t (indepPoly T))).sum :=
  components indepPoly F (fun a _ => (partition_pos ht a).1)

theorem forest_reserve {t : ℝ} (ht : 0 < t) (A : ℝ) (F : RForest) :
    reserve t A (forestPoly F) = (F.map (fun a => reserve t A (indepPoly a))).sum := by
  simp only [reserve, (forest_moments ht F).1, (forest_moments ht F).2, sum_sub_smul]

def children : RTree → RForest | .node cs => cs
def occupiedPoly (T : RTree) := X * blockedPoly (children T)
def occupancy (t : ℝ) (T : RTree) := Z t (occupiedPoly T) / Z t (indepPoly T)
def odds (t : ℝ) (T : RTree) := Z t (occupiedPoly T) / Z t (deletedPoly T)
def difference (t : ℝ) (T : RTree) := mean t (occupiedPoly T) - mean t (deletedPoly T)

private theorem split (T : RTree) : indepPoly T = deletedPoly T + occupiedPoly T := by
  cases T with | node F => rw [(root_polynomials F).1, (root_polynomials F).2]; rfl

private theorem occupied_pos {t : ℝ} (ht : 0 < t) (T : RTree) : 0 < Z t (occupiedPoly T) := by
  rw [occupiedPoly, map_mul, Z_X]
  exact mul_pos ht (z_prod_pos (fun a _ => (partition_pos ht a).2))

theorem occupancy_bounds {t : ℝ} (ht : 0 < t) (T : RTree) :
    0 < occupancy t T ∧ occupancy t T < 1 := by
  unfold occupancy
  refine ⟨div_pos (occupied_pos ht T) (partition_pos ht T).1, ?_⟩
  rw [div_lt_one (partition_pos ht T).1, split T, map_add]
  linarith [(partition_pos ht T).2]

theorem occupancy_odds {t : ℝ} (ht : 0 < t) (T : RTree) :
    occupancy t T = odds t T / (1 + odds t T) := by
  have hv := (partition_pos ht T).2
  have ho := occupied_pos ht T
  simp only [occupancy, odds, split T, map_add]
  field_simp

private theorem vacant_ratio {t : ℝ} (ht : 0 < t) (T : RTree) :
    1-occupancy t T = Z t (deletedPoly T) / Z t (indepPoly T) := by
  unfold occupancy
  field_simp [(partition_pos ht T).1.ne']; rw [split T, map_add]; ring

theorem odds_node {t : ℝ} (ht : 0 < t) (F : RForest) :
    odds t (.node F) = t * (F.map (fun a => 1-occupancy t a)).prod := by
  simp only [odds, occupiedPoly, children, (root_polynomials F).2, map_mul, Z_X, mul_div_assoc]
  congr 1
  unfold blockedPoly forestPoly
  induction F with
  | nil => simp
  | cons a F ih => simp [vacant_ratio ht a, div_mul_div_comm, ← ih]

private theorem mean_shift {t : ℝ} (ht : 0 < t) (T : RTree) :
    mean t (indepPoly T) = mean t (deletedPoly T) + occupancy t T * difference t T := by
  have e := mean_mix (partition_pos ht T).2 (occupied_pos ht T)
  rw [← split] at e
  unfold occupancy difference
  linarith only [e]

theorem difference_node {t : ℝ} (ht : 0 < t) (F : RForest) :
    difference t (.node F) = 1 - (F.map (fun a => occupancy t a * difference t a)).sum := by
  have H := components deletedPoly F (fun a _ => (partition_pos ht a).2)
  have hb : 0 < Z t (blockedPoly F) := z_prod_pos (fun a _ => (partition_pos ht a).2)
  simp only [difference, occupiedPoly, children, (root_polynomials F).2,
    mean_mul (show Z t X ≠ 0 by simpa using ht.ne') hb.ne', mean_X ht, (forest_moments ht F).1]
  change 1 + mean t (F.map deletedPoly).prod - _ = _
  rw [H.1]
  clear H hb
  induction F with
  | nil => simp
  | cons a F ih =>
    simp only [List.map_cons, List.sum_cons] at *
    change _ = 1 - (occupancy t a * difference t a + _)
    linarith [mean_shift ht a]

theorem deleted_reserve {t : ℝ} (ht : 0 < t) (A : ℝ) (F : RForest) :
    reserve t A (deletedPoly (.node F)) = (F.map (fun a => reserve t A (indepPoly a))).sum := by
  rw [(root_polynomials F).2, forest_reserve ht]

theorem reserve_node {t A : ℝ} (ht : 0 < t) (F : RForest) :
    let p := occupancy t (.node F)
    reserve t A (indepPoly (.node F)) = A*p +
      (1-p)*(F.map (fun a => reserve t A (indepPoly a))).sum +
      p*(F.map (fun a => reserve t A (deletedPoly a))).sum -
      p*(1-p)*(difference t (.node F))^2 := by
  let T := RTree.node F
  have hμ := mean_mix (partition_pos ht T).2 (occupied_pos ht T)
  have hV := variance_mix (partition_pos ht T).2 (occupied_pos ht T)
  dsimp only at hμ hV ⊢
  rw [← split] at hμ hV
  change mean t (indepPoly T) = (1-occupancy t T)*_ + occupancy t T*_ at hμ
  change variance t (indepPoly T) = (1-occupancy t T)*_ + occupancy t T*_ +
    occupancy t T*(1-occupancy t T)*(difference t T)^2 at hV
  have s : reserve t A (indepPoly T) =
      (1-occupancy t T)*reserve t A (deletedPoly T) + occupancy t T*reserve t A (occupiedPoly T) -
      occupancy t T*(1-occupancy t T)*(difference t T)^2 := by
    simp only [reserve, hμ, hV]; ring
  have h := components deletedPoly F (fun a _ => (partition_pos ht a).2)
  have hx : Z t X ≠ 0 := by simpa using ht.ne'
  have hb : 0 < Z t (blockedPoly F) := z_prod_pos (fun a _ => (partition_pos ht a).2)
  have e : reserve t A (occupiedPoly T) = A + (F.map (fun a => reserve t A (deletedPoly a))).sum := by
    change A*mean t (X*blockedPoly F) - variance t (X*blockedPoly F) = _
    rw [mean_mul hx hb.ne', variance_mul hx hb.ne', mean_X ht, variance_X ht]
    change A*(1+mean t (F.map deletedPoly).prod) - (0+variance t (F.map deletedPoly).prod) = _
    rw [h.1,h.2, mul_add, mul_one, zero_add, add_sub_assoc, sum_sub_smul]
    rfl
  rw [s, e, deleted_reserve ht]; ring

theorem leaf_laws {t A : ℝ} (ht : 0 < t) :
    odds t (.node []) = t ∧ occupancy t (.node []) = t/(1+t) ∧
    difference t (.node []) = 1 ∧ reserve t A (indepPoly (.node [])) =
      t/(1+t) * (A-1/(1+t)) := by
  have odds0 : odds t (.node []) = t := by simp [odds_node ht]
  have p0 := (occupancy_odds ht (.node [])).trans (by rw [odds0])
  have d0 : difference t (.node []) = 1 := by simp [difference_node ht]
  refine ⟨odds0, p0, d0, ?_⟩
  rw [reserve_node ht, p0, d0]
  simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, one_pow, mul_one]
  field_simp; ring

theorem leaf_moments {t : ℝ} (ht : 0 < t) :
    let P := indepPoly (.node [])
    mean t P = t/(1+t) ∧ variance t P = (t/(1+t))*(1-t/(1+t)) := by
  have v := (leaf_laws (A := 0) ht).2.2.2
  have u := (leaf_laws (A := 1) ht).2.2.2
  unfold reserve at u v
  dsimp only
  have q : 1-t/(1+t) = 1/(1+t) := by field_simp; ring
  rw [q]; constructor <;> linarith only [v,u]

theorem forest_partition_pos {t : ℝ} (ht : 0 < t) (F : RForest) :
    0 < Z t (forestPoly F) := z_prod_pos (fun a _ => (partition_pos ht a).1)

private theorem moment_bounds {t : ℝ} (ht : 0 < t) (T : RTree) :
    let good := fun n P => 0 ≤ mean t P ∧ mean t P ≤ (n : ℕ)*(t/(1+t)) ∧ 0 ≤ variance t P
    good (order T) (indepPoly T) ∧ good (forestOrder (children T)) (deletedPoly T) := by
  let a := t/(1+t)
  let good (n : ℕ) (P : ℕ[X]) := 0 ≤ mean t P ∧ mean t P ≤ n*a ∧ 0 ≤ variance t P
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have goodList (F : RForest) (f : RTree → ℕ[X]) (ih : ∀ u ∈ F, good (order u) (f u))
      (pos : ∀ u ∈ F, 0 < Z t (f u)) : good (forestOrder F) (F.map f).prod := by
    induction F with
    | nil => simp [good,forestOrder,mean,variance,first,second]
    | cons u F i =>
      obtain ⟨m,M,v⟩ := ih u List.mem_cons_self
      obtain ⟨l,L,w⟩ := i (fun b hb => ih b (List.mem_cons_of_mem _ hb))
        (fun b hb => pos b (List.mem_cons_of_mem _ hb))
      have hp := (pos u List.mem_cons_self).ne'
      have hq := (z_prod_pos (fun b hb => pos b (List.mem_cons_of_mem _ hb))).ne'
      change good (order u+forestOrder F) (f u*(F.map f).prod)
      simp only [good,mean_mul hp hq,variance_mul hp hq,Nat.cast_add,add_mul]
      exact ⟨add_nonneg m l,add_le_add M L,add_nonneg v w⟩
  match T with
  | .node F =>
    let T := RTree.node F
    have gV := goodList F indepPoly (fun b _ => (moment_bounds ht b).1) (fun b _ => (partition_pos ht b).1)
    have gB := goodList F deletedPoly (fun b _ => by
      obtain ⟨m,M,v⟩ := (moment_bounds ht b).2
      refine ⟨m,M.trans ?_,v⟩
      apply mul_le_mul_of_nonneg_right _ ha
      exact_mod_cast (show forestOrder (children b) ≤ order b by cases b; rw [order]; exact Nat.le_succ _))
      (fun b _ => (partition_pos ht b).2)
    change good (order T) (indepPoly T) ∧ good (forestOrder F) (deletedPoly T)
    have gv : good (forestOrder F) (deletedPoly T) := (root_polynomials F).2 ▸ gV
    refine ⟨?_,gv⟩
    let p := occupancy t T
    have pp := occupancy_bounds ht T
    have odds_le : odds t T ≤ t := by
      rw [odds_node ht]
      suffices (F.map (fun b => 1-occupancy t b)).prod ≤ 1 by nlinarith only [mul_le_mul_of_nonneg_left this ht.le]
      clear gV gB gv pp p T
      induction F with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons,List.prod_cons]
        exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (occupancy_bounds ht b).2.le)).trans
          (by linarith [(occupancy_bounds ht b).1])
    have po : p ≤ a := by
      have hp0 : 0 < odds t T := div_pos (occupied_pos ht T) (partition_pos ht T).2
      change occupancy t T ≤ t/(1+t); rw [occupancy_odds ht, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hμ := mean_mix (partition_pos ht T).2 (occupied_pos ht T)
    have hV := variance_mix (partition_pos ht T).2 (occupied_pos ht T)
    dsimp only at hμ hV
    rw [← split] at hμ hV
    have hx : Z t X ≠ 0 := by simpa using ht.ne'
    have hb : 0 < Z t (blockedPoly F) := z_prod_pos (fun b _ => (partition_pos ht b).2)
    have mo : mean t (occupiedPoly T) = 1+mean t (blockedPoly F) := by
      change mean t (X*blockedPoly F) = _; rw [mean_mul hx hb.ne',mean_X ht]
    have vo : variance t (occupiedPoly T) = variance t (blockedPoly F) := by
      change variance t (X*blockedPoly F) = _; rw [variance_mul hx hb.ne',variance_X ht,zero_add]
    change mean t (indepPoly T) = (1-p)*_+p*_ at hμ
    change variance t (indepPoly T) = (1-p)*_+p*_+p*(1-p)*_^2 at hV
    rw [mo] at hμ; rw [vo] at hV
    have vac : 0 ≤ 1-p := sub_nonneg.mpr pp.2.le
    obtain ⟨m,M,v⟩ := gv
    obtain ⟨l,L,w⟩ := gB
    change 0 ≤ mean t (blockedPoly F) at l
    change mean t (blockedPoly F) ≤ (forestOrder F : ℝ)*a at L
    change 0 ≤ variance t (blockedPoly F) at w
    have sz : order T = forestOrder F+1 := by dsimp [T]; rw [order]; rfl
    rw [sz]; unfold good
    rw [hμ,hV]; push_cast
    refine ⟨add_nonneg (mul_nonneg vac m) (mul_nonneg pp.1.le (by linarith)),?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left M vac,mul_le_mul_of_nonneg_left L pp.1.le,po]
    · exact add_nonneg (add_nonneg (mul_nonneg vac v) (mul_nonneg pp.1.le w))
        (mul_nonneg (mul_nonneg pp.1.le vac) (sq_nonneg _))
termination_by sizeOf T
decreasing_by all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by simp_wf)

theorem forest_moment_bounds {t : ℝ} (ht : 0 < t) (F : RForest) :
    0 ≤ mean t (forestPoly F) ∧ mean t (forestPoly F) ≤ (forestOrder F : ℝ)*(t/(1+t)) ∧
    0 ≤ variance t (forestPoly F) := by
  induction F with
  | nil => simp [forestOrder,forestPoly,mean,variance,first,second]
  | cons u F ih =>
    obtain ⟨m,M,v⟩ := (moment_bounds ht u).1
    change 0 ≤ mean t (indepPoly u*forestPoly F) ∧
      mean t (indepPoly u*forestPoly F) ≤ ((order u+forestOrder F : ℕ) : ℝ)*(t/(1+t)) ∧
      0 ≤ variance t (indepPoly u*forestPoly F)
    have hp := (partition_pos ht u).1.ne'
    have hq := (forest_partition_pos ht F).ne'
    simp only [mean_mul hp hq,variance_mul hp hq,Nat.cast_add,add_mul]
    exact ⟨add_nonneg m ih.1,add_le_add M ih.2.1,add_nonneg v ih.2.2⟩

end
end ZZUnimodalityProof
