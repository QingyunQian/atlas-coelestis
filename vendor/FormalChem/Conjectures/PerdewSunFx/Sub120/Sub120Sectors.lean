import Conjectures.PerdewSunFx.Sub120.Sub120Profiles

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open MeasureTheory Set
open scoped Interval
noncomputable section

abbrev Terms (α : Type) := List (α × Int)
def value {α : Type} (f : α → ℝ) (ts : Terms α) : ℝ :=
  (ts.map fun z => (z.2:ℝ)*f z.1).sum

def insertTerm {α : Type} [LinearOrder α] (k : α) (v : Int) : Terms α → Terms α
  | [] => [(k,v)]
  | (j,w)::ls => if k=j then (j,v+w)::ls else if k<j then (k,v)::(j,w)::ls
    else (j,w)::insertTerm k v ls

theorem insert_value {α : Type} [LinearOrder α] (f : α → ℝ) (k : α) (v : Int) (ts : Terms α) :
    value f (insertTerm k v ts) = v*f k + value f ts := by
  induction ts with
  | nil => simp [value,insertTerm]
  | cons z ts ih =>
    rcases z with ⟨j,w⟩
    simp only [insertTerm]
    split_ifs with h e
    · subst j; simp [value,add_mul,add_assoc]
    · simp [value]
    · simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      linarith only [ih]

def group {α : Type} [LinearOrder α] (ts : Terms α) : Terms α :=
  (ts.foldr (fun z acc => insertTerm z.1 z.2 acc) []).filter (fun z => z.2 != 0)

theorem group_value {α : Type} [LinearOrder α] (f : α → ℝ) (ts : Terms α) :
    value f (group ts) = value f ts := by
  have filt (ls : Terms α) : value f (ls.filter (fun z => z.2 != 0)) = value f ls := by
    induction ls with
    | nil => rfl
    | cons z ls ih =>
      by_cases e : z.2 = 0 <;> simp_all [value]
  rw [group,filt]
  induction ts with
  | nil => rfl
  | cons z ts ih => rw [List.foldr_cons,insert_value,ih]; rfl

def rawEnds (ps : Pairs) : Terms (Nat × Nat) :=
  ps.flatMap fun (l,h,m,n,w) =>
    [((h,n),w),((l,n),-w),((h,m),-w),((l,m),w)]

def minSi (a b : ℝ) (k : Nat × Nat) := si (min (k.1*a) (k.2*b))

private theorem interval_si (a b : ℝ) : (∫ x in a..b, Real.sinc (1*x)) = si b - si a := by
  unfold si Certificate.si sincPrim
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := b)
    (f := fun x : ℝ => sinc (1*x)) (by apply Continuous.intervalIntegrable; fun_prop [sinc])
    (by apply Continuous.intervalIntegrable; fun_prop [sinc])]
  ring

private theorem four_min {l h m n : ℝ} (lh : l ≤ h) (mn : m ≤ n) :
    bandOverlap 1 (max l m) (min h n) =
      si (min h n) - si (min l n) - si (min h m) + si (min l m) := by
  unfold bandOverlap
  split_ifs <;> try rw [interval_si]
  all_goals grind

def pairsOK (ps : Pairs) : Bool := ps.all fun (l,h,m,n,_) => l ≤ h && m ≤ n

theorem ends_eq {ps : Pairs} (ok : pairsOK ps = true) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    correction ps a b = value (minSi a b) (rawEnds ps) / 8589934592 := by
  unfold correction
  congr 1
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    rcases z with ⟨l,h,m,n,w⟩
    simp only [pairsOK,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have xx : (l:ℝ)*a ≤ h*a := mul_le_mul_of_nonneg_right (by exact_mod_cast ok.1.1) ha
    have yy : (m:ℝ)*b ≤ n*b := mul_le_mul_of_nonneg_right (by exact_mod_cast ok.1.2) hb
    have H := ih ok.2
    simp only [List.map_cons,List.sum_cons]
    rw [overlap,four_min xx yy,H]
    simp [rawEnds,value,minSi]
    ring

structure Sector where
  l : Nat
  m : Nat
  u : Nat
  v : Nat
  left : Terms Nat
  right : Terms Nat
deriving Inhabited

def Sector.crossOK (s : Sector) (es : Terms (Nat × Nat)) : Bool :=
  es.all fun z => z.1.1*s.m ≤ z.1.2*s.l ||
    z.1.2*s.u ≤ z.1.1*s.v

def Sector.pick (s : Sector) (left : Bool) (z : (Nat × Nat) × Int) : Option (Nat × Int) :=
    let k := z.1
    if k.1*s.m ≤ k.2*s.l then (if left then some (k.1,z.2) else none)
    else (if left then none else some (k.2,z.2))

def Sector.part (s : Sector) (left : Bool) (es : Terms (Nat × Nat)) : Terms Nat := es.filterMap (s.pick left)

def Sector.ok (s : Sector) (es : Terms (Nat × Nat)) : Bool :=
  0 < s.m && 0 < s.v && s.crossOK es && group (s.part true es) == s.left &&
    group (s.part false es) == s.right

def wave (ts : Terms Nat) (x : ℝ) := value (fun k : Nat => si (k*x)) ts

theorem Sector.eval {s : Sector} {es : Terms (Nat × Nat)} (ok : s.ok es = true) {a b : ℝ}
    (ha : 0 ≤ a) (lo : s.l*a ≤ s.m*b) (hi : s.v*b ≤ s.u*a) :
    value (minSi a b) es = wave s.left a + wave s.right b := by
  simp only [Sector.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rcases ok with ⟨⟨⟨⟨hm,hv⟩,cross⟩,L⟩,R⟩
  unfold wave
  rw [← L,← R,group_value,group_value]
  clear L R
  induction es with
  | nil => simp [value,part]
  | cons z es ih =>
    simp only [crossOK,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cross
    have H := ih cross.2
    obtain ⟨⟨i,j⟩,w⟩ := z
    have M : (0:ℝ)<s.m := by exact_mod_cast hm
    have V : (0:ℝ)<s.v := by exact_mod_cast hv
    have crossHead : i*s.m ≤ j*s.l ∨ j*s.u ≤ i*s.v := cross.1
    by_cases d : i*s.m ≤ j*s.l
    · have t : (i:ℝ)*a ≤ j*b := by
        apply le_of_mul_le_mul_right _ M
        have e : (i:ℝ)*s.m ≤ j*s.l := by exact_mod_cast d
        linarith only [mul_le_mul_of_nonneg_right e ha, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg j)]
      have L : s.part true (((i,j),w)::es) = (i,w)::s.part true es := by
        have e : s.pick true ((i,j),w) = some (i,w) := by
          change (if i*s.m ≤ j*s.l then _ else _) = _; simp [d]
        simp only [part,List.filterMap_cons,e]
      have R : s.part false (((i,j),w)::es) = s.part false es := by
        have e : s.pick false ((i,j),w) = none := by
          change (if i*s.m ≤ j*s.l then _ else _) = _; simp [d]
        simp only [part,List.filterMap_cons,e]
      rw [L,R]
      change w*si (min ((i:ℝ)*a) (j*b))+_ = (w*si (i*a)+_) + _
      rw [min_eq_left t]; exact (congrArg ((w*si (i*a):ℝ) + ·) H).trans (add_assoc _ _ _).symm
    · have dj := crossHead.resolve_left d
      have t : (j:ℝ)*b ≤ i*a := by
        apply le_of_mul_le_mul_right _ V
        have e : (j:ℝ)*s.u ≤ i*s.v := by exact_mod_cast dj
        linarith only [mul_le_mul_of_nonneg_right e ha, mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg j)]
      have L : s.part true (((i,j),w)::es) = s.part true es := by
        have e : s.pick true ((i,j),w) = none := by
          change (if i*s.m ≤ j*s.l then _ else _) = _; simp [d]
        simp only [part,List.filterMap_cons,e]
      have R : s.part false (((i,j),w)::es) = (j,w)::s.part false es := by
        have e : s.pick false ((i,j),w) = some (j,w) := by
          change (if i*s.m ≤ j*s.l then _ else _) = _; simp [d]
        simp only [part,List.filterMap_cons,e]
      rw [L,R]
      change w*si (min ((i:ℝ)*a) (j*b))+_ = _ + (w*si (j*b)+_)
      rw [min_eq_right t]; exact (congrArg ((w*si (j*b):ℝ) + ·) H).trans (add_left_comm _ _ _)

end
end PerdewSunFx.Sub120
