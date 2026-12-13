import Conjectures.ZZUnimodality.Catacondensed.RankOrder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ZZCatacondensedUnimod
open Polynomial
noncomputable section

/-- One Boolean mark per clique, in partition order. -/
@[reducible] def Marks : List ℕ → Type
  | [] => Unit
  | _::ms => Bool × Marks ms

instance marksFintype : (ms : List ℕ) → Fintype (Marks ms)
  | [] => inferInstanceAs (Fintype Unit)
  | _::ms => by letI := marksFintype ms; exact inferInstanceAs (Fintype (Bool × Marks ms))

def Nested : (ms : List ℕ) → Marks ms → Marks ms → Prop
  | [], _, _ => True
  | _::ms, (a,x), (b,y) => a ≤ b ∧ Nested ms x y

private theorem nested_refl (ms : List ℕ) (x : Marks ms) : Nested ms x x := by
  induction ms with
  | nil => trivial
  | cons m ms ih => exact ⟨le_rfl,ih x.2⟩

/-- Marking an occupied clique has m choices. An unmarked clique has m+1 choices. -/
def markMass : (ms : List ℕ) → ℤ → Marks ms → ℝ
  | [], k, _ => if k=0 then 1 else 0
  | m::ms, k, (false,x) => (1+(m:ℝ))*markMass ms k x
  | m::ms, k, (true,x) => m*markMass ms (k-1) x

private theorem mark_nonneg (ms : List ℕ) (k : ℤ) (x : Marks ms) : 0 ≤ markMass ms k x := by
  induction ms generalizing k with
  | nil => simp [markMass]; split <;> norm_num
  | cons m ms ih => rcases x with ⟨(_|_),x⟩ <;> exact mul_nonneg (by positivity) (ih _ _)

def markRankCoeff (ms : List ℕ) := rankCoeff (ms.map linearFactor).prod

private theorem vstep (m : ℕ) (ms : List ℕ) (k : ℤ) :
    markRankCoeff (m::ms) k = (1+(m:ℝ))*markRankCoeff ms k + m*markRankCoeff ms (k-1) := factor_update ..

theorem markMass_sum (ms : List ℕ) (k : ℤ) : ∑ x, markMass ms k x = markRankCoeff ms k := by
  induction ms generalizing k with
  | nil =>
    change (∑ _x : Unit, if k=0 then (1:ℝ) else 0) = rankCoeff 1 k
    simp only [Fintype.sum_unique]
    unfold rankCoeff
    split <;> split <;> simp_all [coeff_one]; omega
  | cons m ms ih =>
    rw [vstep]
    change (∑ x : Bool × Marks ms, markMass (m::ms) k x) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [markMass,← Finset.mul_sum,ih]; ring

private theorem mass_zero {ms : List ℕ} {k : ℤ} (z : markRankCoeff ms k = 0) (x : Marks ms) :
    markMass ms k x = 0 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := markMass ms k)
    (fun i _ => mark_nonneg ms k i) (Finset.mem_univ x)
  rw [markMass_sum,z] at h
  exact le_antisymm h (mark_nonneg ..)

private structure Joint (ms : List ℕ) (k : ℤ) where
  mass : Marks ms → Marks ms → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  nested : ∀ x y, ¬ Nested ms x y → mass x y = 0
  row : ∀ x, ∑ y, mass x y = markMass ms k x*markRankCoeff ms (k+1)
  col : ∀ y, ∑ x, mass x y = markMass ms (k+1) y*markRankCoeff ms k

private def zeroJoint {ms : List ℕ} {k : ℤ} (z : markRankCoeff ms k=0 ∨ markRankCoeff ms (k+1)=0) : Joint ms k where
  mass _ _ := 0
  nonneg _ _ := le_rfl
  nested _ _ _ := rfl
  row x := by rcases z with z|z <;> simp [z,mass_zero z]
  col y := by rcases z with z|z <;> simp [z,mass_zero z]

private theorem joint_exists (ms : List ℕ) (k : ℤ) : Nonempty (Joint ms k) := by
  classical
  induction ms generalizing k with
  | nil =>
    apply Nonempty.intro (zeroJoint (ms := []) (k := k) ?_)
    have v (i : ℤ) : markRankCoeff [] i = if i=0 then 1 else 0 := by
      rw [← markMass_sum]; change (∑ _x : Unit, _) = _; simp [markMass]
    rw [v,v]; split_ifs <;> simp_all
  | cons m ms ih =>
    let v := markRankCoeff ms k
    let vp := markRankCoeff ms (k-1)
    let vn := markRankCoeff ms (k+1)
    let a : ℝ := 1+m
    let b : ℝ := m
    let z := a*v+b*vp
    let z' := a*vn+b*v
    have vnn : 0 ≤ v := rank_nonneg ..
    have lc : vp*vn ≤ v*v := product_logConcave ms k k le_rfl
    have e0 : markRankCoeff (m::ms) k = z := vstep ..
    have e1 : markRankCoeff (m::ms) (k+1) = z' := by rw [vstep,add_sub_cancel_right]
    by_cases hz : v = 0
    · apply Nonempty.intro (zeroJoint ?_)
      rw [e0,e1]
      have pm : vp*vn=0 := le_antisymm (by simpa [hz] using lc) (mul_nonneg (rank_nonneg ..) (rank_nonneg ..))
      rcases mul_eq_zero.mp pm with h|h
      · exact Or.inl (by simp [z,hz,h])
      · exact Or.inr (by simp [z',hz,h])
    have hv : 0 < v := lt_of_le_of_ne vnn (Ne.symm hz)
    let next := (ih k).some
    let prev := (ih (k-1)).some
    let l := a*z/v
    let mid := a*b*(v*v-vp*vn)/v
    let r := b*z'/v
    let c : Bool × Marks ms → Bool × Marks ms → ℝ
      | (false,x),(false,y) => l*next.mass x y
      | (false,x),(true,y) => if x=y then mid*markMass ms k x else 0
      | (true,_),(false,_) => 0
      | (true,x),(true,y) => r*prev.mass x y
    have an : 0 ≤ a := by dsimp [a]; positivity
    have bn : 0 ≤ b := by dsimp [b]; positivity
    have ln : 0 ≤ l := div_nonneg (mul_nonneg an (e0 ▸ rank_nonneg ..)) vnn
    have rn : 0 ≤ r := div_nonneg (mul_nonneg bn (e1 ▸ rank_nonneg ..)) vnn
    have mn : 0 ≤ mid := div_nonneg (mul_nonneg (mul_nonneg an bn) (sub_nonneg.mpr lc)) vnn
    refine ⟨⟨c,?_,?_,?_,?_⟩⟩
    · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
      · exact mul_nonneg ln (next.nonneg ..)
      · dsimp [c]; split <;> first | exact mul_nonneg mn (mark_nonneg ..) | rfl
      · rfl
      · exact mul_nonneg rn (prev.nonneg ..)
    · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ h
      · simp [c,next.nested x y (fun q => h ⟨le_rfl,q⟩)]
      · have ne : x ≠ y := fun e => h ⟨by decide,e ▸ nested_refl ms x⟩
        simp [c,ne]
      · rfl
      · simp [c,prev.nested x y (fun q => h ⟨le_rfl,q⟩)]
    · rintro ⟨(_|_),x⟩ <;> rw [Fintype.sum_prod_type,Fintype.sum_bool,e1]
      · simp only [c,Finset.sum_ite_eq, Finset.mem_univ,ite_true, ← Finset.mul_sum,next.row,markMass]
        change mid*markMass ms k x+l*(markMass ms k x*vn) = a*markMass ms k x*z'
        dsimp only [l,mid,z,z']; field_simp [hz]; ring
      · simp only [c,Finset.sum_const_zero,add_zero,← Finset.mul_sum,prev.row,sub_add_cancel,markMass]
        change r*(markMass ms (k-1) x*v) = b*markMass ms (k-1) x*z'
        dsimp only [r]; field_simp [hz]
    · rintro ⟨(_|_),y⟩ <;> rw [Fintype.sum_prod_type,Fintype.sum_bool,e0]
      · simp only [c,Finset.sum_const_zero,zero_add,← Finset.mul_sum,next.col,markMass]
        change l*(markMass ms (k+1) y*v) = a*markMass ms (k+1) y*z
        dsimp only [l]; field_simp [hz]
      · simp only [c,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum,prev.col,sub_add_cancel,markMass,add_sub_cancel_right]
        change r*(markMass ms k y*vp)+mid*markMass ms k y = b*markMass ms k y*z
        dsimp only [mid,r,z,z']; field_simp [hz]; ring

theorem clique_mark_inclusion_coupling (ms : List ℕ) (k : ℕ)
    (hk : 0 < ((ms.map linearFactor).prod.coeff k))
    (hn : 0 < ((ms.map linearFactor).prod.coeff (k+1))) :
    ∃ c : Marks ms → Marks ms → ℝ, (∀ x y, 0 ≤ c x y) ∧
      (∀ x y, ¬ Nested ms x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = markMass ms k x/((ms.map linearFactor).prod.coeff k)) ∧
      (∀ y, ∑ x, c x y = markMass ms (k+1) y/((ms.map linearFactor).prod.coeff (k+1))) := by
  obtain ⟨J⟩ := joint_exists ms k
  have v0 : markRankCoeff ms k = ((ms.map linearFactor).prod.coeff k : ℝ) := rankCoeff_nat ..
  have v1 : markRankCoeff ms ((k:ℤ)+1) = ((ms.map linearFactor).prod.coeff (k+1) : ℝ) := rankCoeff_nat _ (k+1)
  have p0 : 0 < markRankCoeff ms k := v0 ▸ (by exact_mod_cast hk)
  have p1 : 0 < markRankCoeff ms ((k:ℤ)+1) := v1 ▸ (by exact_mod_cast hn)
  refine ⟨fun x y => J.mass x y/(markRankCoeff ms k*markRankCoeff ms (k+1)),fun x y => div_nonneg (J.nonneg ..)
    (mul_nonneg p0.le p1.le),fun x y h => by simp [J.nested x y h],?_,?_⟩
  · intro x; rw [← Finset.sum_div,J.row,← v0]; field_simp [p0.ne',p1.ne']
  · intro y; rw [← Finset.sum_div,J.col,← v1]; field_simp [p0.ne',p1.ne']

end
end ZZCatacondensedUnimod
