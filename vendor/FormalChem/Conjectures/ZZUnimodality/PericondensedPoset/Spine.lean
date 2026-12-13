import Conjectures.ZZUnimodality.PericondensedPoset.Boolean

open Finset Polynomial
namespace ZZPericondensedPoset
noncomputable section

/-- Spine vertices are linearly ordered. Leaf j lies above exactly the first cut j vertices. -/
def Spine (n w : ℕ) (_cut : Fin w → ℕ) := Fin n ⊕ Fin w
namespace Spine
variable {n w : ℕ} {cut : Fin w → ℕ}

def rel : Spine n w cut → Spine n w cut → Prop
  | .inl i, .inl j => i ≤ j
  | .inl i, .inr j => i.val < cut j
  | .inr _, .inl _ => False
  | .inr i, .inr j => i = j

instance : PartialOrder (Spine n w cut) where
  le := rel
  le_refl x := by cases x <;> simp [rel]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [rel] <;> intros <;> first | omega | grind
  le_antisymm a b := by cases a <;> cases b <;> simp [rel] <;> first | omega | grind

instance : Fintype (Spine n w cut) := inferInstanceAs (Fintype (Fin n ⊕ Fin w))

def freeLeaves (cut : Fin w → ℕ) (i : Fin n) : Finset (Fin w) := univ.filter (fun j => cut j ≤ i.val)

private abbrev Code (n w : ℕ) (cut : Fin w → ℕ) :=
  Finset (Fin w) ⊕ (Σ i : Fin n, ↥((freeLeaves cut i).powerset))

private def leaves (s : Code n w cut) : Finset (Fin w) := match s with
  | .inl t => t
  | .inr ⟨_,t⟩ => t.val

private def stems (s : Code n w cut) : Finset (Fin n) := match s with
  | .inl _ => ∅
  | .inr ⟨i,_⟩ => {i}

private def decode (s : Code n w cut) : Antichain (Spine n w cut) :=
  ⟨(stems s).disjSum (leaves s), by
    intro x hx y hy hne h
    change x ∈ (stems s).disjSum (leaves s) at hx
    change y ∈ (stems s).disjSum (leaves s) at hy
    change rel x y at h
    cases s with
    | inl t =>
      cases x with
      | inl _ => exact notMem_empty _ (inl_mem_disjSum.mp hx)
      | inr a =>
        cases y with
        | inl _ => exact h
        | inr b => exact hne (congrArg Sum.inr h)
    | inr z =>
      obtain ⟨i,t,ht⟩ := z
      have hf := mem_powerset.mp ht
      cases x with
      | inl a =>
        cases y with
        | inl b => exact hne (congrArg Sum.inl ((mem_singleton.mp (inl_mem_disjSum.mp hx)).trans (mem_singleton.mp (inl_mem_disjSum.mp hy)).symm))
        | inr b =>
          have ha : a = i := mem_singleton.mp (inl_mem_disjSum.mp hx)
          have hb : b ∈ t := inr_mem_disjSum.mp hy
          have := (mem_filter.mp (hf hb)).2
          change a.val < cut b at h
          omega
      | inr a =>
        cases y <;> simp_all [rel]; grind⟩

private theorem decode_injective : Function.Injective (decode (n:=n) (w:=w) (cut:=cut)) := by
  intro s t h
  have he := congrArg Subtype.val h
  have hl := congrArg Finset.toLeft he
  have hr := congrArg Finset.toRight he
  simp only [decode,toLeft_disjSum,toRight_disjSum] at hl hr
  cases s with
  | inl u =>
    cases t with
    | inl _ => simp_all [stems,leaves]
    | inr z =>
      simp only [stems] at hl
      exact absurd hl.symm (Finset.singleton_ne_empty _)
  | inr z =>
    obtain ⟨i,s⟩ := z
    cases t with
    | inl _ => simp [stems] at hl
    | inr z =>
      obtain ⟨j,t⟩ := z
      have hij : i = j := by simpa [stems] using hl
      subst j
      have hst : s = t := Subtype.ext hr
      cases hst; rfl

private theorem decode_surjective : Function.Surjective (decode (n:=n) (w:=w) (cut:=cut)) := by
  classical
  intro a
  let u : Finset (Fin n ⊕ Fin w) := a.val
  by_cases h : u.toLeft.Nonempty
  · obtain ⟨i,hi⟩ := h
    have heq : u.toLeft = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun j hj => ?_⟩
      have d (x y : Fin n) (hx : x ∈ u.toLeft) (hy : y ∈ u.toLeft) (hxy : x ≤ y) : x = y :=
        Sum.inl.inj (a.property.eq (mem_toLeft.mp hx) (mem_toLeft.mp hy) (show rel (.inl x) (.inl y) from hxy))
      exact (le_total j i).elim (d j i hj hi) (fun z => (d i j hi hj z).symm)
    have hf : u.toRight ⊆ freeLeaves cut i := by
      intro b hb; apply mem_filter.mpr; refine ⟨mem_univ _,le_of_not_gt ?_⟩
      intro hlt
      exact Sum.inl_ne_inr (a.property.eq (mem_toLeft.mp hi) (mem_toRight.mp hb)
        (show rel (cut:=cut) (.inl i) (.inr b) from hlt))
    refine ⟨.inr ⟨i,_,mem_powerset.mpr hf⟩,Subtype.ext ?_⟩
    change ({i} : Finset _).disjSum u.toRight = u
    rw [← heq,toLeft_disjSum_toRight]
  · refine ⟨.inl u.toRight,Subtype.ext ?_⟩
    change (∅ : Finset (Fin n)).disjSum u.toRight = u
    rw [← not_nonempty_iff_eq_empty.mp h,toLeft_disjSum_toRight]

theorem antichainPoly_spine (n w : ℕ) (cut : Fin w → ℕ) :
    antichainPoly (Spine n w cut) = (1 + X)^w +
      ∑ i : Fin n, X * (1 + X)^(freeLeaves cut i).card := by
  classical
  let e := Equiv.ofBijective (decode (n:=n) (cut:=cut)) ⟨decode_injective,decode_surjective⟩
  rw [antichainPoly, ← e.sum_comp (fun a : Antichain (Spine n w cut) => (X : ℕ[X]) ^ a.val.card),
      Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · change ∑ t : Finset (Fin w), (X : ℕ[X]) ^ ((∅ : Finset (Fin n)).disjSum t).card = _
    simpa using powerset_weight (univ : Finset (Fin w))
  · apply sum_congr rfl
    intro i _
    change ∑ t : ↥((freeLeaves cut i).powerset), (X : ℕ[X]) ^ (({i} : Finset _).disjSum t.val).card = _
    simp only [card_disjSum, card_singleton, pow_add, pow_one, ← mul_sum]
    congr 1
    exact (sum_coe_sort _ (fun t : Finset (Fin w) => (X : ℕ[X]) ^ t.card)).trans (powerset_weight _)

end Spine
end
end ZZPericondensedPoset
