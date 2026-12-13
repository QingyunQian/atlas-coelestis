import Conjectures.ZZUnimodality.PericondensedPoset.Boolean

open Finset
namespace ZZPericondensedPoset
noncomputable section
variable {P : Type*} [PartialOrder P] [Fintype P]

theorem antichainEquivOrderIdeal_spec :
    (∀ A : Antichain P, antichainEquivOrderIdeal A = lowerClosure (A.val : Set P)) ∧
    (∀ I : OrderIdeal P, (antichainEquivOrderIdeal.symm I).val = maxElems I) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem booleanInterval_orderIso (I : OrderIdeal P) (S : Finset P) (hs : S ⊆ maxElems I) :
    Nonempty (Set (↥S) ≃o Set.Icc (removeMax I S hs) I) := ⟨booleanIntervalEquiv I S hs⟩

theorem booleanInterval_classification {J I : OrderIdeal P} (hji : J ≤ I) {α : Type*}
    (iso : Nonempty (Set.Icc J I ≃o Set α)) :
    ∃! S : Finset P, ∃ hs : S ⊆ maxElems I, J = removeMax I S hs := by
  classical
  obtain ⟨e⟩ := iso
  let : Fact (J ≤ I) := ⟨hji⟩
  let S := ((I : Set P) \ J).toFinset
  have hs : S ⊆ maxElems I := by
    intro x hx
    obtain ⟨hxI,hxJ⟩ : x ∈ I ∧ x ∉ J := by simpa only [S,Set.mem_toFinset,Set.mem_sdiff,SetLike.mem_coe] using hx
    apply mem_maxElems.mpr
    refine ⟨hxI,fun y hy hxy => ?_⟩
    by_contra h
    let K : Set.Icc J I := ⟨J ⊔ LowerSet.Iic x,le_sup_left,
      sup_le hji (fun _ hz => I.lower hz hxI)⟩
    let M := e.symm (e K)ᶜ
    have hc : IsCompl K M := e.isCompl_iff.mpr (by simpa [M] using (isCompl_compl (x := e K)))
    have hmeet : K.val ⊓ M.val = J := congrArg Subtype.val hc.inf_eq_bot
    have hjoin : K.val ⊔ M.val = I := congrArg Subtype.val hc.sup_eq_top
    have hy' : y ∈ K.val ∨ y ∈ M.val := (show y ∈ K.val ⊔ M.val from by rw [hjoin]; exact hy)
    have hym : y ∈ M.val := hy'.resolve_left (fun hk =>
      (show y ∈ J ∨ y ≤ x from hk).elim (fun hj => hxJ (J.lower hxy hj)) h)
    apply hxJ; rw [← hmeet]; exact ⟨Or.inr le_rfl,M.val.lower hxy hym⟩
  refine ⟨S,⟨hs,?_⟩,?_⟩
  · ext x
    change x ∈ J ↔ x ∈ I ∧ x ∉ S
    simp only [S,Set.mem_toFinset, Set.mem_sdiff,SetLike.mem_coe]; tauto
  · rintro T ⟨ht,he⟩
    ext x
    have hh : x ∈ J ↔ x ∈ I ∧ x ∉ T := by rw [he]; rfl
    have sub : x ∈ T → x ∈ I := fun hx => (mem_maxElems.mp (ht hx)).prop
    simp only [S,Set.mem_toFinset,Set.mem_sdiff,SetLike.mem_coe]; tauto

end
end ZZPericondensedPoset
