import Conjectures.ZZUnimodality.PericondensedPoset.Gate
import Conjectures.ZZUnimodality.PericondensedPoset.Spine

open Finset
namespace ZZPericondensedPoset
noncomputable section
variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The spine with every leaf cut at L is the ordinal sum of an L-chain and a w-antichain. -/
theorem no_order_convex_ordinal_sum_iso (H : HasN3PrincipalFilters P) {L w : ℕ}
    (hL : 2 ≤ L) (hw : 2 ≤ w) (S : Set P) (hS : S.OrdConnected) :
    ¬ Nonempty (Spine L w (fun _ => L) ≃o S) := by
  classical
  rintro ⟨e⟩
  let l : Fin L ↪ P := ⟨fun i => (e (Sum.inl i)).val, fun _ _ h => Sum.inl.inj (e.injective (Subtype.ext h))⟩
  let r : Fin w ↪ P := ⟨fun i => (e (Sum.inr i)).val, fun _ _ h => Sum.inr.inj (e.injective (Subtype.ext h))⟩
  let C := univ.map l
  let A := univ.map r
  have sizes : C.card = L ∧ A.card = w := by simp [C,A]
  have g : GatedChain C A := by
    refine ⟨card_pos.mp (by omega),?_,?_,?_⟩
    · intro a ha b hb _
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact (le_total i j).imp (fun h => e.monotone (show Spine.rel (cut:=fun _ : Fin w => L) (.inl i) (.inl j) from h))
        (fun h => e.monotone (show Spine.rel (cut:=fun _ : Fin w => L) (.inl j) (.inl i) from h))
    · intro a ha b hb hn hab
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact hn (congrArg r (show i = j from e.le_iff_le.mp (show e (.inr i) ≤ e (.inr j) from hab)))
    · intro c hc a ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp hc
      obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      exact e.strictMono (lt_of_le_not_ge (show Spine.rel (cut:=fun _ : Fin w => L) (.inl i) (.inr j) from i.isLt)
        (show ¬ Spine.rel (cut:=fun _ : Fin w => L) (.inr j) (.inl i) from id))
  apply no_order_convex_ordinal_sum H g (by omega) (by omega)
  have eq : (C : Set P) ∪ A = S := by
    ext x
    constructor
    · rintro (hx|hx)
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx; exact (e (.inl i)).property
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx; exact (e (.inr i)).property
    · intro hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      cases y with
      | inl i => exact Or.inl (mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hy⟩)
      | inr i => exact Or.inr (mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hy⟩)
  exact eq ▸ hS

end
end ZZPericondensedPoset
