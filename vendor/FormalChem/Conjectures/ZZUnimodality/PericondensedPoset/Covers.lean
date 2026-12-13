import Conjectures.ZZUnimodality.PericondensedPoset.Examples

namespace ZZPericondensedPoset
noncomputable section

private def arrival : posetCombTree3073 → ℕ
  | .inl i => i.val
  | .inr j => combCut j

private theorem cover_parent {x y : posetCombTree3073} (h : x ⋖ y) :
    ∃ i : Fin (3073+8), x = Sum.inl i ∧ i.val+1 = arrival y := by
  cases x with
  | inr j =>
    cases y with
    | inl u => exact False.elim h.le
    | inr v => exact (h.lt.ne (congrArg Sum.inr (show j = v from h.le))).elim
  | inl i =>
    refine ⟨i,rfl,?_⟩
    have hlt : i.val < arrival y := by
      cases y with
      | inl j =>
        have hl : i ≤ j := h.le
        have hn : i ≠ j := fun he => h.lt.ne (congrArg Sum.inl he)
        exact Fin.lt_def.mp (lt_of_le_of_ne hl hn)
      | inr j => exact h.le
    have hy : arrival y ≤ 3081 := by cases y <;> simp [arrival,combCut] ; omega
    by_contra hn
    have hgap : i.val + 1 < arrival y := by omega
    let j : Fin (3073+8) := ⟨i.val+1,by omega⟩
    let z : posetCombTree3073 := Sum.inl j
    have hxz : @LT.lt posetCombTree3073 _ (Sum.inl i) z := lt_of_le_not_ge
      (show i ≤ j from by change i.val ≤ i.val+1; omega)
      (show ¬ j ≤ i from by change ¬ i.val+1 ≤ i.val; omega)
    apply h.2 hxz
    cases y with
    | inl u => exact lt_of_le_not_ge (show j ≤ u from hgap.le) (show ¬ u ≤ j from hgap.not_ge)
    | inr u => exact lt_of_le_not_ge (show j.val < combCut u from hgap) (fun he => False.elim he)

theorem combTree_lower_cover_degree (y : posetCombTree3073) :
    Nat.card {x : posetCombTree3073 // x ⋖ y} ≤ 1 := by
  classical
  let : Subsingleton {x : posetCombTree3073 // x ⋖ y} := ⟨by
    intro a b
    obtain ⟨i,hi,ei⟩ := cover_parent a.property
    obtain ⟨j,hj,ej⟩ := cover_parent b.property
    exact Subtype.ext (hi.trans ((congrArg Sum.inl (Fin.ext (by omega : i.val = j.val))).trans hj.symm))⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

private def childLabel : posetCombTree3073 → Fin 2
  | .inl _ => 0
  | .inr j => if j.val = 8 then 0 else 1

theorem combTree_upper_cover_degree (x : posetCombTree3073) :
    Nat.card {y : posetCombTree3073 // x ⋖ y} ≤ 2 := by
  classical
  let f (a : {y : posetCombTree3073 // x ⋖ y}) := childLabel a.val
  have inj : Function.Injective f := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ he
    obtain ⟨i,hi,ei⟩ := cover_parent ha
    obtain ⟨j,hj,ej⟩ := cover_parent hb
    have hij : i = j := Sum.inl.inj (hi.symm.trans hj)
    subst j
    change childLabel a = childLabel b at he
    apply Subtype.ext
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext (ei.symm.trans ej))
      | inr b =>
        simp [childLabel] at he
        simp only [arrival,combCut] at ei ej
        omega
    | inr a =>
      cases b with
      | inl b =>
        simp [childLabel] at he
        simp only [arrival,combCut] at ei ej
        omega
      | inr b =>
        apply congrArg Sum.inr
        apply Fin.ext
        simp only [arrival,combCut] at ei ej
        simp only [childLabel] at he
        split_ifs at he <;> omega
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Fintype.card_le_of_injective f inj

end
end ZZPericondensedPoset
