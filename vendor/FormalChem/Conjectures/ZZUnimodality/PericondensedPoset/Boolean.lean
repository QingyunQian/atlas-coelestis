import Conjectures.ZZUnimodality.PericondensedPoset.Core

open Finset Polynomial
namespace ZZPericondensedPoset
noncomputable section
variable {P : Type*} [PartialOrder P] [Fintype P]

def removeMax (I : OrderIdeal P) (S : Finset P) (hS : S ⊆ maxElems I) : OrderIdeal P where
  carrier := (I : Set P) \ S
  lower' := by
    intro x y hxy hy
    refine ⟨I.lower hxy hy.1, fun hx => hy.2 ?_⟩
    have he := (mem_maxElems.mp (hS hx)).eq_of_le hy.1 hxy
    exact he ▸ hx

/-- An intermediate ideal is determined by the removed elements that it retains. -/
def booleanIntervalEquiv (I : OrderIdeal P) (S : Finset P) (hS : S ⊆ maxElems I) :
    Set (↥S) ≃o Set.Icc (removeMax I S hS) I where
  toFun T := ⟨⟨{x | x ∈ I ∧ ∀ h : x ∈ S, (⟨x,h⟩ : S) ∈ T}, by
    intro x y hxy hy
    refine ⟨I.lower hxy hy.1, fun hx => ?_⟩
    have he := (mem_maxElems.mp (hS hx)).eq_of_le hy.1 hxy
    subst y
    exact hy.2 hx⟩, (fun _ hx => ⟨hx.1, fun h => (hx.2 h).elim⟩), (fun _ hx => hx.1)⟩
  invFun J := {s | s.val ∈ J.val}
  left_inv T := by
    ext x
    exact ⟨fun h => h.2 x.property, fun hx => ⟨(mem_maxElems.mp (hS x.property)).prop, fun _ => hx⟩⟩
  right_inv J := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨hx, h⟩
      by_cases hs : x ∈ S
      · exact h hs
      · exact J.property.1 ⟨hx, hs⟩
    · exact fun hx => ⟨J.property.2 hx, fun _ => hx⟩
  map_rel_iff' := by
    intro T U
    constructor
    · intro h x hx
      exact (h (show x.val ∈ I ∧ ∀ h : x.val ∈ S, (⟨x.val,h⟩ : S) ∈ T from
        ⟨(mem_maxElems.mp (hS x.property)).prop, fun _ => hx⟩)).2 x.property
    · exact fun h _ hx => ⟨hx.1, fun hs => h (hx.2 hs)⟩

omit [PartialOrder P] [Fintype P] in
theorem powerset_weight (s : Finset P) :
    ∑ t ∈ s.powerset, (X : ℕ[X]) ^ t.card = (1 + X)^s.card := by
  classical
  simpa using (prod_one_add (f := fun _ : P => (X : ℕ[X])) s).symm

theorem cubePoly_eq_booleanIntervals : cubePoly P =
    ∑ I : OrderIdeal P, ∑ S ∈ (maxElems I).powerset, X ^ S.card := by
  simp [cubePoly, powerset_weight]

end
end ZZPericondensedPoset
