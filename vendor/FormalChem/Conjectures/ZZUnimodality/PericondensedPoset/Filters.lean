import Conjectures.ZZUnimodality.PericondensedPoset.Core

open Finset
namespace ZZPericondensedPoset
noncomputable section
abbrev Grid := Fin 3 → ℕ
variable {P : Type*} [PartialOrder P]

/-- A coordinate embedding identifies the principal filter with its down-closed image. -/
structure FilterChart (p : P) where
  coord : Set.Ici p ↪o Grid
  lower : IsLowerSet (Set.range coord)
  finite : (Set.range coord).Finite

def HasN3PrincipalFilters (P : Type*) [PartialOrder P] := ∀ p : P, Nonempty (FilterChart p)

namespace FilterChart
variable {p : P} (e : FilterChart p)

def lift (v : Grid) (hv : v ∈ Set.range e.coord) : Set.Ici p := Classical.choose hv

@[simp] theorem coord_lift (v : Grid) (hv : v ∈ Set.range e.coord) :
    e.coord (e.lift v hv) = v := Classical.choose_spec hv

theorem coord_base : e.coord ⟨p, le_rfl⟩ = 0 := by
  have h := e.lower (show (0 : Grid) ≤ e.coord ⟨p, le_rfl⟩ from fun _ => Nat.zero_le _)
    (Set.mem_range_self _)
  have hle : (⟨p, le_rfl⟩ : Set.Ici p) ≤ e.lift 0 h := (e.lift 0 h).property
  exact le_antisymm (by simpa using e.coord.monotone hle) (fun _ => Nat.zero_le _)

def box {q : P} (hpq : p ≤ q) :
    Set.Icc p q ≃o ((i : Fin 3) → Fin (e.coord ⟨q,hpq⟩ i + 1)) where
  toFun x i := ⟨e.coord ⟨x.val,x.property.1⟩ i, Nat.lt_succ_of_le
    (e.coord.monotone (show (⟨x.val,x.property.1⟩ : Set.Ici p) ≤ ⟨q,hpq⟩ from x.property.2) i)⟩
  invFun v := by
    let h := e.lower (show (fun i => (v i).val) ≤ e.coord ⟨q,hpq⟩ from fun i => (v i).isLt.le_pred)
      (Set.mem_range_self _)
    let a := e.lift _ h
    exact ⟨a.val, a.property, (show a ≤ ⟨q,hpq⟩ from e.coord.le_iff_le.mp
      (by change e.coord (e.lift _ h) ≤ _; rw [coord_lift]; exact fun i => (v i).isLt.le_pred))⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Ici p => z.val) (e.coord.injective (e.coord_lift (e.coord ⟨x.val,x.property.1⟩) _))
  right_inv v := by
    funext i
    apply Fin.ext
    exact congrFun (e.coord_lift _ _) i
  map_rel_iff' := by
    intro x y
    exact e.coord.le_iff_le

private theorem cover_axis {q : P} (hq : p ⋖ q) :
    ∃ i : Fin 3, e.coord ⟨q,hq.le⟩ = Pi.single i 1 := by
  classical
  let a : Set.Ici p := ⟨q,hq.le⟩
  have hn : e.coord a ≠ 0 := by
    intro h
    have := e.coord.injective (h.trans e.coord_base.symm)
    exact hq.lt.ne' (congrArg Subtype.val this)
  obtain ⟨i, hi⟩ : ∃ i, e.coord a i ≠ 0 := Function.ne_iff.mp hn
  have hle : Pi.single i 1 ≤ e.coord a := by
    intro j
    by_cases h : j = i
    · subst j; simpa using (show 1 ≤ e.coord a i by omega)
    · simp [Pi.single_eq_of_ne h]
  let hv := e.lower hle (Set.mem_range_self _)
  let v := e.lift _ hv
  have hvc : e.coord v = Pi.single i 1 := e.coord_lift _ _
  have hvq : v ≤ a := e.coord.le_iff_le.mp (hvc.trans_le hle)
  have hpv : p < v.val := lt_of_le_of_ne v.property (by
    intro h
    have he : v = ⟨p,le_rfl⟩ := Subtype.ext h.symm
    rw [he, e.coord_base] at hvc
    simpa using congrFun hvc i)
  have he : a = v := (eq_of_le_of_not_lt hvq (hq.2 hpv)).symm
  exact ⟨i, (congrArg e.coord he).trans hvc⟩

theorem upper_cover_card_le [Fintype P] (e : FilterChart p) :
    Nat.card {q : P // p ⋖ q} ≤ 3 := by
  classical
  let f (q : {q : P // p ⋖ q}) := Classical.choose (e.cover_axis q.property)
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun t : Set.Ici p => t.val) (e.coord.injective
      ((Classical.choose_spec (e.cover_axis a.property)).trans
        ((congrArg (fun i : Fin 3 => Pi.single i (1 : ℕ)) hab).trans
        (Classical.choose_spec (e.cover_axis b.property)).symm)))
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj

end FilterChart

theorem principalFilter_orderIso (h : HasN3PrincipalFilters P) (p : P) :
    ∃ D : Set Grid, D.Finite ∧ IsLowerSet D ∧ Nonempty (Set.Ici p ≃o D) := by
  obtain ⟨e⟩ := h p
  exact ⟨_,e.finite,e.lower,⟨{ toEquiv := Equiv.ofInjective e.coord e.coord.injective
                               map_rel_iff' := e.coord.le_iff_le }⟩⟩

theorem closedInterval_product_of_chains (h : HasN3PrincipalFilters P) {p q : P} (hpq : p ≤ q) :
    ∃ d : Grid, Nonempty (Set.Icc p q ≃o ((i : Fin 3) → Fin (d i + 1))) := by
  obtain ⟨e⟩ := h p
  exact ⟨_, ⟨e.box hpq⟩⟩

theorem upper_cover_degree_le_three [Fintype P] (h : HasN3PrincipalFilters P) (p : P) :
    Nat.card {q : P // p ⋖ q} ≤ 3 := by
  classical
  exact (h p).some.upper_cover_card_le

end
end ZZPericondensedPoset
