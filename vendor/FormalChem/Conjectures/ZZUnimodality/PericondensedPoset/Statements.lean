import Conjectures.ZZUnimodality.PericondensedPoset

open Finset Polynomial Filter ZZUnimodality
open scoped Topology
namespace ZZPericondensedPoset.Statements
noncomputable section

section
variable {P : Type*} [PartialOrder P] [Fintype P]

theorem mem_maxElems {I : OrderIdeal P} {x : P} :
    x ∈ maxElems I ↔ Maximal (· ∈ I) x :=
  ZZPericondensedPoset.mem_maxElems

theorem cubePoly_eq_antichainPoly_shift : cubePoly P = (antichainPoly P).comp (X + 1) :=
  ZZPericondensedPoset.cubePoly_eq_antichainPoly_shift

theorem antichainPoly_coeff (k : ℕ) : (antichainPoly P).coeff k =
    Fintype.card {A : Antichain P // A.val.card = k} :=
  ZZPericondensedPoset.antichainPoly_coeff k

theorem antichainPoly_coeff_zero : (antichainPoly P).coeff 0 = 1 :=
  ZZPericondensedPoset.antichainPoly_coeff_zero

theorem antichainPoly_coeff_pos_of_le_width {k : ℕ} (hk : k ≤ width P) :
    0 < (antichainPoly P).coeff k :=
  ZZPericondensedPoset.antichainPoly_coeff_pos_of_le_width hk

theorem cubePoly_coeff (k : ℕ) : (cubePoly P).coeff k =
    ∑ A : Antichain P, A.val.card.choose k :=
  ZZPericondensedPoset.cubePoly_coeff k

theorem cubePoly_right_half_strict_anti {k : ℕ} (hk : k < width P) (hhalf : width P ≤ 2*k+1) :
    (cubePoly P).coeff (k+1) < (cubePoly P).coeff k :=
  ZZPericondensedPoset.cubePoly_right_half_strict_anti hk hhalf

end

section
variable {P : Type*} [PartialOrder P] [Fintype P]

omit [PartialOrder P] [Fintype P] in
theorem powerset_weight (s : Finset P) :
    ∑ t ∈ s.powerset, (X : ℕ[X]) ^ t.card = (1 + X)^s.card :=
  ZZPericondensedPoset.powerset_weight s

theorem cubePoly_eq_booleanIntervals : cubePoly P =
    ∑ I : OrderIdeal P, ∑ S ∈ (maxElems I).powerset, X ^ S.card :=
  ZZPericondensedPoset.cubePoly_eq_booleanIntervals

end

section
variable {P : Type*} [PartialOrder P] [Fintype P]

theorem antichainEquivOrderIdeal_spec :
    (∀ A : Antichain P, antichainEquivOrderIdeal A = lowerClosure (A.val : Set P)) ∧
    (∀ I : OrderIdeal P, (antichainEquivOrderIdeal.symm I).val = maxElems I) :=
  ZZPericondensedPoset.antichainEquivOrderIdeal_spec

theorem booleanInterval_orderIso (I : OrderIdeal P) (S : Finset P) (hs : S ⊆ maxElems I) :
    Nonempty (Set (↥S) ≃o Set.Icc (removeMax I S hs) I) :=
  ZZPericondensedPoset.booleanInterval_orderIso I S hs

theorem booleanInterval_classification {J I : OrderIdeal P} (hji : J ≤ I) {α : Type*}
    (iso : Nonempty (Set.Icc J I ≃o Set α)) :
    ∃! S : Finset P, ∃ hs : S ⊆ maxElems I, J = removeMax I S hs :=
  ZZPericondensedPoset.booleanInterval_classification hji iso

end

section
variable {P : Type*} [PartialOrder P] {p : P} (e : FilterChart p)

theorem FilterChart.coord_lift (v : Grid) (hv : v ∈ Set.range e.coord) :
    e.coord (e.lift v hv) = v :=
  ZZPericondensedPoset.FilterChart.coord_lift e v hv

theorem FilterChart.coord_base : e.coord ⟨p, le_rfl⟩ = 0 :=
  ZZPericondensedPoset.FilterChart.coord_base e

theorem FilterChart.upper_cover_card_le [Fintype P] (e : FilterChart p) :
    Nat.card {q : P // p ⋖ q} ≤ 3 :=
  ZZPericondensedPoset.FilterChart.upper_cover_card_le e

theorem principalFilter_orderIso (h : HasN3PrincipalFilters P) (p : P) :
    ∃ D : Set Grid, D.Finite ∧ IsLowerSet D ∧ Nonempty (Set.Ici p ≃o D) :=
  ZZPericondensedPoset.principalFilter_orderIso h p

theorem closedInterval_product_of_chains (h : HasN3PrincipalFilters P) {p q : P} (hpq : p ≤ q) :
    ∃ d : Grid, Nonempty (Set.Icc p q ≃o ((i : Fin 3) → Fin (d i + 1))) :=
  ZZPericondensedPoset.closedInterval_product_of_chains h hpq

theorem upper_cover_degree_le_three [Fintype P] (h : HasN3PrincipalFilters P) (p : P) :
    Nat.card {q : P // p ⋖ q} ≤ 3 :=
  ZZPericondensedPoset.upper_cover_degree_le_three h p

end

section
variable {P : Type*} [PartialOrder P] [Fintype P] {C A : Finset P}

theorem gated_chain_antichain_card_bound (H : HasN3PrincipalFilters P) (g : GatedChain C A) :
    C.card * A.card + 1 ≤ Fintype.card P :=
  ZZPericondensedPoset.gated_chain_antichain_card_bound H g

theorem gated_chain_antichain_coeff_bound (H : HasN3PrincipalFilters P) (g : GatedChain C A)
    {k : ℕ} (hk : 1 ≤ k) :
    C.card * A.card.choose k ≤ (antichainPoly P).coeff k :=
  ZZPericondensedPoset.gated_chain_antichain_coeff_bound H g hk

theorem no_order_convex_ordinal_sum (H : HasN3PrincipalFilters P) (g : GatedChain C A)
    (hC : 2 ≤ C.card) (hA : 2 ≤ A.card) : ¬ Set.OrdConnected ((C : Set P) ∪ A) :=
  ZZPericondensedPoset.no_order_convex_ordinal_sum H g hC hA

end

section
open ZZPericondensedPoset.Spine

theorem Spine.antichainPoly_spine (n w : ℕ) (cut : Fin w → ℕ) :
    antichainPoly (Spine n w cut) = (1 + X)^w +
      ∑ i : Fin n, X * (1 + X)^(freeLeaves cut i).card :=
  ZZPericondensedPoset.Spine.antichainPoly_spine n w cut

end

section
variable {P : Type*} [PartialOrder P] [Fintype P]

theorem no_order_convex_ordinal_sum_iso (H : HasN3PrincipalFilters P) {L w : ℕ}
    (hL : 2 ≤ L) (hw : 2 ≤ w) (S : Set P) (hS : S.OrdConnected) :
    ¬ Nonempty (Spine L w (fun _ => L) ≃o S) :=
  ZZPericondensedPoset.no_order_convex_ordinal_sum_iso H hL hw S hS

end

section

theorem antichainPoly_C2305A9 : antichainPoly posetC2305A9 = (1+X)^9 + 2305*X :=
  ZZPericondensedPoset.antichainPoly_C2305A9

theorem antichainPoly_combTree3073 : antichainPoly posetCombTree3073 = (1+X)^9 + 3073*X +
    ∑ j : Fin 8, X * (1+X)^j.val :=
  ZZPericondensedPoset.antichainPoly_combTree3073

theorem cubePoly_C2305A9_coeffs : (cubePoly posetC2305A9).coeff 1 = 4609 ∧
    (cubePoly posetC2305A9).coeff 2 = 4608 ∧ (cubePoly posetC2305A9).coeff 3 = 5376 :=
  ZZPericondensedPoset.cubePoly_C2305A9_coeffs

theorem not_weaklyUnimodal_cubePoly_C2305A9 : ¬ WeaklyUnimodal (cubePoly posetC2305A9) :=
  ZZPericondensedPoset.not_weaklyUnimodal_cubePoly_C2305A9

theorem cubePoly_combTree3073_coeffs : (cubePoly posetCombTree3073).coeff 1 = 6401 ∧
    (cubePoly posetCombTree3073).coeff 2 = 6400 ∧ (cubePoly posetCombTree3073).coeff 3 = 7168 :=
  ZZPericondensedPoset.cubePoly_combTree3073_coeffs

theorem not_weaklyUnimodal_cubePoly_combTree3073 : ¬ WeaklyUnimodal (cubePoly posetCombTree3073) :=
  ZZPericondensedPoset.not_weaklyUnimodal_cubePoly_combTree3073

end

section

theorem combTree_lower_cover_degree (y : posetCombTree3073) :
    Nat.card {x : posetCombTree3073 // x ⋖ y} ≤ 1 :=
  ZZPericondensedPoset.combTree_lower_cover_degree y

theorem combTree_upper_cover_degree (x : posetCombTree3073) :
    Nat.card {y : posetCombTree3073 // x ⋖ y} ≤ 2 :=
  ZZPericondensedPoset.combTree_upper_cover_degree x

end

section

theorem pinned_shift (R : Type*) [CommSemiring R] (n : ℕ) :
    (pinnedPoly R n).comp (X+1) = pinnedZZ R n :=
  ZZPericondensedPoset.pinned_shift R n

theorem pinned_roots {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ((pinnedPoly ℂ n).IsRoot z ↔ z = -(1/2) ∨ z = -1) ∧
    ((pinnedZZ ℂ n).IsRoot z ↔ z = -(3/2) ∨ z = -2) :=
  ZZPericondensedPoset.pinned_roots hn z

theorem pinned_moments (n : ℕ) :
    meanAtOne (pinnedPoly ℝ n) = 4/3 + n/2 ∧
    varianceAtOne (pinnedPoly ℝ n) = 4/9 + n/4 :=
  ZZPericondensedPoset.pinned_moments n

theorem pinned_ratio_eq (n : ℕ) : pinnedRatio n = (9*n+16)/(18*n+48) ∧
    pinnedRatio n = 1/2 - 8/(18*n+48) :=
  ZZPericondensedPoset.pinned_ratio_eq n

theorem pinned_ratio_strictMono : StrictMono pinnedRatio :=
  ZZPericondensedPoset.pinned_ratio_strictMono

theorem pinned_ratio_tendsto : Tendsto pinnedRatio atTop (𝓝 (1/2)) :=
  ZZPericondensedPoset.pinned_ratio_tendsto

theorem pinned_ratio_247 : pinnedRatio 247 = 2239/4494 :=
  ZZPericondensedPoset.pinned_ratio_247

end

section
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]

theorem antichainPoly_disjoint_sum : antichainPoly (P ⊕ Q) = antichainPoly P * antichainPoly Q :=
  ZZPericondensedPoset.antichainPoly_disjoint_sum

theorem pinnedPoset_antichainPoly (n : ℕ) : antichainPoly (pinnedPoset n) = pinnedPoly ℕ n :=
  ZZPericondensedPoset.pinnedPoset_antichainPoly n

theorem pinnedPoset_cubePoly (n : ℕ) : cubePoly (pinnedPoset n) = pinnedZZ ℕ n :=
  ZZPericondensedPoset.pinnedPoset_cubePoly n

end

section

theorem pinned_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedPoly ℕ n).coeff k * (pinnedPoly ℕ n).coeff (k+2) ≤ (pinnedPoly ℕ n).coeff (k+1)^2) ∧
    WeaklyUnimodal (pinnedPoly ℕ n) :=
  ZZPericondensedPoset.pinned_logConcave_unimodal n

theorem pinnedZZ_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedZZ ℕ n).coeff k * (pinnedZZ ℕ n).coeff (k+2) ≤ (pinnedZZ ℕ n).coeff (k+1)^2) ∧
    WeaklyUnimodal (pinnedZZ ℕ n) :=
  ZZPericondensedPoset.pinnedZZ_logConcave_unimodal n

end

section

theorem benzenoid_shift {S : Finset Cell} (h : IsBenzenoid S) (v : Cell) :
    IsBenzenoid (shiftCells v S) :=
  ZZPericondensedPoset.benzenoid_shift h v

theorem benzenoid_glue {H K : Finset Cell} (hH : IsBenzenoid H) (hK : IsBenzenoid K)
    (dis : Disjoint H K) {a b : Cell} (ha : a ∈ H) (hb : b ∈ K) (ab : Adj a b)
    (unique : ∀ x ∈ H, ∀ y ∈ K, Adj x y → x = a ∧ y = b) : IsBenzenoid (H ∪ K) :=
  ZZPericondensedPoset.benzenoid_glue hH hK dis ha hb ab unique

end

section

theorem pinnedSystem_benzenoid (n : ℕ) : IsBenzenoid (pinnedSystem n) :=
  ZZPericondensedPoset.pinnedSystem_benzenoid n

theorem pinnedSystem_card (n : ℕ) : (pinnedSystem n).card = 2*n+6 :=
  ZZPericondensedPoset.pinnedSystem_card n

theorem pinnedSystem_internal_vertex (n : ℕ) :
    ∃ v : Vertex, ∃ a ∈ pinnedSystem n, ∃ b ∈ pinnedSystem n, ∃ c ∈ pinnedSystem n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ v ∈ faceVerts a ∧ v ∈ faceVerts b ∧ v ∈ faceVerts c :=
  ZZPericondensedPoset.pinnedSystem_internal_vertex n

theorem pinnedSystem_not_catacondensed (n : ℕ) : ¬ IsCatacondensedTree (pinnedSystem n) :=
  ZZPericondensedPoset.pinnedSystem_not_catacondensed n

end

end
end ZZPericondensedPoset.Statements
