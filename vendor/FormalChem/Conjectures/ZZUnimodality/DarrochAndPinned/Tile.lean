import Conjectures.ZZUnimodality.BlockGraph.CatacondensedGrammar

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality Finset Polynomial
noncomputable section

abbrev foot (s : Finset ClarTile) := s.biUnion tileVerts
abbrev packing (s : Finset ClarTile) := (s : Set ClarTile).PairwiseDisjoint tileVerts

def sextets : ClarTile → ℕ
  | .inl _ => 1
  | .inr _ => 0

def summand (s : Finset ClarTile) (R : Finset Vertex) : ℕ[X] := by
  classical exact if packing s ∧ foot s = R then X ^ (∑ t ∈ s, sextets t) else 0

theorem tile_sum (A : Finset ClarTile) (R : Finset Vertex) :
    tilePoly A R = ∑ s ∈ A.powerset, summand s R := by
  classical
  unfold tilePoly summand
  apply sum_congr rfl
  intro s _
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro t _
  cases t <;> simp [sextets] <;> rfl

private theorem union_sums {α : Type*} [DecidableEq α] {A B : Finset α}
    (dis : Disjoint A B) (f : Finset α → ℕ[X]) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ r ∈ B.powerset, ∑ p ∈ A.powerset, f (p ∪ r) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp
  | insert b B hb ih =>
    have ab := Finset.disjoint_left.mp dis
    have ha : b ∉ A := fun h => ab h (mem_insert_self ..)
    rw [union_insert, sum_powerset_insert (by simp [ha,hb]),sum_powerset_insert hb]
    rw [ih (dis.mono_right (subset_insert ..)) f]
    have e : (∑ t ∈ (A ∪ B).powerset, f (insert b t)) =
        ∑ r ∈ B.powerset, ∑ p ∈ A.powerset, f (insert b (p ∪ r)) := by
      exact ih (dis.mono_right (subset_insert ..)) (fun t => f (insert b t))
    simp only [e,union_insert]

private theorem union_packing {p r : Finset ClarTile} (dis : Disjoint p r) :
    packing (p ∪ r) ↔ packing p ∧ packing r ∧ Disjoint (foot p) (foot r) := by
  rw [packing,coe_union,Set.pairwiseDisjoint_union]
  simp only [foot,disjoint_biUnion_left,disjoint_biUnion_right]
  constructor
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun b hb a ha => cross ha hb (fun eq => disjoint_left.mp dis ha (eq ▸ hb))⟩
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun _ ha _ hb _ => cross _ hb _ ha⟩

open scoped Classical in
private theorem splitTerm {p r : Finset ClarTile} (dis : Disjoint p r) (R : Finset Vertex) :
    summand (p ∪ r) R =
      if packing r ∧ foot r ⊆ R then summand p (R \ foot r) * X ^ (∑ t ∈ r, sextets t) else 0 := by
  classical
  have eq : packing (p∪r) ∧ foot (p∪r) = R ↔
      (packing r ∧ foot r ⊆ R) ∧ (packing p ∧ foot p = R \ foot r) := by
    simp only [union_packing dis,foot,union_biUnion]
    constructor
    · rintro ⟨⟨hp,hr,h⟩,rfl⟩
      exact ⟨⟨hr,subset_union_right⟩,hp,by rw [union_sdiff_right,sdiff_eq_self_of_disjoint h]⟩
    · rintro ⟨⟨hr,sub⟩,hp,eq⟩
      exact ⟨⟨hp,hr,eq ▸ sdiff_disjoint⟩,by
        rw [eq,sdiff_union_of_subset sub]⟩
  unfold summand
  simp only [eq,sum_union dis,pow_add]
  split_ifs <;> simp_all

open scoped Classical in
theorem expand_tiles {A B : Finset ClarTile} (dis : Disjoint A B) (R : Finset Vertex) :
    tilePoly (A ∪ B) R = ∑ r ∈ B.powerset,
      if packing r ∧ foot r ⊆ R then tilePoly A (R \ foot r) * X ^ (∑ t ∈ r, sextets t) else 0 := by
  classical
  rw [tile_sum,union_sums dis]
  apply sum_congr rfl
  intro r hr
  have rb := mem_powerset.mp hr
  by_cases h : packing r ∧ foot r ⊆ R
  · rw [ite_eq_left h,tile_sum,sum_mul]
    exact sum_congr rfl fun p hp => by rw [splitTerm (dis.mono (mem_powerset.mp hp) rb),ite_eq_left h]
  · simp only [h,ite_false]
    exact sum_eq_zero fun p hp => by rw [splitTerm (dis.mono (mem_powerset.mp hp) rb),ite_eq_right h]

theorem tile_outside {A : Finset ClarTile} {R : Finset Vertex} (outside : ¬ R ⊆ foot A) :
    tilePoly A R = 0 := by
  rw [tile_sum]
  apply sum_eq_zero
  intro s hs
  have sub := biUnion_subset_biUnion_of_subset_left tileVerts (mem_powerset.mp hs)
  have ne : foot s ≠ R := fun eq => outside (eq ▸ sub)
  simp [summand,ne]

/-- A prefix with just one feasible boundary state factors against any continuation. -/
theorem forced_boundary {A B : Finset ClarTile} {V S R : Finset Vertex} {x : Vertex} {p : ℕ[X]}
    (dis : Disjoint A B) (spanA : foot A ⊆ V) (inside : V ⊆ R)
    (seam : V ∩ foot B ⊆ S) (xs : x ∈ S) (sv : S ⊆ V)
    (profile : ∀ U ⊆ S, tilePoly A (V \ U) = if U = {x} then p else 0) :
    tilePoly (A ∪ B) R = p * tilePoly B (R \ (V \ {x})) := by
  classical
  rw [expand_tiles dis,tile_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  let F := foot r
  have fs : F ⊆ foot B := biUnion_subset_biUnion_of_subset_left _ (mem_powerset.mp hr)
  have us : V ∩ F ⊆ S := fun z hz => seam (mem_inter.mpr ⟨(mem_inter.mp hz).1,fs (mem_inter.mp hz).2⟩)
  have xv := sv xs
  by_cases pack : packing r
  · by_cases fr : F ⊆ R
    · rw [ite_eq_left ⟨pack,fr⟩]
      by_cases fits : R \ F ⊆ V
      · have eq : R \ F = V \ (V ∩ F) := by
          ext z
          simp only [mem_sdiff,mem_inter]
          have f := @fits z
          simp only [mem_sdiff] at f
          grind
        rw [eq,profile _ us]
        have state : V ∩ F = {x} ↔ F = R \ (V \ {x}) := by
          constructor <;> intro e <;> ext z
          · have ev := Finset.ext_iff.mp e z
            have f := @fits z
            simp only [mem_sdiff,mem_inter,mem_singleton] at *
            grind
          · have ev := Finset.ext_iff.mp e z
            simp only [mem_sdiff,mem_inter,mem_singleton] at *
            grind
        unfold summand
        change (if V ∩ F = {x} then p else 0) * _ =
          p * (if packing r ∧ F = _ then _ else _)
        simp only [state]
        split_ifs <;> simp_all
      · have no : F ≠ R \ (V \ {x}) := by
          rintro e
          apply fits
          rw [e]
          exact fun z hz => by
            simp only [mem_sdiff,mem_singleton] at hz
            tauto
        rw [tile_outside (fun h => fits (h.trans spanA)),zero_mul]
        simp [summand,show foot r ≠ _ from no]
    · have no : F ≠ R \ (V \ {x}) := fun e => fr (e ▸ sdiff_subset)
      simp [summand,pack,show ¬ foot r ⊆ R from fr,show foot r ≠ _ from no]
  · simp [summand,pack]

end
end ZZDarrochAndPinned
