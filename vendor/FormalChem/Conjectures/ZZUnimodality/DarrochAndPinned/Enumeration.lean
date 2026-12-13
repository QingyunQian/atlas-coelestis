import Conjectures.ZZUnimodality.DarrochAndPinned.Tile

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality Finset Polynomial

/-- Sextet counts of the exact covers, with one entry per cover. -/
def degrees : List ClarTile → Finset Vertex → List ℕ
  | [], R => if R = ∅ then [0] else []
  | t::ts, R => degrees ts R ++
      (if tileVerts t ⊆ R then (degrees ts (R \ tileVerts t)).map (· + sextets t) else [])

noncomputable def generating (ds : List ℕ) : ℕ[X] := (ds.map fun d => (X : ℕ[X]) ^ d).sum

private theorem gen_add (ds : List ℕ) (k : ℕ) :
    generating (ds.map (· + k)) = generating ds * X^k := by
  induction ds with
  | nil => simp [generating]
  | cons a ds ih =>
    simp only [generating,List.map_cons,List.sum_cons,pow_add,add_mul] at *
    rw [ih]

theorem enumerate_tiles (ts : List ClarTile) (distinct : ts.Nodup) (R : Finset Vertex) :
    tilePoly ts.toFinset R = generating (degrees ts R) := by
  classical
  induction ts generalizing R with
  | nil =>
    simp only [List.toFinset_nil,tile_sum,powerset_empty,sum_singleton,summand,
      foot,biUnion_empty,packing,coe_empty,Set.pairwiseDisjoint_empty,true_and,
      sum_empty,pow_zero,degrees,generating]
    by_cases he : R = ∅ <;> simp [he,eq_comm]
  | cons t ts ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp distinct
    have dis : Disjoint ts.toFinset {t} := by simpa using ht
    have two : ({t} : Finset ClarTile).powerset = {∅,{t}} := by
      ext r
      simp [Finset.subset_singleton_iff]
    rw [List.toFinset_cons,← union_singleton,expand_tiles dis,two]
    simp only [sum_insert (by simp : (∅ : Finset ClarTile) ∉ {{t}}),sum_singleton,
      packing,coe_empty,Set.pairwiseDisjoint_empty,coe_singleton,Set.pairwiseDisjoint_singleton,
      foot,biUnion_empty,empty_subset,true_and,ite_true,sdiff_empty,sum_empty,pow_zero,mul_one,
      singleton_biUnion,ih nd,degrees]
    rw [show ∀ a b, generating (a++b) = generating a + generating b from
      fun _ _ => by simp [generating]]
    by_cases h : tileVerts t ⊆ R
    · simp [h,gen_add]
    · simp [h,generating]

def tileList (cs : List Cell) : List ClarTile :=
  (cs.dedup.map Sum.inl) ++
    ((cs.flatMap fun c => (List.finRange 6).map (side c)).dedup.map Sum.inr)

theorem tileList_pool (cs : List Cell) :
    (tileList cs).toFinset = cs.toFinset.disjSum (edges cs.toFinset) := by
  ext (c|e) <;> simp [tileList,edges,faceEdges]

theorem local_enumeration (cs : List Cell) (R : Finset Vertex) :
    tilePoly (cs.toFinset.disjSum (edges cs.toFinset)) R = generating (degrees (tileList cs) R) := by
  rw [← tileList_pool]
  apply enumerate_tiles
  apply List.nodup_append'.mpr
  refine ⟨(List.nodup_dedup _).map Sum.inl_injective,
    (List.nodup_dedup _).map Sum.inr_injective,?_⟩
  intro a ha hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  simp at hb

end ZZDarrochAndPinned
