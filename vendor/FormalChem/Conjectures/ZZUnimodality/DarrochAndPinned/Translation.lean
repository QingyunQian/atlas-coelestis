import Conjectures.ZZUnimodality.DarrochAndPinned.Geometry
import Conjectures.ZZUnimodality.DarrochAndPinned.Pools

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality Finset Polynomial
noncomputable section

private def tileShift (k : ℕ) : ClarTile ↪ ClarTile :=
  (cellShift k).sumMap (vertexShift k).sym2Map

private theorem tile_shift_face (k : ℕ) (t : ClarTile) :
    tileVerts (tileShift k t) = (tileVerts t).map (vertexShift k) := by
  cases t with
  | inl c => exact shift_face k c
  | inr e =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      change s(vertexShift k a,vertexShift k b).toFinset = (s(a,b).toFinset).map _
      simp [Sym2.toFinset_mk_eq]

private theorem shift_edges (k : ℕ) (H : Finset Cell) :
    edges (H.map (cellShift k)) = (edges H).map (vertexShift k).sym2Map := by
  have he (c : Cell) : faceEdges (cellShift k c) = (faceEdges c).map (vertexShift k).sym2Map := by
    ext e
    simp [faceEdges,side,shift_corner,Function.Embedding.sym2Map]
  induction H using Finset.induction_on with
  | empty => simp [edges]
  | insert c H _ ih =>
    simp only [map_insert,edges,biUnion_insert,map_union,he] at *
    rw [ih]

private theorem shift_pool (k : ℕ) (H : Finset Cell) :
    pool (H.map (cellShift k)) = (pool H).map (tileShift k) := by
  ext (c|e) <;> simp [pool,shift_edges,tileShift,mem_map,Sum.exists,Function.Embedding.coe_sumMap]

private theorem shift_foot (k : ℕ) (s : Finset ClarTile) :
    foot (s.map (tileShift k)) = (foot s).map (vertexShift k) := by
  induction s using Finset.induction_on with
  | empty => simp [foot]
  | insert t s _ ih =>
    simp only [foot,map_insert,biUnion_insert,map_union,tile_shift_face] at *
    rw [ih]

private theorem shift_pack (k : ℕ) (s : Finset ClarTile) :
    packing (s.map (tileShift k)) ↔ packing s := by
  constructor
  · intro h x hx y hy ne
    apply (disjoint_map (vertexShift k)).mp
    rw [← tile_shift_face,← tile_shift_face]
    exact h (mem_map_of_mem _ hx) (mem_map_of_mem _ hy) ((tileShift k).injective.ne ne)
  · intro h x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    change Disjoint (tileVerts (tileShift k a)) (tileVerts (tileShift k b))
    rw [tile_shift_face,tile_shift_face,disjoint_map]
    exact h ha hb (fun e => ne (congrArg _ e))

theorem translated_poly (k : ℕ) (H : Finset Cell) (R : Finset Vertex) :
    tilePoly (pool (H.map (cellShift k))) (R.map (vertexShift k)) = tilePoly (pool H) R := by
  classical
  rw [shift_pool,tile_sum,tile_sum]
  symm
  apply sum_bij (fun s _ => s.map (tileShift k))
  · exact fun s hs => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hs))
  · exact fun _ _ _ _ he => Finset.map_injective _ he
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨s,mem_powerset.mpr hs,rfl⟩
  · intro s _
    have wt (t : ClarTile) : sextets (tileShift k t) = sextets t := by cases t <;> rfl
    simp [summand,shift_pack,shift_foot,wt]

end
end ZZDarrochAndPinned
