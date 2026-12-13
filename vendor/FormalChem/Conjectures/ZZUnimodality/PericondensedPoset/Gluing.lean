import Conjectures.ZZUnimodality.HexagonalSystems.HexSystem
import Mathlib

open Finset ZZUnimodality
namespace ZZPericondensedPoset
noncomputable section

def shiftCells (v : Cell) (S : Finset Cell) := S.map (Equiv.addLeft v).toEmbedding

private def shiftVertex (v : Cell) : Vertex ↪ Vertex :=
  (Equiv.addLeft (v.1-v.2, v.1+2*v.2)).toEmbedding

private theorem corner_shift (v c : Cell) (i : Fin 6) :
    corner (v+c) i = shiftVertex v (corner c i) := by
  ext <;> simp [shiftVertex,corner] <;> ring

private theorem shift_card {α : Type*} [DecidableEq α] (tile : Cell → Finset α)
    (v : Cell) (e : α ↪ α) (transl : ∀ c, tile (v+c) = (tile c).map e) (S : Finset Cell) :
    ((shiftCells v S).biUnion tile).card = (S.biUnion tile).card := by
  have he : (shiftCells v S).biUnion tile = (S.biUnion tile).map e := by
    ext x
    simp only [shiftCells,mem_biUnion,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addLeft]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp (transl c ▸ hx)
      exact ⟨y,⟨c,hc,hy⟩,rfl⟩
    · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
      exact ⟨v+c,⟨_,hc,rfl⟩,transl c ▸ mem_map.mpr ⟨_,hy,rfl⟩⟩
  rw [he,card_map]

theorem benzenoid_shift {S : Finset Cell} (h : IsBenzenoid S) (v : Cell) :
    IsBenzenoid (shiftCells v S) := by
  have hv := shift_card faceVerts v (shiftVertex v) (by
    intro c
    ext x
    simp [faceVerts,corner_shift]) S
  have he := shift_card faceEdges v (shiftVertex v).sym2Map (by
    intro c
    ext x
    simp [faceEdges,side,corner_shift]) S
  let m : dualGraph S →g dualGraph (shiftCells v S) :=
    ⟨fun x => ⟨v+x.val,mem_map.mpr ⟨_,x.property,rfl⟩⟩, by
      rintro x y ⟨i,hxy⟩; exact ⟨i,by change v+y.val = v+x.val+dir i; rw [hxy,add_assoc]⟩⟩
  have onto : Function.Surjective m := by
    rintro ⟨y,hy⟩; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨a,ha⟩ := h.1
  refine ⟨⟨_,(m ⟨a,ha⟩).property⟩,?_,?_⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨m ⟨a,ha⟩,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    exact (h.2.1 _ x).map m
  · change ((shiftCells v S).biUnion faceVerts).card + (S.map _).card =
        ((shiftCells v S).biUnion faceEdges).card + 1
    rw [hv,he,card_map]; exact h.2.2

/-- Disjoint systems with a unique adjacent pair share precisely the endpoints and edge of that side. -/
theorem benzenoid_glue {H K : Finset Cell} (hH : IsBenzenoid H) (hK : IsBenzenoid K)
    (dis : Disjoint H K) {a b : Cell} (ha : a ∈ H) (hb : b ∈ K) (ab : Adj a b)
    (unique : ∀ x ∈ H, ∀ y ∈ K, Adj x y → x = a ∧ y = b) : IsBenzenoid (H ∪ K) := by
  classical
  have inter {α : Type} [DecidableEq α] (tiles : Cell → Finset α)
      (touch : ∀ {x y t}, x ≠ y → t ∈ tiles x → t ∈ tiles y → Adj x y) :
      (H.biUnion tiles ∩ K.biUnion tiles) = tiles a ∩ tiles b := by
    ext t; simp only [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨⟨x,hx,tx⟩,y,hy,ty⟩
      obtain ⟨rfl,rfl⟩ := unique x hx y hy (touch (fun e => disjoint_left.mp dis hx (e ▸ hy)) tx ty)
      exact ⟨tx,ty⟩
    · exact fun h => ⟨⟨a,ha,h.1⟩,⟨b,hb,h.2⟩⟩
  have iv := inter faceVerts (fun h hx hy => adj_of_common_vertex h hx hy)
  have ie := inter faceEdges (by
    intro x y t ne hx hy
    induction t using Sym2.inductionOn with
    | _ s u =>
      have hs : s ∈ s(s,u).toFinset := by simp
      exact adj_of_common_vertex ne (endpoints_subset hx hs) (endpoints_subset hy hs))
  let l : dualGraph H →g dualGraph (H ∪ K) := ⟨fun x => ⟨x.val,mem_union_left _ x.property⟩,fun h => h⟩
  let r : dualGraph K →g dualGraph (H ∪ K) := ⟨fun x => ⟨x.val,mem_union_right _ x.property⟩,fun h => h⟩
  refine ⟨⟨a,mem_union_left _ ha⟩,?_,?_⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨l ⟨a,ha⟩,?_⟩
    rintro ⟨x,hx⟩
    rcases mem_union.mp hx with hh|kk
    · exact (hH.2.1 ⟨a,ha⟩ ⟨x,hh⟩).map l
    · have edge : (dualGraph (H∪K)).Adj (l ⟨a,ha⟩) (r ⟨b,hb⟩) := ab
      exact edge.reachable.trans ((hK.2.1 ⟨b,hb⟩ ⟨x,kk⟩).map r)
  · have hv := card_union_add_card_inter (verts H) (verts K)
    have he := card_union_add_card_inter (edges H) (edges K)
    have h1 := hH.2.2; have h2 := hK.2.2
    simp only [verts,edges,union_biUnion,card_union_of_disjoint dis] at *
    rw [iv,adj_shared_verts ab] at hv
    rw [ie,adj_shared_edges ab] at he
    omega

end
end ZZPericondensedPoset
