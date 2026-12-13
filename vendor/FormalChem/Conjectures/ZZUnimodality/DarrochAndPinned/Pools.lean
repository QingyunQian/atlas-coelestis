import Conjectures.ZZUnimodality.DarrochAndPinned.Tile

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality Finset Polynomial
noncomputable section

def pool (H : Finset Cell) := H.disjSum (edges H)

private theorem edge_size {H : Finset Cell} {e : Edge} (h : e ∈ edges H) :
    e.toFinset.card = 2 := by
  obtain ⟨a,_,hx⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have ne := (corner_injective a).ne ((by decide : ∀ i : Fin 6, i ≠ i+1) i)
  simp [side,Sym2.toFinset_mk_eq,ne]

theorem pool_size {H : Finset Cell} {t : ClarTile} (h : t ∈ pool H) : 2 ≤ (tileVerts t).card := by
  cases t with
  | inl c => rw [tileVerts,faceVerts_card]; decide
  | inr e => exact (edge_size (inr_mem_disjSum.mp h)).ge

theorem foot_pool (H : Finset Cell) : foot (pool H) = verts H := by
  ext v
  constructor
  · intro h
    obtain ⟨c|e,ht,hv⟩ := mem_biUnion.mp h
    · exact mem_biUnion.mpr ⟨_,inl_mem_disjSum.mp ht,hv⟩
    · obtain ⟨c,hc,he⟩ := mem_biUnion.mp (inr_mem_disjSum.mp ht)
      exact mem_biUnion.mpr ⟨c,hc,endpoints_subset he hv⟩
  · intro h
    obtain ⟨c,hc,hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨Sum.inl c,inl_mem_disjSum.mpr hc,hv⟩

theorem pool_union (H K : Finset Cell) : pool (H∪K) = pool H ∪ pool K := by
  ext (c|e) <;> simp [pool,edges,union_biUnion]

theorem zz_tile (H : Finset Cell) : zzPoly H = tilePoly (pool H) (verts H) := by
  let e : Edge := s((0,0),(0,0))
  have absent : e ∉ edges H := by
    intro he
    have eq := edge_size he
    simp [e,Sym2.toFinset_mk_eq] at eq
  have no : ∀ p ∈ clarCovers H, e ∉ p.2 := by
    rintro ⟨S,M⟩ hp h
    exact absent ((mem_clarCovers.mp hp).2.1 h)
  have z : portU H e = 0 := Finset.sum_eq_zero fun p h =>
    ((no p (mem_filter.mp h).1) (mem_filter.mp h).2).elim
  rw [zzPoly_eq_portU_add_portC H e,z,zero_add,portC_eq_tilePoly]
  simp [branchTiles,pool,erase_eq_of_notMem absent]

private theorem prune {A B : Finset ClarTile} {R : Finset Vertex}
    (sub : A ⊆ B) (forbidden : ∀ t ∈ B, t ∉ A → ¬ tileVerts t ⊆ R) :
    tilePoly A R = tilePoly B R := by
  rw [tile_sum,tile_sum]
  apply Finset.sum_subset (powerset_mono.mpr sub)
  intro s hs no
  have sb := mem_powerset.mp hs
  obtain ⟨t,ht,miss⟩ := Finset.not_subset.mp (fun h => no (mem_powerset.mpr h))
  have ne : foot s ≠ R := by
    rintro rfl
    exact forbidden t (sb ht) miss (fun v hv => mem_biUnion.mpr ⟨t,ht,hv⟩)
  simp [summand,ne]

/-- Split the original tile pool at a two-vertex seam. The single surviving
prefix state also excludes every tile common to the two pools. -/
theorem join_cells {H K : Finset Cell} {x y : Vertex} {U : Finset Vertex} {p : ℕ[X]}
    (ne : x ≠ y) (contact : verts H ∩ verts K ⊆ {x,y})
    (inH : {x,y} ⊆ verts H) (inK : {x,y} ⊆ verts K)
    (outside : Disjoint (verts H) U)
    (profile : ∀ D ⊆ ({x,y} : Finset Vertex), tilePoly (pool H) (verts H \ D) =
      if D = {x} then p else 0) :
    tilePoly (pool (H ∪ K)) (verts (H ∪ K) \ U) =
      p * tilePoly (pool K) ((verts K \ {y}) \ U) := by
  classical
  let A := pool H
  let B := pool K \ A
  let R := verts (H ∪ K) \ U
  have vun : verts (H ∪ K) = verts H ∪ verts K := union_biUnion ..
  have bu : foot B ⊆ verts K := (foot_pool K) ▸ biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  have hin : verts H ⊆ R := fun z hz =>
    mem_sdiff.mpr ⟨vun ▸ mem_union_left _ hz, fun h => disjoint_left.mp outside hz h⟩
  have hv : verts H ∩ foot B ⊆ {x,y} := fun z hz =>
    contact (mem_inter.mpr ⟨(mem_inter.mp hz).1,bu (mem_inter.mp hz).2⟩)
  have split := forced_boundary (A := A) (B := B) (R := R) disjoint_sdiff
    (foot_pool H).le hin hv (mem_insert_self ..) inH profile
  have hu : A ∪ B = pool (H∪K) := by rw [pool_union]; exact union_sdiff_self_eq_union
  rw [hu] at split
  rw [split]
  congr 1
  have eq : R \ (verts H \ {x}) = (verts K \ {y}) \ U := by
    ext z
    have cc := @contact z
    have xx := inK (mem_insert_self x {y})
    have yy := inH (show y ∈ ({x,y} : Finset Vertex) by simp)
    simp only [R,vun,mem_sdiff,mem_singleton,mem_union,mem_inter,mem_insert] at *
    grind
  rw [eq]
  refine prune sdiff_subset ?_
  intro t ht miss sub
  have ta : t ∈ A := by simpa [B,ht] using miss
  have single : tileVerts t ⊆ {x} := by
    intro v h
    have vH : v ∈ verts H := foot_pool H ▸ mem_biUnion.mpr ⟨t,ta,h⟩
    obtain ⟨hK,ny⟩ := mem_sdiff.mp (mem_sdiff.mp (sub h)).1
    have key := contact (mem_inter.mpr ⟨vH,hK⟩)
    simpa [mem_insert,ny] using key
  have hc := card_le_card single
  have htwo := pool_size ht
  simp at hc
  omega

end
end ZZDarrochAndPinned
