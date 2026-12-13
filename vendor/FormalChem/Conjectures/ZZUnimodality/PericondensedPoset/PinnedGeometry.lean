import Conjectures.ZZUnimodality.PericondensedPoset.Gluing

open Finset ZZUnimodality
namespace ZZPericondensedPoset
noncomputable section

private def leftCap : Finset Cell := {(-2,0),(-1,-1),(-1,0)}
private def level (n : ℕ) : ℤ := (-(n : ℤ))/2
private def low (n : ℕ) : ℤ := level n - (n : ℤ)%2
private def block (n : ℕ) : Finset Cell := {((n : ℤ),low n),((n : ℤ),low n+1)}
private def rightCap (n : ℕ) : Finset Cell := insert ((n : ℤ)+1,low n) (block n)
private def strip (n : ℕ) : Finset Cell := leftCap ∪ (range n).biUnion block

/-- The alternating two-cell columns between the fixed left and translated right triangles. -/
def pinnedSystem (n : ℕ) := strip n ∪ rightCap n

private theorem star_benzenoid {S : Finset Cell} {a : Cell} (ha : a ∈ S)
    (star : ∀ b ∈ S, b = a ∨ Adj a b)
    (euler : (verts S).card + S.card = (edges S).card+1) : IsBenzenoid S := by
  refine ⟨⟨a,ha⟩,(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a,ha⟩,?_⟩,euler⟩
  rintro ⟨b,hb⟩
  rcases star b hb with rfl | h
  · rfl
  · exact SimpleGraph.Adj.reachable (G := dualGraph S) h

private theorem left_benzenoid : IsBenzenoid leftCap := by
  apply star_benzenoid (a := (-2,0)) (by decide)
  · simp [leftCap,adj_iff_bounds]
  · decide +kernel

private theorem tile_benzenoid (n : ℕ) : IsBenzenoid (block n) ∧ IsBenzenoid (rightCap n) := by
  let D : Finset Cell := {(0,0),(0,1)}
  let T : Finset Cell := insert (1,0) D
  have hd : IsBenzenoid D := by
    apply star_benzenoid (a := (0,0)) (by decide)
    · simp [D,adj_iff_bounds]
    · decide +kernel
  have ht : IsBenzenoid T := by
    apply star_benzenoid (a := (0,0)) (by decide)
    · simp [T,D,adj_iff_bounds]
    · decide +kernel
  have hD : shiftCells (n,low n) D = block n := by ext c; simp [shiftCells,D,block,Prod.mk_add_mk]
  have hT : shiftCells (n,low n) T = rightCap n := by ext c; simp [shiftCells,T,D,block,rightCap,Prod.mk_add_mk]
  exact ⟨hD ▸ benzenoid_shift hd _, hT ▸ benzenoid_shift ht _⟩

private theorem mem_strip {x y : ℤ} {n : ℕ} : (x,y) ∈ strip n ↔
    (x = -2 ∧ y = 0) ∨ (x = -1 ∧ (y = -1 ∨ y = 0)) ∨
    ∃ i < n, x = (i : ℤ) ∧ (y = low i ∨ y = low i + 1) := by
  simp [strip,leftCap,block,Prod.ext_iff, and_or_left,or_assoc]

private theorem mem_right {u v : ℤ} {n : ℕ} : (u,v) ∈ rightCap n ↔
    (u = n ∧ (v = low n ∨ v = low n+1)) ∨ (u = n+1 ∧ v = low n) := by
  simp [rightCap,block,Prod.ext_iff]; tauto

private def fromCell (n : ℕ) : Cell := ((n:ℤ)-1,(-((n:ℤ)-1))/2)
private def toCell (n : ℕ) : Cell := (n,level n)

private theorem seam (n : ℕ) :
    fromCell n ∈ strip n ∧ toCell n ∈ block n ∧ Adj (fromCell n) (toCell n) := by
  refine ⟨mem_strip.mpr ?_,?_,?_⟩
  · cases n with
    | zero => decide
    | succ i =>
      right; right; refine ⟨i,by omega,?_,?_⟩ <;> simp [level,low] ; omega
  · simp [toCell,block,low,Prod.ext_iff]; omega
  · rw [adj_iff_bounds]
    simp [fromCell,toCell,level,Prod.ext_iff]; omega

private theorem separation (n : ℕ) : Disjoint (strip n) (rightCap n) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  have hs := mem_strip.mp hx
  have hr := mem_right.mp hy
  rcases hs with h|h|⟨i,hi,h⟩ <;> omega

private theorem contact (n : ℕ) (a : Cell) (ha : a ∈ strip n) (b : Cell) (hb : b ∈ rightCap n)
    (hab : Adj a b) : a = fromCell n ∧ b = toCell n := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b
  have hs := mem_strip.mp ha; have hr := mem_right.mp hb
  have bounds := (adj_iff_bounds.mp hab).2
  simp only [fromCell,toCell,low,level,Prod.mk.injEq] at *
  rcases hs with h|h|⟨i,hi,h⟩ <;> omega

private theorem strip_succ (n : ℕ) : strip (n+1) = strip n ∪ block n := by
  ext c; simp [strip,range_add_one]; exact or_congr_right or_comm

private theorem strip_properties (n : ℕ) : IsBenzenoid (strip n) ∧ (strip n).card = 2*n+3 := by
  induction n with
  | zero => simpa [strip] using (And.intro left_benzenoid (by decide : leftCap.card = 3))
  | succ n ih =>
    have hsub : block n ⊆ rightCap n := subset_insert _ _
    have hdis := (separation n).mono_right hsub
    obtain ⟨ha,hb,adj⟩ := seam n
    rw [strip_succ]
    refine ⟨benzenoid_glue ih.1 (tile_benzenoid n).1 hdis ha hb adj
      (fun a ha b hb => contact n a ha b (hsub hb)),?_⟩
    have hc : (block n).card = 2 := by simp [block]
    rw [card_union_of_disjoint hdis,ih.2,hc]; omega

theorem pinnedSystem_benzenoid (n : ℕ) : IsBenzenoid (pinnedSystem n) := by
  obtain ⟨ha,hb,adj⟩ := seam n
  exact benzenoid_glue (strip_properties n).1 (tile_benzenoid n).2 (separation n) ha
    (mem_insert_of_mem hb) adj (contact n)

theorem pinnedSystem_card (n : ℕ) : (pinnedSystem n).card = 2*n+6 := by
  have hr : (rightCap n).card = 3 := by simp [rightCap,block]
  rw [pinnedSystem,card_union_of_disjoint (separation n),(strip_properties n).2,hr]

theorem pinnedSystem_internal_vertex (n : ℕ) :
    ∃ v : Vertex, ∃ a ∈ pinnedSystem n, ∃ b ∈ pinnedSystem n, ∃ c ∈ pinnedSystem n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ v ∈ faceVerts a ∧ v ∈ faceVerts b ∧ v ∈ faceVerts c := by
  have sub : leftCap ⊆ pinnedSystem n := fun _ h => mem_union_left _ (mem_union_left _ h)
  exact ⟨(-1,-2),(-2,0),sub (by decide),(-1,-1),sub (by decide),(-1,0),sub (by decide),by decide⟩

theorem pinnedSystem_not_catacondensed (n : ℕ) : ¬ IsCatacondensedTree (pinnedSystem n) := by
  obtain ⟨_,_,ha,_,hb,_,hc,ab,bc,ca,va,vb,vc⟩ := pinnedSystem_internal_vertex n
  exact fun t => t.no_three_at_vertex ha hb hc ab bc ca va vb vc

end
end ZZPericondensedPoset
