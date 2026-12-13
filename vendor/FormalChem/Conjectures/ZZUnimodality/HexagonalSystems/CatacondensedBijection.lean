import Conjectures.ZZUnimodality.HexagonalSystems.HexSystem
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace ZZUnimodality
open Polynomial

/-- All shared sides of a face belong to a single alternating triple of sides. -/
def AlternatingSides (H : Finset Cell) : Prop :=
  ∃ parity : Cell → Fin 2, ∀ a ∈ H, ∀ i : Fin 6,
    a + dir i ∈ H → i.val % 2 = (parity a).val

def alternatingMatching (a : Cell) (p : Fin 2) : Finset Edge :=
  (Finset.univ.filter (fun i : Fin 6 => i.val%2 = p.val)).image (side a)

private theorem mem_alternatingMatching {a : Cell} {p : Fin 2} {e : Edge} :
    e ∈ alternatingMatching a p ↔ ∃ i : Fin 6, i.val%2 = p.val ∧ side a i = e := by
  simp [alternatingMatching]

private theorem alternatingMatching_subset (a : Cell) (p : Fin 2) :
    alternatingMatching a p ⊆ faceEdges a := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_alternatingMatching.mp he
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem alternatingMatching_at_corner (a : Cell) (p : Fin 2) (j : Fin 6) :
    ∃! e, e ∈ alternatingMatching a p ∧ corner a j ∈ e.toFinset := by
  have h : ∀ (p : Fin 2) (j : Fin 6), ∃! i : Fin 6,
      i.val%2 = p.val ∧ (j = i ∨ j = i+1) := by unfold ExistsUnique; decide
  obtain ⟨i,⟨hi,hj⟩,hu⟩ := h p j
  refine ⟨side a i, ⟨mem_alternatingMatching.mpr ⟨i,hi,rfl⟩, ?_⟩, ?_⟩
  · rcases hj with rfl | rfl <;> simp [side]
  · rintro e ⟨he,hv⟩
    obtain ⟨k,hk,rfl⟩ := mem_alternatingMatching.mp he
    have hv' := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)
    exact congrArg (side a) (hu k ⟨hk,hv'.imp (fun hh => corner_injective a hh) (fun hh => corner_injective a hh)⟩)

private theorem alternatingMatching_at {v : Vertex} {a : Cell} (p : Fin 2) (ha : v ∈ faceVerts a) :
    ∃! e, e ∈ alternatingMatching a p ∧ v ∈ e.toFinset := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact alternatingMatching_at_corner a p i

def baseMatching (H : Finset Cell) (parity : Cell → Fin 2) : Finset Edge :=
  H.biUnion (fun a => alternatingMatching a (parity a))

theorem baseMatching_clarCover {H : Finset Cell} {parity : Cell → Fin 2}
    (phase : ∀ a ∈ H, ∀ i : Fin 6, a+dir i ∈ H → i.val%2 = (parity a).val) :
    IsClarCover H ∅ (baseMatching H parity) := by
  have sub : baseMatching H parity ⊆ edges H := by
    intro e he
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨a,ha,alternatingMatching_subset _ _ he⟩
  have unique : ∀ {a b e f v}, a ∈ H → b ∈ H →
      e ∈ alternatingMatching a (parity a) → f ∈ alternatingMatching b (parity b) →
      v ∈ e.toFinset → v ∈ f.toFinset → e = f := by
    intro a b e f v ha hb he hf hve hvf
    have hva := endpoints_subset (alternatingMatching_subset _ _ he) hve
    have hvb := endpoints_subset (alternatingMatching_subset _ _ hf) hvf
    obtain ⟨_,_,ua⟩ := alternatingMatching_at (parity a) hva
    by_cases hab : a = b
    · subst b; exact (ua e ⟨he,hve⟩).trans (ua f ⟨hf,hvf⟩).symm
    obtain ⟨i,rfl⟩ := adj_of_common_vertex hab hva hvb
    let shared := side a i
    have sv : v ∈ shared.toFinset := shared_vertices_side a i ▸ Finset.mem_inter.mpr ⟨hva,hvb⟩
    have sa : shared ∈ alternatingMatching a (parity a) :=
      mem_alternatingMatching.mpr ⟨i,phase _ ha i hb,rfl⟩
    have back : a + dir i + dir (i+3) = a := by
      have op : dir i + dir (i+3) = 0 := by fin_cases i <;> decide
      rw [add_assoc,op,add_zero]
    have sb : shared ∈ alternatingMatching (a+dir i) (parity (a+dir i)) :=
      mem_alternatingMatching.mpr ⟨i+3,phase _ hb _ (by rw [back]; exact ha), side_add_opposite a i⟩
    obtain ⟨_,_,ub⟩ := alternatingMatching_at (parity (a+dir i)) hvb
    exact ((ua e ⟨he,hve⟩).trans (ua shared ⟨sa,sv⟩).symm).trans
      ((ub shared ⟨sb,sv⟩).trans (ub f ⟨hf,hvf⟩).symm)
  refine ⟨Finset.empty_subset _,sub,by simp,?_,by simp [verts],?_⟩
  · intro e he f hf hne
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b,hb,hf⟩ := Finset.mem_biUnion.mp hf
    exact Finset.disjoint_left.mpr (fun _ hve hvf => hne (unique ha hb he hf hve hvf))
  · simp only [verts,Finset.biUnion_empty,Finset.empty_union]
    ext v
    constructor
    · intro hv
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp (sub he)
      exact Finset.mem_biUnion.mpr ⟨a,ha,endpoints_subset hea hv⟩
    · intro hv
      obtain ⟨a,ha,hva⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨e,⟨he,hve⟩,_⟩ := alternatingMatching_at (parity a) hva
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_biUnion.mpr ⟨a,ha,he⟩,hve⟩

theorem AlternatingSides.isKekulean {H : Finset Cell} (h : AlternatingSides H) : IsKekulean H := by
  obtain ⟨parity,phase⟩ := h
  rw [IsKekulean,zzPoly_coeff,Finset.card_pos]
  exact ⟨(∅, baseMatching H parity), Finset.mem_filter.mpr
    ⟨mem_clarCovers.mpr (baseMatching_clarCover phase),rfl⟩⟩

/-- A choice of alternating triples containing every shared side. -/
private structure Frame (H : Finset Cell) where
  p : Cell → Fin 2
  phase : ∀ a ∈ H, ∀ i : Fin 6, a+dir i ∈ H → i.val%2 = (p a).val

private abbrev Frame.K {H} (F : Frame H) := baseMatching H F.p

private theorem Frame.port {H} (F : Frame H) {a i} (ha : a ∈ H) (hb : a+dir i ∈ H) :
    side a i ∈ F.K :=
  Finset.mem_biUnion.mpr ⟨a,ha,mem_alternatingMatching.mpr ⟨i,F.phase a ha i hb,rfl⟩⟩

private theorem IsClarCover.edge_unique {H S M} (C : IsClarCover H S M) {e f v}
    (he : e ∈ M) (hf : f ∈ M) (hv : v ∈ e.toFinset) (hw : v ∈ f.toFinset) : e = f := by
  by_contra ne
  exact Finset.disjoint_left.mp (C.2.2.2.1 he hf ne) hv hw

private theorem IsClarCover.face_edge {H S M} (C : IsClarCover H S M) {a e v}
    (ha : a ∈ S) (he : e ∈ M) (hv : v ∈ faceVerts a) (hw : v ∈ e.toFinset) : False :=
  Finset.disjoint_left.mp C.2.2.2.2.1 (Finset.mem_biUnion.mpr ⟨a,ha,hv⟩)
    (Finset.mem_biUnion.mpr ⟨e,he,hw⟩)

private theorem Frame.edge_unique {H} (F : Frame H) {e f v}
    (he : e ∈ F.K) (hf : f ∈ F.K) (hv : v ∈ e.toFinset) (hw : v ∈ f.toFinset) : e = f :=
  (baseMatching_clarCover F.phase).edge_unique he hf hv hw

private theorem Frame.touching {H} (F : Frame H) {a b v e} (ha : a ∈ H) (hb : b ∈ H)
    (hna : a ≠ b) (hv : v ∈ faceVerts a) (hw : v ∈ faceVerts b)
    (he : e ∈ F.K) (hve : v ∈ e.toFinset) :
    ∃ i : Fin 6, b = a+dir i ∧ e = side a i ∧ e.toFinset ⊆ faceVerts b := by
  obtain ⟨i,rfl⟩ := adj_of_common_vertex hna hv hw
  have h : v ∈ (side a i).toFinset := shared_vertices_side a i ▸ Finset.mem_inter.mpr ⟨hv,hw⟩
  have eq := F.edge_unique he (F.port ha hb) hve h
  refine ⟨i,rfl,eq,?_⟩
  rw [eq, ← shared_vertices_side]
  exact Finset.inter_subset_right

private theorem Frame.local_side {H} (F : Frame H) {a} (ha : a ∈ H) (i : Fin 6) :
    side a i ∈ F.K ↔ i.val%2 = (F.p a).val := by
  constructor
  · intro he
    have hv : corner a i ∈ faceVerts a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨f,⟨hf,hv'⟩,_⟩ := alternatingMatching_at (F.p a) hv
    have eq := F.edge_unique he (Finset.mem_biUnion.mpr ⟨a,ha,hf⟩) (by simp [side]) hv'
    obtain ⟨j,hp,ej⟩ := mem_alternatingMatching.mp hf
    exact side_injective a (eq.trans ej.symm) ▸ hp
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨a,ha,mem_alternatingMatching.mpr ⟨i,hi,rfl⟩⟩

private theorem Frame.private_unique {H} (F : Frame H) {a b e}
    (ha : a ∈ H) (hb : b ∈ H) (ea : e ∈ faceEdges a) (eb : e ∈ faceEdges b)
    (he : e ∉ F.K) : a = b := by
  by_contra ne
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty
  obtain ⟨i,rfl⟩ := adj_of_common_vertex ne (endpoints_subset ea hv) (endpoints_subset eb hv)
  have h := adj_shared_edges (show Adj a (a+dir i) from ⟨i,rfl⟩)
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp h
  have outer : side a i ∈ faceEdges a ∩ faceEdges (a+dir i) := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    rw [← side_add_opposite a i]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have h1 := Finset.mem_inter.mpr ⟨ea,eb⟩
  rw [hs,Finset.mem_singleton] at h1 outer
  exact he ((h1.trans outer.symm) ▸ F.port ha hb)

/-- A vertex is assigned to a face if the face is marked or provides its private dimer. -/
private def Frame.owns {H} (F : Frame H) (S : Finset Cell) (M : Finset Edge) (a : Cell)
    (v : Vertex) : Prop :=
  (a ∈ S ∧ v ∈ faceVerts a) ∨
    ∃ e ∈ M, e ∉ F.K ∧ e ∈ faceEdges a ∧ v ∈ e.toFinset

private theorem Frame.owns_mem {H S M a v} {F : Frame H} (h : F.owns S M a v) :
    v ∈ faceVerts a := by
  rcases h with h | ⟨_,_,_,he,hv⟩
  · exact h.2
  · exact endpoints_subset he hv

private theorem Frame.owns_unique {H S M a b v} (F : Frame H) (C : IsClarCover H S M)
    (ha : a ∈ H) (hb : b ∈ H) (va : F.owns S M a v) (vb : F.owns S M b v) : a = b := by
  rcases va with ⟨hs,hv⟩ | ⟨e,he,hne,ea,hve⟩ <;>
    rcases vb with ⟨ht,hw⟩ | ⟨f,hf,hnf,fb,hwf⟩
  · by_contra ne
    exact Finset.disjoint_left.mp (C.2.2.1 hs ht ne) hv hw
  · exact (C.face_edge hs hf hv hwf).elim
  · exact (C.face_edge ht he hw hve).elim
  · have eq := C.edge_unique he hf hve hwf
    subst f
    exact F.private_unique ha hb ea fb hne

private theorem Frame.base_or_owner {H S M v} (F : Frame H) (C : IsClarCover H S M)
    (hv : v ∈ verts H) :
    (∃ e ∈ M, e ∈ F.K ∧ v ∈ e.toFinset) ∨ ∃ a ∈ H, F.owns S M a v := by
  rw [← C.2.2.2.2.2,Finset.mem_union] at hv
  rcases hv with hv | hv
  · obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
    exact Or.inr ⟨a,C.1 ha,Or.inl ⟨ha,hv⟩⟩
  · obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
    by_cases h : e ∈ F.K
    · exact Or.inl ⟨e,he,h,hv⟩
    · obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp (C.2.1 he)
      exact Or.inr ⟨a,ha,Or.inr ⟨e,he,h,ea,hv⟩⟩

private theorem Frame.owned_no_base {H S M a v e} (F : Frame H) (C : IsClarCover H S M)
    (ho : F.owns S M a v) (he : e ∈ F.K) (hv : v ∈ e.toFinset) : e ∉ M := by
  intro hm
  rcases ho with h | ⟨f,hf,hn,_,hf'⟩
  · exact C.face_edge h.1 hm h.2 hv
  · exact hn (C.edge_unique hf hm hf' hv ▸ he)

private theorem Frame.private_side_owns {H S M a i} (F : Frame H)
    (ha : a ∈ H) (hi : side a i ∉ F.K) {v} (hv : v ∈ (side a i).toFinset) :
    F.owns S M a v ↔ a ∈ S ∨ side a i ∈ M := by
  have ea : side a i ∈ faceEdges a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  constructor
  · rintro (hs | ⟨f,hf,hn,ef,hv'⟩)
    · exact Or.inl hs.1
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ef
      have hi' := mt (F.local_side ha i).mpr hi
      have hj' := mt (F.local_side ha j).mpr hn
      have ei := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)
      have ej := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv')
      have lemma' : ∀ (p : Fin 2) (i j : Fin 6), i.val%2 ≠ p.val → j.val%2 ≠ p.val →
          (i=j ∨ i=j+1 ∨ i+1=j ∨ i+1=j+1) → i=j := by decide
      have he : i=j := lemma' (F.p a) i j hi' hj' (by
        rcases ei with h | h <;> rcases ej with h' | h' <;>
          have hh := corner_injective a (h.symm.trans h')
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr (Or.inl hh))
        · exact Or.inr (Or.inr (Or.inr hh)))
      exact Or.inr (he ▸ hf)
  · rintro (h | h)
    · exact Or.inl ⟨h,endpoints_subset ea hv⟩
    · exact Or.inr ⟨_,h,hi,ea,hv⟩

private def Frame.mixed {H} (F : Frame H) (S : Finset Cell) (M : Finset Edge) (a : Cell) :=
  a ∈ H ∧ (∃ v, F.owns S M a v) ∧ ∃ w ∈ faceVerts a, ¬F.owns S M a w

private theorem Frame.neighbor_of_split {H S M a i v w} (F : Frame H) (C : IsClarCover H S M)
    (ha : a ∈ H) (he : side a i ∈ F.K)
    (hv : v ∈ (side a i).toFinset) (hw : w ∈ (side a i).toFinset)
    (av : F.owns S M a v) (aw : ¬ F.owns S M a w) :
    F.mixed S M (a+dir i) := by
  have ea : side a i ∈ faceEdges a := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have wa := endpoints_subset ea hw
  rcases F.base_or_owner C (Finset.mem_biUnion.mpr ⟨a,ha,wa⟩) with ⟨f,hfm,hfk,hfw⟩ | ⟨b,hb,bw⟩
  · have eq := F.edge_unique hfk he hfw hw
    exact (F.owned_no_base C av he hv (eq ▸ hfm)).elim
  · have ne : a ≠ b := fun eq => aw (eq ▸ bw)
    obtain ⟨j,eb,ej,sub⟩ := F.touching ha hb ne wa (F.owns_mem bw) he hw
    have hij := side_injective a ej
    subst j
    rw [← eb]
    exact ⟨hb,⟨w,bw⟩,v,sub hv,fun bv => ne (F.owns_unique C ha hb av bv)⟩

private theorem boundary_changes :
    ∀ (p : Fin 2) (mark : Fin 6 → Bool),
      (∀ i : Fin 6, i.val%2 ≠ p.val → mark i = mark (i+1)) →
      (∃ i, mark i = true) → (∃ i, mark i = false) →
      ∃ i j : Fin 6, i ≠ j ∧ mark i ≠ mark (i+1) ∧ mark j ≠ mark (j+1) := by
  intro p
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  fin_cases p <;> decide

private theorem Frame.no_mixed {H S M} (F : Frame H) (C : IsClarCover H S M)
    (tree : IsCatacondensedTree H) : ∀ a, ¬F.mixed S M a := by
  classical
  apply tree.no_two_neighbors {a | F.mixed S M a} (fun _ h => h.1)
  intro a mixed
  obtain ⟨ha,⟨v,hv⟩,w,hw,hw'⟩ := mixed
  let flags (i : Fin 6) := decide (F.owns S M a (corner a i))
  obtain ⟨r,_,er⟩ := Finset.mem_image.mp (F.owns_mem hv)
  obtain ⟨s,_,es⟩ := Finset.mem_image.mp hw
  have same (i : Fin 6) (hi : i.val%2 ≠ (F.p a).val) : flags i = flags (i+1) := by
    have hp := mt (F.local_side ha i).mp hi
    have v1 := F.private_side_owns (S := S) (M := M) ha hp (v := corner a i) (by simp [side])
    have v2 := F.private_side_owns (S := S) (M := M) ha hp (v := corner a (i+1)) (by simp [side])
    simp only [flags,v1,v2]
  obtain ⟨i,j,hij,hi,hj⟩ := boundary_changes (F.p a) flags same
    ⟨r,by simp [flags,er,hv]⟩ ⟨s,by simp [flags,es,hw']⟩
  have neighbor (i : Fin 6) (diff : flags i ≠ flags (i+1)) : F.mixed S M (a+dir i) := by
    have he := (F.local_side ha i).mpr (Classical.byContradiction (fun hn => diff (same i hn)))
    have hv : corner a i ∈ (side a i).toFinset := by simp [side]
    have hw : corner a (i+1) ∈ (side a i).toFinset := by simp [side]
    by_cases own : F.owns S M a (corner a i)
    · exact F.neighbor_of_split C ha he hv hw own (fun h => diff (by simp [flags,own,h]))
    · apply F.neighbor_of_split C ha he hw hv _ own
      by_contra h
      exact diff (by simp [flags,own,h])
  exact ⟨a+dir i,neighbor i hi,a+dir j,neighbor j hj,
    fun e => hij (dir_injective (add_left_cancel e)),⟨i,rfl⟩,⟨j,rfl⟩⟩

def FacesIndependent (J : Finset Cell) :=
  (J : Set Cell).Pairwise (fun a b => Disjoint (faceVerts a) (faceVerts b))

private theorem FacesIndependent.eq {J a b v} (h : FacesIndependent J) (ha : a ∈ J) (hb : b ∈ J)
    (va : v ∈ faceVerts a) (vb : v ∈ faceVerts b) : a=b := by
  by_contra ne
  exact Finset.disjoint_left.mp (h ha hb ne) va vb

private theorem face_vertex (a : Cell) : corner a 0 ∈ faceVerts a :=
  Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩

private theorem Frame.base_closed {H a e v} (F : Frame H) (ha : a ∈ H) (he : e ∈ F.K)
    (va : v ∈ faceVerts a) (ve : v ∈ e.toFinset) : e.toFinset ⊆ faceVerts a := by
  obtain ⟨f,⟨hf,hv⟩,_⟩ := alternatingMatching_at (F.p a) va
  have eq := F.edge_unique he (Finset.mem_biUnion.mpr ⟨a,ha,hf⟩) ve hv
  exact eq ▸ endpoints_subset (alternatingMatching_subset _ _ hf)

private theorem Frame.private_at {H a v} (F : Frame H) (ha : a ∈ H) (va : v ∈ faceVerts a) :
    ∃! e, e ∈ faceEdges a ∧ e ∉ F.K ∧ v ∈ e.toFinset := by
  let q := F.p a + 1
  have parity : ∀ p : Fin 2, ∀ i : Fin 6, (i.val%2 = (p+1).val) ↔ (i.val%2 ≠ p.val) := by decide
  have equiv (e : Edge) : e ∈ alternatingMatching a q ↔ e ∈ faceEdges a ∧ e ∉ F.K := by
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_alternatingMatching.mp he
      exact ⟨alternatingMatching_subset _ _ he, mt (F.local_side ha i).mp ((parity _ _).mp hi)⟩
    · rintro ⟨he,hn⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact mem_alternatingMatching.mpr ⟨i,(parity _ _).mpr (mt (F.local_side ha i).mpr hn),rfl⟩
  simpa only [equiv,and_assoc] using alternatingMatching_at q va

private noncomputable def Frame.active {H} (F : Frame H) (S : Finset Cell) (M : Finset Edge) := by
  classical
  exact H.filter (fun a => ∃ v, F.owns S M a v)

private theorem Frame.active_spec {H S M} (F : Frame H) (C : IsClarCover H S M)
    (tree : IsCatacondensedTree H) :
    F.active S M ⊆ H ∧ S ⊆ F.active S M ∧ FacesIndependent (F.active S M) ∧
      ∀ a ∈ F.active S M, ∀ v ∈ faceVerts a, F.owns S M a v := by
  classical
  have allown : ∀ a ∈ F.active S M, ∀ v ∈ faceVerts a, F.owns S M a v := by
    intro a ha v hv
    have h := Finset.mem_filter.mp ha
    by_contra ne
    exact F.no_mixed C tree a ⟨h.1,h.2,v,hv,ne⟩
  refine ⟨Finset.filter_subset _ _,?_,?_,allown⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨C.1 ha,corner a 0,Or.inl ⟨ha,face_vertex a⟩⟩
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v va vb
    exact ne (F.owns_unique C (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (allown _ ha v va) (allown _ hb v vb))

/-- Keep baseline dimers outside the active faces, and flip the unmarked active faces. -/
private def Frame.dimers {H} (F : Frame H) (J S : Finset Cell) : Finset Edge :=
  F.K.filter (fun e => Disjoint e.toFinset (verts J)) ∪
    (J \ S).biUnion (fun a => faceEdges a \ F.K)

private theorem Frame.mem_dimers {H J S e} (F : Frame H) :
    e ∈ F.dimers J S ↔
      (e ∈ F.K ∧ Disjoint e.toFinset (verts J)) ∨
      ∃ a ∈ J, a ∉ S ∧ e ∈ faceEdges a ∧ e ∉ F.K := by
  simp only [Frame.dimers,Finset.mem_union,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_sdiff]
  aesop

private theorem Frame.recover_dimers {H S M} (F : Frame H) (C : IsClarCover H S M)
    (tree : IsCatacondensedTree H) : F.dimers (F.active S M) S = M := by
  classical
  obtain ⟨sub,_,_,allown⟩ := F.active_spec C tree
  ext e
  rw [F.mem_dimers]
  constructor
  · rintro (⟨ek,dis⟩ | ⟨a,ha,ns,ea,ne⟩)
    · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty
      obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp ((baseMatching_clarCover F.phase).2.1 ek)
      rcases F.base_or_owner C (Finset.mem_biUnion.mpr ⟨a,ha,endpoints_subset ea hv⟩) with
        ⟨f,fm,fk,vf⟩ | ⟨b,hb,ho⟩
      · exact F.edge_unique ek fk hv vf ▸ fm
      · have act : b ∈ F.active S M := Finset.mem_filter.mpr ⟨hb,v,ho⟩
        exact (Finset.disjoint_left.mp dis hv (Finset.mem_biUnion.mpr ⟨b,act,F.owns_mem ho⟩)).elim
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ea
      have ve : corner a i ∈ (side a i).toFinset := by simp [side]
      exact ((F.private_side_owns (sub ha) ne ve).mp
        (allown a ha _ (endpoints_subset ea ve))).resolve_left ns
  · intro em
    by_cases ek : e ∈ F.K
    · apply Or.inl
      refine ⟨ek,Finset.disjoint_left.mpr ?_⟩
      intro v ve vj
      obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp vj
      exact F.owned_no_base C (allown a ha _ va) ek ve em
    · obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp (C.2.1 em)
      obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty
      have act : a ∈ F.active S M := Finset.mem_filter.mpr ⟨ha,v,Or.inr ⟨e,em,ek,ea,hv⟩⟩
      exact Or.inr ⟨a,act,fun hs => C.face_edge hs em (endpoints_subset ea hv) hv,ea,ek⟩

private theorem Frame.construct {H J S} (F : Frame H) (jh : J ⊆ H) (sj : S ⊆ J)
    (ind : FacesIndependent J) : IsClarCover H S (F.dimers J S) := by
  let M := F.dimers J S
  have sub : M ⊆ edges H := by
    intro e he
    rcases F.mem_dimers.mp he with h | ⟨a,ha,_,ea,_⟩
    · exact (baseMatching_clarCover F.phase).2.1 h.1
    · exact Finset.mem_biUnion.mpr ⟨a,jh ha,ea⟩
  have veJ {a v} (ha : a ∈ J) (hv : v ∈ faceVerts a) : v ∈ verts J :=
    Finset.mem_biUnion.mpr ⟨a,ha,hv⟩
  refine ⟨sj.trans jh,sub,fun _ ha _ hb ne => ind (sj ha) (sj hb) ne,?_,?_,?_⟩
  · intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro v ve vf
    rcases F.mem_dimers.mp he with eb | ⟨a,ha,_,ea,ek⟩ <;>
      rcases F.mem_dimers.mp hf with fb | ⟨b,hb,_,ff,fk⟩
    · exact ne (F.edge_unique eb.1 fb.1 ve vf)
    · exact Finset.disjoint_left.mp eb.2 ve (veJ hb (endpoints_subset ff vf))
    · exact Finset.disjoint_left.mp fb.2 vf (veJ ha (endpoints_subset ea ve))
    · have eq := ind.eq ha hb (endpoints_subset ea ve) (endpoints_subset ff vf)
      subst b
      exact ne ((F.private_at (jh ha) (endpoints_subset ea ve)).unique ⟨ea,ek,ve⟩ ⟨ff,fk,vf⟩)
  · apply Finset.disjoint_left.mpr
    intro v vs vm
    obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp vs
    obtain ⟨e,he,ve⟩ := Finset.mem_biUnion.mp vm
    rcases F.mem_dimers.mp he with eb | ⟨b,hb,ns,ef,_⟩
    · exact Finset.disjoint_left.mp eb.2 ve (veJ (sj ha) va)
    · exact ns (ind.eq (sj ha) hb va (endpoints_subset ef ve) ▸ ha)
  · ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with vs | vm
      · obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp vs
        exact Finset.mem_biUnion.mpr ⟨a,jh (sj ha),va⟩
      · obtain ⟨e,he,ve⟩ := Finset.mem_biUnion.mp vm
        obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp (sub he)
        exact Finset.mem_biUnion.mpr ⟨a,ha,endpoints_subset ea ve⟩
    · intro hv
      apply Finset.mem_union.mpr
      by_cases act : v ∈ verts J
      · obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp act
        by_cases hs : a ∈ S
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,hs,va⟩)
        · obtain ⟨e,⟨ea,ek,ve⟩,_⟩ := F.private_at (jh ha) va
          exact Or.inr (Finset.mem_biUnion.mpr ⟨e,F.mem_dimers.mpr (Or.inr ⟨a,ha,hs,ea,ek⟩),ve⟩)
      · obtain ⟨b,hb,vb⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨e,⟨eb,ve⟩,_⟩ := alternatingMatching_at (F.p b) vb
        have ek : e ∈ F.K := Finset.mem_biUnion.mpr ⟨b,hb,eb⟩
        refine Or.inr (Finset.mem_biUnion.mpr ⟨e,F.mem_dimers.mpr (Or.inl ⟨ek,?_⟩),ve⟩)
        apply Finset.disjoint_left.mpr
        intro w we wj
        obtain ⟨a,ha,wa⟩ := Finset.mem_biUnion.mp wj
        exact act (veJ ha (F.base_closed (jh ha) ek wa we ve))

private theorem Frame.recover_active {H J S} (F : Frame H) (jh : J ⊆ H) (sj : S ⊆ J) :
    F.active S (F.dimers J S) = J := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨ah,v,ho⟩ := Finset.mem_filter.mp ha
    rcases ho with h | ⟨e,he,ek,ea,_⟩
    · exact sj h.1
    · rcases F.mem_dimers.mp he with h | ⟨b,hb,_,eb,_⟩
      · exact (ek h.1).elim
      · exact F.private_unique ah (jh hb) ea eb ek ▸ hb
  · intro ha
    refine Finset.mem_filter.mpr ⟨jh ha,corner a 0,?_⟩
    by_cases hs : a ∈ S
    · exact Or.inl ⟨hs,face_vertex a⟩
    · obtain ⟨e,⟨ea,ek,ve⟩,_⟩ := F.private_at (jh ha) (face_vertex a)
      exact Or.inr ⟨e,F.mem_dimers.mpr (Or.inr ⟨a,ha,hs,ea,ek⟩),ek,ea,ve⟩

noncomputable def independentSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun s => (s : Set V).Pairwise (fun a b => ¬ G.Adj a b))

noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ s ∈ independentSets G, X ^ s.card

/-- Mark an arbitrary subset of each independent set. The remaining vertices carry weight one. -/
theorem indepPoly_shift_marks {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).comp (X+1) =
      ∑ j ∈ independentSets G, ∑ s ∈ j.powerset, (X : ℕ[X]) ^ s.card := by
  classical
  simp only [indepPoly, sum_comp, X_pow_comp]
  apply Finset.sum_congr rfl
  intro j _
  simpa using (Finset.sum_pow_mul_eq_add_pow (X : ℕ[X]) 1 j).symm

noncomputable def independentFaces (H : Finset Cell) : Finset (Finset Cell) := by
  classical
  exact H.powerset.filter FacesIndependent

theorem mem_independentFaces {H J} :
    J ∈ independentFaces H ↔ J ⊆ H ∧ FacesIndependent J := by
  classical
  simp [independentFaces]

private theorem map_independent {H : Finset Cell} (s : Finset H) :
    s ∈ independentSets (dualGraph H) ↔ s.map (Function.Embedding.subtype _) ∈ independentFaces H := by
  classical
  simp only [independentSets,Finset.mem_filter,Finset.mem_univ,true_and,mem_independentFaces]
  constructor
  · intro h
    refine ⟨fun _ hv => s.property_of_mem_map_subtype hv,?_⟩
    intro a ha b hb ne
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    exact Finset.disjoint_left.mpr (fun _ va vb => h ha' hb' (fun eq => ne (congrArg Subtype.val eq))
      (adj_of_common_vertex ne va vb))
  · rintro ⟨_,h⟩ a ha b hb ne ab
    obtain ⟨i,eq⟩ : Adj a.val b.val := ab
    have hab : a.val ≠ b.val := fun e => ne (Subtype.ext e)
    have dis := h (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb) hab
    have ve : corner a.val i ∈ (side a.val i).toFinset := by simp [side]
    rw [← shared_vertices_side,← eq] at ve
    exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp ve).1 (Finset.mem_inter.mp ve).2

theorem indepPoly_dual (H : Finset Cell) :
    indepPoly (dualGraph H) = ∑ j ∈ independentFaces H, (X : ℕ[X])^j.card := by
  classical
  unfold indepPoly
  apply Finset.sum_bij (fun (s : Finset H) _ => s.map (Function.Embedding.subtype _))
  · exact fun s => (map_independent s).mp
  · exact fun _ _ _ _ h => Finset.map_injective _ h
  · intro j hj
    have hj' := Finset.subtype_map_of_mem (mem_independentFaces.mp hj).1
    exact ⟨j.subtype (· ∈ H),(map_independent _).mpr (by rw [hj']; exact hj),hj'⟩
  · simp

/-- A pair consists of an independent set J and its subset of marked faces S.
The flipped faces are precisely the elements of J outside S. -/
noncomputable def markedIndependentSets (H : Finset Cell) :
    Finset (Σ _ : Finset Cell, Finset Cell) :=
  (independentFaces H).sigma Finset.powerset

noncomputable def clarCoverEquiv {H : Finset Cell} (tree : IsCatacondensedTree H)
    (alt : AlternatingSides H) :
    {p // p ∈ clarCovers H} ≃ {q // q ∈ markedIndependentSets H} := by
  classical
  let F : Frame H := ⟨alt.choose,alt.choose_spec⟩
  refine
    { toFun := fun ⟨p,hp⟩ => ⟨⟨F.active p.1 p.2,p.1⟩,?_⟩
      invFun := fun ⟨q,hq⟩ => ⟨(q.2,F.dimers q.1 q.2),?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have C := mem_clarCovers.mp (show (p.1,p.2) ∈ clarCovers H from hp)
    obtain ⟨jh,sj,ind,_⟩ := F.active_spec C tree
    exact Finset.mem_sigma.mpr ⟨mem_independentFaces.mpr ⟨jh,ind⟩,Finset.mem_powerset.mpr sj⟩
  · obtain ⟨hj,hs⟩ := Finset.mem_sigma.mp hq
    obtain ⟨jh,ind⟩ := mem_independentFaces.mp hj
    exact mem_clarCovers.mpr (F.construct jh (Finset.mem_powerset.mp hs) ind)
  · rintro ⟨⟨s,m⟩,hp⟩
    apply Subtype.ext
    exact congrArg (Prod.mk s) (F.recover_dimers (mem_clarCovers.mp hp) tree)
  · rintro ⟨⟨j,s⟩,hq⟩
    apply Subtype.ext
    obtain ⟨hj,hs⟩ := Finset.mem_sigma.mp hq
    exact congrArg (fun j => Sigma.mk j s) (F.recover_active
      (mem_independentFaces.mp hj).1 (Finset.mem_powerset.mp hs))

/-- The two coordinates are the marked faces and the flipped, unmarked faces. -/
noncomputable def clarCoverPairEquiv {H : Finset Cell} (tree : IsCatacondensedTree H)
    (alt : AlternatingSides H) :
    {p // p ∈ clarCovers H} ≃ {q : Finset Cell × Finset Cell //
      Disjoint q.1 q.2 ∧ q.1 ∪ q.2 ∈ independentFaces H} := by
  apply (clarCoverEquiv tree alt).trans
  refine
    { toFun := fun ⟨⟨j,s⟩,h⟩ => ⟨(s,j \ s),?_⟩
      invFun := fun ⟨⟨s,t⟩,h⟩ => ⟨⟨s ∪ t,s⟩,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨hj,hs⟩ := Finset.mem_sigma.mp h
    have eq := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hs)
    exact ⟨Finset.disjoint_sdiff,by simpa only [eq] using hj⟩
  · exact Finset.mem_sigma.mpr ⟨h.2,Finset.mem_powerset.mpr Finset.subset_union_left⟩
  · rintro ⟨⟨j,s⟩,h⟩
    apply Subtype.ext
    exact congrArg (fun u => Sigma.mk u s) (Finset.union_sdiff_of_subset
      (Finset.mem_powerset.mp (Finset.mem_sigma.mp h).2))
  · rintro ⟨⟨s,t⟩,h⟩
    apply Subtype.ext
    exact congrArg (Prod.mk s) ((Finset.union_sdiff_left s t).trans
      (Finset.sdiff_eq_self_iff_disjoint.mpr h.1.symm))

theorem clarCoverPairEquiv_marks {H : Finset Cell} (tree : IsCatacondensedTree H)
    (alt : AlternatingSides H) (p : {p // p ∈ clarCovers H}) :
    ((clarCoverPairEquiv tree alt p).val).1 = p.val.1 := rfl

theorem zzPoly_eq_indepPoly_shift {H : Finset Cell} (tree : IsCatacondensedTree H)
    (alt : AlternatingSides H) : zzPoly H = (indepPoly (dualGraph H)).comp (X+1) := by
  classical
  let equiv := clarCoverEquiv tree alt
  calc
    zzPoly H = ∑ q ∈ markedIndependentSets H, (X : ℕ[X])^q.2.card := by
      unfold zzPoly
      apply Finset.sum_bij (fun p hp => (equiv ⟨p,hp⟩).val)
      · exact fun p hp => (equiv ⟨p,hp⟩).property
      · intro a ha b hb eq
        exact congrArg Subtype.val (equiv.injective (Subtype.ext eq))
      · intro q hq
        let p := equiv.symm ⟨q,hq⟩
        exact ⟨p.val,p.property,congrArg Subtype.val (equiv.apply_symm_apply ⟨q,hq⟩)⟩
      · intro p hp; rfl
    _ = ∑ j ∈ independentFaces H, ∑ s ∈ j.powerset, (X : ℕ[X])^s.card := by
      rw [markedIndependentSets,Finset.sum_sigma]
    _ = _ := by
      rw [indepPoly_dual,sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [X_pow_comp]
      simpa using Finset.sum_pow_mul_eq_add_pow (X : ℕ[X]) 1 j

end ZZUnimodality
