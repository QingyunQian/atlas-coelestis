import Conjectures.ZZUnimodality.HexagonalSystems.HexSystem

namespace ZZBlockGraph
open ZZUnimodality Polynomial

private abbrev support (M : Finset Edge) := M.biUnion Sym2.toFinset

/-- A set of disjoint dimers with allowed edges E and covered vertex set R. -/
def Matches (E : Finset Edge) (R : Finset Vertex) (M : Finset Edge) : Prop :=
  M ⊆ E ∧ (M : Set Edge).Pairwise (fun a b => Disjoint a.toFinset b.toFinset) ∧
    M.biUnion Sym2.toFinset = R

/-- Branch at the first still-uncovered vertex. Each possible incident edge forces
both its endpoints, which are removed before the recursive call. -/
def matchingsOn (E : Finset Edge) : List Vertex → Finset Vertex → Finset (Finset Edge)
  | [], R => if R = ∅ then {∅} else ∅
  | v :: l, R =>
      if v ∈ R then ((E.filter fun e => v ∈ e.toFinset ∧ e.toFinset ⊆ R).biUnion
        fun e => (matchingsOn E l (R \ e.toFinset)).image (insert e))
      else matchingsOn E l R

private theorem support_erase {M : Finset Edge} {e : Edge} (he : e ∈ M)
    (pw : (M : Set Edge).Pairwise (fun a b => Disjoint a.toFinset b.toFinset)) :
    support (M.erase e) = support M \ e.toFinset := by
  ext v
  simp only [support, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro ⟨f,⟨hne,hf⟩,hv⟩
    exact ⟨⟨f,hf,hv⟩,fun h => Finset.disjoint_left.mp (pw hf he hne) hv h⟩
  · rintro ⟨⟨f,hf,hv⟩,h⟩
    exact ⟨f,⟨fun eq => h (eq ▸ hv),hf⟩,hv⟩

theorem mem_matchingsOn {E : Finset Edge} {l : List Vertex} {R : Finset Vertex}
    {M : Finset Edge} (sub : R ⊆ l.toFinset) :
    M ∈ matchingsOn E l R ↔ Matches E R M := by
  induction l generalizing R M with
  | nil =>
    have hr : R = ∅ := by simpa using sub
    subst R
    simp only [matchingsOn, ite_true, Finset.mem_singleton]
    refine ⟨fun e => e ▸ ⟨Finset.empty_subset _,by simp,by simp⟩,?_⟩
    rintro ⟨_,_,he⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨x,y⟩ := e
    have : x ∈ support M := Finset.mem_biUnion.mpr ⟨_,h,by simp⟩
    simp_all [support]
  | cons v l ih =>
    by_cases hv : v ∈ R
    · simp only [matchingsOn, hv, ite_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      have smaller {e : Edge} (ve : v ∈ e.toFinset) : R \ e.toFinset ⊆ l.toFinset := by
        intro x hx
        have h := sub (Finset.mem_sdiff.mp hx).1
        simp only [List.toFinset_cons, Finset.mem_insert] at h
        exact h.resolve_left fun eq => (Finset.mem_sdiff.mp hx).2 (eq ▸ ve)
      constructor
      · rintro ⟨e,⟨he,ve,er⟩,m,hm,rfl⟩
        obtain ⟨me,pw,hs⟩ := (ih (smaller ve)).mp hm
        have dis (f : Edge) (hf : f ∈ m) : Disjoint e.toFinset f.toFinset := by
          apply Finset.disjoint_left.mpr
          intro x xe xf
          have xm : x ∈ support m := Finset.mem_biUnion.mpr ⟨f,hf,xf⟩
          rw [show support m = R \ e.toFinset from hs] at xm
          exact (Finset.mem_sdiff.mp xm).2 xe
        refine ⟨Finset.insert_subset he me, ?_, ?_⟩
        · simp only [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨pw, fun f hf _ => ⟨dis f hf,(dis f hf).symm⟩⟩
        · rw [Finset.biUnion_insert, hs, Finset.union_sdiff_of_subset er]
      · rintro ⟨me,pw,hs⟩
        have hvM : v ∈ M.biUnion Sym2.toFinset := by rwa [hs]
        obtain ⟨e,he,ve⟩ := Finset.mem_biUnion.mp hvM
        have er : e.toFinset ⊆ R := fun x hx => hs ▸ Finset.mem_biUnion.mpr ⟨e,he,hx⟩
        refine ⟨e,⟨me he,ve,er⟩,M.erase e,(ih (smaller ve)).mpr ?_,Finset.insert_erase he⟩
        exact ⟨(Finset.erase_subset ..).trans me,pw.mono (by exact_mod_cast Finset.erase_subset e M),
          (support_erase he pw).trans (congrArg (· \ e.toFinset) hs)⟩
    · rw [show matchingsOn E (v :: l) R = matchingsOn E l R by simp [matchingsOn,hv]]
      apply ih
      intro x hx
      have h := sub hx
      simp only [List.toFinset_cons, Finset.mem_insert] at h
      exact h.resolve_left fun eq => hv (eq ▸ hx)

private def allowedSextets (H S : Finset Cell) : Prop :=
  S ⊆ H ∧ (S : Set Cell).Pairwise (fun a b => Disjoint (faceVerts a) (faceVerts b))

private instance (H S : Finset Cell) : Decidable (allowedSextets H S) := by
  unfold allowedSextets Set.Pairwise
  simp only [Finset.mem_coe]
  infer_instance

/-- Enumerate sextet sets and complete the remaining vertices by dimers. -/
def coversOn (H : Finset Cell) (R : Finset Vertex) (E : Finset Edge) (order : List Vertex) :=
  ((H.powerset.filter fun S => allowedSextets H S ∧ verts S ⊆ R).biUnion fun S =>
    (matchingsOn E order (R \ verts S)).image (fun M => (S,M)))

theorem clarCovers_eq_coversOn (H : Finset Cell) (order : List Vertex)
    (sub : verts H ⊆ order.toFinset) :
    clarCovers H = coversOn H (verts H) (edges H) order := by
  ext ⟨S,M⟩
  have sm : verts H \ verts S ⊆ order.toFinset := (Finset.sdiff_subset).trans sub
  simp only [coversOn, mem_clarCovers, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image, Prod.mk.injEq, exists_eq_right_right, mem_matchingsOn sm]
  constructor
  · rintro ⟨sh,me,pw,mpw,dis,un⟩
    have vs : verts S ⊆ verts H := un ▸ Finset.subset_union_left
    refine ⟨⟨sh,⟨sh,pw⟩,vs⟩,me,mpw,?_⟩
    rw [← un, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint dis.symm]
  · rintro ⟨⟨_,⟨sh,pw⟩,vs⟩,me,mpw,hs⟩
    refine ⟨sh,me,pw,mpw,?_,?_⟩
    · rw [hs]; exact Finset.disjoint_sdiff
    · rw [hs,Finset.union_sdiff_of_subset vs]

noncomputable def portU (H : Finset Cell) (e : Edge) : ℕ[X] :=
  ∑ p ∈ (clarCovers H).filter (fun p => e ∈ p.2), X ^ p.1.card

noncomputable def portC (H : Finset Cell) (e : Edge) : ℕ[X] :=
  ∑ p ∈ (clarCovers H).filter (fun p => e ∉ p.2), X ^ p.1.card

theorem zzPoly_eq_portU_add_portC (H : Finset Cell) (e : Edge) :
    zzPoly H = portU H e + portC H e :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- A rooted construction, indexed by its actual cells, root cell and incoming side. -/
inductive RootedBranch : Cell → Fin 6 → Finset Cell → Prop
  | leaf {a i} : RootedBranch a i {a}
  | left {a i L} : RootedBranch (a + dir (i+2)) (i+2+3) L →
      RootedBranch a i (insert a L)
  | right {a i R} : RootedBranch (a + dir (i+4)) (i+4+3) R →
      RootedBranch a i (insert a R)
  | fork {a i L R} : RootedBranch (a + dir (i+2)) (i+2+3) L →
      RootedBranch (a + dir (i+4)) (i+4+3) R → RootedBranch a i (insert a (L ∪ R))
  | straight {a i S} : RootedBranch (a + dir (i+3)) (i+3+3) S →
      RootedBranch a i (insert a S)

theorem RootedBranch.root_mem {a i H} (h : RootedBranch a i H) : a ∈ H := by
  cases h <;> simp

private abbrev Allowed (i j : Fin 6) := j = i+2 ∨ j = i+3 ∨ j = i+4

def Admissible (H : Finset Cell) (a : Cell) (i : Fin 6) : Prop :=
  ∀ j, a + dir j ∈ H → j = i+2 ∨ j = i+3 ∨ j = i+4

private theorem reverse_dir (a : Cell) (i : Fin 6) : a + dir i + dir (i+3) = a := by
  have h : dir i + dir (i+3) = 0 := by fin_cases i <;> decide
  rw [add_assoc, h, add_zero]

private theorem distinct_directions {a : Cell} {i j : Fin 6} (ne : i ≠ j) :
    a + dir i ≠ a + dir j := fun e => ne (dir_injective (add_left_cancel e))

theorem shared_sides_separated {H : Finset Cell} (tree : IsCatacondensedTree H)
    {a : Cell} (ha : a ∈ H) {i j : Fin 6} (hi : a+dir i ∈ H) (hj : a+dir j ∈ H)
    (ne : j ≠ i) : j = i+2 ∨ j = i+3 ∨ j = i+4 := by
  by_contra no
  have bad : Adj (dir i) (dir j) := by
    have claim : ∀ i j : Fin 6, j ≠ i → ¬ Allowed i j →
        ∃ k : Fin 6, dir j = dir i + dir k := by decide
    exact claim i j ne no
  obtain ⟨k,hk⟩ := bad
  have ij : Adj (a+dir i) (a+dir j) := ⟨k,by rw [hk,add_assoc]⟩
  let b := a+dir i
  let c := a+dir j
  have ab : Adj a b := ⟨i,rfl⟩
  have ac : Adj a c := ⟨j,rfl⟩
  have ab' : a ≠ b := fun e => adj_irrefl a (e ▸ ab)
  have ac' : a ≠ c := fun e => adj_irrefl a (e ▸ ac)
  have bc' : b ≠ c := (distinct_directions ne).symm
  let T : Set Cell := {x | x = a ∨ x = b ∨ x = c}
  apply tree.no_two_neighbors T _ _ a (Or.inl rfl)
  · rintro x (rfl|rfl|rfl) <;> assumption
  · rintro x (rfl|rfl|rfl)
    · exact ⟨b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),bc',ab,ac⟩
    · exact ⟨a,Or.inl rfl,c,Or.inr (Or.inr rfl),ac',adj_symm ab,ij⟩
    · exact ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),ab',adj_symm ac,adj_symm ij⟩

private theorem enter_child {G : Finset Cell} (tree : IsCatacondensedTree G)
    {a : Cell} {j : Fin 6} (ha : a ∈ G) (hc : a+dir j ∈ G) {S : Finset Cell}
    (sub : S ⊆ G) (fresh : a ∉ S) : Admissible S (a+dir j) (j+3) := by
  intro k hk
  apply shared_sides_separated tree hc (i := j+3) (by simpa [reverse_dir] using ha) (sub hk)
  rintro rfl
  exact fresh (by simpa [reverse_dir] using hk)

private theorem new_child_allowed {G : Finset Cell} (tree : IsCatacondensedTree G)
    {a p b : Cell} {j k : Fin 6} (ha : a ∈ G) (hc : a+dir j ∈ G)
    (hb : b ∈ G) (ne : b ≠ a) (hbdir : b = p+dir k) (eq : p = a+dir j) :
    Allowed (j+3) k := by
  subst p
  subst b
  apply shared_sides_separated tree hc (i := j+3) (by simpa [reverse_dir] using ha) hb
  rintro rfl
  exact ne (reverse_dir _ _)

private theorem grow_branch {a i H} (h : RootedBranch a i H)
    {G : Finset Cell} (tree : IsCatacondensedTree G) (sub : H ⊆ G)
    {p b : Cell} {k : Fin 6} (hp : p ∈ H) (hb : b ∈ G) (fresh : b ∉ H)
    (eq : b = p+dir k) (ad : p = a → Allowed i k) : RootedBranch a i (insert b H) := by
  induction h with
  | leaf =>
    have pa := Finset.mem_singleton.mp hp
    subst p
    rcases ad rfl with hk|hk|hk <;> subst k <;> subst b <;> rw [Finset.pair_comm]
    · exact .left .leaf
    · exact .straight .leaf
    · exact .right .leaf
  | @left a i L l ih =>
    have ha := sub (Finset.mem_insert_self a L)
    have sl := (Finset.subset_insert a L).trans sub
    have al := sl l.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a L)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+2 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ l.root_mem))
      have sep := shared_sides_separated tree ha al (eq ▸ hb) hd
      have choice := ad rfl
      have four : k = i+4 := by
        exact (by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+2) k → k = i+4) i k choice sep
      subst k
      subst b
      simpa only [Finset.union_singleton, Finset.insert_comm] using (RootedBranch.fork l .leaf)
    · have more := ih sl ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha al hb ba eq)
      rw [Finset.insert_comm]
      exact .left more
  | @right a i R r ih =>
    have ha := sub (Finset.mem_insert_self a R)
    have sr := (Finset.subset_insert a R).trans sub
    have ar := sr r.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a R)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+4 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ r.root_mem))
      have sep := shared_sides_separated tree ha ar (eq ▸ hb) hd
      have two : k = i+2 :=
        (by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+4) k → k = i+2) i k (ad rfl) sep
      subst k
      subst b
      simpa only [Finset.singleton_union, Finset.insert_comm] using (RootedBranch.fork .leaf r)
    · have more := ih sr ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha ar hb ba eq)
      rw [Finset.insert_comm]
      exact .right more
  | @straight a i S s ih =>
    have ha := sub (Finset.mem_insert_self a S)
    have ss := (Finset.subset_insert a S).trans sub
    have as' := ss s.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a S)
    by_cases pa : p = a
    · subst p
      have hd : k ≠ i+3 := fun h => fresh (Finset.mem_insert_of_mem (eq ▸ h ▸ s.root_mem))
      have sep := shared_sides_separated tree ha as' (eq ▸ hb) hd
      exact False.elim ((by decide : ∀ i k : Fin 6, Allowed i k → ¬ Allowed (i+3) k)
        i k (ad rfl) sep)
    · have more := ih ss ((Finset.mem_insert.mp hp).resolve_left pa)
            (fun h => fresh (Finset.mem_insert_of_mem h)) (new_child_allowed tree ha as' hb ba eq)
      rw [Finset.insert_comm]
      exact .straight more
  | @fork a i L R l r ihl ihr =>
    have ha := sub (Finset.mem_insert_self a (L ∪ R))
    have sl := Finset.subset_union_left.trans ((Finset.subset_insert a (L ∪ R)).trans sub)
    have sr := Finset.subset_union_right.trans ((Finset.subset_insert a (L ∪ R)).trans sub)
    have al := sl l.root_mem
    have ar := sr r.root_mem
    have ba : b ≠ a := fun e => fresh (e ▸ Finset.mem_insert_self a (L ∪ R))
    by_cases pa : p = a
    · subst p
      have nl : k ≠ i+2 := fun h =>
        fresh (Finset.mem_insert_of_mem (Finset.mem_union_left _ (eq ▸ h ▸ l.root_mem)))
      have nr : k ≠ i+4 := fun h =>
        fresh (Finset.mem_insert_of_mem (Finset.mem_union_right _ (eq ▸ h ▸ r.root_mem)))
      have sep := shared_sides_separated tree ha al (eq ▸ hb) nl
      exact (nr ((by decide : ∀ i k : Fin 6, Allowed i k → Allowed (i+2) k → k = i+4)
        i k (ad rfl) sep)).elim
    · rcases Finset.mem_union.mp ((Finset.mem_insert.mp hp).resolve_left pa) with hp | hp
      · have more := ihl sl hp (fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
            (new_child_allowed tree ha al hb ba eq)
        rw [Finset.insert_comm, ← Finset.insert_union]
        exact .fork more r
      · have more := ihr sr hp (fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
            (new_child_allowed tree ha ar hb ba eq)
        rw [Finset.insert_comm, ← Finset.union_insert]
        exact .fork l more

/-- Every admissible root port gives a bottom-up construction of the actual lattice cell set. -/
theorem rooted_grammar_complete {H : Finset Cell} (tree : IsCatacondensedTree H)
    {a : Cell} (ha : a ∈ H) (i : Fin 6) (ad : Admissible H a i) : RootedBranch a i H := by
  induction tree generalizing a i with
  | single c =>
    obtain rfl := Finset.mem_singleton.mp ha
    exact .leaf
  | @attach H t b fresh one ih =>
    have full := t.attach b fresh one
    obtain ⟨p,⟨hp,j,hj⟩,_⟩ := one
    have bp : Adj b p := ⟨j,hj⟩
    rcases Finset.mem_insert.mp ha with rfl|ha
    · have ch := ad j (Finset.mem_insert_of_mem (hj ▸ hp))
      have childAd := enter_child full (Finset.mem_insert_self a H)
        (Finset.mem_insert_of_mem (hj ▸ hp)) (Finset.subset_insert a H) fresh
      have child := ih (hj ▸ hp) (j+3) childAd
      rcases ch with hj|hj|hj <;> subst j
      · exact .left child
      · exact .straight child
      · exact .right child
    · obtain ⟨k,hk⟩ := adj_symm bp
      have old := ih ha i (fun j hj => ad j (Finset.mem_insert_of_mem hj))
      exact grow_branch old full (Finset.subset_insert b H) hp (Finset.mem_insert_self b H)
        fresh hk (fun pa => ad k (pa ▸ hk ▸ Finset.mem_insert_self b H))


/-- Root a leaf using either free side two positions from its unique neighbor. -/
theorem rooted_grammar_at_leaf {H : Finset Cell} (tree : IsCatacondensedTree H) {a : Cell}
    (ha : a ∈ H) (leaf : ∀ j k, a+dir j ∈ H → a+dir k ∈ H → j = k) :
    ∃ i, Admissible H a i ∧ RootedBranch a i H := by
  by_cases h : ∃ j, a+dir j ∈ H
  · obtain ⟨j,hj⟩ := h
    have ad : Admissible H a (j+4) := by
      intro k hk
      rw [leaf k j hk hj]
      exact Or.inl ((by decide : ∀ j : Fin 6, j = j+4+2) j)
    exact ⟨_,ad,rooted_grammar_complete tree ha _ ad⟩
  · have ad : Admissible H a 0 := fun k hk => (h ⟨k,hk⟩).elim
    exact ⟨_,ad,rooted_grammar_complete tree ha _ ad⟩

theorem catacondensed_grammar_complete {H : Finset Cell} (tree : IsCatacondensedTree H) :
    ∃ a ∈ H, ∃ i, Admissible H a i ∧ RootedBranch a i H := by
  cases tree with
  | single a =>
    refine ⟨a,by simp,rooted_grammar_at_leaf (.single _) (by simp) ?_⟩
    intro j _ hj _
    have eq : a+dir j = a := Finset.mem_singleton.mp hj
    exact (adj_irrefl a ⟨j,eq.symm⟩).elim
  | @attach H t b fresh one =>
    refine ⟨b,Finset.mem_insert_self ..,rooted_grammar_at_leaf (t.attach b fresh one)
      (Finset.mem_insert_self ..) ?_⟩
    have old {j} (hj : b+dir j ∈ insert b H) : b+dir j ∈ H :=
      (Finset.mem_insert.mp hj).resolve_left fun eq => adj_irrefl b ⟨j,eq.symm⟩
    intro j k hj hk
    exact dir_injective (add_left_cancel (one.unique ⟨old hj,⟨j,rfl⟩⟩ ⟨old hk,⟨k,rfl⟩⟩))

/-- The two endpoints of the port are excluded from the set to be covered. -/
def IsVacantCover (H : Finset Cell) (e : Edge) (S : Finset Cell) (M : Finset Edge) : Prop :=
  S ⊆ H ∧ M ⊆ edges H ∧
    (S : Set Cell).Pairwise (fun a b => Disjoint (faceVerts a) (faceVerts b)) ∧
    (M : Set Edge).Pairwise (fun f g => Disjoint f.toFinset g.toFinset) ∧
    Disjoint (verts S) (M.biUnion Sym2.toFinset) ∧
    verts S ∪ M.biUnion Sym2.toFinset = verts H \ e.toFinset

private theorem edge_verts {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    e.toFinset ⊆ verts H := by
  obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp he
  exact fun _ hv => Finset.mem_biUnion.mpr ⟨a,ha,endpoints_subset ea hv⟩

theorem vacant_iff_insert_port {H S : Finset Cell} {M : Finset Edge} {e : Edge}
    (he : e ∈ edges H) :
    IsVacantCover H e S M ↔ e ∉ M ∧ IsClarCover H S (insert e M) := by
  constructor
  · rintro ⟨sh,me,ps,pm,dis,un⟩
    have ds : Disjoint e.toFinset (verts S) := by
      apply Finset.disjoint_sdiff.mono_right
      rw [← un]
      exact Finset.subset_union_left
    have dm : Disjoint e.toFinset (support M) := by
      apply Finset.disjoint_sdiff.mono_right
      rw [← un]
      exact Finset.subset_union_right
    have em (f) (hf : f ∈ M) : Disjoint e.toFinset f.toFinset :=
      dm.mono_right fun _ hx => Finset.mem_biUnion.mpr ⟨f,hf,hx⟩
    have en : e ∉ M := by
      intro hf
      obtain ⟨x,y⟩ := e
      exact Finset.disjoint_left.mp (em _ hf) (by simp : x ∈ s(x,y).toFinset) (by simp)
    refine ⟨en,sh,Finset.insert_subset he me,ps,?_,?_,?_⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨pm,fun f hf _ => ⟨em f hf,(em f hf).symm⟩⟩
    · simpa [Finset.biUnion_insert] using And.intro ds.symm dis
    · rw [Finset.biUnion_insert, Finset.union_left_comm, un, Finset.union_sdiff_of_subset (edge_verts he)]
  · rintro ⟨en,sh,me,ps,pm,dis,un⟩
    have sub : M ⊆ insert e M := Finset.subset_insert ..
    have small := support_erase (Finset.mem_insert_self e M) pm
    rw [Finset.erase_insert en] at small
    have su : support M ⊆ support (insert e M) := Finset.biUnion_subset_biUnion_of_subset_left _ sub
    refine ⟨sh,sub.trans me,ps,pm.mono (by exact_mod_cast sub),dis.mono_right su,?_⟩
    rw [← un, Finset.union_sdiff_distrib, ← small]
    have ds : Disjoint (verts S) e.toFinset :=
      dis.mono_right (fun _ h => Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_self ..,h⟩)
    rw [Finset.sdiff_eq_self_of_disjoint ds]

private instance (H S : Finset Cell) (e : Edge) (M : Finset Edge) : Decidable (IsVacantCover H e S M) := by
  unfold IsVacantCover Set.Pairwise
  simp only [Finset.mem_coe]
  infer_instance

/-- Erasure of the port dimer preserves the entire marked sextet set. -/
theorem portU_eq_vacantCovers {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    portU H e = ∑ p ∈ (H.powerset ×ˢ (edges H).powerset).filter
      (fun p => IsVacantCover H e p.1 p.2), (X : ℕ[X]) ^ p.1.card := by
  classical
  unfold portU
  apply Finset.sum_bij (fun p _ => (p.1,p.2.erase e))
  · rintro ⟨S,M⟩ hp
    obtain ⟨hc,em⟩ := Finset.mem_filter.mp hp
    have h := mem_clarCovers.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h.1,
      Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans h.2.1)⟩,
      (vacant_iff_insert_port he).mpr ⟨Finset.notMem_erase e M,by simpa [em] using h⟩⟩
  · rintro ⟨S,M⟩ hm ⟨T,N⟩ hn eq
    have h := congrArg (fun p : Finset Cell × Finset Edge => (p.1,insert e p.2)) eq
    simpa only [Finset.insert_erase (Finset.mem_filter.mp hm).2,
      Finset.insert_erase (Finset.mem_filter.mp hn).2] using h
  · rintro ⟨S,M⟩ h
    obtain ⟨en,cc⟩ := (vacant_iff_insert_port he).mp (Finset.mem_filter.mp h).2
    exact ⟨(S,insert e M),Finset.mem_filter.mpr ⟨mem_clarCovers.mpr cc,Finset.mem_insert_self ..⟩,
      by simp [en]⟩
  · intro _ _; rfl

abbrev ClarTile := Cell ⊕ Edge

def tileVerts : ClarTile → Finset Vertex
  | .inl a => faceVerts a
  | .inr e => e.toFinset

private abbrev covered (s : Finset ClarTile) := s.biUnion tileVerts
private abbrev packs (s : Finset ClarTile) := (s : Set ClarTile).PairwiseDisjoint tileVerts

private noncomputable def wt : ClarTile → ℕ[X]
  | .inl _ => X
  | .inr _ => 1

/-- Exact-cover polynomial on an arbitrary specified vertex set and tile pool. -/
noncomputable def tilePoly (A : Finset ClarTile) (R : Finset Vertex) : ℕ[X] := by
  classical exact ∑ s ∈ A.powerset, if packs s ∧ covered s = R then ∏ t ∈ s, wt t else 0

private theorem sum_union_subsets {α : Type*} [DecidableEq α] {A B : Finset α}
    (dis : Disjoint A B) (f : Finset α → ℕ[X]) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ p ∈ A.powerset, ∑ r ∈ B.powerset, f (p ∪ r) := by
  classical
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun (z : Finset α × Finset α) _ => z.1 ∪ z.2)
  · rintro ⟨p,r⟩ hz
    obtain ⟨hp,hr⟩ := Finset.mem_product.mp hz
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hp) (Finset.mem_powerset.mp hr))
  · rintro ⟨p,r⟩ hx ⟨s,t⟩ hy hu
    obtain ⟨hp,hr⟩ := Finset.mem_product.mp hx
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hy
    simp only [Finset.mem_powerset] at hp hr hs ht
    have sep := Finset.disjoint_left.mp dis
    apply Prod.ext <;> ext v <;> have ve := Finset.ext_iff.mp hu v <;> simp only [Finset.mem_union] at ve
    all_goals grind
  · intro u hu
    refine ⟨(u ∩ A,u ∩ B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    exact (Finset.inter_union_distrib_left ..).symm.trans (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hu))
  · intro _ _; rfl

private theorem pack_union {p r : Finset ClarTile} (dis : Disjoint p r) :
    packs (p ∪ r) ↔ packs p ∧ packs r ∧ Disjoint (covered p) (covered r) := by
  rw [packs,Finset.coe_union,Set.pairwiseDisjoint_union]
  simp only [covered,Finset.disjoint_biUnion_left,Finset.disjoint_biUnion_right]
  constructor
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun b hb a ha => cross ha hb (fun eq => Finset.disjoint_left.mp dis ha (eq ▸ hb))⟩
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun _ ha _ hb _ => cross _ hb _ ha⟩

private theorem boundary_cases {A B I P Q : Finset Vertex}
    (ai : Disjoint A I) (qi : Disjoint Q I) (ip : Disjoint I P)
    (bsub : B ⊆ I ∪ P) (two : P.card = 2) (evI : Even I.card) (evB : Even B.card) :
    (Disjoint A B ∧ A ∪ B = Q ∪ I) ↔
      (A = Q ∧ B = I) ∨ (P ⊆ Q ∧ A = Q \ P ∧ B = I ∪ P) := by
  constructor
  · rintro ⟨ab,un⟩
    have inc : I ⊆ B := by
      intro x hx
      have hx' := Finset.mem_union_right Q hx
      rw [← un] at hx'
      exact (Finset.mem_union.mp hx').resolve_left (fun h => Finset.disjoint_left.mp ai h hx)
    have tail : B \ I ⊆ P := by
      intro x hx
      exact (Finset.mem_union.mp (bsub (Finset.mem_sdiff.mp hx).1)).resolve_left (Finset.mem_sdiff.mp hx).2
    have bc := Finset.card_sdiff_add_card_eq_card inc
    have bound := Finset.card_le_card tail
    obtain ⟨m,hm⟩ := evI
    obtain ⟨n,hn⟩ := evB
    have dich : (B \ I).card = 0 ∨ (B \ I).card = P.card := by omega
    rcases dich with h|h
    · have be : B = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)) inc
      subst B
      left
      exact ⟨by
        ext x
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        grind [Finset.disjoint_left],rfl⟩
    · have bp := Finset.eq_of_subset_of_card_le tail h.ge
      have be : B = I ∪ P := by rw [← bp, Finset.union_sdiff_of_subset inc]
      subst B
      right
      have ps : P ⊆ Q := by
        intro x hx
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        grind [Finset.disjoint_left]
      exact ⟨ps,by
        ext x
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        simp only [Finset.mem_sdiff]
        grind [Finset.disjoint_left],rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨ps,rfl,rfl⟩)
    · exact ⟨qi,rfl⟩
    · refine ⟨Finset.disjoint_union_right.mpr ⟨qi.mono_left Finset.sdiff_subset,Finset.sdiff_disjoint⟩,?_⟩
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      grind

/-- A child attached through two vertices can supply either both or neither.
The interior vertex count and all tile cardinalities are even. -/
theorem tilePoly_glue {A B : Finset ClarTile} {I P Q : Finset Vertex}
    (dis : Disjoint A B) (ai : Disjoint (covered A) I) (qi : Disjoint Q I) (ip : Disjoint I P)
    (bsub : covered B ⊆ I ∪ P) (two : P.card = 2) (evI : Even I.card)
    (ev : ∀ t ∈ B, Even (tileVerts t).card) :
    tilePoly (A ∪ B) (Q ∪ I) = tilePoly A Q * tilePoly B I +
      (if P ⊆ Q then tilePoly A (Q \ P) * tilePoly B (I ∪ P) else 0) := by
  classical
  have diff : I ≠ I ∪ P := by
    intro eq
    have hc := Finset.card_union_of_disjoint ip
    rw [← eq,two] at hc
    omega
  unfold tilePoly
  rw [sum_union_subsets dis]
  by_cases pq : P ⊆ Q <;> simp only [pq,ite_true,ite_false,add_zero,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have pa := Finset.mem_powerset.mp hp
    have rb := Finset.mem_powerset.mp hr
    have pr := (dis.mono pa rb)
    have spanA := Finset.biUnion_subset_biUnion_of_subset_left tileVerts pa
    have spanB := Finset.biUnion_subset_biUnion_of_subset_left tileVerts rb
    simp only [pack_union pr, covered, Finset.union_biUnion, Finset.prod_union pr, ite_zero_mul_ite_zero]
    by_cases pp : packs p <;> by_cases rr : packs r
    all_goals try (simp [pp,rr]; done)
    have evenR : Even (covered r).card := by
      rw [covered,Finset.card_biUnion rr]
      exact Finset.even_sum _ fun t ht => ev t (rb ht)
    have states := boundary_cases (ai.mono_left spanA) qi ip (spanB.trans bsub) two evI evenR
    simp only [pp,rr,true_and]
    simp only [states, pq, true_and, false_and, or_false]
  by_cases c0 : covered p = Q ∧ covered r = I
  · have n1 : ¬ (covered p = Q \ P ∧ covered r = I ∪ P) := fun h => diff (c0.2.symm.trans h.2)
    rw [ite_eq_left (Or.inl c0), ite_eq_left c0, ite_eq_right n1, add_zero]
  · simp only [or_iff_right c0, ite_eq_right c0, zero_add]

private theorem covered_disjSum (S : Finset Cell) (M : Finset Edge) :
    covered (S.disjSum M) = verts S ∪ support M := by
  ext v
  simp only [covered,verts,support,Finset.mem_biUnion,Finset.mem_union,Sum.exists,
    Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,tileVerts]

private theorem packs_disjSum (S : Finset Cell) (M : Finset Edge) :
    packs (S.disjSum M) ↔ (S : Set Cell).PairwiseDisjoint faceVerts ∧
      (M : Set Edge).PairwiseDisjoint Sym2.toFinset ∧ Disjoint (verts S) (support M) := by
  have cross : Disjoint (verts S) (support M) ↔ ∀ a ∈ S, ∀ e ∈ M, Disjoint (faceVerts a) e.toFinset := by
    rw [verts,Finset.disjoint_biUnion_left]
    simp only [support,Finset.disjoint_biUnion_right]
  rw [cross]
  constructor
  · intro pw
    refine ⟨fun a ha b hb ne => pw (Finset.inl_mem_disjSum.mpr ha) (Finset.inl_mem_disjSum.mpr hb)
      (fun eq => ne (Sum.inl.inj eq)),fun a ha b hb ne => pw (Finset.inr_mem_disjSum.mpr ha)
      (Finset.inr_mem_disjSum.mpr hb) (fun eq => ne (Sum.inr.inj eq)),?_⟩
    exact fun a ha e he => pw (Finset.inl_mem_disjSum.mpr ha) (Finset.inr_mem_disjSum.mpr he) (by simp)
  · rintro ⟨ps,pm,d⟩ (a|e) ha (b|f) hb ne
    · exact ps (Finset.inl_mem_disjSum.mp ha) (Finset.inl_mem_disjSum.mp hb) (fun eq => ne (congrArg _ eq))
    · exact d _ (Finset.inl_mem_disjSum.mp ha) _ (Finset.inr_mem_disjSum.mp hb)
    · exact (d _ (Finset.inl_mem_disjSum.mp hb) _ (Finset.inr_mem_disjSum.mp ha)).symm
    · exact pm (Finset.inr_mem_disjSum.mp ha) (Finset.inr_mem_disjSum.mp hb) (fun eq => ne (congrArg _ eq))

private noncomputable def configurations (H : Finset Cell) (E : Finset Edge) (R : Finset Vertex) :
    Finset (Finset Cell × Finset Edge) := by
  classical
  exact (H.powerset ×ˢ E.powerset).filter fun p =>
    packs (p.1.disjSum p.2) ∧ covered (p.1.disjSum p.2) = R

private theorem mem_config {H E R S M} : (S,M) ∈ configurations H E R ↔
    S ⊆ H ∧ M ⊆ E ∧
    (S : Set Cell).PairwiseDisjoint faceVerts ∧ (M : Set Edge).PairwiseDisjoint Sym2.toFinset ∧
    Disjoint (verts S) (support M) ∧ verts S ∪ support M = R := by
  classical
  simp [configurations,packs_disjSum,covered_disjSum,and_assoc]

private theorem config_poly (H : Finset Cell) (E : Finset Edge) (R : Finset Vertex) :
    (∑ p ∈ configurations H E R, (X : ℕ[X])^p.1.card) = tilePoly (H.disjSum E) R := by
  classical
  unfold tilePoly
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (p : Finset Cell × Finset Edge) _ => p.1.disjSum p.2)
  · rintro ⟨S,M⟩ h
    obtain ⟨dom,attrs⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,hm⟩ := Finset.mem_product.mp dom
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.disjSum_mono
      (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hm)),attrs⟩
  · rintro ⟨S,M⟩ _ ⟨T,N⟩ _ eq
    obtain ⟨rfl,rfl⟩ := Finset.disjSum_inj.mp eq
    rfl
  · intro t ht
    obtain ⟨hs,attr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl,hr⟩ := Finset.subset_disjSum.mp (Finset.mem_powerset.mp hs)
    exact ⟨(t.toLeft,t.toRight),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hl,Finset.mem_powerset.mpr hr⟩,
       by simpa only [Finset.toLeft_disjSum_toRight] using attr⟩,Finset.toLeft_disjSum_toRight⟩
  · rintro ⟨S,M⟩ _
    simp [Finset.prod_disjSum,wt]

def branchTiles (H : Finset Cell) (e : Edge) := H.disjSum ((edges H).erase e)

theorem portC_eq_tilePoly (H : Finset Cell) (e : Edge) :
    portC H e = tilePoly (branchTiles H e) (verts H) := by
  rw [branchTiles, ← config_poly,portC]
  congr 1
  ext ⟨S,M⟩
  simp only [Finset.mem_filter,mem_clarCovers,IsClarCover,mem_config,Finset.subset_erase]
  tauto

theorem portU_eq_tilePoly {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    portU H e = tilePoly (branchTiles H e) (verts H \ e.toFinset) := by
  rw [portU_eq_vacantCovers he,branchTiles,← config_poly]
  congr 1
  ext ⟨S,M⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,mem_config,Finset.subset_erase]
  have en (h : IsVacantCover H e S M) := ((vacant_iff_insert_port he).mp h).1
  unfold IsVacantCover at *
  tauto

private abbrev SideIdx := Fin 6
private def cornersAt (a : Cell) (i : SideIdx) : SideIdx ↪ Vertex :=
  ⟨fun j => corner a (i+j),fun _ _ eq => add_left_cancel (corner_injective a eq)⟩

private def tilesAt (a : Cell) (i : SideIdx) : Option SideIdx ↪ ClarTile where
  toFun
    | none => .inl a
    | some j => .inr (side a (i+j))
  inj' := by
    rintro (_|x) (_|y) eq
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (add_left_cancel (side_injective a (Sum.inr.inj eq)))

private def localFoot : Option SideIdx → Finset SideIdx
  | none => Finset.univ
  | some j => {j,j+1}

private def localPool : Finset (Option SideIdx) := Finset.univ.erase (some 0)

private theorem cornerImage (a : Cell) (i : SideIdx) :
    Finset.univ.map (cornersAt a i) = faceVerts a := by
  ext v
  simp only [faceVerts,Finset.mem_map,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,h⟩ => ⟨i+j,h⟩,fun ⟨j,h⟩ => ⟨j-i,by change corner a (i+(j-i)) = v; simpa [add_comm i] using h⟩⟩

private theorem footImage (a : Cell) (i : SideIdx) (t : Option SideIdx) :
    (localFoot t).map (cornersAt a i) = tileVerts (tilesAt a i t) := by
  cases t with
  | none => exact cornerImage a i
  | some j => simp [localFoot,cornersAt,tilesAt,tileVerts,side,Sym2.toFinset_mk_eq,Function.Embedding.coeFn_mk,add_assoc]; rfl

private theorem poolImage (a : Cell) (i : SideIdx) :
    localPool.map (tilesAt a i) = branchTiles {a} (side a i) := by
  ext t
  cases t with
  | inl c =>
    simp only [branchTiles, Finset.inl_mem_disjSum, Finset.mem_singleton, Finset.mem_map]
    constructor
    · rintro ⟨(_|j),_,eq⟩
      · exact (Sum.inl.inj eq).symm
      · contradiction
    · rintro rfl; exact ⟨none,by decide,rfl⟩
  | inr e =>
    simp only [branchTiles, Finset.inr_mem_disjSum, Finset.mem_erase, edges, Finset.singleton_biUnion,
      faceEdges,Finset.mem_image, Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨(_|j),hj,eq⟩
      · contradiction
      · obtain rfl := Sum.inr.inj eq
        refine ⟨fun h => (Finset.mem_erase.mp hj).1 (congrArg some ?_),i+j,rfl⟩
        exact add_left_cancel (by simpa using side_injective a h : i+j = i+0)
    · rintro ⟨ne,j,rfl⟩
      exact ⟨some (j-i),by
        apply Finset.mem_erase.mpr
        refine ⟨fun h => ne ?_,Finset.mem_univ _⟩
        exact congrArg (side a) (sub_eq_zero.mp (Option.some.inj h)),
        by change Sum.inr (side a (i+(j-i))) = _; simp [add_comm i]⟩

private def localChoices (R : Finset SideIdx) : Finset (Finset (Option SideIdx)) :=
  localPool.powerset.filter fun s =>
    (∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint (localFoot t) (localFoot u)) ∧ s.biUnion localFoot = R

private def localCensus (R : Finset SideIdx) : ℕ × ℕ :=
  (((localChoices R).filter fun s => none ∉ s).card, ((localChoices R).filter fun s => none ∈ s).card)

private theorem localCount (a : Cell) (i : SideIdx) (R : Finset SideIdx) :
    tilePoly (branchTiles {a} (side a i)) (R.map (cornersAt a i)) =
      ((localCensus R).1 : ℕ[X]) + ((localCensus R).2 : ℕ[X]) * X := by
  classical
  let f := tilesAt a i
  let g := cornersAt a i
  have pack (s : Finset (Option SideIdx)) : packs (s.map f) ↔
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint (localFoot t) (localFoot u) := by
    constructor
    · intro h t ht u hu ne
      apply (Finset.disjoint_map g).mp
      simpa only [g,footImage] using h (Finset.mem_map_of_mem f ht) (Finset.mem_map_of_mem f hu) (f.injective.ne ne)
    · intro h x hx y hy ne
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
      change Disjoint (tileVerts (tilesAt a i t)) (tileVerts (tilesAt a i u))
      simpa only [g,footImage] using
        (show Disjoint ((localFoot t).map g) ((localFoot u).map g) from (Finset.disjoint_map g).mpr (h t ht u hu fun eq => ne (congrArg f eq)))
  have span (s : Finset (Option SideIdx)) : covered (s.map f) = (s.biUnion localFoot).map g := by
    induction s using Finset.induction_on with
    | empty => simp [covered]
    | insert x s _ ih =>
      simp only [Finset.map_insert,covered, Finset.biUnion_insert, Finset.map_union,← ih,footImage,g,f]
  have pool := poolImage a i
  unfold tilePoly
  rw [← Finset.sum_filter]
  trans ∑ s ∈ localChoices R, (if none ∈ s then (X : ℕ[X]) else 1)
  · symm
    apply Finset.sum_bij (fun s _ => s.map f)
    · intro s hs
      obtain ⟨hl,pw,sv⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (pool ▸ Finset.map_subset_map.mpr (Finset.mem_powerset.mp hl)), (pack s).mpr pw,?_⟩
      rw [span,sv]
    · exact fun _ _ _ _ eq => Finset.map_injective f eq
    · intro t ht
      obtain ⟨dom,pw,sv⟩ := Finset.mem_filter.mp ht
      have sub := Finset.mem_powerset.mp dom
      rw [← pool] at sub
      obtain ⟨s,hs,rfl⟩ := Finset.subset_map_iff.mp sub
      exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,(pack s).mp pw,
        Finset.map_injective g ((span s).symm.trans sv)⟩,rfl⟩
    · intro s _
      rw [Finset.prod_map]
      by_cases hn : none ∈ s
      · rw [ite_eq_left hn,Finset.prod_eq_single none]
        · rfl
        · rintro (_|t) _ h <;> first | exact (h rfl).elim | rfl
        · exact fun h => (h hn).elim
      · rw [ite_eq_right hn]
        symm
        exact Finset.prod_eq_one fun t ht => by cases t <;> first | exact (hn ht).elim | rfl
  · rw [← Finset.sum_filter_add_sum_filter_not (localChoices R) (fun s => none ∉ s)]
    simp [localCensus, Finset.sum_ite, Finset.filter_filter]

private def Outward {G : Finset Cell} (H : Finset Cell) (a x : G) (i : SideIdx) :=
  ∃ w : (dualGraph G).Walk a x, w.IsPath ∧ w.snd.val ≠ a.val+dir i ∧
    ∀ y ∈ w.support, y.val ∈ H

private theorem outward_self {G H : Finset Cell} {a : G} {i : SideIdx} (ha : a.val ∈ H) :
    Outward H a a i := by
  refine ⟨.nil,.nil,fun h => adj_irrefl a.val ⟨i,h⟩,?_⟩
  simpa using ha

private theorem precede {G H S : Finset Cell} (tree : IsCatacondensedTree G)
    {a x : G} {i j : SideIdx} {c : G} (hc : c.val = a.val+dir j)
    (out : Outward S c x (j+3)) (ha : a.val ∈ H) (sub : S ⊆ H) (ne : j ≠ i) :
    Outward H a x i := by
  obtain ⟨w,pw,back,scope⟩ := out
  have adj : (dualGraph G).Adj a c := ⟨j,hc⟩
  have no : a ∉ w.support := by
    intro hu
    have e := tree.dual_isTree.isAcyclic.eq_snd_of_adj_start pw adj.symm hu
    exact back ((congrArg Subtype.val e).symm.trans (by rw [hc,reverse_dir]))
  exact ⟨w.cons adj,pw.cons no,(by rw [w.snd_cons,hc]; exact distinct_directions ne),
    by intro y hy; rcases List.mem_cons.mp hy with rfl|hy; exact ha; exact sub (scope y hy)⟩

private theorem outward_path {G H : Finset Cell} {a : Cell} {i : SideIdx}
    (branch : RootedBranch a i H) (tree : IsCatacondensedTree G) (sub : H ⊆ G)
    {x : Cell} (hx : x ∈ H) : Outward H ⟨a,sub branch.root_mem⟩ ⟨x,sub hx⟩ i := by
  induction branch generalizing x with
  | @leaf a i =>
    obtain rfl := Finset.mem_singleton.mp hx
    exact outward_self (by simp)
  | @left a i L l ih | @right a i L l ih | @straight a i L l ih =>
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact outward_self (by simp)
    · apply precede tree rfl (ih ((Finset.subset_insert a L).trans sub) h) (by simp) (Finset.subset_insert a L)
      first | exact (by decide : ∀ i : SideIdx, i+2 ≠ i) i
            | exact (by decide : ∀ i : SideIdx, i+4 ≠ i) i
            | exact (by decide : ∀ i : SideIdx, i+3 ≠ i) i
  | @fork a i L R l r ih jh =>
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact outward_self (by simp)
    · rcases Finset.mem_union.mp h with h|h
      · have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
        exact precede tree rfl (ih (sl.trans sub) h) (by simp) sl ((by decide : ∀ i : SideIdx, i+2 ≠ i) i)
      · have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
        exact precede tree rfl (jh (sr.trans sub) h) (by simp) sr ((by decide : ∀ i : SideIdx, i+4 ≠ i) i)

private def Leg {G : Finset Cell} (a x c : G) (S : Finset Cell) :=
  ∃ w : (dualGraph G).Walk a x, w.IsPath ∧ w.snd = c ∧
    a ≠ x ∧ ∀ y ∈ w.support, y = a ∨ y.val ∈ S

private theorem legPath {G S : Finset Cell} (tree : IsCatacondensedTree G) {a : G} {j : SideIdx}
    (b : RootedBranch (a.val+dir j) (j+3) S) (sub : S ⊆ G) {x} (hx : x ∈ S) :
    Leg a ⟨x,sub hx⟩ ⟨_,sub b.root_mem⟩ S := by
  obtain ⟨w,pw,back,scope⟩ := outward_path b tree sub hx
  let c : G := ⟨_, sub b.root_mem⟩
  have adj : (dualGraph G).Adj a c := ⟨j,rfl⟩
  have no : a ∉ w.support := by
    intro hu
    have e := tree.dual_isTree.isAcyclic.eq_snd_of_adj_start pw adj.symm hu
    exact back ((congrArg Subtype.val e).symm.trans (reverse_dir a.val j).symm)
  exact ⟨w.cons adj,pw.cons no,w.snd_cons _,fun eq => no (eq ▸ w.end_mem_support), by
    intro y hy
    exact (List.mem_cons.mp hy).imp id (scope y)⟩

private theorem legs_disjoint {G L R : Finset Cell} (tree : IsCatacondensedTree G) {a : G}
    {j k : SideIdx} (ne : j ≠ k) (l : RootedBranch (a.val+dir j) (j+3) L)
    (r : RootedBranch (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G) : Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro x xl xr
  obtain ⟨p,hp,ps,_⟩ := legPath tree l sl xl
  obtain ⟨q,hq,qs,_⟩ := legPath tree r sr xr
  have eq : p = q := Subtype.mk.inj (tree.dual_isTree.isAcyclic.subsingleton_path _ _ |>.elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact distinct_directions ne (congrArg Subtype.val (ps.symm.trans (eq ▸ qs)))

private theorem legs_nonadjacent {G L R : Finset Cell} (tree : IsCatacondensedTree G) {a : G}
    {j k : SideIdx} (ne : j ≠ k) (l : RootedBranch (a.val+dir j) (j+3) L)
    (r : RootedBranch (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G)
    {x y} (xl : x ∈ L) (yr : y ∈ R) : ¬ Adj x y := by
  intro adj
  obtain ⟨p,hp,_,ax,scopeP⟩ := legPath tree l sl xl
  obtain ⟨q,hq,_,ay,scopeQ⟩ := legPath tree r sr yr
  have dis := Finset.disjoint_left.mp (legs_disjoint tree ne l r sl sr)
  have no : (⟨x,sl xl⟩ : G) ∉ q.support := fun h =>
    (scopeQ _ h).elim (fun e => ax e.symm) (dis xl)
  have mem := tree.dual_isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq adj no
  exact (scopeP _ mem).elim (fun e => ay e.symm) (fun h => dis h yr)

theorem RootedBranch.catacondensed_of_subset {G H : Finset Cell} {a i} (b : RootedBranch a i H)
    (tree : IsCatacondensedTree G) (sub : H ⊆ G) : IsCatacondensedTree H := by
  let f : dualGraph H →g dualGraph G := ⟨fun x => ⟨x.val,sub x.property⟩,fun h => h⟩
  apply catacondensedTree_iff_dual_isTree.mpr
  refine ⟨?_,tree.dual_isTree.isAcyclic.comap f (fun _ _ h => Subtype.ext (congrArg (fun y : G => y.val) h))⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,b.root_mem⟩,?_⟩
  intro x
  obtain ⟨p,_,_,scope⟩ := outward_path b tree sub x.property
  let S : Set G := {y | y.val ∈ H}
  let back : (dualGraph G).induce S →g dualGraph H := ⟨fun y => ⟨y.val.val,y.property⟩,fun h => h⟩
  exact ⟨(p.induce S scope).map back⟩

private theorem side_mem (a : Cell) (j : SideIdx) : side a j ∈ faceEdges a :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

private theorem side_card (a : Cell) (i : SideIdx) : (side a i).toFinset.card = 2 := by
  have ne : corner a i ≠ corner a (i+1) := (corner_injective a).ne ((by decide : ∀ i : SideIdx, i ≠ i+1) i)
  simp [side,Sym2.toFinset_mk_eq,ne]

private theorem vertsOfCell {a : Cell} {H : Finset Cell} (ha : a ∈ H) : faceVerts a ⊆ verts H :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨a,ha,hv⟩

private theorem edgesOfCell {a : Cell} {H : Finset Cell} (ha : a ∈ H) : faceEdges a ⊆ edges H :=
  fun _ he => Finset.mem_biUnion.mpr ⟨a,ha,he⟩

private theorem child_only {G S : Finset Cell} (tree : IsCatacondensedTree G) {a : G} {j : SideIdx}
    (b : RootedBranch (a.val+dir j) (j+3) S) (sub : S ⊆ G) :
    a.val ∉ S ∧ ∀ x ∈ S, Adj a.val x → x = a.val+dir j := by
  constructor
  · intro h
    obtain ⟨_,_,_,ne,_⟩ := legPath tree b sub h
    exact ne rfl
  · intro x hx ax
    obtain ⟨w,pw,hs,_,_⟩ := legPath tree b sub hx
    have e := tree.dual_isTree.isAcyclic.eq_snd_of_adj_start pw (show (dualGraph G).Adj a ⟨x,sub hx⟩ from ax)
      w.end_mem_support
    exact congrArg Subtype.val (e.trans hs)

private structure Interface (A B : Finset Cell) (a : Cell) (j : SideIdx) : Prop where
  root : a ∈ A
  child : a+dir j ∈ B
  apart : Disjoint A B
  only : ∀ x ∈ A, ∀ y ∈ B, Adj x y → x = a ∧ y = a+dir j

private theorem single_interface {G B : Finset Cell} (tree : IsCatacondensedTree G)
    {a : G} {j : SideIdx} (b : RootedBranch (a.val+dir j) (j+3) B) (sub : B ⊆ G) :
    Interface {a.val} B a.val j := by
  have h := child_only tree b sub
  refine ⟨by simp,b.root_mem,by simpa using h.1,?_⟩
  intro x hx y hy adj
  obtain rfl := Finset.mem_singleton.mp hx
  exact ⟨rfl,h.2 _ hy adj⟩

private theorem fork_interface {G L R : Finset Cell} (tree : IsCatacondensedTree G)
    {a : G} {j k : SideIdx} (ne : j ≠ k) (l : RootedBranch (a.val+dir j) (j+3) L)
    (r : RootedBranch (a.val+dir k) (k+3) R) (sl : L ⊆ G) (sr : R ⊆ G) :
    Interface (insert a.val L) R a.val k := by
  have h := child_only tree r sr
  refine ⟨Finset.mem_insert_self ..,r.root_mem,Finset.disjoint_insert_left.mpr ⟨h.1,legs_disjoint tree ne l r sl sr⟩,?_⟩
  intro x hx y hy adj
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨rfl,h.2 _ hy adj⟩
  · exact (legs_nonadjacent tree ne l r sl sr hx hy adj).elim

private theorem Interface.vertex_overlap {A B a j} (h : Interface A B a j) :
    verts A ∩ verts B = (side a j).toFinset := by
  rw [← shared_vertices_side]
  ext v
  simp only [verts, Finset.mem_inter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,hx,vx⟩,y,hy,vy⟩
    have ne : x ≠ y := fun e => Finset.disjoint_left.mp h.apart hx (e ▸ hy)
    obtain ⟨rfl,rfl⟩ := h.only _ hx _ hy (adj_of_common_vertex ne vx vy)
    exact ⟨vx,vy⟩
  · rintro ⟨vx,vy⟩
    exact ⟨⟨_,h.root,vx⟩,_,h.child,vy⟩

private theorem Interface.edge_overlap {A B a j} (h : Interface A B a j) :
    edges A ∩ edges B = {side a j} := by
  have sh : side a j ∈ faceEdges (a+dir j) := side_add_opposite a j ▸ side_mem (a+dir j) (j+3)
  have small : faceEdges a ∩ faceEdges (a+dir j) = {side a j} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨side_mem ..,sh⟩))
      (by simp [adj_shared_edges (show Adj a (a+dir j) from ⟨j,rfl⟩)])).symm
  ext e
  simp only [edges,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    have ne : x ≠ y := fun eq => Finset.disjoint_left.mp h.apart hx (eq ▸ hy)
    obtain ⟨v,w⟩ := e
    have ve : v ∈ s(v,w).toFinset := by simp
    obtain ⟨rfl,rfl⟩ := h.only _ hx _ hy (adj_of_common_vertex ne (endpoints_subset ex ve) (endpoints_subset ey ve))
    exact Finset.mem_singleton.mp (small ▸ Finset.mem_inter.mpr ⟨ex,ey⟩)
  · rintro rfl
    exact ⟨⟨_,h.root,side_mem ..⟩,_,h.child,sh⟩

private def region (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx) :=
  (verts H \ faceVerts a) ∪ R.map (cornersAt a i)

private noncomputable def slice (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx) :=
  tilePoly (branchTiles H (side a i)) (region H a i R)

private noncomputable def initial (R : Finset SideIdx) : ℕ[X] :=
  ((localCensus R).1 : ℕ[X]) + ((localCensus R).2 : ℕ[X])*X

private abbrev endPair (k : SideIdx) := localFoot (some k)

private noncomputable def addPort (k : SideIdx) (u c : ℕ[X])
    (f : Finset SideIdx → ℕ[X]) (R : Finset SideIdx) : ℕ[X] :=
  f R * u + if endPair k ⊆ R then f (R \ endPair k) * c else 0

private theorem slice_single (a : Cell) (i : SideIdx) : slice {a} a i = initial := by
  funext R
  simpa only [slice,region,verts,Finset.singleton_biUnion,Finset.sdiff_self,Finset.empty_union,initial]
    using localCount a i R

private theorem region_full {H : Finset Cell} {a : Cell} (ha : a ∈ H) (i : SideIdx) :
    region H a i Finset.univ = verts H := by
  rw [region,cornerImage,Finset.sdiff_union_of_subset (vertsOfCell ha)]

private theorem pairImage (a : Cell) (i k : SideIdx) :
    (endPair k).map (cornersAt a i) = (side a (i+k)).toFinset := footImage a i (some k)

private theorem region_hole (H : Finset Cell) (a : Cell) (i : SideIdx) (R : Finset SideIdx)
    (k : SideIdx) : region H a i (R \ endPair k) = region H a i R \ (side a (i+k)).toFinset := by
  have sub := endpoints_subset (side_mem a (i+k))
  simp only [region,Finset.map_sdiff,pairImage,Finset.union_sdiff_distrib]
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.sdiff_disjoint.mono_right sub)]

private theorem port_slice {H : Finset Cell} {a : Cell} (ha : a ∈ H) (i : SideIdx) :
    portU H (side a i) = slice H a i (Finset.univ \ endPair 0) ∧
    portC H (side a i) = slice H a i Finset.univ := by
  simp [slice, region_hole,region_full ha, portU_eq_tilePoly (edgesOfCell ha (side_mem a i)),portC_eq_tilePoly]

private theorem child_even {B : Finset Cell} (t : IsCatacondensedTree B) {e : Edge}
    (he : e ∈ edges B) (two : e.toFinset.card = 2) :
    Even (verts B \ e.toFinset).card := by
  rw [Finset.card_sdiff_of_subset (edge_verts he),t.counts.1,two]
  exact ⟨2*B.card,by omega⟩

private theorem covered_branch (H : Finset Cell) (e : Edge) : covered (branchTiles H e) = verts H := by
  rw [branchTiles,covered_disjSum,Finset.union_eq_left]
  intro v hv
  obtain ⟨f,hf,vf⟩ := Finset.mem_biUnion.mp hv
  exact edge_verts (Finset.mem_of_mem_erase hf) vf

private theorem pool_even (H : Finset Cell) (e : Edge) {z : ClarTile}
    (hz : z ∈ branchTiles H e) : Even (tileVerts z).card := by
  cases z with
  | inl a => rw [tileVerts,faceVerts_card]; decide
  | inr f =>
    obtain ⟨a,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase (Finset.inr_mem_disjSum.mp hz))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    rw [tileVerts,side_card]
    decide

private theorem region_logic {a b f p m : Prop} (ov : a ∧ b ↔ p) (fa : f → a) (pf : p → f) :
    ((a ∨ b) ∧ ¬ f ∨ m) ↔ (a ∧ ¬ f ∨ m) ∨ b ∧ ¬ p := by tauto

private theorem attach_slice {A B a i k} (h : Interface A B a (i+k))
    (tree : IsCatacondensedTree B) (nk : k ≠ 0) :
    slice (A ∪ B) a i = addPort k (portU B (side a (i+k))) (portC B (side a (i+k))) (slice A a i) := by
  classical
  let e := side a (i+k)
  let parent := side a i
  let P := e.toFinset
  let I := verts B \ P
  have ep : e ≠ parent := fun eq => nk (add_left_cancel (by simpa [e,parent] using side_injective a eq : i+k = i+0))
  have ev := h.edge_overlap
  have vv := h.vertex_overlap
  change edges A ∩ edges B = {e} at ev
  change verts A ∩ verts B = P at vv
  have eA : e ∈ edges A := edgesOfCell h.root (side_mem ..)
  have parA : parent ∈ edges A := edgesOfCell h.root (side_mem ..)
  have eB : e ∈ edges B := (Finset.mem_inter.mp (ev.symm ▸ Finset.mem_singleton_self e)).2
  have parB : parent ∉ edges B := fun h => ep.symm (Finset.mem_singleton.mp (ev ▸ Finset.mem_inter.mpr ⟨parA,h⟩))
  have footprint : P ⊆ faceVerts a := endpoints_subset (side_mem ..)
  have vertApart : Disjoint (verts A) I := by
    apply Finset.disjoint_left.mpr
    intro x ax ix
    exact (Finset.mem_sdiff.mp ix).2 (vv ▸ Finset.mem_inter.mpr ⟨ax,(Finset.mem_sdiff.mp ix).1⟩)
  have tilesApart : Disjoint (branchTiles A parent) (branchTiles B e) := by
    apply Finset.disjoint_left.mpr
    rintro (x|f) hx hy
    · exact Finset.disjoint_left.mp h.apart (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
    · have af := Finset.inr_mem_disjSum.mp hx
      have bf := Finset.inr_mem_disjSum.mp hy
      exact (Finset.ne_of_mem_erase bf) (Finset.mem_singleton.mp (ev ▸
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase af,Finset.mem_of_mem_erase bf⟩))
  have pools : branchTiles (A ∪ B) parent = branchTiles A parent ∪ branchTiles B e := by
    ext z
    cases z with
    | inl x => simp [branchTiles]
    | inr f =>
      simp only [branchTiles,Finset.inr_mem_disjSum,Finset.mem_erase,Finset.mem_union]
      rw [show edges (A ∪ B) = edges A ∪ edges B from Finset.union_biUnion]
      simp only [Finset.mem_union]
      by_cases fe : f = e
      · subst f; simp [ep,eA]
      · by_cases fp : f = parent
        · subst f; simp [parB]
        · simp [fp,fe]
  have fullB : I ∪ P = verts B := Finset.sdiff_union_of_subset (edge_verts eB)
  funext R
  let Q := region A a i R
  have Qsub : Q ⊆ verts A := Finset.union_subset Finset.sdiff_subset
    ((Finset.map_subset_map.mpr (Finset.subset_univ R)).trans ((cornerImage a i) ▸ vertsOfCell h.root))
  have regions : region (A ∪ B) a i R = Q ∪ I := by
    have fa := vertsOfCell h.root
    ext x
    have ov := Finset.ext_iff.mp vv x
    simp only [Finset.mem_inter] at ov
    have faX : x ∈ faceVerts a → x ∈ verts A := fun hx => fa hx
    have fpX : x ∈ P → x ∈ faceVerts a := fun hx => footprint hx
    simp only [region,Q,I,show verts (A ∪ B) = verts A ∪ verts B from Finset.union_biUnion,
      Finset.mem_union,Finset.mem_sdiff]
    exact region_logic ov faX fpX
  have en : P ⊆ Q ↔ endPair k ⊆ R := by
    rw [← Finset.map_subset_map (f := cornersAt a i),pairImage]
    constructor
    · intro h x hx
      exact (Finset.mem_union.mp (h hx)).resolve_left (fun no => (Finset.mem_sdiff.mp no).2 (footprint hx))
    · exact fun h => h.trans Finset.subset_union_right
  unfold slice addPort
  rw [regions,pools,tilePoly_glue tilesApart (covered_branch A parent ▸ vertApart)
    (vertApart.mono_left Qsub) (show Disjoint I P from Finset.sdiff_disjoint)
    (by rw [fullB,covered_branch]) (side_card ..) (child_even tree eB (side_card ..))
    (fun z hz => pool_even B e hz)]
  simp only [en,fullB,region_hole,portU_eq_tilePoly eB,portC_eq_tilePoly,Q,I,P,e,parent]


private abbrev allCorners : Finset SideIdx := Finset.univ
private abbrev vacantCorners := allCorners \ endPair 0

private theorem initial_table :
    localCensus allCorners = (1, 1) ∧
    localCensus (allCorners \ endPair 0) = (1, 0) ∧
    localCensus (allCorners \ endPair 2) = (0, 0) ∧
    localCensus (allCorners \ endPair 3) = (1, 0) ∧
    localCensus (allCorners \ endPair 4) = (0, 0) ∧
    localCensus ((allCorners \ endPair 0) \ endPair 2) = (1, 0) ∧
    localCensus ((allCorners \ endPair 0) \ endPair 3) = (0, 0) ∧
    localCensus ((allCorners \ endPair 0) \ endPair 4) = (1, 0) ∧
    localCensus ((allCorners \ endPair 4) \ endPair 2) = (0, 0) ∧
    localCensus (((allCorners \ endPair 0) \ endPair 4) \ endPair 2) = (1, 0) := by decide +kernel

theorem leaf_profile (a : Cell) (i : Fin 6) :
    portU {a} (side a i) = 1 ∧ portC {a} (side a i) = 1 + X := by
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_singleton_self a) i
  rw [hu,hc,slice_single]
  obtain ⟨full,vacant,_⟩ := initial_table
  simp [initial,full,vacant]

private theorem angular_table (k : SideIdx) (hk : k = 2 ∨ k = 4) (u c : ℕ[X]) :
    addPort k u c initial vacantCorners = u+c ∧
    addPort k u c initial allCorners = (1+X)*u := by
  obtain ⟨f,v,f2,_,f4,v2,_,v4,_,_⟩ := initial_table
  rcases hk with rfl|rfl
  · have hv : endPair 2 ⊆ vacantCorners := by decide
    simp [addPort,initial,hv,vacantCorners,f,v,f2,v2]
  · have hv : endPair 4 ⊆ vacantCorners := by decide
    simp [addPort,initial,hv,vacantCorners,f,v,f4,v4]

private theorem straight_table (u c : ℕ[X]) :
    addPort 3 u c initial vacantCorners = u ∧
    addPort 3 u c initial allCorners = c+(1+X)*u := by
  obtain ⟨f,v,_,f3,_,_,v3,_,_,_⟩ := initial_table
  have hv : endPair 3 ⊆ vacantCorners := by decide
  simp [addPort,initial,hv,vacantCorners,f,v,f3,v3,add_comm]

private theorem fork_table (u c v d : ℕ[X]) :
    addPort 4 v d (addPort 2 u c initial) vacantCorners = (u+c)*(v+d) ∧
    addPort 4 v d (addPort 2 u c initial) allCorners = (1+X)*(u*v) := by
  obtain ⟨f,z,f2,_,f4,z2,_,z4,f42,z42⟩ := initial_table
  have h4 : endPair 4 ⊆ vacantCorners := by decide
  have h2 : endPair 2 ⊆ vacantCorners := by decide
  have h24 : endPair 2 ⊆ vacantCorners \ endPair 4 := by decide
  have hF : endPair 2 ⊆ allCorners \ endPair 4 := by decide
  simp [addPort,initial,h4,h2,h24,hF,vacantCorners,f,z,f2,f4,z2,z4,f42,z42]
  constructor <;> ring

private theorem slice_one {a : Cell} {i k : SideIdx} {B : Finset Cell}
    (b : RootedBranch (a+dir (i+k)) (i+k+3) B) (tree : IsCatacondensedTree (insert a B))
    (nk : k ≠ 0) :
    slice (insert a B) a i = addPort k (portU B (side a (i+k))) (portC B (side a (i+k))) initial := by
  let av : (insert a B : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sub := Finset.subset_insert a B
  have intf := single_interface tree (a := av) b sub
  simpa only [Finset.singleton_union,slice_single] using attach_slice intf (b.catacondensed_of_subset tree sub) nk

theorem angular_profile {a : Cell} {i k : SideIdx} {B : Finset Cell}
    (hk : k = 2 ∨ k = 4) (b : RootedBranch (a+dir (i+k)) (i+k+3) B)
    (tree : IsCatacondensedTree (insert a B)) :
    portU (insert a B) (side a i) = portU B (side a (i+k)) + portC B (side a (i+k)) ∧
    portC (insert a B) (side a i) = (1+X)*portU B (side a (i+k)) := by
  have nk : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a B) i
  rw [hu,hc,slice_one b tree nk]
  exact angular_table k hk _ _

theorem straight_profile {a : Cell} {i : SideIdx} {B : Finset Cell}
    (b : RootedBranch (a+dir (i+3)) (i+3+3) B) (tree : IsCatacondensedTree (insert a B)) :
    portU (insert a B) (side a i) = portU B (side a (i+3)) ∧
    portC (insert a B) (side a i) = portC B (side a (i+3)) + (1+X)*portU B (side a (i+3)) := by
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a B) i
  rw [hu,hc,slice_one b tree (by decide)]
  exact straight_table _ _

theorem fork_profile {a : Cell} {i : SideIdx} {L R : Finset Cell}
    (l : RootedBranch (a+dir (i+2)) (i+2+3) L) (r : RootedBranch (a+dir (i+4)) (i+4+3) R)
    (tree : IsCatacondensedTree (insert a (L ∪ R))) :
    portU (insert a (L ∪ R)) (side a i) = (portU L (side a (i+2))+portC L (side a (i+2))) *
        (portU R (side a (i+4))+portC R (side a (i+4))) ∧
    portC (insert a (L ∪ R)) (side a i) = (1+X)*(portU L (side a (i+2))*portU R (side a (i+4))) := by
  let av : (insert a (L ∪ R) : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have al : insert a L ⊆ insert a (L ∪ R) := Finset.insert_subset_insert _ Finset.subset_union_left
  have nk : i+2 ≠ i+4 := (by decide : ∀ i : SideIdx, i+2 ≠ i+4) i
  have intf := fork_interface tree (a := av) nk l r sl sr
  have first := slice_one l ((RootedBranch.left l).catacondensed_of_subset tree al) (by decide)
  have second := attach_slice intf (r.catacondensed_of_subset tree sr) (by decide : (4 : SideIdx) ≠ 0)
  obtain ⟨hu,hc⟩ := port_slice (Finset.mem_insert_self a (L ∪ R)) i
  rw [Finset.insert_union] at second
  rw [hu,hc,second,first]
  exact fork_table _ _ _ _

theorem branch_insert_card {a : Cell} {j : Fin 6} {B : Finset Cell}
    (b : RootedBranch (a+dir j) (j+3) B) (tree : IsCatacondensedTree (insert a B)) :
    (insert a B).card = B.card + 1 := by
  let av : (insert a B : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  exact Finset.card_insert_of_notMem (child_only tree (a := av) b (Finset.subset_insert a B)).1

theorem branch_fork_card {a : Cell} {i : Fin 6} {L R : Finset Cell}
    (l : RootedBranch (a+dir (i+2)) (i+2+3) L) (r : RootedBranch (a+dir (i+4)) (i+4+3) R)
    (tree : IsCatacondensedTree (insert a (L ∪ R))) :
    (insert a (L ∪ R)).card = L.card + R.card + 1 := by
  let av : (insert a (L ∪ R) : Finset Cell) := ⟨a,Finset.mem_insert_self ..⟩
  have sl : L ⊆ insert a (L ∪ R) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have sr : R ⊆ insert a (L ∪ R) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hl := (child_only tree (a := av) l sl).1
  have hr := (child_only tree (a := av) r sr).1
  have dis := legs_disjoint tree (a := av) ((by decide : ∀ i : Fin 6, i+2 ≠ i+4) i) l r sl sr
  rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_union.mp h).elim hl hr), Finset.card_union_of_disjoint dis]

/-- Extend through the outgoing side repeatedly, preserving the outgoing orientation. -/
def straightRun (a : Cell) (i : Fin 6) (H : Finset Cell) : ℕ → Cell × Finset Cell
  | 0 => (a,H)
  | n+1 =>
    let (c,B) := straightRun a i H n
    (c+dir i,insert (c+dir i) B)

private theorem run_branch {a i H} (b : RootedBranch a i H) (n : ℕ) :
    RootedBranch (straightRun a i H n).1 i (straightRun a i H n).2 := by
  induction n with
  | zero => exact b
  | succ n ih =>
    apply RootedBranch.straight
    simpa only [straightRun,reverse_dir,show i+3+3 = i from (by decide : ∀ i : Fin 6, i+3+3 = i) i] using ih

theorem straight_run_profile {a i H} (b : RootedBranch a i H) (n : ℕ)
    (tree : IsCatacondensedTree (straightRun a i H n).2) :
    portU (straightRun a i H n).2 (side (straightRun a i H n).1 i) = portU H (side a i) ∧
    portC (straightRun a i H n).2 (side (straightRun a i H n).1 i) =
      portC H (side a i) + (n : ℕ[X])*(1+X)*portU H (side a i) := by
  induction n with
  | zero => simp [straightRun]
  | succ n ih =>
    let c := (straightRun a i H n).1
    let B := (straightRun a i H n).2
    have cur : RootedBranch c i B := run_branch b n
    have old := ih (cur.catacondensed_of_subset tree (Finset.subset_insert (c+dir i) B))
    have move : RootedBranch (c+dir i+dir (i+3)) (i+3+3) B := by
      simpa only [reverse_dir,show i+3+3 = i from (by decide : ∀ i : Fin 6, i+3+3 = i) i] using cur
    have step := straight_profile move tree
    simp only [side_add_opposite] at step
    change portU (insert (c+dir i) B) (side (c+dir i) i) = _ ∧
      portC (insert (c+dir i) B) (side (c+dir i) i) = _
    rw [step.1,step.2]
    change portU B (side c i) = _ ∧ portC B (side c i) = _ at old
    rw [old.1,old.2,Nat.cast_succ]
    exact ⟨rfl,by ring⟩

end ZZBlockGraph
