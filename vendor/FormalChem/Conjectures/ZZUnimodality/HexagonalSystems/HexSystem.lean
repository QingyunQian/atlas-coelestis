import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

namespace ZZUnimodality
open Polynomial

abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ
abbrev Edge := Sym2 Vertex

def dir : Fin 6 → Cell := ![(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]

def hexDirs : List Cell := List.ofFn dir

def corner (c : Cell) (i : Fin 6) : Vertex :=
  (c.1 - c.2 + (dir i).1, c.1 + 2*c.2 + (dir i).2)

def side (c : Cell) (i : Fin 6) : Edge := s(corner c i, corner c (i+1))

def faceVerts (c : Cell) : Finset Vertex := Finset.univ.image (corner c)
def faceEdges (c : Cell) : Finset Edge := Finset.univ.image (side c)

def verts (H : Finset Cell) : Finset Vertex := H.biUnion faceVerts
def edges (H : Finset Cell) : Finset Edge := H.biUnion faceEdges

def Adj (a b : Cell) : Prop := ∃ i : Fin 6, b = a + dir i

theorem adj_symm {a b : Cell} (h : Adj a b) : Adj b a := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨i+3, ?_⟩
  have h : dir i + dir (i+3) = 0 := by fin_cases i <;> decide
  rw [add_assoc, h, add_zero]

theorem adj_irrefl (a : Cell) : ¬ Adj a a := by
  rintro ⟨i, he⟩
  have h : dir i = 0 := add_left_cancel (he.symm.trans (add_zero a).symm)
  fin_cases i <;> revert h <;> decide

def dualGraph (H : Finset Cell) : SimpleGraph H where
  Adj a b := Adj a.val b.val
  symm := ⟨fun _ _ => adj_symm⟩
  loopless := ⟨fun a => adj_irrefl a⟩

/-- A nonempty hexagonal system with connected dual graph and no holes.
For a connected union of cells, the Euler characteristic condition
`|V| + |H| = |E| + 1` rules out bounded complementary regions.
Distinct cells meeting at a vertex share an edge by `adj_of_common_vertex`
and `adj_shared_edges`, so the lattice also excludes vertex-only pinch points. -/
def IsBenzenoid (H : Finset Cell) : Prop :=
  H.Nonempty ∧ (dualGraph H).Connected ∧ (verts H).card + H.card = (edges H).card + 1

/-- The six neighbors of the missing central cell. -/
def sixCoronoid : Finset Cell := {(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)}

theorem not_isBenzenoid_sixCoronoid : ¬ IsBenzenoid sixCoronoid := by
  intro h
  have counts : (verts sixCoronoid).card = 24 ∧ sixCoronoid.card = 6 ∧
      (edges sixCoronoid).card = 30 := by decide +kernel
  have := h.2.2
  omega

/-- Grow a dual tree by attaching each new face along exactly one shared edge. -/
inductive IsCatacondensedTree : Finset Cell → Prop
  | single (a : Cell) : IsCatacondensedTree {a}
  | attach {H : Finset Cell} (tree : IsCatacondensedTree H) (b : Cell) (fresh : b ∉ H)
      (one : ∃! a, a ∈ H ∧ Adj b a) : IsCatacondensedTree (insert b H)

private def translate (a : Cell) : Vertex ↪ Vertex where
  toFun v := (a.1 - a.2, a.1 + 2*a.2) + v
  inj' := fun _ _ h => add_left_cancel h

private theorem corner_add (a b : Cell) (i : Fin 6) :
    corner (a+b) i = translate a (corner b i) := by
  change corner (a+b) i = (a.1-a.2, a.1+2*a.2) + corner b i
  ext <;> simp [corner] <;> ring

private theorem faceVerts_add (a b : Cell) :
    faceVerts (a+b) = (faceVerts b).map (translate a) := by
  simp [faceVerts, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  congr 1
  funext i
  exact corner_add a b i

private theorem faceEdges_add (a b : Cell) :
    faceEdges (a+b) = (faceEdges b).map (translate a).sym2Map := by
  simp [faceEdges, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  congr 1
  funext i
  simp [side, corner_add]

theorem faceVerts_card (a : Cell) : (faceVerts a).card = 6 := by
  rw [← add_zero a, faceVerts_add, Finset.card_map]
  decide

theorem faceEdges_card (a : Cell) : (faceEdges a).card = 6 := by
  rw [← add_zero a, faceEdges_add, Finset.card_map]
  decide

theorem adj_shared_verts {a b : Cell} (h : Adj a b) :
    (faceVerts a ∩ faceVerts b).card = 2 := by
  obtain ⟨i, rfl⟩ := h
  nth_rw 1 [← add_zero a]
  rw [faceVerts_add, faceVerts_add, ← Finset.map_inter, Finset.card_map]
  fin_cases i <;> decide

theorem adj_shared_edges {a b : Cell} (h : Adj a b) :
    (faceEdges a ∩ faceEdges b).card = 1 := by
  obtain ⟨i, rfl⟩ := h
  nth_rw 1 [← add_zero a]
  rw [faceEdges_add, faceEdges_add, ← Finset.map_inter, Finset.card_map]
  fin_cases i <;> decide

theorem side_add_opposite (a : Cell) (i : Fin 6) :
    side (a+dir i) (i+3) = side a i := by
  have e : side (dir i) (i+3) = side 0 i := by fin_cases i <;> decide
  apply_fun Sym2.map (translate a) at e
  change s(translate a (corner (dir i) (i+3)), translate a (corner (dir i) (i+3+1))) =
    s(translate a (corner 0 i), translate a (corner 0 (i+1))) at e
  simpa only [side, ← corner_add, add_zero] using e

theorem shared_vertices_side (a : Cell) (i : Fin 6) :
    faceVerts a ∩ faceVerts (a+dir i) = (side a i).toFinset := by
  have e : faceVerts 0 ∩ faceVerts (dir i) = (side 0 i).toFinset := by fin_cases i <;> decide
  nth_rw 1 [← add_zero a]
  rw [faceVerts_add,faceVerts_add,← Finset.map_inter,e]
  simp only [side,Sym2.toFinset_mk_eq,Finset.map_insert,Finset.map_singleton,
    ← corner_add,add_zero]

theorem corner_injective (a : Cell) : Function.Injective (corner a) := by
  have h : ∀ i j : Fin 6, corner 0 i = corner 0 j → i = j := by decide
  intro i j he
  nth_rw 1 [← add_zero a] at he
  nth_rw 2 [← add_zero a] at he
  rw [corner_add,corner_add] at he
  exact h _ _ ((translate a).injective he)

theorem side_injective (a : Cell) : Function.Injective (side a) := by
  intro i j he
  have e := Sym2.eq_iff.mp he
  change (_ ∧ _) ∨ (_ ∧ _) at e
  rcases e with ⟨h,_⟩ | ⟨h,k⟩
  · exact corner_injective a h
  · have h := corner_injective a h
    have k := corner_injective a k
    have no : ∀ i j : Fin 6, i = j+1 → i+1 = j → False := by decide
    exact (no i j h k).elim

theorem dir_injective : Function.Injective dir := by
  change ∀ ⦃i j : Fin 6⦄, dir i = dir j → i = j
  decide

theorem adj_iff_bounds {a b : Cell} : Adj a b ↔
    a ≠ b ∧
    -1 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 1 ∧ -1 ≤ b.2-a.2 ∧ b.2-a.2 ≤ 1 ∧
    -1 ≤ b.1+b.2-a.1-a.2 ∧ b.1+b.2-a.1-a.2 ≤ 1 := by
  obtain ⟨p,q⟩ := a
  obtain ⟨r,s⟩ := b
  constructor
  · rintro ⟨i, h⟩
    fin_cases i <;> simp [dir, Prod.ext_iff] at h ⊢ <;> omega
  · intro h
    simp only [ne_eq, Prod.mk.injEq] at h
    simp only [Adj, Fin.exists_fin_succ, Fin.exists_fin_zero,
      dir, Matrix.cons_val_zero, Matrix.cons_val_succ, Prod.ext_iff]
    norm_num at *
    omega

private theorem dir_bounds (i : Fin 6) :
    -1 ≤ (dir i).1 ∧ (dir i).1 ≤ 1 ∧ -1 ≤ (dir i).2 ∧ (dir i).2 ≤ 1 ∧
    -1 ≤ (dir i).1 + (dir i).2 ∧ (dir i).1 + (dir i).2 ≤ 1 := by
  fin_cases i <;> decide

theorem adj_of_common_vertex {a b : Cell} (hab : a ≠ b) {v : Vertex}
    (ha : v ∈ faceVerts a) (hb : v ∈ faceVerts b) : Adj a b := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hb
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [corner] at hx hy
  have hi := dir_bounds i
  have hj := dir_bounds j
  exact adj_iff_bounds.mpr ⟨hab, by omega⟩

theorem endpoints_subset {a : Cell} {e : Edge} (he : e ∈ faceEdges a) :
    e.toFinset ⊆ faceVerts a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  intro v hv
  rcases (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)) with rfl | rfl <;>
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

private theorem unique_inter {α : Type*} [DecidableEq α] (tiles : Cell → Finset α)
    (touch : ∀ {a b v}, a ≠ b → v ∈ tiles a → v ∈ tiles b → Adj a b)
    {H : Finset Cell} {a b : Cell} (fresh : b ∉ H) (ha : a ∈ H)
    (one : ∀ c, c ∈ H ∧ Adj b c → c = a) :
    tiles b ∩ H.biUnion tiles = tiles b ∩ tiles a := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hb, c, hc, hv⟩
    have he := one c ⟨hc, touch (fun e => fresh (e ▸ hc)) hb hv⟩
    exact ⟨hb, he ▸ hv⟩
  · rintro ⟨hb, hv⟩
    exact ⟨hb, a, ha, hv⟩

private theorem adj_of_common_edge {a b : Cell} (hab : a ≠ b) {e : Edge}
    (ha : e ∈ faceEdges a) (hb : e ∈ faceEdges b) : Adj a b := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx : x ∈ s(x,y).toFinset := by simp
    exact adj_of_common_vertex hab (endpoints_subset ha hx) (endpoints_subset hb hx)

theorem IsCatacondensedTree.counts {H : Finset Cell} (h : IsCatacondensedTree H) :
    (verts H).card = 4*H.card+2 ∧ (edges H).card = 5*H.card+1 := by
  induction h with
  | single a => simp [verts, edges, faceVerts_card, faceEdges_card]
  | @attach H tree b fresh one ih =>
    obtain ⟨a, ⟨ha, adj⟩, only⟩ := one
    have hv := Finset.card_union_add_card_inter (faceVerts b) (verts H)
    have he := Finset.card_union_add_card_inter (faceEdges b) (edges H)
    rw [verts, unique_inter faceVerts (fun ne => adj_of_common_vertex ne) fresh ha only,
      adj_shared_verts adj, faceVerts_card] at hv
    rw [edges, unique_inter faceEdges (fun ne => adj_of_common_edge ne) fresh ha only,
      adj_shared_edges adj, faceEdges_card] at he
    simp only [verts, edges, Finset.biUnion_insert, Finset.card_insert_of_notMem fresh] at *
    omega

theorem IsCatacondensedTree.connected {H : Finset Cell} (h : IsCatacondensedTree H) :
    (dualGraph H).Connected := by
  induction h with
  | single a => exact ⟨fun u v => by have e : u = v := Subsingleton.elim ..; rw [e]⟩
  | @attach H tree b fresh one ih =>
    obtain ⟨a, ⟨ha, hadj⟩, _⟩ := one
    let f : dualGraph H →g dualGraph (insert b H) :=
      ⟨fun u => ⟨u.val, Finset.mem_insert_of_mem u.property⟩, fun h => h⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨f ⟨a,ha⟩, ?_⟩
    rintro ⟨x,hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact SimpleGraph.Adj.reachable (G := dualGraph _) (adj_symm hadj)
    · exact (ih ⟨a,ha⟩ ⟨x,hx'⟩).map f

/-- A nonempty vertex subset in a tree has a vertex with at most one neighbor inside it. -/
theorem IsCatacondensedTree.no_two_neighbors {H : Finset Cell} (t : IsCatacondensedTree H)
    (B : Set Cell) (sub : ∀ c ∈ B, c ∈ H)
    (two : ∀ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ Adj a b ∧ Adj a c) :
    ∀ a, a ∉ B := by
  induction t with
  | single a =>
    intro b hb
    obtain ⟨c,hc,d,hd,hcd,_⟩ := two b hb
    exact hcd ((Finset.mem_singleton.mp (sub c hc)).trans (Finset.mem_singleton.mp (sub d hd)).symm)
  | @attach H t b fresh one ih =>
    have hb : b ∉ B := by
      intro h
      obtain ⟨c,hc,d,hd,hcd,ac,ad⟩ := two b h
      have old {c} (hc : c ∈ B) (hadj : Adj b c) : c ∈ H :=
        (Finset.mem_insert.mp (sub _ hc)).resolve_left (fun e => adj_irrefl b (e ▸ hadj))
      exact hcd (one.unique ⟨old hc ac,ac⟩ ⟨old hd ad,ad⟩)
    exact ih (fun c hc => (Finset.mem_insert.mp (sub c hc)).resolve_left (fun e => hb (e ▸ hc)))

theorem IsCatacondensedTree.dual_isTree {H : Finset Cell} (t : IsCatacondensedTree H) :
    (dualGraph H).IsTree := by
  classical
  refine ⟨t.connected,?_⟩
  intro u walk cycle
  let B : Set Cell := {a | ∃ x : H, x.val = a ∧ x ∈ walk.support}
  have sub : ∀ a ∈ B, a ∈ H := by
    rintro a ⟨x,rfl,_⟩
    exact x.property
  apply (t.no_two_neighbors B sub _ u.val) ⟨u,rfl,walk.start_mem_support⟩
  rintro a ⟨x,rfl,hx⟩
  have hn := cycle.ncard_neighborSet_toSubgraph_eq_two hx
  obtain ⟨b,hb,c,hc,ne⟩ := (Set.one_lt_ncard_iff_nontrivial.mp (show
    1 < (walk.toSubgraph.neighborSet x).ncard by omega))
  have adjb : walk.toSubgraph.Adj x b := hb
  have adjc : walk.toSubgraph.Adj x c := hc
  exact ⟨b.val,⟨b,rfl,walk.mem_verts_toSubgraph.mp adjb.snd_mem⟩,
    c.val,⟨c,rfl,walk.mem_verts_toSubgraph.mp adjc.snd_mem⟩,
    fun e => ne (Subtype.ext e),adjb.adj_sub,adjc.adj_sub⟩

theorem catacondensedTree_iff_dual_isTree {H : Finset Cell} :
    IsCatacondensedTree H ↔ (dualGraph H).IsTree := by
  classical
  refine ⟨IsCatacondensedTree.dual_isTree,?_⟩
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro tree
    rcases subsingleton_or_nontrivial H with sing | nontriv
    · obtain ⟨a⟩ := tree.connected.nonempty
      have eq : H = {a.val} := by
        ext b
        refine ⟨fun hb => Finset.mem_singleton.mpr (congrArg Subtype.val (sing.elim ⟨b,hb⟩ a)),?_⟩
        intro hb; simpa only [Finset.mem_singleton.mp hb] using a.property
      rw [eq]; exact .single _
    · let := nontriv
      obtain ⟨v,hdeg⟩ := tree.exists_vert_degree_one_of_nontrivial
      let T : Set H := {v}ᶜ
      let iso : dualGraph (H.erase v.val) ≃g (dualGraph H).induce T :=
        { toFun := fun a => ⟨⟨a.val,Finset.mem_of_mem_erase a.property⟩,
            fun e => Finset.ne_of_mem_erase a.property (congrArg Subtype.val e)⟩
          invFun := fun a => ⟨a.val.val,Finset.mem_erase.mpr ⟨fun e => a.property (Subtype.ext e),a.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have old := ih _ (Finset.erase_ssubset v.property) (iso.isTree_iff.mpr
        ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hdeg,tree.isAcyclic.induce T⟩)
      obtain ⟨b,adj,only⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have fresh : v.val ∉ H.erase v.val := by simp
      have one : ∃! b, b ∈ H.erase v.val ∧ Adj v.val b := by
        refine ⟨b.val,⟨Finset.mem_erase.mpr ⟨fun e => adj.ne (Subtype.ext e.symm),b.property⟩,adj⟩,?_⟩
        rintro c ⟨hc,ac⟩
        exact congrArg Subtype.val (only ⟨c,Finset.mem_of_mem_erase hc⟩ ac)
      simpa only [Finset.insert_erase v.property] using old.attach v.val fresh one

theorem IsCatacondensedTree.no_three_at_vertex {H : Finset Cell} (t : IsCatacondensedTree H)
    {a b c : Cell} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) {v : Vertex}
    (va : v ∈ faceVerts a) (vb : v ∈ faceVerts b) : v ∉ faceVerts c := by
  intro vc
  let B : Set Cell := {x | x = a ∨ x = b ∨ x = c}
  have hab := adj_of_common_vertex ab va vb
  have hbc := adj_of_common_vertex bc vb vc
  have hca := adj_of_common_vertex ca vc va
  have sub : ∀ x ∈ B, x ∈ H := by
    rintro x (rfl | rfl | rfl) <;> assumption
  apply t.no_two_neighbors B sub _ a (Or.inl rfl)
  rintro x (rfl | rfl | rfl)
  · exact ⟨b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),bc,hab,adj_symm hca⟩
  · exact ⟨c,Or.inr (Or.inr rfl),a,Or.inl rfl,ca,hbc,adj_symm hab⟩
  · exact ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),ab,hca,adj_symm hbc⟩

theorem IsCatacondensedTree.isBenzenoid {H : Finset Cell} (h : IsCatacondensedTree H) :
    IsBenzenoid H := by
  obtain ⟨v⟩ := h.connected.nonempty
  have counts := h.counts
  exact ⟨⟨v, v.property⟩, h.connected, by omega⟩

def IsClarCover (H S : Finset Cell) (M : Finset Edge) : Prop :=
  S ⊆ H ∧ M ⊆ edges H ∧
  (S : Set Cell).Pairwise (fun a b => Disjoint (faceVerts a) (faceVerts b)) ∧
  (M : Set Edge).Pairwise (fun a b => Disjoint a.toFinset b.toFinset) ∧
  Disjoint (verts S) (M.biUnion Sym2.toFinset) ∧
  verts S ∪ M.biUnion Sym2.toFinset = verts H

noncomputable def clarCovers (H : Finset Cell) : Finset (Finset Cell × Finset Edge) := by
  classical
  exact (H.powerset ×ˢ (edges H).powerset).filter (fun p => IsClarCover H p.1 p.2)

@[simp] theorem mem_clarCovers {H S : Finset Cell} {M : Finset Edge} :
    (S,M) ∈ clarCovers H ↔ IsClarCover H S M := by
  classical
  simp only [clarCovers, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

noncomputable def zzPoly (H : Finset Cell) : ℕ[X] :=
  ∑ p ∈ clarCovers H, X ^ p.1.card

theorem zzPoly_coeff (H : Finset Cell) (k : ℕ) :
    (zzPoly H).coeff k = ((clarCovers H).filter (fun p => p.1.card = k)).card := by
  classical
  simp [zzPoly, coeff_X_pow, Finset.sum_boole, eq_comm]

def IsKekulean (H : Finset Cell) : Prop := 0 < (zzPoly H).coeff 0

theorem zzPoly_benzene : zzPoly {(0,0)} = 2 + Polynomial.X := by
  let c : Cell := (0,0)
  let even : Finset Edge := {side c 0, side c 2, side c 4}
  let odd : Finset Edge := {side c 1, side c 3, side c 5}
  let coverDec (p : Finset Cell × Finset Edge) : Decidable (IsClarCover {c} p.1 p.2) := by
    unfold IsClarCover Set.Pairwise
    simp only [Finset.mem_coe]
    infer_instance
  have covers : clarCovers {c} = {(∅, even), (∅, odd), ({c}, ∅)} := by
    trans (({c} : Finset Cell).powerset ×ˢ (edges {c}).powerset).filter
      (fun p => IsClarCover {c} p.1 p.2)
    · exact Finset.filter_congr_decidable _ _ _
    · decide +kernel
  change zzPoly {c} = _
  rw [zzPoly, covers]
  have ne : even ≠ odd := by decide
  simp [ne]
  ring

end ZZUnimodality
