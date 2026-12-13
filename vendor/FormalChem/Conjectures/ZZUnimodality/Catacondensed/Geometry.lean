import Conjectures.ZZUnimodality.Catacondensed.Exposed
import Conjectures.ZZUnimodality.Catacondensed.Price

namespace ZZCatacondensedUnimod
open ZZBlockGraph Finset Function
open scoped Classical SimpleGraph
noncomputable section
local instance (priority := 2000) {α : Type*} : DecidableEq (Option α) := Classical.decEq _
local instance (priority := 2000) {α β : Type*} : DecidableEq (Sum α β) := Classical.decEq _

def fullCost (s : BranchShape) := minCost s.graph univ
def awayCost (s : BranchShape) := minCost s.graph (univ \ s.exposed)
def grow (s : BranchShape) : ℕ → BranchShape
  | 0 => s
  | n+1 => .straight (grow s n)

theorem grow_eq_iterate (s : BranchShape) (n : ℕ) : grow s n = BranchShape.straight^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow,Function.iterate_succ_apply',ih]

private def liftNode (s : BranchShape) : (n : ℕ) → s.Node ↪ (grow s n).Node
  | 0 => Embedding.refl _
  | n+1 => (liftNode s n).trans Embedding.some

private def fresh (s : BranchShape) : (n : ℕ) → Finset (grow s n).Node
  | 0 => ∅
  | n+1 => insertNone (fresh s n)

private theorem insertNone_union_image {V W : Type*} (A : Finset W) (C : Finset V) (e : V ↪ W) :
    insertNone (A ∪ C.map e) = insertNone A ∪ C.map (e.trans Embedding.some) := by
  ext (_|x) <;> simp [Finset.mem_map]

private theorem grow_sets (s : BranchShape) (L : ℕ) :
    let e := liftNode s L
    let f := fresh s L
    let n := grow s L
    (∀ x y, n.graph.Adj (e x) (e y) ↔ s.graph.Adj x y) ∧
    f.card = L ∧ Disjoint f (univ.map e) ∧
    n.exposed = f ∪ s.exposed.map e ∧ (univ : Finset n.Node) = f ∪ univ.map e := by
  induction L with
  | zero =>
    refine ⟨fun _ _ => Iff.rfl,rfl,Finset.disjoint_empty_left _,?_,?_⟩
    · change s.exposed = ∅ ∪ s.exposed.map (Embedding.refl _)
      rw [map_refl,empty_union]
    · change (univ : Finset s.Node) = ∅ ∪ univ.map (Embedding.refl _)
      rw [map_refl,empty_union]
  | succ L ih =>
    dsimp only at ih ⊢
    obtain ⟨edge,card,dis,ex,all⟩ := ih
    refine ⟨edge,(card_insertNone _).trans (congrArg (·+1) card),?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hm
      obtain ⟨v,_,rfl⟩ := mem_map.mp hm
      exact disjoint_left.mp dis (some_mem_insertNone.mp hx) (mem_map_of_mem _ (mem_univ v))
    · change insertNone (grow s L).exposed =
        insertNone (fresh s L) ∪ s.exposed.map ((liftNode s L).trans Embedding.some)
      rw [ex,insertNone_union_image]
    · change (univ : Finset (Option (grow s L).Node)) =
        insertNone (fresh s L) ∪ univ.map ((liftNode s L).trans Embedding.some)
      rw [← insertNone_union_image,← all]
      ext (_|x) <;> simp

theorem grow_costs (s : BranchShape) (L : ℕ) :
    (grow s L).exposed.card = s.exposed.card+L ∧ awayCost (grow s L) = awayCost s ∧
    fullCost (grow s L) ≤ weight (s.exposed.card+L)+awayCost s ∧
    fullCost (grow s L) ≤ weight L+fullCost s := by
  obtain ⟨edge,card,dis,ex,all⟩ := grow_sets s L
  let e := liftNode s L
  let n := grow s L
  have out : (univ \ n.exposed) = (univ \ s.exposed).map e := by
    ext x
    rw [all,ex,Finset.map_sdiff]
    simp only [mem_sdiff,mem_union]
    constructor
    · tauto
    · rintro ⟨h₁,h₂⟩
      exact ⟨Or.inr h₁,fun h => h.elim (fun hf => disjoint_left.mp dis hf h₁) h₂⟩
  have ca : n.exposed.card = s.exposed.card+L := by
    rw [ex,card_union_of_disjoint (dis.mono_right (map_subset_map.mpr (subset_univ _))),card_map,card]
    exact Nat.add_comm ..
  have away : awayCost n = awayCost s := by
    unfold awayCost; rw [out]; exact minCost_map _ edge _
  refine ⟨ca,away,?_,?_⟩
  · have d : Disjoint n.exposed (univ \ n.exposed) := disjoint_sdiff
    have u : n.exposed ∪ (univ \ n.exposed) = univ := by ext; simp
    have bound := (minCost_union_le n.graph d).trans (add_le_add_left (minCost_clique_le n.exposed_isClique) _)
    rw [u,ca] at bound
    exact bound.trans_eq (congrArg (_+·) away)
  · have cl := n.exposed_isClique.subset (show (↑(fresh s L):Set n.Node) ⊆ n.exposed from ex ▸ subset_union_left)
    have bound := (minCost_union_le n.graph dis).trans (add_le_add (minCost_clique_le cl)
      (minCost_map_le e (fun h => (edge ..).mpr h) univ))
    rw [← all,card] at bound
    exact bound

private theorem option_away {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    minCost (joinMarked G D) (univ \ {none}) = minCost G univ := by
  have eq : (univ \ {none} : Finset (Option V)) = univ.map Embedding.some := by ext (_|x) <;> simp
  rw [eq]
  exact minCost_map _ (fun _ _ => Iff.rfl) _

private theorem option_merge {V : Type*} [Fintype V] (G : SimpleGraph V) {D C : Finset V}
    (cl : G.IsClique ↑C) (sub : C ⊆ D) :
    minCost (joinMarked G D) univ ≤ weight (C.card+1)+minCost G (univ \ C) := by
  let rest := (univ \ C).map Embedding.some
  have cc : (joinMarked G D).IsClique ↑(insertNone C) := by
    rintro (_|x) hx (_|y) hy ne
    · exact (ne rfl).elim
    · exact sub (some_mem_insertNone.mp hy)
    · exact sub (some_mem_insertNone.mp hx)
    · exact cl (some_mem_insertNone.mp hx) (some_mem_insertNone.mp hy) (fun e => ne (congrArg some e))
  have dis : Disjoint (insertNone C) rest := by
    apply disjoint_left.mpr; rintro (_|x) hx hr <;> simp_all [rest]
  have all : insertNone C ∪ rest = univ := by ext (_|x) <;> simp [rest]; tauto
  have bound := (minCost_union_le (joinMarked G D) dis).trans (add_le_add (minCost_clique_le cc)
    (minCost_map_le (G := G) Embedding.some (fun h => h) (univ \ C)))
  simpa only [all,card_insertNone] using bound

private theorem sum_cost {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (K : SimpleGraph W) (A : Finset V) (B : Finset W) :
    minCost (G ⊕g K) (A.disjSum B) = minCost G A + minCost K B := by
  have split : A.disjSum B = A.map Embedding.inl ∪ B.map Embedding.inr := by ext (_|_) <;> simp
  rw [split,minCost_separated _ (disjoint_map_inl_map_inr ..)]
  · congr 1
    · exact minCost_map _ (fun _ _ => by simp) _
    · exact minCost_map _ (fun _ _ => by simp) _
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    simp

theorem leaf_away_cost : awayCost .leaf = 0 := by
  have zero : minCost BranchShape.leaf.graph ∅ = 0 := by
    obtain ⟨ds,h,eq⟩ := minCost_attained BranchShape.leaf.graph ∅
    rw [← eq,price_finset h]
    apply Finset.sum_eq_zero; intro C hc
    have em : C = ∅ := Finset.subset_empty.mp (part_subset h (List.mem_toFinset.mp hc))
    simp [em,weight]
  apply Eq.trans _ zero
  unfold awayCost
  congr 1
  ext ⟨⟩; simp [BranchShape.exposed]

theorem unary_costs (s : BranchShape) :
    awayCost (.angular s) = fullCost s ∧
    fullCost (.angular s) ≤ weight (s.exposed.card+1)+awayCost s :=
  ⟨option_away s.graph s.exposed,option_merge s.graph s.exposed_isClique Subset.rfl⟩

theorem binary_costs (s r : BranchShape) :
    awayCost (.fork s r) = fullCost s+fullCost r ∧
    fullCost (.fork s r) ≤ weight (s.exposed.card+1)+awayCost s+fullCost r ∧
    fullCost (.fork s r) ≤ weight (r.exposed.card+1)+fullCost s+awayCost r := by
  let G := s.graph ⊕g r.graph
  let D := s.exposed.disjSum r.exposed
  have all : (univ:Finset (s.Node ⊕ r.Node)) = univ.disjSum univ := by ext (_|_) <;> simp
  refine ⟨(option_away G D).trans (all ▸ sum_cost s.graph r.graph univ univ),?_,?_⟩
  · let C := s.exposed.map (Embedding.inl : s.Node ↪ s.Node ⊕ r.Node)
    have cl : G.IsClique ↑C := by
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact (show G.Adj (.inl u) (.inl v) from by simpa [G] using s.exposed_isClique hu hv (fun e => ne (congrArg Sum.inl e)))
    have sub : C ⊆ D := by intro x hx; obtain ⟨u,hu,rfl⟩ := mem_map.mp hx; exact inl_mem_disjSum.mpr hu
    have comp : univ \ C = (univ \ s.exposed).disjSum univ := by ext (_|_) <;> simp [C]
    have bound := option_merge G cl sub
    rw [comp,sum_cost] at bound
    simpa [G,D,C,BranchShape.graph,fullCost,awayCost,add_assoc] using bound
  · let C := r.exposed.map (Embedding.inr : r.Node ↪ s.Node ⊕ r.Node)
    have cl : G.IsClique ↑C := by
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact (show G.Adj (.inr u) (.inr v) from by simpa [G] using r.exposed_isClique hu hv (fun e => ne (congrArg Sum.inr e)))
    have sub : C ⊆ D := by intro x hx; obtain ⟨u,hu,rfl⟩ := mem_map.mp hx; exact inr_mem_disjSum.mpr hu
    have comp : univ \ C = univ.disjSum (univ \ r.exposed) := by ext (_|_) <;> simp [C]
    have bound := option_merge G cl sub
    rw [comp,sum_cost] at bound
    simpa [G,D,C,BranchShape.graph,fullCost,awayCost,add_assoc] using bound

end
end ZZCatacondensedUnimod
