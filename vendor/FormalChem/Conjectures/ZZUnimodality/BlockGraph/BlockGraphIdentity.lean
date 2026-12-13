import Conjectures.ZZUnimodality.BlockGraph.BlockDecomposition
import Conjectures.ZZUnimodality.BlockGraph.CatacondensedGrammar
import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum

namespace ZZBlockGraph
open Polynomial ZZUnimodality
open scoped SimpleGraph

/-- Sum over independent sets of G avoiding the forbidden vertices. -/
noncomputable def avoiding {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (q : ℕ[X]) : ℕ[X] := by
  classical exact ∑ s : Finset V, if G.IsIndepSet s ∧ Disjoint s D then q^s.card else 0

theorem avoiding_eq_indepPoly_comp {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ[X]) :
    avoiding G ∅ q = (indepPoly G).comp q := by
  classical
  unfold indepPoly
  rw [sum_comp]
  simp [avoiding, independentSets, Finset.sum_filter, SimpleGraph.IsIndepSet]

private theorem indep_disjSum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G ⊕g H).IsIndepSet (s.disjSum t) ↔ G.IsIndepSet s ∧ H.IsIndepSet t := by
  constructor
  · intro hp
    exact ⟨fun x hx y hy hn => fun h => hp (Finset.inl_mem_disjSum.mpr hx)
      (Finset.inl_mem_disjSum.mpr hy) (fun e => hn (Sum.inl.inj e)) (by simpa using h),
      fun x hx y hy hn => fun h => hp (Finset.inr_mem_disjSum.mpr hx)
      (Finset.inr_mem_disjSum.mpr hy) (fun e => hn (Sum.inr.inj e)) (by simpa using h)⟩
  · rintro ⟨hs,ht⟩ (x|x) hx (y|y) hy hn <;>
      simp_all [SimpleGraph.IsIndepSet, Set.Pairwise]

private theorem sum_disjoint_sets {V W : Type*} [Fintype V] [Fintype W]
    (f : Finset (V ⊕ W) → ℕ[X]) : (∑ u, f u) = ∑ s : Finset V, ∑ t : Finset W, f (s.disjSum t) := by
  classical
  calc
    _ = ∑ p : Finset V × Finset W, f (p.1.disjSum p.2) :=
      ((Finset.sumEquiv (α := V) (β := W)).symm.toEquiv.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _


theorem avoiding_disjSum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V) (E : Finset W) (q : ℕ[X]) :
    avoiding (G ⊕g H) (D.disjSum E) q = avoiding G D q * avoiding H E q := by
  classical
  unfold avoiding
  rw [sum_disjoint_sets]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [indep_disjSum, Finset.card_disjSum, pow_add]
  have hd : Disjoint (s.disjSum t) (D.disjSum E) ↔ Disjoint s D ∧ Disjoint t E := by
    simp only [Finset.disjoint_left, Sum.forall, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  simp only [hd, ite_zero_mul_ite_zero, and_and_and_comm]

/-- Add a new vertex joined precisely to the marked vertices. -/
def joinMarked {V : Type*} (G : SimpleGraph V) (D : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v | some v, none => v ∈ D
    | some v, some w => G.Adj v w
  symm := ⟨by rintro (_|v) (_|w) h <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by rintro (_|v) <;> first | exact id | exact G.loopless.irrefl v⟩

private theorem indep_some {V : Type*} (G : SimpleGraph V) (D s : Finset V) :
    (joinMarked G D).IsIndepSet (s.map Function.Embedding.some) ↔ G.IsIndepSet s := by
  constructor
  · intro hp x hx y hy hn
    exact hp (Finset.mem_map.mpr ⟨_,hx,rfl⟩) (Finset.mem_map.mpr ⟨_,hy,rfl⟩)
      (fun e => hn (Option.some.inj e))
  · intro hp x hx y hy hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
    exact hp hv hw (fun e => hn (congrArg _ e))

private theorem indep_with_root {V : Type*} (G : SimpleGraph V) (D s : Finset V) :
    (joinMarked G D).IsIndepSet (Finset.insertNone s) ↔ G.IsIndepSet s ∧ Disjoint s D := by
  classical
  have h : Finset.insertNone s = insert none (s.map Function.Embedding.some) := by
    ext (_|x) <;> simp
  rw [h, SimpleGraph.IsIndepSet, Finset.coe_insert, Set.pairwise_insert]
  change ((joinMarked G D).IsIndepSet (s.map Function.Embedding.some) ∧ _) ↔ _
  rw [indep_some, Finset.disjoint_left]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact (h (some x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩) (by simp)).1
  · intro h y hy _
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨h hx, h hx⟩

private def optionSets {V : Type*} [DecidableEq V] : Bool × Finset V ≃ Finset (Option V) where
  toFun p := if p.1 then Finset.insertNone p.2 else p.2.map Function.Embedding.some
  invFun s := (decide (none ∈ s), s.eraseNone)
  left_inv := by rintro ⟨(_|_),s⟩ <;> simp
  right_inv s := by by_cases h : none ∈ s <;> simp [h]

open scoped Classical in
theorem avoiding_joinMarked {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (B : Finset (Option V)) (q : ℕ[X]) :
    avoiding (joinMarked G D) B q = avoiding G B.eraseNone q +
      (if none ∈ B then 0 else q * avoiding G (D ∪ B.eraseNone) q) := by
  classical
  unfold avoiding
  rw [← (optionSets (V := V)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [optionSets, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, ite_true]
  have without (s : Finset V) : Disjoint (s.map Function.Embedding.some) B ↔ Disjoint s B.eraseNone := by
    simp [Finset.disjoint_left]
  have withRoot (s : Finset V) : Disjoint (Finset.insertNone s) B ↔ none ∉ B ∧ Disjoint s B.eraseNone := by
    simp [Finset.disjoint_left, Option.forall]
  simp_rw [indep_some, indep_with_root, without, withRoot]
  simp only [Finset.card_map, Finset.card_insertNone, pow_succ]
  by_cases h : none ∈ B
  · simp [h]
  · simp only [h, not_false_eq_true, true_and, ite_false, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.disjoint_union_right, mul_ite_zero, and_assoc, mul_comm]

inductive BranchShape
  | leaf
  | angular (s : BranchShape)
  | fork (s t : BranchShape)
  | straight (s : BranchShape)
  deriving DecidableEq

namespace BranchShape

def Order : BranchShape → ℕ
  | .leaf => 1
  | .angular s | .straight s => s.Order + 1
  | .fork s t => s.Order + t.Order + 1

@[reducible] def Node : BranchShape → Type
  | .leaf => Unit
  | .angular s | .straight s => Option s.Node
  | .fork s t => Option (Sum s.Node t.Node)

instance nodeFintype : (s : BranchShape) → Fintype s.Node
  | .leaf => inferInstanceAs (Fintype Unit)
  | .angular s | .straight s => by
    letI := nodeFintype s
    exact inferInstanceAs (Fintype (Option s.Node))
  | .fork s t => by
    letI := nodeFintype s
    letI := nodeFintype t
    exact inferInstanceAs (Fintype (Option (s.Node ⊕ t.Node)))

theorem card_node (s : BranchShape) : Fintype.card s.Node = s.Order := by
  induction s with
  | leaf => rfl
  | angular s ih | straight s ih =>
    change Fintype.card (Option s.Node) = _
    simp [Fintype.card_option, Order, ih]
  | fork s t ih jt =>
    change Fintype.card (Option (s.Node ⊕ t.Node)) = _
    simp [Fintype.card_option, Fintype.card_sum, Order, ih, jt]

def exposed : (s : BranchShape) → Finset s.Node
  | .leaf => {()}
  | .angular _ | .fork _ _ => {none}
  | .straight s => Finset.insertNone s.exposed

def graph : (s : BranchShape) → SimpleGraph s.Node
  | .leaf => ⊥
  | .angular s | .straight s => joinMarked s.graph s.exposed
  | .fork s t => joinMarked (s.graph ⊕g t.graph) (s.exposed.disjSum t.exposed)

theorem exposed_isClique (s : BranchShape) : s.graph.IsClique s.exposed := by
  induction s with
  | leaf | angular | fork =>
    intro a ha b hb hn
    exact (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  | straight s ih =>
    rintro (_|a) ha (_|b) hb hn
    · exact (hn rfl).elim
    · exact Finset.some_mem_insertNone.mp hb
    · exact Finset.some_mem_insertNone.mp ha
    · exact ih (Finset.some_mem_insertNone.mp ha) (Finset.some_mem_insertNone.mp hb)
        (fun e => hn (congrArg some e))

/-- The two entries are U and C for the abstract rooted operations. -/
noncomputable def profile (q : ℕ[X]) : BranchShape → ℕ[X] × ℕ[X]
  | .leaf => (1,q)
  | .angular s =>
    let (u,c) := profile q s
    (u+c,q*u)
  | .fork s t =>
    let (u,c) := profile q s
    let (v,d) := profile q t
    ((u+c)*(v+d),q*(u*v))
  | .straight s =>
    let (u,c) := profile q s
    (u,c+q*u)

theorem straight_iterate (s : BranchShape) (L : ℕ) (q : ℕ[X]) :
    profile q (straight^[L] s) =
      ((profile q s).1, (profile q s).2 + L*q*(profile q s).1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', profile, ih, Nat.cast_succ]
    simp only [Prod.mk.injEq, true_and]
    ring

private theorem leaf_avoiding (q : ℕ[X]) :
    avoiding leaf.graph leaf.exposed q = 1 ∧ avoiding leaf.graph ∅ q = 1+q := by
  classical
  have un : (Finset.univ : Finset (Finset Unit)) = {∅,{()}} := by decide
  change avoiding (⊥ : SimpleGraph Unit) {()} q = _ ∧ avoiding (⊥ : SimpleGraph Unit) ∅ q = _
  simp [avoiding, un, SimpleGraph.IsIndepSet, Set.Pairwise]

theorem graph_profile (s : BranchShape) (q : ℕ[X]) :
    avoiding s.graph s.exposed q = (profile q s).1 ∧
    avoiding s.graph ∅ q = (profile q s).1 + (profile q s).2 := by
  classical
  induction s with
  | leaf => exact leaf_avoiding q
  | angular s ih =>
    change avoiding (joinMarked s.graph s.exposed) {none} q = _ ∧
      avoiding (joinMarked s.graph s.exposed) ∅ q = _
    simp [avoiding_joinMarked, profile, ih.1, ih.2]
  | straight s ih =>
    change avoiding (joinMarked s.graph s.exposed) (Finset.insertNone s.exposed) q = _ ∧
      avoiding (joinMarked s.graph s.exposed) ∅ q = _
    simp [avoiding_joinMarked, profile, ih.1, ih.2, add_assoc]
  | fork s t ih jt =>
    change avoiding (joinMarked (s.graph ⊕g t.graph) (s.exposed.disjSum t.exposed)) {none} q = _ ∧
      avoiding (joinMarked (s.graph ⊕g t.graph) (s.exposed.disjSum t.exposed)) ∅ q = _
    have em : (∅ : Finset (s.Node ⊕ t.Node)) = (∅ : Finset s.Node).disjSum (∅ : Finset t.Node) := rfl
    simp only [avoiding_joinMarked, Finset.eraseNone_none, Finset.eraseNone_empty, Finset.union_empty,
      Finset.mem_singleton_self, ite_true, add_zero, Finset.notMem_empty, ite_false]
    rw [em, avoiding_disjSum, avoiding_disjSum]
    simp only [ih.1,ih.2,jt.1,jt.2,profile,and_self]

theorem profile_sum_eq_shift (s : BranchShape) :
    (profile (X+1) s).1 + (profile (X+1) s).2 = (indepPoly s.graph).comp (X+1) :=
  (s.graph_profile (X+1)).2.symm.trans (avoiding_eq_indepPoly_comp _ _)

end BranchShape

def acene (n : ℕ) : Finset Cell := (Finset.range n).image fun i : ℕ => ((i : ℤ),0)

private def anthraceneVertices : List Vertex :=
  [(-1,0),(-1,1),(0,-1),(0,1),(0,2),(1,-1),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,1),(3,2)]

private def anthraceneCovers := coversOn (acene 3) (verts (acene 3)) (edges (acene 3)) anthraceneVertices

private theorem anthracene_census : anthraceneCovers.val.map (fun p => p.1.card) =
    Multiset.replicate 4 0 + Multiset.replicate 3 1 := by decide +kernel

theorem anthracene_zzPoly : zzPoly (acene 3) = 4 + 3*X := by
  rw [zzPoly, clarCovers_eq_coversOn _ anthraceneVertices (by decide +kernel), Finset.sum_eq_multiset_sum]
  change (anthraceneCovers.val.map ((fun k : ℕ => (X : ℕ[X])^k) ∘ (fun p => p.1.card))).sum = _
  rw [← Multiset.map_map, anthracene_census]
  simp
  ring

private theorem acene_succ (n : ℕ) : acene (n+1) = insert ((n : ℤ),0) (acene n) := by
  simp only [acene,Finset.range_add_one,Finset.image_insert]

private theorem acene_mem (n : ℕ) (c : Cell) : c ∈ acene n ↔ ∃ j : ℕ, j < n ∧ c = ((j : ℤ),0) := by
  simp [acene,eq_comm]

theorem acene_catacondensed (n : ℕ) : IsCatacondensedTree (acene (n+1)) := by
  induction n with
  | zero =>
    have he : acene 1 = {(0,0)} := by decide
    rw [he]; exact .single _
  | succ n ih =>
    rw [acene_succ (n+1)]
    apply ih.attach
    · simp [acene_mem]; omega
    · refine ⟨((n : ℤ),0),⟨(acene_mem ..).mpr ⟨n,by omega,rfl⟩,⟨3,?_⟩⟩,?_⟩
      · simp [dir]
      · rintro c ⟨hc,adj⟩
        obtain ⟨j,hj,rfl⟩ := (acene_mem ..).mp hc
        have b := (adj_iff_bounds.mp adj).2.1
        simp only [Prod.mk.injEq, and_true]
        push_cast at b
        omega

private theorem acene_run (n : ℕ) :
    straightRun (0,0) 0 {(0,0)} n = (((n : ℤ),0),acene (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [straightRun,ih,acene_succ (n+1)]
    simp [dir]

theorem acene_zzPoly (n : ℕ) : zzPoly (acene n) = ((n : ℕ[X])+1) + (n : ℕ[X])*X := by
  cases n with
  | zero =>
    have he : acene 0 = ∅ := rfl
    rw [he,zzPoly,clarCovers_eq_coversOn _ [] (by simp [verts])]
    have hz : coversOn ∅ (verts ∅) (edges ∅) [] = {(∅,∅)} := by decide
    simp [hz]
  | succ n =>
    have tr := acene_catacondensed n
    have run := acene_run n
    have prof := straight_run_profile (a := (0,0)) (i := 0) .leaf n (by rw [run]; exact tr)
    rw [run] at prof
    obtain ⟨u,c⟩ := leaf_profile (0,0) 0
    rw [u,c] at prof
    rw [zzPoly_eq_portU_add_portC _ (side ((n : ℤ),0) 0),prof.1,prof.2,Nat.cast_succ]
    ring

private theorem represented {a i H} (b : RootedBranch a i H) (t : IsCatacondensedTree H) :
    ∃ s : BranchShape, s.Order = H.card ∧
      portU H (side a i) = (s.profile (X+1)).1 ∧ portC H (side a i) = (s.profile (X+1)).2 := by
  induction b with
  | leaf =>
    obtain ⟨u,c⟩ := leaf_profile _ _
    exact ⟨.leaf,by simp [BranchShape.Order],u,c.trans (add_comm ..)⟩
  | @left a i B b ih | @right a i B b ih =>
    obtain ⟨s,count,u,c⟩ := ih (b.catacondensed_of_subset t (Finset.subset_insert ..))
    simp only [side_add_opposite] at u c
    have pa := angular_profile (b := b) (by first | exact Or.inl rfl | exact Or.inr rfl) t
    refine ⟨.angular s,by rw [branch_insert_card b t]; exact congrArg (·+1) count,?_⟩
    simpa only [BranchShape.profile,u,c,add_comm 1 (X : ℕ[X])] using pa
  | @straight a i B b ih =>
    obtain ⟨s,count,u,c⟩ := ih (b.catacondensed_of_subset t (Finset.subset_insert ..))
    simp only [side_add_opposite] at u c
    have pa := straight_profile b t
    refine ⟨.straight s,by rw [branch_insert_card b t]; exact congrArg (·+1) count,?_⟩
    simpa only [BranchShape.profile,u,c,add_comm 1 (X : ℕ[X])] using pa
  | @fork a i L R l r ih jh =>
    obtain ⟨s,ls,u,c⟩ := ih (l.catacondensed_of_subset t (Finset.subset_union_left.trans (Finset.subset_insert ..)))
    obtain ⟨v,rs,y,d⟩ := jh (r.catacondensed_of_subset t (Finset.subset_union_right.trans (Finset.subset_insert ..)))
    simp only [side_add_opposite] at u c y d
    have pa := fork_profile l r t
    refine ⟨.fork s v,by rw [branch_fork_card l r t,BranchShape.Order,ls,rs],?_⟩
    simpa only [BranchShape.profile,u,c,y,d,add_comm 1 (X : ℕ[X])] using pa

theorem catacondensed_shape_identity {H : Finset Cell} (tree : IsCatacondensedTree H) :
    ∃ s : BranchShape, Fintype.card s.Node = H.card ∧ zzPoly H = (indepPoly s.graph).comp (X+1) := by
  obtain ⟨a,_,i,_,b⟩ := catacondensed_grammar_complete tree
  obtain ⟨s,h,u,c⟩ := represented b tree
  exact ⟨s,s.card_node.trans h,by rw [zzPoly_eq_portU_add_portC _ (side a i),u,c,s.profile_sum_eq_shift]⟩

namespace BranchShape

private def anchor : (s : BranchShape) → s.Node
  | .leaf => ()
  | .angular _ | .straight _ | .fork _ _ => none

private theorem anchor_mem : ∀ s : BranchShape, s.anchor ∈ s.exposed
  | .leaf => Finset.mem_singleton_self _
  | .angular _ | .fork _ _ => Finset.mem_singleton_self _
  | .straight _ => Finset.none_mem_insertNone

private theorem attached_reach {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (conn : G.Connected) (D : Finset W) (f : G →g H) {v : V} (hv : f v ∈ D) (x : V) :
    (joinMarked H D).Reachable none (some (f x)) := by
  let g : H →g joinMarked H D := ⟨some,fun h => h⟩
  exact (SimpleGraph.Adj.reachable (G := joinMarked H D) (u := none) (v := some (f v)) hv).trans
    (((conn v x).map f).map g)

theorem graph_connected (s : BranchShape) : s.graph.Connected := by
  induction s with
  | leaf => exact ⟨fun x y => by cases x; cases y; rfl⟩
  | angular s ih | straight s ih =>
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨none,?_⟩
    rintro (_|x)
    · rfl
    · exact attached_reach ih s.exposed (⟨id,fun h => h⟩ : s.graph →g s.graph) (v := s.anchor) s.anchor_mem x
  | fork s t ih jt =>
    let l : s.graph →g s.graph ⊕g t.graph := ⟨Sum.inl,fun h => by simpa using h⟩
    let r : t.graph →g s.graph ⊕g t.graph := ⟨Sum.inr,fun h => by simpa using h⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨none,?_⟩
    rintro (_|x)
    · rfl
    · rcases x with x|x
      · exact attached_reach ih _ l (Finset.inl_mem_disjSum.mpr s.anchor_mem) x
      · exact attached_reach jt _ r (Finset.inr_mem_disjSum.mpr t.anchor_mem) x

/-- A straight extension enlarges the exposed clique. An angular root starts a
new singleton label for its outgoing port. -/
@[reducible] def Label : BranchShape → Type
  | .leaf => Unit
  | .straight s => s.Label
  | .angular s => Option s.Label
  | .fork s t => Option (s.Label ⊕ t.Label)

instance labelFintype : (s : BranchShape) → Fintype s.Label
  | .leaf => inferInstanceAs (Fintype Unit)
  | .straight s => labelFintype s
  | .angular s => by letI := labelFintype s; exact inferInstanceAs (Fintype (Option s.Label))
  | .fork s t => by
    letI := labelFintype s
    letI := labelFintype t
    exact inferInstanceAs (Fintype (Option (s.Label ⊕ t.Label)))

private def marked : (s : BranchShape) → s.Label
  | .leaf => ()
  | .straight s => s.marked
  | .angular _ | .fork _ _ => none

def memberships : (s : BranchShape) → s.Node → Finset s.Label
  | .leaf, _ => {()}
  | .straight s, none => {s.marked}
  | .straight s, some x => s.memberships x
  | .angular s, none => Finset.insertNone {s.marked}
  | .angular s, some x => (s.memberships x).map Function.Embedding.some
  | .fork s t, none => Finset.insertNone (({s.marked} : Finset s.Label).disjSum {t.marked})
  | .fork s _, some (.inl x) => ((s.memberships x).disjSum ∅).map Function.Embedding.some
  | .fork _ t, some (.inr y) => ((∅ : Finset _).disjSum (t.memberships y)).map Function.Embedding.some

private theorem marked_mem (s : BranchShape) (x : s.Node) : s.marked ∈ s.memberships x ↔ x ∈ s.exposed := by
  induction s with
  | leaf => cases x; rfl
  | angular s ih => cases x <;> simp [marked,memberships,exposed]
  | straight s ih => cases x <;> simp [marked,memberships,exposed,ih]
  | fork s t ih jt => rcases x with _|(_|_) <;> simp [marked,memberships,exposed]

private theorem labels_used (s : BranchShape) (c : s.Label) : ∃ v, c ∈ s.memberships v := by
  induction s with
  | leaf => exact ⟨(),by cases c; exact Finset.mem_singleton_self _⟩
  | straight s ih =>
    obtain ⟨v,h⟩ := ih c
    exact ⟨some v,h⟩
  | angular s ih =>
    cases c with
    | none => exact ⟨none,Finset.none_mem_insertNone⟩
    | some d =>
      obtain ⟨v,h⟩ := ih d
      exact ⟨some v,Finset.mem_map_of_mem Function.Embedding.some h⟩
  | fork s t ih jt =>
    rcases c with _|(d|d)
    · exact ⟨none,Finset.none_mem_insertNone⟩
    · obtain ⟨v,h⟩ := ih d
      exact ⟨some (.inl v),Finset.mem_map_of_mem Function.Embedding.some (Finset.inl_mem_disjSum.mpr h)⟩
    · obtain ⟨v,h⟩ := jt d
      exact ⟨some (.inr v),Finset.mem_map_of_mem Function.Embedding.some (Finset.inr_mem_disjSum.mpr h)⟩

private theorem memberships_nonempty (s : BranchShape) (x : s.Node) : (s.memberships x).Nonempty := by
  induction s with
  | leaf => exact ⟨(),Finset.mem_singleton_self _⟩
  | straight s ih => cases x with
    | none => exact ⟨_,Finset.mem_singleton_self _⟩
    | some v => exact ih v
  | angular s ih => cases x with
    | none => exact Finset.insertNone_nonempty
    | some v => exact (ih v).map
  | fork s t ih jt =>
    rcases x with _|(v|v)
    · exact Finset.insertNone_nonempty
    · obtain ⟨d,h⟩ := ih v
      exact ⟨_,Finset.mem_map_of_mem Function.Embedding.some (Finset.inl_mem_disjSum.mpr h)⟩
    · obtain ⟨d,h⟩ := jt v
      exact ⟨_,Finset.mem_map_of_mem Function.Embedding.some (Finset.inr_mem_disjSum.mpr h)⟩

theorem memberships_le_three (s : BranchShape) (x : s.Node) : (s.memberships x).card ≤ 3 := by
  induction s with
  | leaf => cases x; decide
  | straight s ih | angular s ih => cases x <;> simp [memberships]; apply ih
  | fork s t ih jt => rcases x with _|(_|_) <;> simp [memberships] <;> first | apply ih | apply jt

private theorem rep_adj (s : BranchShape) (x y : s.Node) :
    s.graph.Adj x y ↔ x ≠ y ∧ ∃ c, c ∈ s.memberships x ∧ c ∈ s.memberships y := by
  classical
  induction s with
  | leaf => cases x; cases y; simp [graph]
  | straight s ih =>
    cases x <;> cases y <;> simp [graph,joinMarked,memberships,ih,s.marked_mem]
  | angular s ih =>
    cases x <;> cases y <;>
      simp [graph,joinMarked,memberships, Option.exists,ih,s.marked_mem]
  | fork s t ih jt =>
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;>
      simp [graph,joinMarked,memberships,Option.exists,Sum.exists,ih,jt,s.marked_mem,t.marked_mem]

private theorem incidence_count (s : BranchShape) :
    (∑ v, (s.memberships v).card) + 1 = Fintype.card s.Node + Fintype.card s.Label := by
  induction s with
  | leaf => decide
  | straight s ih =>
    change (∑ v : Option s.Node, (memberships (.straight s) v).card) + 1 =
      Fintype.card (Option s.Node) + Fintype.card s.Label
    simp only [Fintype.sum_option,memberships,Finset.card_singleton,Fintype.card_option]
    omega
  | angular s ih =>
    change (∑ v : Option s.Node, (memberships (.angular s) v).card) + 1 =
      Fintype.card (Option s.Node) + Fintype.card (Option s.Label)
    simp only [Fintype.sum_option,memberships,Finset.card_insertNone,Finset.card_map,Finset.card_singleton,Fintype.card_option]
    omega
  | fork s t ih jt =>
    change (∑ v : Option (s.Node ⊕ t.Node), (memberships (.fork s t) v).card) + 1 =
      Fintype.card (Option (s.Node ⊕ t.Node)) + Fintype.card (Option (s.Label ⊕ t.Label))
    simp only [Fintype.sum_option,Fintype.sum_sum_type,memberships,Finset.card_insertNone,Finset.card_map,
      Finset.card_singleton, Finset.card_disjSum,Finset.card_empty,zero_add,add_zero,Fintype.card_option,Fintype.card_sum]
    omega

theorem isBlockGraph (s : BranchShape) : IsBlockGraph s.graph := by
  classical
  have : Nonempty s.Node := ⟨s.anchor⟩
  have tree : (incidence s.memberships).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨incidence_connected s.graph_connected s.labels_used (fun h => ((s.rep_adj ..).mp h).2),?_⟩
    rw [incidence_card,Nat.card_eq_fintype_card,Fintype.card_sum]
    exact s.incidence_count
  exact isBlockGraph_of_incidence s.graph s.memberships tree s.memberships_nonempty s.labels_used
    s.rep_adj s.memberships_le_three

end BranchShape

/-- Every finite catacondensed system has the shifted independence polynomial
of a block graph with one vertex per cell. -/
theorem catacondensed_zzPoly_eq_blockGraph_indepPoly_shift {H : Finset Cell}
    (tree : IsCatacondensedTree H) :
    ∃ (V : Type) (_ : Fintype V) (B : SimpleGraph V),
      Fintype.card V = H.card ∧ IsBlockGraph B ∧ zzPoly H = (indepPoly B).comp (X+1) := by
  obtain ⟨s,h,eq⟩ := catacondensed_shape_identity tree
  exact ⟨s.Node,s.nodeFintype,s.graph,h,s.isBlockGraph,eq⟩


open scoped Classical in
theorem avoiding_eq_induced_complement {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (q : ℕ[X]) :
    avoiding G D q = (indepPoly (G.induce ((D : Set V)ᶜ))).comp q := by
  classical
  let S := (D : Set V)ᶜ
  let e : S ↪ V := Function.Embedding.subtype _
  have eq (s : Finset S) : s ∈ independentSets (G.induce S) ↔
      G.IsIndepSet (s.map e) ∧ Disjoint (s.map e) D := by
    simp only [independentSets, Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · intro h
      refine ⟨?_,Finset.disjoint_left.mpr ?_⟩
      · intro a ha b hb ne
        obtain ⟨a,ha₀,rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b,hb₀,rfl⟩ := Finset.mem_map.mp hb
        exact h ha₀ hb₀ (fun eq => ne (congrArg e eq))
      · intro x hx
        obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
        exact x.property
    · rintro ⟨ind,_⟩ x hx y hy ne
      exact ind (Finset.mem_map_of_mem e hx) (Finset.mem_map_of_mem e hy) (e.injective.ne ne)
  unfold avoiding indepPoly
  rw [sum_comp, ← Finset.sum_filter]
  simp only [X_pow_comp]
  symm
  apply Finset.sum_bij (fun s _ => s.map e)
  · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(eq s).mp hs⟩
  · exact fun _ _ _ _ h => Finset.map_injective e h
  · intro t ht
    obtain ⟨ind,dis⟩ := (Finset.mem_filter.mp ht).2
    have sub : ∀ v ∈ t, v ∈ S := fun _ hv => Finset.disjoint_left.mp dis hv
    have hm : (t.subtype (· ∈ S)).map e = t := Finset.subtype_map_of_mem sub
    exact ⟨_,(eq _).mpr (hm.symm ▸ And.intro ind dis),hm⟩
  · simp

open scoped Classical in
theorem rooted_blockGraph_profile {H : Finset Cell} {a i} (tree : IsCatacondensedTree H)
    (b : RootedBranch a i H) :
    ∃ s : BranchShape, Fintype.card s.Node = H.card ∧ IsBlockGraph s.graph ∧
      s.graph.IsClique s.exposed ∧
      portU H (side a i) = (indepPoly (s.graph.induce ((s.exposed : Set s.Node)ᶜ))).comp (X+1) ∧
      portU H (side a i) + portC H (side a i) = (indepPoly s.graph).comp (X+1) := by
  obtain ⟨s,n,u,c⟩ := represented b tree
  refine ⟨s,s.card_node.trans n,s.isBlockGraph,s.exposed_isClique,?_,?_⟩
  · exact u.trans ((s.graph_profile (X+1)).1.symm.trans (avoiding_eq_induced_complement ..))
  · rw [u,c,s.profile_sum_eq_shift]

theorem indepPoly_complete {V : Type*} [Fintype V] :
    indepPoly (⊤ : SimpleGraph V) = 1 + (Fintype.card V : ℕ[X])*X := by
  classical
  let f : V ↪ Finset V := ⟨singleton,fun _ _ h => Finset.singleton_injective h⟩
  have fval (v : V) : f v = {v} := rfl
  have sets : independentSets (⊤ : SimpleGraph V) = insert ∅ (Finset.univ.map f) := by
    ext s
    simp only [independentSets,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_map]
    constructor
    · intro h
      by_cases em : s = ∅
      · exact Or.inl em
      · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr em
        refine Or.inr ⟨v,Finset.Subset.antisymm (Finset.singleton_subset_iff.mpr hv) ?_⟩
        intro u hu
        apply Finset.mem_singleton.mpr
        by_contra ne
        exact h hu hv ne ne
    · rintro (rfl|⟨v,rfl⟩)
      · simp
      · change (({v} : Finset V) : Set V).Pairwise _
        simp
  rw [indepPoly,sets,Finset.sum_insert (by simp [Finset.mem_map,fval])]
  simp [fval, nsmul_eq_mul]

theorem acene_eq_complete_shift (n : ℕ) :
    zzPoly (acene n) = (indepPoly (⊤ : SimpleGraph (Fin n))).comp (X+1) := by
  rw [acene_zzPoly,indepPoly_complete]
  simp [add_comp,mul_comp]
  ring

end ZZBlockGraph
