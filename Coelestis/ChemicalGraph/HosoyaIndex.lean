import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Fib.Basic

/-!
# Hosoya index (CG-10)

Hosoya (1971) introduced the topological index `Z(G)`: the number of ways to choose a set of
bonds of the hydrogen-suppressed skeleton `G` so that no two chosen bonds share an atom (a
*matching*, or set of non-adjacent edges), counting the empty choice. Equivalently
`Z(G) = Σ_k p(G, k)`, where `p(G, k)` is the number of `k`-matchings.

Definition used here. For a simple graph `G` on a vertex type `V`, a finite set `M` of edges
(`Finset (Sym2 V)`) is a *bond matching* (`IsBondMatching`) if two chosen edges that share a vertex
are equal; `bondMatchings G` is the set of bond matchings contained in `G.edgeSet`, and
`hosoyaIndex G` is its cardinality `Set.ncard`. Matchings are thus identified with their edge
sets. We do not use `SimpleGraph.Subgraph.IsMatching`: a Mathlib subgraph also carries a vertex
set, so counting subgraphs would need a bijection with edge sets before any counting, and the
edge-set form makes the deletion recursion a direct split of a finite set. The definition needs no
decidability instances; the theorems assume `[Finite V]` where a finite count matters.

Results:
* CG-10.1 `hosoyaIndex_bot`: the edgeless graph has `Z = 1` (only the empty matching).
* CG-10.2 `hosoyaIndex_eq_add_of_adj`: for an edge `uv`,
  `Z(G) = Z(G - uv) + Z(G - u - v)`, where here `G - u - v` keeps `u` and `v` as isolated vertices
  (all edges at `u` or `v` are deleted).
* CG-10.3 `hosoyaIndex_map`: `Z` is unchanged under relabelling/embedding the vertex set
  (`G.map f`, `f` injective); in particular extra isolated vertices do not change `Z`.
* CG-10.4 `hosoyaIndex_eq_add_induce`: the same edge recursion with true vertex deletion,
  `G - u - v = G.induce {w | w ≠ u ∧ w ≠ v}` (the induced graph on the remaining vertices).
* CG-10.5 `hosoyaIndex_eq_add_induce_of_leaf`: if `v` is a leaf (degree one) attached to `u`,
  `Z(G) = Z(G - v) + Z(G - u - v)` with vertex deletion. (`hosoyaIndex_eq_add_of_leaf` is the
  isolated-vertex form; `hosoyaIndex_induce` relates the two forms.)
* CG-10.6 `hosoyaIndex_pathGraph`: for the path `P_n` on `n` vertices (Mathlib `pathGraph n`,
  vertices `0, …, n-1`, the carbon skeleton of n-alkane CₙH₂ₙ₊₂), `Z(P_n) = Nat.fib (n + 1)`
  (`fib 0 = 0, fib 1 = 1`), so `Z(P_1) = 1, Z(P_2) = 2, Z(P_3) = 3, Z(P_4) = 5`.
* CG-10.7 `hosoyaIndex_of_edges_meet`: if every two edges share a vertex, `Z(G) = |E(G)| + 1`.
* CG-10.8 `hosoyaIndex_starGraph`: the star on `V` (Mathlib `starGraph r`, every vertex joined to
  the centre `r`) has `Z = |V|`; for `K_{1,n}` (`n + 1` vertices) this is `n + 1`
  (`hosoyaIndex_starGraph_fin`).
* CG-10.9 `hosoyaIndex_cycleGraph`: the cycle `C_m` (Mathlib `cycleGraph m`) for `m = n + 3 ≥ 3`
  has `Z(C_m) = fib (m - 1) + fib (m + 1)`, the Lucas number `L_m` (stated as
  `fib (n + 2) + fib (n + 4)`; Mathlib has no Lucas numbers).

Setting and assumptions: finite simple graphs (no multiple bonds, loops, weights or heteroatom
labels). Not covered: the matching (Z-counting) polynomial and its relation to the characteristic
polynomial of forests; Hosoya's correlation with boiling points (empirical); extremal results
(paths maximise and stars minimise `Z` among trees); `Z` for other ring families.

Proof sketch: matchings of `G` either avoid the edge `uv` (matchings of `G - uv`) or contain it,
and then the remaining edges avoid `u` and `v` (matchings of `G - u - v`, injected by
`M ↦ insert uv M`); the two families are disjoint. Injective maps of vertices carry matchings
bijectively onto matchings of the image graph. For the path, the last vertex is a leaf, and the two
smaller graphs are paths `P_{n+1}`, `P_n` embedded by `Fin.castLE`; the Fibonacci recursion follows.
If all edges meet, a matching has at most one edge. In the cycle, deleting the edge `0, m-1` gives
`P_m` and deleting its end vertices gives `P_{m-2}`.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph

variable {V W : Type*}

/-- A finite set of bonds is a *bond matching* if two chosen bonds sharing an atom are the same
bond, i.e. distinct chosen bonds are disjoint. -/
def IsBondMatching (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ x : V, x ∈ e → x ∈ f → e = f

/-- The matchings of `G`: bond matchings made of edges of `G` (the empty set included). -/
def bondMatchings (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {M | (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ IsBondMatching M}

/-- Hosoya index `Z(G)`: the number of matchings of `G`, including the empty matching. -/
noncomputable def hosoyaIndex (G : SimpleGraph V) : ℕ := (bondMatchings G).ncard

/-- CG-10.1. The edgeless graph has exactly one matching, the empty one. -/
theorem hosoyaIndex_bot : hosoyaIndex (⊥ : SimpleGraph V) = 1 := by
  have : bondMatchings (⊥ : SimpleGraph V) = {∅} := by
    ext M
    simp only [bondMatchings, edgeSet_bot, Set.subset_empty_iff, Finset.coe_eq_empty,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    simp [IsBondMatching]
  rw [hosoyaIndex, this, Set.ncard_singleton]

/-- CG-10.2. Edge recursion: for an edge `uv`, `Z(G) = Z(G - uv) + Z(G - u - v)`, where `G - u - v`
is formed by deleting every edge at `u` or `v` (the two atoms stay as isolated vertices). -/
theorem hosoyaIndex_eq_add_of_adj [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {s(u, v)}) +
      hosoyaIndex (G.deleteEdges {e | u ∈ e ∨ v ∈ e}) := by
  classical
  have := Fintype.ofFinite V
  set e : Sym2 V := s(u, v) with he
  have hsplit : bondMatchings G = bondMatchings (G.deleteEdges {e}) ∪
      (insert e) '' bondMatchings (G.deleteEdges {e | u ∈ e ∨ v ∈ e}) := by
    ext M
    simp only [bondMatchings, edgeSet_deleteEdges, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro ⟨hsub, hM⟩
      by_cases heM : e ∈ M
      · right
        refine ⟨M.erase e, ⟨?_, ?_⟩, Finset.insert_erase heM⟩
        · intro f hf
          rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hf
          have hfM : f ∈ M := hf.1
          refine ⟨hsub hfM, ?_⟩
          rintro (hu | hv)
          · exact hf.2 (hM f hfM e heM u hu (by simp [he]))
          · exact hf.2 (hM f hfM e heM v hv (by simp [he]))
        · intro f hf g hg x hxf hxg
          exact hM f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg) x hxf hxg
      · left
        refine ⟨fun f hf => ⟨hsub hf, ?_⟩, hM⟩
        rintro rfl
        exact heM hf
    · rintro (⟨hsub, hM⟩ | ⟨M', ⟨hsub, hM⟩, rfl⟩)
      · exact ⟨fun f hf => (hsub hf).1, hM⟩
      · have hav : ∀ f ∈ M', u ∉ f ∧ v ∉ f := fun f hf => by
          have := (hsub hf).2
          simp only [Set.mem_ofPred_eq, not_or] at this
          exact this
        refine ⟨?_, ?_⟩
        · intro f hf
          rw [Finset.coe_insert, Set.mem_insert_iff] at hf
          rcases hf with rfl | hf
          · exact huv
          · exact (hsub hf).1
        · have key : ∀ f ∈ M', ∀ x : V, x ∈ e → x ∈ f → False := by
            intro f hf x hxe hxf
            rw [he, Sym2.mem_iff] at hxe
            rcases hxe with rfl | rfl
            · exact (hav f hf).1 hxf
            · exact (hav f hf).2 hxf
          intro f hf g hg x hxf hxg
          rw [Finset.mem_insert] at hf hg
          rcases hf with rfl | hf <;> rcases hg with rfl | hg
          · rfl
          · exact (key g hg x hxf hxg).elim
          · exact (key f hf x hxg hxf).elim
          · exact hM f hf g hg x hxf hxg
  have hdisj : Disjoint (bondMatchings (G.deleteEdges {e}))
      ((insert e) '' bondMatchings (G.deleteEdges {e | u ∈ e ∨ v ∈ e})) := by
    rw [Set.disjoint_left]
    rintro M ⟨hsub, -⟩ ⟨M', -, rfl⟩
    have := hsub (Finset.mem_insert_self e M')
    simp [edgeSet_deleteEdges] at this
  have hnot : ∀ M' ∈ bondMatchings (G.deleteEdges {e | u ∈ e ∨ v ∈ e}), e ∉ M' := by
    rintro M' ⟨hsub, -⟩ heM
    have := (hsub heM)
    simp [edgeSet_deleteEdges, he] at this
  rw [hosoyaIndex, hsplit, Set.ncard_union_eq hdisj, hosoyaIndex, hosoyaIndex,
    Set.InjOn.ncard_image]
  intro A hA B hB hAB
  exact Finset.insert_injOn_notMem e (hnot A hA) (hnot B hB) hAB

/-- CG-10.3. Relabelling or embedding the atoms (`f` injective) does not change `Z`; in
particular adding isolated vertices does not change `Z`. -/
theorem hosoyaIndex_map (f : V ↪ W) (G : SimpleGraph V) :
    hosoyaIndex (G.map f) = hosoyaIndex G := by
  classical
  have hset : bondMatchings (G.map f) = (Finset.image f.sym2Map) '' bondMatchings G := by
    ext M
    simp only [bondMatchings, edgeSet_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hsub, hM⟩
      obtain ⟨M', hsub', rfl⟩ := Finset.subset_set_image_iff.mp hsub
      refine ⟨M', ⟨hsub', ?_⟩, rfl⟩
      intro a ha b hb x hxa hxb
      have := hM (f.sym2Map a) (Finset.mem_image_of_mem _ ha) (f.sym2Map b)
        (Finset.mem_image_of_mem _ hb) (f x)
        (by rw [Function.Embedding.sym2Map_apply]; exact Sym2.mem_map.mpr ⟨x, hxa, rfl⟩)
        (by rw [Function.Embedding.sym2Map_apply]; exact Sym2.mem_map.mpr ⟨x, hxb, rfl⟩)
      exact f.sym2Map.injective this
    · rintro ⟨M', ⟨hsub, hM⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_image]
        exact Set.image_mono hsub
      · intro a ha b hb x hxa hxb
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hxa hxb
        obtain ⟨y, hy, rfl⟩ := hxa
        obtain ⟨z, hz, hzy⟩ := hxb
        rw [f.injective hzy] at hz
        rw [hM a' ha' b' hb' y hy hz]
  rw [hosoyaIndex, hset, Set.ncard_image_of_injective _ (Finset.image_injective
    f.sym2Map.injective), hosoyaIndex]

/-- Leaf recursion (isolated-vertex form): if `v` is a leaf attached only to `u`,
`Z(G) = Z(G - v) + Z(G - u - v)` with the removed atoms kept as isolated vertices. -/
theorem hosoyaIndex_eq_add_of_leaf [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hleaf : ∀ w, G.Adj v w → w = u) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {e | v ∈ e}) +
      hosoyaIndex (G.deleteEdges {e | u ∈ e ∨ v ∈ e}) := by
  have hdel : G.deleteEdges {s(u, v)} = G.deleteEdges {e | v ∈ e} := by
    ext a b
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Set.mem_ofPred_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨hab, hne⟩
      refine ⟨hab, ?_⟩
      rintro (rfl | rfl)
      · exact hne (by rw [hleaf b hab]; exact Sym2.eq_swap)
      · exact hne (by rw [hleaf a hab.symm])
    · rintro ⟨hab, hv⟩
      refine ⟨hab, fun h => hv ?_⟩
      rw [Sym2.eq_iff] at h
      tauto
  rw [hosoyaIndex_eq_add_of_adj G huv, hdel]

/-- Deleting the vertices outside `s` (induced subgraph on `s`) has the same `Z` as deleting only
the edges that leave `s`. -/
theorem hosoyaIndex_induce (G : SimpleGraph V) (s : Set V) :
    hosoyaIndex (G.induce s) = hosoyaIndex (G.deleteEdges {e | ∃ x ∈ e, x ∉ s}) := by
  rw [← hosoyaIndex_map (Function.Embedding.subtype _)]
  congr 1
  ext a b
  rw [SimpleGraph.induce, map_adj]
  simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, Set.mem_ofPred_eq,
    Sym2.mem_iff]
  constructor
  · rintro ⟨a', b', hab, rfl, rfl⟩
    refine ⟨hab, ?_⟩
    rintro ⟨x, rfl | rfl, hx⟩
    · exact hx a'.2
    · exact hx b'.2
  · rintro ⟨hab, hs⟩
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
      · exact (hs ⟨b, Or.inr rfl, hb⟩).elim
    · exact (hs ⟨a, Or.inl rfl, ha⟩).elim

private lemma setOf_exists_not_mem_pair (u v : V) :
    {e : Sym2 V | ∃ x ∈ e, x ∉ {w | w ≠ u ∧ w ≠ v}} = {e | u ∈ e ∨ v ∈ e} := by
  ext e
  simp only [Set.mem_ofPred_eq, not_and_or, not_not]
  constructor
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨v, h, Or.inr rfl⟩

/-- CG-10.4. Edge recursion with vertex deletion: `Z(G) = Z(G - uv) + Z(G - u - v)`, where
`G - u - v` is the induced subgraph on the vertices other than `u` and `v`. -/
theorem hosoyaIndex_eq_add_induce [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {s(u, v)}) +
      hosoyaIndex (G.induce {w | w ≠ u ∧ w ≠ v}) := by
  rw [hosoyaIndex_induce, setOf_exists_not_mem_pair, hosoyaIndex_eq_add_of_adj G huv]

/-- CG-10.5. Leaf recursion with vertex deletion: if `v` is a leaf whose only neighbour is `u`,
`Z(G) = Z(G - v) + Z(G - u - v)`. -/
theorem hosoyaIndex_eq_add_induce_of_leaf [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hleaf : ∀ w, G.Adj v w → w = u) :
    hosoyaIndex G = hosoyaIndex (G.induce {w | w ≠ v}) +
      hosoyaIndex (G.induce {w | w ≠ u ∧ w ≠ v}) := by
  have hv : {e : Sym2 V | ∃ x ∈ e, x ∉ {w | w ≠ v}} = {e | v ∈ e} := by
    ext e
    simp only [Set.mem_ofPred_eq, not_not]
    exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun h => ⟨v, h, rfl⟩⟩
  rw [hosoyaIndex_induce, hosoyaIndex_induce, hv, setOf_exists_not_mem_pair,
    hosoyaIndex_eq_add_of_leaf G huv hleaf]

/-- The path `P_k` sits inside `P_m` (`k ≤ m`) as the first `k` vertices: its image is `P_m`
with every edge touching a vertex `≥ k` deleted. -/
theorem pathGraph_map_castLE {k m : ℕ} (hkm : k ≤ m) :
    (pathGraph k).map (Fin.castLEEmb hkm) =
      (pathGraph m).deleteEdges {e | ∃ x ∈ e, k ≤ (x : ℕ)} := by
  ext a b
  simp only [map_adj, deleteEdges_adj, pathGraph_adj, Set.mem_ofPred_eq, Sym2.mem_iff]
  constructor
  · rintro ⟨a', b', hab, rfl, rfl⟩
    simp only [Fin.castLEEmb_apply, Fin.val_castLE]
    refine ⟨hab, ?_⟩
    rintro ⟨x, rfl | rfl, hx⟩ <;> simp only [Fin.val_castLE] at hx <;> omega
  · rintro ⟨hab, hk⟩
    have ha : (a : ℕ) < k := by
      by_contra h
      exact hk ⟨a, Or.inl rfl, by omega⟩
    have hb : (b : ℕ) < k := by
      by_contra h
      exact hk ⟨b, Or.inr rfl, by omega⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, Fin.ext rfl, Fin.ext rfl⟩

/-- CG-10.6. The path `P_n` on `n` vertices `0, …, n-1` (n-alkane skeleton) has
`Z(P_n) = F_{n+1}` (`Nat.fib`, with `F_0 = 0`, `F_1 = 1`). -/
theorem hosoyaIndex_pathGraph (n : ℕ) : hosoyaIndex (pathGraph n) = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 =>
    have : pathGraph 0 = ⊥ := by
      ext a
      exact a.elim0
    rw [this, hosoyaIndex_bot]
    rfl
  | 1 =>
    have : pathGraph 1 = ⊥ := by
      ext a b
      simp only [pathGraph_adj, bot_adj, iff_false]
      omega
    rw [this, hosoyaIndex_bot]
    rfl
  | n + 2 =>
    have hadj : (pathGraph (n + 2)).Adj ⟨n, by omega⟩ ⟨n + 1, by omega⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    have hleaf : ∀ w, (pathGraph (n + 2)).Adj ⟨n + 1, by omega⟩ w → w = ⟨n, by omega⟩ := by
      intro w hw
      rw [pathGraph_adj] at hw
      ext
      simp only at hw ⊢
      omega
    have h1 : {e : Sym2 (Fin (n + 2)) | (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ e} =
        {e | ∃ x : Fin (n + 2), x ∈ e ∧ n + 1 ≤ (x : ℕ)} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨_, h, le_rfl⟩
      · rintro ⟨x, hx, hle⟩
        have : x = ⟨n + 1, by omega⟩ := Fin.ext (by have := x.2; simp only; omega)
        exact this ▸ hx
    have h2 : {e : Sym2 (Fin (n + 2)) |
        (⟨n, by omega⟩ : Fin (n + 2)) ∈ e ∨ (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ e} =
        {e | ∃ x : Fin (n + 2), x ∈ e ∧ n ≤ (x : ℕ)} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (h | h)
        · exact ⟨_, h, le_rfl⟩
        · exact ⟨_, h, Nat.le_succ n⟩
      · rintro ⟨x, hx, hle⟩
        rcases Nat.lt_or_ge (x : ℕ) (n + 1) with hlt | hge
        · have : x = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
          exact Or.inl (this ▸ hx)
        · have : x = ⟨n + 1, by omega⟩ := Fin.ext (by have := x.2; simp only; omega)
          exact Or.inr (this ▸ hx)
    rw [hosoyaIndex_eq_add_of_leaf _ hadj hleaf, h1, h2,
      ← pathGraph_map_castLE (by omega : n + 1 ≤ n + 2), ← pathGraph_map_castLE (by omega : n ≤ n + 2),
      hosoyaIndex_map, hosoyaIndex_map, ih n (by omega), ih (n + 1) (by omega),
      Nat.fib_add_two (n := n + 1)]
    omega

/-- CG-10.7. If every two edges share a vertex, the matchings are the empty one and the single
edges, so `Z(G) = |E(G)| + 1`. -/
theorem hosoyaIndex_of_edges_meet [Finite V] (G : SimpleGraph V)
    (hmeet : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ x, x ∈ e ∧ x ∈ f) :
    hosoyaIndex G = G.edgeSet.ncard + 1 := by
  classical
  have := Fintype.ofFinite V
  have hset : bondMatchings G = insert ∅ ((fun e => ({e} : Finset (Sym2 V))) '' G.edgeSet) := by
    ext M
    simp only [bondMatchings, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨hsub, hM⟩
      rcases M.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨e, hsub he, ?_⟩
        symm
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨he, fun f hf => ?_⟩
        obtain ⟨x, hxf, hxe⟩ := hmeet f (hsub hf) e (hsub he)
        exact hM f hf e he x hxf hxe
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ⟨by simp, by simp [IsBondMatching]⟩
      · refine ⟨by simpa using he, ?_⟩
        intro a ha b hb _ _ _
        rw [Finset.mem_singleton] at ha hb
        rw [ha, hb]
  have hnot : (∅ : Finset (Sym2 V)) ∉ (fun e => ({e} : Finset (Sym2 V))) '' G.edgeSet := by
    rintro ⟨e, -, he⟩
    exact (Finset.singleton_nonempty e).ne_empty he
  rw [hosoyaIndex, hset, Set.ncard_insert_of_notMem hnot,
    Set.ncard_image_of_injective _ Finset.singleton_injective]

/-- CG-10.8. The star graph on `V` (all vertices joined to the centre `r`) has `Z = |V|`. -/
theorem hosoyaIndex_starGraph [Fintype V] (r : V) :
    hosoyaIndex (starGraph r) = Fintype.card V := by
  classical
  have hmeet : ∀ e ∈ (starGraph r).edgeSet, ∀ f ∈ (starGraph r).edgeSet, ∃ x, x ∈ e ∧ x ∈ f := by
    have hr : ∀ e ∈ (starGraph r).edgeSet, r ∈ e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet, starGraph_adj] at he
        rcases he.2 with rfl | rfl <;> simp
    exact fun e he f hf => ⟨r, hr e he, hr f hf⟩
  have hedges : (starGraph r).edgeSet = (fun x => s(r, x)) '' {r}ᶜ := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, starGraph_adj, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · exact ⟨b, Ne.symm hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Ne.symm hx, Or.inl rfl⟩
        · exact ⟨hx, Or.inr rfl⟩
  have hinj : Function.Injective (fun x : V => s(r, x)) := fun x y h => Sym2.congr_right.mp h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [hosoyaIndex_of_edges_meet _ hmeet, hedges, Set.ncard_image_of_injective _ hinj,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  omega

/-- The star `K_{1,n}` (centre `0`, `n` leaves) has `Z = n + 1`. -/
theorem hosoyaIndex_starGraph_fin (n : ℕ) :
    hosoyaIndex (starGraph (0 : Fin (n + 1))) = n + 1 := by
  rw [hosoyaIndex_starGraph, Fintype.card_fin]

private lemma mod_eq_one_iff (x m : ℕ) (hm : 2 ≤ m) (hx : x < 2 * m) :
    x % m = 1 ↔ x = 1 ∨ x = m + 1 := by
  rcases Nat.lt_or_ge x m with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- Adjacency in the cycle `C_{n+3}` in terms of vertex numbers: consecutive numbers, or the pair
`0, n+2` closing the ring. -/
theorem cycleGraph_adj_val (n : ℕ) (u v : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj u v ↔ (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u ∨
      ((u : ℕ) = 0 ∧ (v : ℕ) = n + 2) ∨ ((v : ℕ) = 0 ∧ (u : ℕ) = n + 2) := by
  rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]
  simp only
  rw [mod_eq_one_iff _ _ (by omega) (by omega), mod_eq_one_iff _ _ (by omega) (by omega)]
  omega

/-- CG-10.9. The cycle `C_m`, `m = n + 3 ≥ 3`, has `Z(C_m) = F_{m-1} + F_{m+1}`, the Lucas number
`L_m`. -/
theorem hosoyaIndex_cycleGraph (n : ℕ) :
    hosoyaIndex (cycleGraph (n + 3)) = Nat.fib (n + 2) + Nat.fib (n + 4) := by
  have hadj : (cycleGraph (n + 3)).Adj ⟨0, by omega⟩ ⟨n + 2, by omega⟩ := by
    rw [cycleGraph_adj_val]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h1 : (cycleGraph (n + 3)).deleteEdges {s(⟨0, by omega⟩, ⟨n + 2, by omega⟩)} =
      pathGraph (n + 3) := by
    ext a b
    simp only [deleteEdges_adj, cycleGraph_adj_val, pathGraph_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, Fin.ext_iff]
    omega
  let emb : Fin (n + 1) ↪ Fin (n + 3) :=
    ⟨fun x => ⟨x.val + 1, by omega⟩, fun x y h => by
      simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at h; exact Fin.ext h⟩
  have h2 : (cycleGraph (n + 3)).deleteEdges
      {e | (⟨0, by omega⟩ : Fin (n + 3)) ∈ e ∨ (⟨n + 2, by omega⟩ : Fin (n + 3)) ∈ e} =
      (pathGraph (n + 1)).map emb := by
    ext a b
    rw [map_adj]
    simp only [deleteEdges_adj, cycleGraph_adj_val, pathGraph_adj, Set.mem_ofPred_eq,
      Sym2.mem_iff, Fin.ext_iff, emb]
    constructor
    · rintro ⟨hab, hne⟩
      refine ⟨⟨(a : ℕ) - 1, by omega⟩, ⟨(b : ℕ) - 1, by omega⟩, ?_, ?_, ?_⟩
      · dsimp only [Fin.val_mk]
        omega
      · show (a : ℕ) - 1 + 1 = a
        omega
      · show (b : ℕ) - 1 + 1 = b
        omega
    · rintro ⟨a', b', hab, ha, hb⟩
      change (a' : ℕ) + 1 = a at ha
      change (b' : ℕ) + 1 = b at hb
      omega
  rw [hosoyaIndex_eq_add_of_adj _ hadj, h1, h2, hosoyaIndex_map, hosoyaIndex_pathGraph,
    hosoyaIndex_pathGraph]
  exact Nat.add_comm _ _
end Coelestis.ChemicalGraph
