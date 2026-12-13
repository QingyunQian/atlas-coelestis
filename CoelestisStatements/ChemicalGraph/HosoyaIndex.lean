import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Fib.Basic

/-!
# Hosoya index (CG-10) — statements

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
  sorry

/-- CG-10.2. Edge recursion: for an edge `uv`, `Z(G) = Z(G - uv) + Z(G - u - v)`, where `G - u - v`
is formed by deleting every edge at `u` or `v` (the two atoms stay as isolated vertices). -/
theorem hosoyaIndex_eq_add_of_adj [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {s(u, v)}) +
      hosoyaIndex (G.deleteEdges {e | u ∈ e ∨ v ∈ e}) := by
  sorry

/-- CG-10.3. Relabelling or embedding the atoms (`f` injective) does not change `Z`; in
particular adding isolated vertices does not change `Z`. -/
theorem hosoyaIndex_map (f : V ↪ W) (G : SimpleGraph V) :
    hosoyaIndex (G.map f) = hosoyaIndex G := by
  sorry

/-- Leaf recursion (isolated-vertex form): if `v` is a leaf attached only to `u`,
`Z(G) = Z(G - v) + Z(G - u - v)` with the removed atoms kept as isolated vertices. -/
theorem hosoyaIndex_eq_add_of_leaf [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hleaf : ∀ w, G.Adj v w → w = u) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {e | v ∈ e}) +
      hosoyaIndex (G.deleteEdges {e | u ∈ e ∨ v ∈ e}) := by
  sorry

/-- Deleting the vertices outside `s` (induced subgraph on `s`) has the same `Z` as deleting only
the edges that leave `s`. -/
theorem hosoyaIndex_induce (G : SimpleGraph V) (s : Set V) :
    hosoyaIndex (G.induce s) = hosoyaIndex (G.deleteEdges {e | ∃ x ∈ e, x ∉ s}) := by
  sorry

/-- CG-10.4. Edge recursion with vertex deletion: `Z(G) = Z(G - uv) + Z(G - u - v)`, where
`G - u - v` is the induced subgraph on the vertices other than `u` and `v`. -/
theorem hosoyaIndex_eq_add_induce [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {s(u, v)}) +
      hosoyaIndex (G.induce {w | w ≠ u ∧ w ≠ v}) := by
  sorry

/-- CG-10.5. Leaf recursion with vertex deletion: if `v` is a leaf whose only neighbour is `u`,
`Z(G) = Z(G - v) + Z(G - u - v)`. -/
theorem hosoyaIndex_eq_add_induce_of_leaf [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hleaf : ∀ w, G.Adj v w → w = u) :
    hosoyaIndex G = hosoyaIndex (G.induce {w | w ≠ v}) +
      hosoyaIndex (G.induce {w | w ≠ u ∧ w ≠ v}) := by
  sorry

/-- The path `P_k` sits inside `P_m` (`k ≤ m`) as the first `k` vertices: its image is `P_m`
with every edge touching a vertex `≥ k` deleted. -/
theorem pathGraph_map_castLE {k m : ℕ} (hkm : k ≤ m) :
    (pathGraph k).map (Fin.castLEEmb hkm) =
      (pathGraph m).deleteEdges {e | ∃ x ∈ e, k ≤ (x : ℕ)} := by
  sorry

/-- CG-10.6. The path `P_n` on `n` vertices `0, …, n-1` (n-alkane skeleton) has
`Z(P_n) = F_{n+1}` (`Nat.fib`, with `F_0 = 0`, `F_1 = 1`). -/
theorem hosoyaIndex_pathGraph (n : ℕ) : hosoyaIndex (pathGraph n) = Nat.fib (n + 1) := by
  sorry

/-- CG-10.7. If every two edges share a vertex, the matchings are the empty one and the single
edges, so `Z(G) = |E(G)| + 1`. -/
theorem hosoyaIndex_of_edges_meet [Finite V] (G : SimpleGraph V)
    (hmeet : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ x, x ∈ e ∧ x ∈ f) :
    hosoyaIndex G = G.edgeSet.ncard + 1 := by
  sorry

/-- CG-10.8. The star graph on `V` (all vertices joined to the centre `r`) has `Z = |V|`. -/
theorem hosoyaIndex_starGraph [Fintype V] (r : V) :
    hosoyaIndex (starGraph r) = Fintype.card V := by
  sorry

/-- The star `K_{1,n}` (centre `0`, `n` leaves) has `Z = n + 1`. -/
theorem hosoyaIndex_starGraph_fin (n : ℕ) :
    hosoyaIndex (starGraph (0 : Fin (n + 1))) = n + 1 := by
  sorry

/-- Adjacency in the cycle `C_{n+3}` in terms of vertex numbers: consecutive numbers, or the pair
`0, n+2` closing the ring. -/
theorem cycleGraph_adj_val (n : ℕ) (u v : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj u v ↔ (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u ∨
      ((u : ℕ) = 0 ∧ (v : ℕ) = n + 2) ∨ ((v : ℕ) = 0 ∧ (u : ℕ) = n + 2) := by
  sorry

/-- CG-10.9. The cycle `C_m`, `m = n + 3 ≥ 3`, has `Z(C_m) = F_{m-1} + F_{m+1}`, the Lucas number
`L_m`. -/
theorem hosoyaIndex_cycleGraph (n : ℕ) :
    hosoyaIndex (cycleGraph (n + 3)) = Nat.fib (n + 2) + Nat.fib (n + 4) := by
  sorry

end Coelestis.ChemicalGraph
