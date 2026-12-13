import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Wiener index (CG-09)

Wiener (1947) correlated paraffin boiling points with the "path number", the sum of the
shortest-path distances (counted in bonds) between all pairs of carbon atoms. For a finite simple
graph `G` (vertices = atoms, edges = bonds; hydrogen-suppressed skeleton) the Wiener index is

  W(G) = ½ Σ_u Σ_v d(u, v),

the sum of `d(u, v)` over unordered pairs of distinct vertices, with `d = SimpleGraph.dist`
(Mathlib's graph distance, the length of a shortest walk). It is a natural number.

Results:
* CG-09.1 `two_mul_wienerIndex`: `2 W(G)` is the sum of all entries of the distance matrix
  (the halving in the definition is exact).
* CG-09.2 `wienerIndex_top`: for the complete graph `K_n`, `2 W = n (n - 1)`, i.e. `W(K_n) = n(n-1)/2`.
* CG-09.3 `pathGraph_dist`: in the path graph `P_n` (the carbon skeleton of n-alkane
  CₙH₂ₙ₊₂, vertices `0, …, n-1`), `d(i, j) = |i - j|`.
* CG-09.4 `wienerIndex_pathGraph`: `6 W(P_n) = n³ - n`, i.e. `W(P_n) = (n³ - n)/6 = C(n+1, 3)`.
* CG-09.5 `card_mul_le_two_mul_wienerIndex`: every connected graph on `n` vertices has
  `W(G) ≥ n(n-1)/2`.
* CG-09.6 `two_mul_wienerIndex_eq_iff`: for connected `G`, equality holds iff `G` is complete.

Setting and assumptions: a finite vertex type, simple graphs (no multiple bonds, no loops, no
weights or heteroatom labels). Connectedness is an explicit hypothesis where it is needed: Mathlib
sets `dist u v = 0` for unreachable pairs, so `W` of a disconnected graph only counts the distances
inside components. The `n(n-1)` and `n³ - n` identities are stated multiplied out (`2 W = …`,
`6 W = …`) so that no natural-number division appears in the statements.

Not covered: Wiener's boiling-point regression itself (an empirical correlation, not a theorem);
the polarity number p; trees and the upper bound `W ≤ W(P_n)` for connected graphs; weighted or
vertex-labelled distances; Hosoya's and other topological indices.

Proof sketch: the distance-matrix sum is even because it is symmetric with zero diagonal (pair
`(u, v)` with `(v, u)` modulo 2). In `K_n` every off-diagonal distance is 1. In `P_n` each edge
changes the index by one, so every walk from `i` to `j` has length at least `|i - j|`, and the
straight walk attains it; the closed form follows by induction on `n`. For a connected graph each
off-diagonal distance is at least 1, with equality exactly on edges.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- Wiener index: half the sum of all graph distances `d(u, v)` over ordered pairs, i.e. the sum
over unordered pairs of distinct vertices. Unreachable pairs contribute `0` (Mathlib convention). -/
def wienerIndex (G : SimpleGraph V) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- CG-09.1. Twice the Wiener index is the sum of all entries of the distance matrix. -/
theorem two_mul_wienerIndex (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u, ∑ v, G.dist u v := by
  sorry

/-- CG-09.2. Complete graph `K_n`: `2 W(K_n) = n (n - 1)`. -/
theorem wienerIndex_top :
    2 * wienerIndex (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) := by
  sorry

/-- CG-09.3. In the path graph `P_n` the distance between `i` and `j` is `|i - j|`. -/
theorem pathGraph_dist {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - v.val) := by
  sorry

/-- CG-09.4. Path graph (n-alkane skeleton): `6 W(P_n) = n³ - n`. -/
theorem wienerIndex_pathGraph (n : ℕ) :
    6 * wienerIndex (pathGraph n) = n ^ 3 - n := by
  sorry

/-- CG-09.5. Lower bound: a connected graph on `n` vertices has `n (n - 1) ≤ 2 W(G)`. -/
theorem card_mul_le_two_mul_wienerIndex (G : SimpleGraph V) (hConn : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) ≤ 2 * wienerIndex G := by
  sorry

/-- CG-09.6. For a connected graph the lower bound is attained iff the graph is complete. -/
theorem two_mul_wienerIndex_eq_iff (G : SimpleGraph V) (hConn : G.Connected) :
    2 * wienerIndex G = Fintype.card V * (Fintype.card V - 1) ↔ G = ⊤ := by
  sorry

end Coelestis.ChemicalGraph
