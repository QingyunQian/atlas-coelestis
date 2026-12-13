import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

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

/-- The distance-matrix sum is even (symmetric matrix, zero diagonal). -/
theorem two_dvd_sum_dist (G : SimpleGraph V) : 2 ∣ ∑ u, ∑ v, G.dist u v := by
  rw [← ZMod.natCast_eq_zero_iff, ← Finset.sum_product']
  push_cast
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
  · intro p _
    rw [Prod.fst_swap, Prod.snd_swap, dist_comm]
    exact ZModModule.add_self _
  · intro p _ hp hswap
    apply hp
    have : p.1 = p.2 := by
      have := congrArg Prod.fst hswap; simpa using this.symm
    simp [this]

/-- CG-09.1. Twice the Wiener index is the sum of all entries of the distance matrix. -/
theorem two_mul_wienerIndex (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u, ∑ v, G.dist u v :=
  Nat.mul_div_cancel' (two_dvd_sum_dist G)

/-- CG-09.2. Complete graph `K_n`: `2 W(K_n) = n (n - 1)`. -/
theorem wienerIndex_top :
    2 * wienerIndex (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [two_mul_wienerIndex]
  simp only [dist_top]
  have hrow : ∀ u : V, (∑ v, if u = v then 0 else 1) = Fintype.card V - 1 := by
    intro u
    rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
    rw [show (univ.filter fun v => ¬u = v) = univ.erase u by ext; simp [eq_comm]]
    simp [card_erase_of_mem, card_univ]
  simp [hrow, card_univ]

/-- Every walk in the path graph is at least as long as the index gap. -/
theorem pathGraph_walk_length {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    u.val ≤ v.val + p.length ∧ v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    simp only [Walk.length_cons]
    omega

/-- The straight walk in the path graph: `d(i, j) ≤ j - i` for `i ≤ j`. -/
theorem pathGraph_dist_le {n : ℕ} (u v : Fin n) (huv : u.val ≤ v.val) :
    (pathGraph n).dist u v ≤ v.val - u.val := by
  have hconn : (pathGraph n).Connected :=
    connected_pathGraph.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt))
  obtain ⟨k, hk⟩ : ∃ k, v.val = u.val + k := ⟨v.val - u.val, by omega⟩
  induction k generalizing v with
  | zero =>
    have : v = u := Fin.ext (by omega)
    subst this; simp
  | succ k ih =>
    have hw : u.val + k < n := by omega
    obtain ⟨w, hwv⟩ : ∃ w : Fin n, w.val = u.val + k := ⟨⟨u.val + k, hw⟩, rfl⟩
    have h1 := ih w (by omega) hwv
    have hadj : (pathGraph n).Adj w v := by rw [pathGraph_adj]; omega
    have h2 := hconn.dist_triangle (u := u) (v := w) (w := v)
    rw [dist_eq_one_iff_adj.mpr hadj] at h2
    omega

/-- CG-09.3. In the path graph `P_n` the distance between `i` and `j` is `|i - j|`. -/
theorem pathGraph_dist {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - v.val) := by
  have hconn : (pathGraph n).Connected :=
    connected_pathGraph.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt))
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hlow := pathGraph_walk_length p
  rw [hp] at hlow
  rcases le_total u.val v.val with huv | hvu
  · have := pathGraph_dist_le u v huv
    omega
  · have := pathGraph_dist_le v u hvu
    rw [dist_comm] at this
    omega

/-- `2 Σ_{j<n} (n - j) = n (n + 1)`. -/
theorem two_mul_sum_range_sub (n : ℕ) : 2 * ∑ j ∈ range n, (n - j) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have : ∑ j ∈ range n, (n + 1 - j) = ∑ j ∈ range n, (n - j) + n := by
      rw [sum_congr rfl fun j hj => (show n + 1 - j = (n - j) + 1 by
        have := mem_range.mp hj; omega), sum_add_distrib]
      simp
    rw [this, show n + 1 - n = 1 by omega]
    nlinarith [ih]

/-- `3 Σ_{i,j<n} |i - j| + n = n³`. -/
theorem sum_natAbs_range (n : ℕ) :
    3 * (∑ i ∈ range n, ∑ j ∈ range n, Int.natAbs ((i : ℤ) - j)) + n = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ j ∈ range n, Int.natAbs ((n : ℤ) - j) = ∑ j ∈ range n, (n - j) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj; omega
    have hcol : ∑ i ∈ range n, Int.natAbs ((i : ℤ) - n) = ∑ j ∈ range n, (n - j) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj; omega
    have hgauss := two_mul_sum_range_sub n
    simp only [sum_range_succ, Finset.sum_add_distrib]
    rw [hrow, hcol]
    simp only [sub_self, Int.natAbs_zero, add_zero]
    nlinarith [ih, hgauss]

/-- CG-09.4. Path graph (n-alkane skeleton): `6 W(P_n) = n³ - n`. -/
theorem wienerIndex_pathGraph (n : ℕ) :
    6 * wienerIndex (pathGraph n) = n ^ 3 - n := by
  have h := two_mul_wienerIndex (pathGraph n)
  simp only [pathGraph_dist] at h
  have hsum : ∑ u : Fin n, ∑ v : Fin n, Int.natAbs ((u.val : ℤ) - v.val) =
      ∑ i ∈ range n, ∑ j ∈ range n, Int.natAbs ((i : ℤ) - j) := by
    calc _ = ∑ u : Fin n, ∑ j ∈ range n, Int.natAbs ((u.val : ℤ) - j) :=
          sum_congr rfl fun u _ =>
            Fin.sum_univ_eq_sum_range (fun j => Int.natAbs ((u.val : ℤ) - j)) n
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, Int.natAbs ((i : ℤ) - j)) n
  rw [hsum] at h
  have := sum_natAbs_range n
  omega

/-- CG-09.5. Lower bound: a connected graph on `n` vertices has `n (n - 1) ≤ 2 W(G)`. -/
theorem card_mul_le_two_mul_wienerIndex (G : SimpleGraph V) (hConn : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) ≤ 2 * wienerIndex G := by
  classical
  rw [← wienerIndex_top, two_mul_wienerIndex, two_mul_wienerIndex]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [dist_top]
  split_ifs with h
  · exact Nat.zero_le _
  · exact hConn.pos_dist_of_ne h

/-- CG-09.6. For a connected graph the lower bound is attained iff the graph is complete. -/
theorem two_mul_wienerIndex_eq_iff (G : SimpleGraph V) (hConn : G.Connected) :
    2 * wienerIndex G = Fintype.card V * (Fintype.card V - 1) ↔ G = ⊤ := by
  classical
  constructor
  · intro hEq
    rw [← wienerIndex_top, two_mul_wienerIndex, two_mul_wienerIndex] at hEq
    have hle : ∀ u ∈ (univ : Finset V), ∑ v, (⊤ : SimpleGraph V).dist u v ≤ ∑ v, G.dist u v :=
      fun u _ => sum_le_sum fun v _ => by
        rw [dist_top]; split_ifs with h
        · exact Nat.zero_le _
        · exact hConn.pos_dist_of_ne h
    have hrow := (sum_eq_sum_iff_of_le hle).mp hEq.symm
    ext u v
    simp only [top_adj]
    constructor
    · intro h; exact G.ne_of_adj h
    · intro hne
      have hcol := (sum_eq_sum_iff_of_le (fun v _ => by
        rw [dist_top]; split_ifs with h
        · exact Nat.zero_le _
        · exact hConn.pos_dist_of_ne h)).mp (hrow u (mem_univ u)) v (mem_univ v)
      simp only [dist_top, hne, ↓reduceIte] at hcol
      exact dist_eq_one_iff_adj.mp hcol.symm
  · rintro rfl
    exact wienerIndex_top

end Coelestis.ChemicalGraph
