import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.ZMod.Basic

/-! # Molecular graphs

## ModelAssumptions

* A finite simple graph represents the σ skeleton, with one edge per bonded pair.
  Bond-order excess counts one unit for each additional π bond.
* The hydrogen count models a single-bonded, tetravalent carbon skeleton with
  degree at most four at each vertex and hydrogen filling the remaining valences.
* For alternant hydrocarbons, the two vertex classes of the conjugated skeleton
  carry parity labels in `ZMod 2`.
-/

namespace ChemPaperLib.Structure.MolecularGraph

noncomputable section

open scoped BigOperators

variable {V : Type*}

/-- Number of independent cycles in the σ skeleton. -/
def cycleRank [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] : ℤ :=
  (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + (Fintype.card G.ConnectedComponent : ℤ)

/-- Index of hydrogen deficiency including the supplied bond-order excess. -/
def totalIHD [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] (bondExcess : ℤ) : ℤ :=
  cycleRank G + bondExcess

/-- Sum of the unused valences in the tetravalent carbon model. -/
def hydrogenCount [Fintype V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] : ℤ :=
  ∑ v, (4 - (G.degree v : ℤ))

/-- A two-coloring advances the parity label by one along each edge. -/
def IsTwoColoring (G : SimpleGraph V) (c : V → ZMod 2) : Prop :=
  ∀ v w, G.Adj v w → c w = c v + 1

theorem cycleRank_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] : 0 ≤ cycleRank G := by
  have h : Nat.card V ≤ G.edgeSet.ncard + Fintype.card G.ConnectedComponent := by
    rw [← G.sum_connectedComponent_ncard_supp, ← G.sum_connectedComponent_ncard_edgeSet,
      Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at h
  rw [cycleRank, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  omega

theorem cycleRank_eq_zero_of_isAcyclic [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] (h : G.IsAcyclic) : cycleRank G = 0 := by
  have hcard := h.ncard_edgeSet_add_card_connectedComponent
  simp only [Nat.card_eq_fintype_card] at hcard
  rw [cycleRank, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  omega

private theorem hydrogenCount_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [∀ v, Fintype (G.neighborSet v)] :
    hydrogenCount G = 4 * (Fintype.card V : ℤ) - 2 * G.edgeFinset.card := by
  have h : ∑ v, (G.degree v : ℤ) = 2 * G.edgeFinset.card := by
    have hnat : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
      simpa only [← SimpleGraph.ncard_neighborSet, SimpleGraph.edgeFinset_card,
        Set.fintypeCard_eq_ncard] using G.sum_degrees_eq_twice_card_edges
    exact_mod_cast hnat
  simp [hydrogenCount, Finset.sum_sub_distrib, h, mul_comm]

theorem alkane_hydrogenCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [∀ v, Fintype (G.neighborSet v)] (h : G.IsTree) :
    hydrogenCount G = 2 * (Fintype.card V : ℤ) + 2 := by
  rw [hydrogenCount_eq]
  have hcard := h.card_edgeFinset
  omega

theorem tree_leaves_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [∀ v, Fintype (G.neighborSet v)] (h : G.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    2 ≤ (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u, v, huv, hu, hv⟩ := h.exists_ne_and_degree_eq_one
  exact Finset.one_lt_card_iff.mpr ⟨u, v, by simpa using hu, by simpa using hv, huv⟩

/-- In the one-vertex tree, natural subtraction truncates before the component is added. -/
theorem nat_truncation_single_vertex :
    (((0 : ℕ) - 1 + 1) = 1) ∧ (((0 : ℤ) - 1 + 1) = 0) := by decide

theorem isTree_of_connected_and_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Finite V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : Nat.card G.edgeSet + 1 = Nat.card V) : G.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

theorem isTree_of_connected_and_hydrogenCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [∀ v, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (hH : hydrogenCount G = 2 * (Fintype.card V : ℤ) + 2) :
    G.IsTree := by
  apply isTree_of_connected_and_card G hconn
  rw [hydrogenCount_eq, G.edgeFinset_card] at hH
  simp only [Nat.card_eq_fintype_card]
  omega

theorem walk_parity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : V → ZMod 2} (hc : IsTwoColoring G c)
    {u v : V} (p : G.Walk u v) : c v = c u + (p.length : ZMod 2) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [ih, hc _ _ e, SimpleGraph.Walk.length_cons, Nat.cast_add_one]
    ac_rfl

theorem even_closed_walk [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : V → ZMod 2} (hc : IsTwoColoring G c)
    {u : V} (p : G.Walk u u) : Even p.length := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa using (walk_parity G hc p).symm

/-- Five-membered σ ring. -/
def C5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j => (i.val + 1) % 5 = j.val

/-- Six-membered σ ring. -/
def C6 : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j => (i.val + 1) % 6 = j.val

theorem C5_not_twoColorable : ¬∃ c : Fin 5 → ZMod 2, IsTwoColoring C5 c := by
  rintro ⟨c, hc⟩
  have edge : ∀ i : Fin 5, C5.Adj i (i + 1) := by
    simp only [C5, SimpleGraph.fromRel_adj]
    decide
  let ringWalk : C5.Walk 0 0 :=
    .cons (edge 0) (.cons (edge 1) (.cons (edge 2) (.cons (edge 3) (.cons (edge 4) .nil))))
  have h : Even 5 := even_closed_walk C5 hc ringWalk
  exact (by decide : ¬Even 5) h

theorem C6_twoColorable : ∃ c : Fin 6 → ZMod 2, IsTwoColoring C6 c := by
  refine ⟨fun i => (i.val : ZMod 2), ?_⟩
  unfold IsTwoColoring C6
  simp only [SimpleGraph.fromRel_adj]
  decide

end
end ChemPaperLib.Structure.MolecularGraph
