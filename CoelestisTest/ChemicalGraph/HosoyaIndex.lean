import Coelestis.ChemicalGraph.HosoyaIndex

/-!
# Tests for CG-10 · Hosoya index

1. **The hypotheses can hold together** (the statements are not vacuous): in the ethane skeleton
   `P_2` the vertices `0, 1` are adjacent and `1` is a leaf attached to `0`; in the triangle `K_3`
   every two edges share a vertex.
2. **Known answers** (Hosoya 1971 counts): edgeless graph `Z = 1`; `K_2 = P_2` (ethane) `Z = 2`;
   n-butane `Z(P_4) = 5`; n-hexane `Z(P_6) = 13`; isobutane skeleton `K_{1,3}` `Z = 4`;
   benzene skeleton `C_6` `Z = 18`; triangle `K_3` `Z = 4`, which agrees with the cycle formula
   `Z(C_3) = L_3 = 4` (two independent routes to the same number).
-/

namespace Coelestis.ChemicalGraph.Test

open SimpleGraph

/-- Test 1a: an edge with a leaf end exists (ethane skeleton `P_2`). -/
example : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)

example : ∀ w, (pathGraph 2).Adj 1 w → w = 0 := by
  intro w hw
  rw [pathGraph_adj] at hw
  ext
  simp only [Fin.val_one, Fin.val_zero] at hw ⊢
  omega

/-- Test 1b: in the triangle every two edges meet. -/
theorem top_fin3_edges_meet : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
    ∀ f ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, ∃ x, x ∈ e ∧ x ∈ f := by
  intro e he f hf
  induction e using Sym2.ind with
  | _ a b =>
  induction f using Sym2.ind with
  | _ c d =>
  rw [mem_edgeSet, top_adj] at he hf
  simp only [Sym2.mem_iff]
  revert a b c d
  decide

/-- Test 2a: the edgeless graph on five atoms. -/
example : hosoyaIndex (⊥ : SimpleGraph (Fin 5)) = 1 := hosoyaIndex_bot

/-- Test 2b: `K_2` (one bond): the empty matching and the bond itself. -/
example : hosoyaIndex (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have : (⊤ : SimpleGraph (Fin 2)) = pathGraph 2 := by
    ext a b
    rw [top_adj, pathGraph_adj]
    revert a b
    decide
  rw [this, hosoyaIndex_pathGraph]
  rfl

/-- Test 2c: n-butane. -/
example : hosoyaIndex (pathGraph 4) = 5 := by
  rw [hosoyaIndex_pathGraph]
  rfl

/-- Test 2d: n-hexane. -/
example : hosoyaIndex (pathGraph 6) = 13 := by
  rw [hosoyaIndex_pathGraph]
  rfl

/-- Test 2e: isobutane skeleton `K_{1,3}`. -/
example : hosoyaIndex (starGraph (0 : Fin 4)) = 4 := hosoyaIndex_starGraph_fin 3

/-- Test 2f: benzene skeleton `C_6`. -/
example : hosoyaIndex (cycleGraph 6) = 18 := by
  rw [hosoyaIndex_cycleGraph 3]
  rfl

/-- Test 2g: the triangle by the "all edges meet" count, `3 + 1`. -/
example : hosoyaIndex (⊤ : SimpleGraph (Fin 3)) = 4 := by
  rw [hosoyaIndex_of_edges_meet _ top_fin3_edges_meet, Set.ncard_eq_toFinset_card',
    Set.toFinset_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  rfl

/-- Test 2h: the same number from the cycle formula, `Z(C_3) = F_2 + F_4 = 1 + 3`. -/
example : hosoyaIndex (cycleGraph 3) = 4 := by
  rw [hosoyaIndex_cycleGraph 0]
  rfl

end Coelestis.ChemicalGraph.Test
