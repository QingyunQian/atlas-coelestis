import Coelestis.CriticalPhenomena.PottsRandomCluster

/-!
# Tests for CP-15 · Finite Potts and random-cluster representation

A single bond at positive coupling exercises the stated representation. Independent
checks count the connected components with the bond present or absent and verify the
Potts partition function for one color and at zero coupling.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Coelestis.CriticalPhenomena.Test

private def twoSites : SimpleGraph (Fin 2) := ⊤

private instance : DecidableRel twoSites.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- The representation applies with two colors and a nonzero coupling on one bond. -/
example : pottsPartition twoSites 2 1 =
    Real.exp (Fintype.card twoSites.edgeSet) * randomClusterPartition twoSites 2 (1 - Real.exp (-1)) := by
  simpa using pottsPartition_eq_randomCluster twoSites 2 1

/-- Closing the bond leaves two isolated vertices, both counted as components. -/
example : Nat.card (pottsOpenGraph twoSites ∅).ConnectedComponent = 2 := by
  rw [show pottsOpenGraph twoSites ∅ = ⊥ by simp [pottsOpenGraph, SimpleGraph.fromEdgeSet_empty]]
  let components : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift id fun _ _ h => SimpleGraph.reachable_bot.mp h
      invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
      left_inv := fun c => c.ind (fun _ => rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr components, Nat.card_fin]

/-- Opening the bond joins the two vertices into one component. -/
example : Nat.card (pottsOpenGraph twoSites Finset.univ).ConnectedComponent = 1 := by
  have hOpen : pottsOpenGraph twoSites Finset.univ = twoSites := by
    have hEdges : Subtype.val '' ((Finset.univ : Finset twoSites.edgeSet) :
        Set twoSites.edgeSet) = twoSites.edgeSet := by
      ext e
      simp
    rw [pottsOpenGraph, hEdges, SimpleGraph.fromEdgeSet_edgeSet]
  rw [hOpen, SimpleGraph.card_connectedComponent_eq_one_iff]
  exact SimpleGraph.connected_top

/-- With one color the single edge is always aligned, giving one weight `exp K`. -/
example (K : ℝ) : pottsPartition twoSites 1 K = Real.exp K := by
  have hCard : Fintype.card twoSites.edgeSet = 1 := by
    rw [SimpleGraph.card_edgeSet]
    change (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hWeight (σ : Fin 2 → Fin 1) (e : twoSites.edgeSet) :
      Real.exp (if pottsEdgeAligned σ e.val then K else 0) = Real.exp K := by
    refine e.val.ind ?_
    intro u v
    have hAligned : pottsEdgeAligned σ s(u, v) := Subsingleton.elim (σ u) (σ v)
    rw [ite_eq_left hAligned]
  simp [pottsPartition, hWeight, Finset.prod_const, hCard]

/-- At zero coupling the four spin configurations all have unit weight. -/
example : pottsPartition twoSites 2 0 = 4 := by
  have hWeight (σ : Fin 2 → Fin 2) (e : twoSites.edgeSet) :
      Real.exp (if pottsEdgeAligned σ e.val then 0 else 0) = 1 := by simp
  simp only [pottsPartition, hWeight, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

end Coelestis.CriticalPhenomena.Test
