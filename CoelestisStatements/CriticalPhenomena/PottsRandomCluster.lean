import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Finite Potts and random-cluster partition functions (CP-15)

The graph is finite, simple and undirected. All `q` spin values are available at
every vertex, with a uniform dimensionless interaction `K = βJ` and no external
field. The Potts partition function uses the Hamiltonian `−J Σₑ δₑ`,
where `δₑ` is the equality indicator of the endpoint spins. Multiplying its
Boltzmann weights by `e^{-K|E|}` gives the convention with Hamiltonian
`J Σₑ (1 − δₑ)`. For `p = 1-e^{-K}`, these shifted weights expand over
open edge sets `A`, with one independent spin choice per connected component of
the spanning graph `(V,A)`, including each isolated vertex.

The polynomial identity holds for every real `K` and natural `q`, with the
usual physical range `K ≥ 0`, `q ≥ 1`. The setting uses free boundary conditions.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Coelestis.CriticalPhenomena

variable {V : Type*}

/-- The spanning subgraph whose open edges are exactly the elements of `A`. -/
def pottsOpenGraph (G : SimpleGraph V) (A : Finset G.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))

/-- The endpoint spins agree on the unordered edge `e`. -/
def pottsEdgeAligned {q : ℕ} (σ : V → Fin q) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => σ u = σ v, fun _ _ => propext eq_comm⟩ e

/-- Partition function for Boltzmann factors `exp (K * δ)` per edge. -/
noncomputable def pottsPartition [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (K : ℝ) : ℝ :=
  ∑ σ : V → Fin q, ∏ e : G.edgeSet,
    Real.exp (if pottsEdgeAligned σ e.val then K else 0)

/-- The random-cluster polynomial in the Bernoulli edge parameter `p`. -/
noncomputable def randomClusterPartition [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (p : ℝ) : ℝ :=
  ∑ A : Finset G.edgeSet, p ^ A.card * (1 - p) ^ (Fintype.card G.edgeSet - A.card) *
    (q : ℝ) ^ Nat.card (pottsOpenGraph G A).ConnectedComponent

/-- The number of spins compatible with the open edges is `q` to the component count. -/
theorem pottsCompatibleColorings_card [Finite V] (G : SimpleGraph V) (A : Finset G.edgeSet)
    (q : ℕ) :
    Nat.card {σ : V → Fin q // ∀ e ∈ A, pottsEdgeAligned σ e.val} =
      q ^ Nat.card (pottsOpenGraph G A).ConnectedComponent := by
  sorry

/-- The shifted Potts partition function equals the random-cluster partition function. -/
theorem shiftedPottsPartition_eq_randomCluster [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) (K : ℝ) :
    Real.exp (-K * Fintype.card G.edgeSet) * pottsPartition G q K =
      randomClusterPartition G q (1 - Real.exp (-K)) := by
  sorry

/-- The conventional Potts partition function retains the overall Boltzmann factor. -/
theorem pottsPartition_eq_randomCluster [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (q : ℕ) (K : ℝ) :
    pottsPartition G q K =
      Real.exp (K * Fintype.card G.edgeSet) * randomClusterPartition G q (1 - Real.exp (-K)) := by
  sorry

end Coelestis.CriticalPhenomena
