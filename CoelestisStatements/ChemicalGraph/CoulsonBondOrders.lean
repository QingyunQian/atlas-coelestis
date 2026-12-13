import ChemPaperLib.QuantumChemistry.HohenbergKohnAndHuckel
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Coulson bond orders and π-electron populations (CG-07)

The finite Hückel model uses one orthonormal atomic orbital per vertex of a simple
graph, common site energy α, and common hopping β on every edge. The orbitals have
real coefficients and occupations in {0, 1, 2}. The theorem hypotheses express
orthonormality in coordinates and, for the energy identity, the Hückel eigenvalue
equation. The orbitals need not span the space.

Summing diagonal density entries gives the number of electrons by normalization.
The energy is the sum of occupied orbital energies. Pairing the two orientations
of each undirected edge in the energy expectation gives the factor of two.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.ChemicalGraph

open ChemPaperLib.QuantumChemistry.HohenbergKohnAndHuckel (hamiltonian)

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Charge-and-bond-order matrix entry. The diagonal is an electron population. -/
def coulsonBondOrder (occ : K → Fin 3) (c : K → V → ℝ) (r s : V) : ℝ :=
  ∑ k, (occ k : ℕ) * c k r * c k s

/-- Coulson π-electron population of an atom. -/
def coulsonPopulation (occ : K → Fin 3) (c : K → V → ℝ) (r : V) : ℝ :=
  coulsonBondOrder occ c r r

/-- The CG-02 Hückel matrix form αI + βA on an arbitrary finite simple graph. -/
def hueckelGraphHamiltonian [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℝ) : Matrix V V ℝ :=
  hamiltonian (β • G.adjMatrix ℝ) (fun _ => α)

/-- CG-07.1. The site populations sum to the number of π electrons. -/
theorem coulson_population_sum [DecidableEq K] (occ : K → Fin 3) (c : K → V → ℝ)
    (hOrthonormal : ∀ k l, (∑ r, c k r * c l r) = if k = l then 1 else 0) :
    ∑ r, coulsonPopulation occ c r = ∑ k, ((occ k : ℕ) : ℝ) := by
  sorry

/-- CG-07.2. The sum of occupied Hückel levels is Nα plus the bond-order term.
The order on the vertices selects one orientation of each edge. -/
theorem coulson_total_energy [LinearOrder V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (occ : K → Fin 3)
    (c : K → V → ℝ) (ε : K → ℝ)
    (hOrthonormal : ∀ k l, (∑ r, c k r * c l r) = if k = l then 1 else 0)
    (hEigen : ∀ k, (hueckelGraphHamiltonian G α β).mulVec (c k) = ε k • c k) :
    ∑ k, (occ k : ℕ) * ε k = α * (∑ k, ((occ k : ℕ) : ℝ)) +
      2 * β * ∑ r, ∑ s, if r < s ∧ G.Adj r s then coulsonBondOrder occ c r s else 0 := by
  sorry

end Coelestis.ChemicalGraph
