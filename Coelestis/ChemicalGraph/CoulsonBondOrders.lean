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
  simp_rw [coulsonPopulation, coulsonBondOrder, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hOrthonormal]

private theorem sum_oriented_edges [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → V → ℝ) (hSymm : ∀ r s, p r s = p s r) :
    (∑ r, ∑ s, if G.Adj r s then p r s else 0) =
      2 * ∑ r, ∑ s, if r < s ∧ G.Adj r s then p r s else 0 := by
  let upper : V → V → ℝ := fun r s => if r < s ∧ G.Adj r s then p r s else 0
  have hSplit (r s : V) : (if G.Adj r s then p r s else 0) = upper r s + upper s r := by
    obtain hlt | rfl | hgt := lt_trichotomy r s
    · simp [upper, hlt, not_lt_of_gt hlt]
    · simp [upper]
    · simp [upper, not_lt_of_gt hgt, hgt, G.adj_comm, hSymm]
  simp_rw [hSplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r s => upper s r), two_mul]

/-- CG-07.2. The sum of occupied Hückel levels is Nα plus the bond-order term.
The order on the vertices selects one orientation of each edge. -/
theorem coulson_total_energy [LinearOrder V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (occ : K → Fin 3)
    (c : K → V → ℝ) (ε : K → ℝ)
    (hOrthonormal : ∀ k l, (∑ r, c k r * c l r) = if k = l then 1 else 0)
    (hEigen : ∀ k, (hueckelGraphHamiltonian G α β).mulVec (c k) = ε k • c k) :
    ∑ k, (occ k : ℕ) * ε k = α * (∑ k, ((occ k : ℕ) : ℝ)) +
      2 * β * ∑ r, ∑ s, if r < s ∧ G.Adj r s then coulsonBondOrder occ c r s else 0 := by
  let H := hueckelGraphHamiltonian G α β
  let p := coulsonBondOrder occ c
  have hOrbital (k : K) : (∑ r, c k r * (H.mulVec (c k)) r) = ε k := by
    change (∑ r, c k r * ((hueckelGraphHamiltonian G α β).mulVec (c k)) r) = _
    rw [hEigen k]
    change (∑ r, c k r * (ε k * c k r)) = _
    simp_rw [mul_left_comm (c k _) (ε k)]
    simp [← Finset.mul_sum, hOrthonormal]
  have hContract :
      (∑ k, (occ k : ℕ) * ε k) = ∑ r, ∑ s, H r s * p r s := by
    calc
      _ = ∑ k, ∑ r, ∑ s, H r s * ((occ k : ℕ) * c k r * c k s) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← hOrbital k]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        simp only [p, coulsonBondOrder, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hMatrix (r s : V) : H r s =
      (if G.Adj r s then β else 0) + (if r = s then α else 0) := by
    simp [H, hueckelGraphHamiltonian, hamiltonian, SimpleGraph.adjMatrix_apply, mul_ite,
      Matrix.diagonal_apply]
  have hPopulation : ∑ r, p r r = ∑ k, ((occ k : ℕ) : ℝ) :=
    coulson_population_sum occ c hOrthonormal
  have hSymm (r s : V) : p r s = p s r := by
    simp only [p, coulsonBondOrder, mul_assoc, mul_comm (c _ r) (c _ s)]
  calc
    _ = ∑ r, ∑ s, H r s * p r s := hContract
    _ = β * (∑ r, ∑ s, if G.Adj r s then p r s else 0) + α * ∑ r, p r r := by
      simp [hMatrix, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, mul_ite]
    _ = _ := by rw [sum_oriented_edges G p hSymm, hPopulation]; ring

end Coelestis.ChemicalGraph
