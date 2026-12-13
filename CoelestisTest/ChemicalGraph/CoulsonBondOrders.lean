import Coelestis.ChemicalGraph.CoulsonBondOrders

/-!
# CG-07 checks on ethylene

Two real orthonormal orbitals span the two sites of the one-edge graph. Two
electrons in the symmetric orbital give population one on each site, π bond
order one, and total π energy 2α + 2β. It is the bonding orbital for negative
hopping; the algebraic checks below allow arbitrary α and β.
-/

set_option autoImplicit false

noncomputable section

namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph
open ChemPaperLib.QuantumChemistry.HohenbergKohnAndHuckel (hamiltonian openChainH)

private abbrev ethylene : SimpleGraph (Fin 2) := ⊤

private def amplitude : ℝ := Real.sqrt 2 / 2

private theorem amplitude_mul_self : amplitude * amplitude = 1 / 2 := by
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold amplitude
  nlinarith

private def coeff : Fin 2 → Fin 2 → ℝ :=
  ![![amplitude, amplitude], ![amplitude, -amplitude]]

private def occupation : Fin 2 → Fin 3 := ![2, 0]

private def levels (α β : ℝ) : Fin 2 → ℝ := ![α + β, α - β]

private theorem ethylene_orthonormal (k l : Fin 2) :
    (∑ r, coeff k r * coeff l r) = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    norm_num [coeff, Fin.sum_univ_two, amplitude_mul_self]

example (α β : ℝ) : hueckelGraphHamiltonian ethylene α β = openChainH 2 α β := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    norm_num [hueckelGraphHamiltonian, hamiltonian, openChainH, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, SimpleGraph.top_adj, Fin.ext_iff]

private theorem ethylene_eigen (α β : ℝ) (k : Fin 2) :
    (hueckelGraphHamiltonian ethylene α β).mulVec (coeff k) = levels α β k • coeff k := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [hueckelGraphHamiltonian, hamiltonian, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, SimpleGraph.top_adj, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coeff, levels, Fin.ext_iff] <;> ring

example (r : Fin 2) : coulsonPopulation occupation coeff r = 1 := by
  fin_cases r <;>
    norm_num [coulsonPopulation, coulsonBondOrder, occupation, coeff, Fin.sum_univ_two] <;>
    nlinarith only [amplitude_mul_self]

example : coulsonBondOrder occupation coeff 0 1 = 1 := by
  norm_num [coulsonBondOrder, occupation, coeff, Fin.sum_univ_two]
  nlinarith only [amplitude_mul_self]

example (α β : ℝ) : (∑ k, (occupation k : ℕ) * levels α β k) = 2 * α + 2 * β := by
  norm_num [Fin.sum_univ_two, occupation, levels]
  ring

example (α β : ℝ) :
    (∑ k, (occupation k : ℕ) * levels α β k) =
      α * (∑ k, ((occupation k : ℕ) : ℝ)) +
        2 * β * ∑ r, ∑ s,
          if r < s ∧ ethylene.Adj r s then coulsonBondOrder occupation coeff r s else 0 :=
  coulson_total_energy ethylene α β occupation coeff (levels α β)
    ethylene_orthonormal (ethylene_eigen α β)

end CoelestisTest.ChemicalGraph
