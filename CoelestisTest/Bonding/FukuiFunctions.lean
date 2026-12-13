import Coelestis.Bonding.FukuiFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for CB-08 · Finite-difference Fukui functions

Three cells have populations totaling 1, 2, and 3 electrons in the adjacent sectors.
The first two cells belong to atom 0 and the third belongs to atom 1. In this example
one cell loses population when an electron is added, and the two directional Fukui
functions give different condensed values.
-/

open scoped BigOperators

namespace Coelestis.Bonding.Test

private noncomputable def lowerDensity : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
private noncomputable def centralDensity : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
private noncomputable def upperDensity : Fin 3 → ℝ := ![1 / 4, 5 / 4, 3 / 2]
private def atomOfCell : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The three particle-number hypotheses hold together for the specified populations. -/
example : (∑ i, lowerDensity i) = (2 : ℝ) - 1 ∧
    (∑ i, centralDensity i) = 2 ∧ (∑ i, upperDensity i) = (2 : ℝ) + 1 := by
  norm_num [Fin.sum_univ_succ, lowerDensity, centralDensity, upperDensity]

/-- The local addition and removal values differ, and their mean is zero on cell 0. -/
example : fukuiPlus centralDensity upperDensity 0 = -(1 / 4 : ℝ) ∧
    fukuiMinus lowerDensity centralDensity 0 = 1 / 4 ∧
    fukuiRadical lowerDensity centralDensity upperDensity 0 = 0 := by
  norm_num [fukuiPlus, fukuiMinus, fukuiRadical, lowerDensity, centralDensity, upperDensity]

/-- Atom 0 groups two cells, with radical value halfway between addition and removal. -/
example : condenseFukui atomOfCell (fukuiPlus centralDensity upperDensity) 0 = 0 ∧
    condenseFukui atomOfCell (fukuiMinus lowerDensity centralDensity) 0 = 3 / 4 ∧
    condenseFukui atomOfCell (fukuiRadical lowerDensity centralDensity upperDensity) 0 = 3 / 8 := by
  simp only [condenseFukui, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num [atomOfCell, fukuiPlus, fukuiMinus, fukuiRadical, lowerDensity, centralDensity,
    upperDensity]

end Coelestis.Bonding.Test
