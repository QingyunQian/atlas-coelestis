import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Thermodynamic step energies of a four-electron OER / ORR cycle

The four one-electron steps use electronvolts for energies and volts for the
equilibrium potential. Cycle closure fixes the fourth step. The empirical
OH/OOH scaling relation is the hypothesis in `ModelAssumptions`.
-/

namespace Papers.ElectrocatalysisScalingWall

open scoped BigOperators

noncomputable section

/-- Step free energies `(ΔG₁, ΔG₂, ΔG₃, ΔG₄)` of the four-electron cycle
`* → *OH → *O → *OOH → *` at equilibrium potential `U`, in electronvolts,
in terms of the adsorbed-intermediate formation energies
`ΔG_OH`, `ΔG_O`, `ΔG_OOH`. The fourth step closes the cycle, so its energy is
`4 U - ΔG_OOH` — this is the thermodynamic identity `Σ ΔG_i = 4 U` in
disguise, and is proved as `oerSteps_sum`. -/
def oerSteps (dG_OH dG_O dG_OOH U : ℝ) : Fin 4 → ℝ :=
  ![dG_OH, dG_O - dG_OH, dG_OOH - dG_O, 4 * U - dG_OOH]

/-- Linear OH/OOH scaling with a fixed offset for the adsorbed intermediates. -/
structure ModelAssumptions (dG_OH dG_OOH c : ℝ) : Prop where
  scaling : dG_OOH = dG_OH + c

/-- The family of step vectors satisfying the linear scaling relation
`ΔG_OOH = ΔG_OH + c` identically, parametrised by `ΔG_OH = a` and `ΔG_O = b`.
Every admissible step vector of the scaling-constrained problem is of this form. -/
def oerScalingFamily (c U a b : ℝ) : Fin 4 → ℝ :=
  ![a, b - a, a + c - b, 4 * U - a - c]

/-- The `*OOH`-`*OH` scaling offset. -/
def scalingOffset (dG_OH dG_OOH : ℝ) : ℝ := dG_OOH - dG_OH

/-- Thermodynamic overpotential of an anodic (OER) cycle: the highest step energy
above the equilibrium potential. Formulated for an arbitrary finite step family
so that the sharp bound for general serial chains is a special case. -/
def theoOverpotentialOER {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty dG - U

/-- Thermodynamic overpotential of the reverse (ORR) cycle: the lowest step energy
below the equilibrium potential. `theoOverpotentialORR (oerSteps …) U` is the
overpotential of the same four step energies read in the discharge direction. -/
def theoOverpotentialORR {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ) : ℝ :=
  U - Finset.univ.inf' Finset.univ_nonempty dG

/-- `wall` is the sharp value of `f` over the admissible set `S`: it is a lower
bound and it is attained. -/
def IsSharpBound {α : Type*} (S : Set α) (f : α → ℝ) (wall : ℝ) : Prop :=
  (∀ x ∈ S, wall ≤ f x) ∧ ∃ x ∈ S, f x = wall

/-- The sharp wall as a closed form: `|c/2 - U|`. -/
def oerWall (c U : ℝ) : ℝ := |c / 2 - U|

/-- The unifying witness for both the OER and the ORR sharp bound: the step vector
with `ΔG_OH = 2U - c/2`, `ΔG_O = 2U`, i.e. `(2U - c/2, c/2, c/2, 2U - c/2)`. -/
def oerWitness (c U : ℝ) : Fin 4 → ℝ :=
  oerScalingFamily c U (2 * U - c / 2) (2 * U)

/-- A pair of elementary steps whose free energies are pinned to sum to `c t`. -/
def pairSum {m : ℕ} (dG : Fin m → Fin 2 → ℝ) (t : Fin m) : ℝ := dG t 0 + dG t 1

/-- Flattening of an `m`-pair chain to its `2m` individual steps. -/
def chainSteps {m : ℕ} (dG : Fin m → Fin 2 → ℝ) : Fin m × Fin 2 → ℝ := fun p => dG p.1 p.2

/-- Total driving force of an `m`-pair chain. -/
def chainTotal {m : ℕ} (dG : Fin m → Fin 2 → ℝ) : ℝ := ∑ t, pairSum dG t

end

end Papers.ElectrocatalysisScalingWall
