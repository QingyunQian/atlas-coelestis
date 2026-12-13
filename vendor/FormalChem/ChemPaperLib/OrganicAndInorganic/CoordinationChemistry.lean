import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Crystal-field energies and electron counting

## ModelAssumptions

An ideal crystal field splits the five d orbitals into a triplet and a doublet.
The octahedral and tetrahedral splitting parameters are independent. The model
uses only the splitting and a constant pairing cost, omitting Racah parameters,
nephelauxetic effects, spin-orbit coupling, and Jahn–Teller distortions.

The d shell holds at most ten electrons. Within each degenerate subshell, electrons
occupy distinct orbitals before pairing. Each pair in either spin configuration
incurs the same cost relative to the free-ion reference. In the ligand count,
each ligand donates two electrons and the metal contributes its d electrons.

## High-spin filling and spin crossover

At d⁶ the sixth high-spin electron pairs in the triplet. Counting pairs in both
configurations gives a low-spin energy advantage precisely when the splitting
exceeds the pairing cost for d⁴ through d⁷.
-/

noncomputable section

namespace ChemPaperLib.OrganicAndInorganic.CoordinationChemistry

/-- Octahedral CFSE for occupations of the lower triplet and upper doublet. -/
def cfseO (Δ : ℝ) (nT2g nEg : ℕ) : ℝ :=
  (nT2g : ℝ) * (-(2 / 5) * Δ) + (nEg : ℝ) * ((3 / 5) * Δ)

/-- Tetrahedral CFSE for occupations of the upper triplet and lower doublet. -/
def cfseT (Δt : ℝ) (nT2 nE : ℕ) : ℝ :=
  (nT2 : ℝ) * ((2 / 5) * Δt) + (nE : ℝ) * (-(3 / 5) * Δt)

/-- High-spin octahedral occupations, with the second pass starting in the triplet. -/
def hsOcc (n : ℕ) : ℕ × ℕ :=
  let t2g := min n 3 + min (n - 5) 3
  (t2g, n - t2g)

/-- Low-spin octahedral occupations, filling the triplet to capacity first. -/
def lsOcc (n : ℕ) : ℕ × ℕ := (min n 6, n - min n 6)

/-- Number of electron pairs, after single occupation within each subshell. -/
def pairCount (nT2g nEg : ℕ) : ℕ := (nT2g - 3) + (nEg - 2)

/-- High-spin energy including the cost of all electron pairs. -/
def energyHS (Δ P : ℝ) (n : ℕ) : ℝ :=
  cfseO Δ (hsOcc n).1 (hsOcc n).2 + (pairCount (hsOcc n).1 (hsOcc n).2 : ℝ) * P

/-- Low-spin energy with the same pairing reference as the high-spin energy. -/
def energyLS (Δ P : ℝ) (n : ℕ) : ℝ :=
  cfseO Δ (lsOcc n).1 (lsOcc n).2 + (pairCount (lsOcc n).1 (lsOcc n).2 : ℝ) * P

theorem barycenter_oct (Δ : ℝ) : 3 * (-(2 / 5) * Δ) + 2 * ((3 / 5) * Δ) = 0 := by
  ring

theorem barycenter_tet (Δt : ℝ) : 2 * (-(3 / 5) * Δt) + 3 * ((2 / 5) * Δt) = 0 := by
  ring

theorem barycenter_general (a b : ℝ) (h : 3 * a + 2 * b = 0) (x y : ℕ) :
    (x : ℝ) * a + (y : ℝ) * b = b * ((y : ℝ) - 2 / 3 * (x : ℝ)) := by
  have ha : a = -(2 / 3) * b := by linarith
  rw [ha]
  ring

theorem cfseO_eq (Δ : ℝ) (x y : ℕ) :
    cfseO Δ x y = (3 / 5) * Δ * ((y : ℝ) - 2 / 3 * (x : ℝ)) := by
  exact barycenter_general _ _ (barycenter_oct Δ) x y

theorem hsOcc_values :
    hsOcc 4 = (3, 1) ∧ hsOcc 5 = (3, 2) ∧ hsOcc 6 = (4, 2) ∧ hsOcc 7 = (5, 2) ∧
      hsOcc 8 = (6, 2) ∧ hsOcc 9 = (6, 3) ∧ hsOcc 10 = (6, 4) := by
  decide

theorem hsOcc_capacity (n : ℕ) (hn : n ≤ 10) :
    (hsOcc n).1 ≤ 6 ∧ (hsOcc n).2 ≤ 4 ∧ (hsOcc n).1 + (hsOcc n).2 = n := by
  interval_cases n <;> decide

theorem crossover_d4 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 4 < energyHS Δ P 4 ↔ P < Δ := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

theorem crossover_d5 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 5 < energyHS Δ P 5 ↔ 2 * P - 2 * Δ < 0 := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

theorem crossover_d6 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 6 < energyHS Δ P 6 ↔ 2 * P - 2 * Δ < 0 := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

theorem crossover_d7 (Δ P : ℝ) (_hΔ : 0 < Δ) (_hP : 0 < P) :
    energyLS Δ P 7 < energyHS Δ P 7 ↔ P < Δ := by
  norm_num [energyLS, energyHS, cfseO, hsOcc, lsOcc, pairCount]
  constructor <;> intro h <;> linarith only [h]

theorem cfseHS_extremum (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (hn : n ≤ 10) :
    -(6 / 5) * Δ ≤ cfseO Δ (hsOcc n).1 (hsOcc n).2 ∧
      (cfseO Δ (hsOcc n).1 (hsOcc n).2 = -(6 / 5) * Δ ↔ n = 3 ∨ n = 8) := by
  interval_cases n <;> norm_num [hsOcc, cfseO] <;>
    constructor <;> linarith

theorem cfseLS_extremum (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (hn : n ≤ 10) :
    -(12 / 5) * Δ ≤ cfseO Δ (lsOcc n).1 (lsOcc n).2 ∧
      (cfseO Δ (lsOcc n).1 (lsOcc n).2 = -(12 / 5) * Δ ↔ n = 6) := by
  interval_cases n <;> norm_num [lsOcc, cfseO] <;>
    constructor <;> linarith

theorem eighteen_electron (n L : ℕ) (hn : n ≤ 10) :
    n + 2 * L = 18 ↔ L = (18 - n) / 2 ∧ Even (18 - n) := by
  rw [Nat.even_iff]
  omega

theorem no_eighteen_of_odd (n L : ℕ) (hodd : n % 2 = 1) : n + 2 * L ≠ 18 := by
  omega

end ChemPaperLib.OrganicAndInorganic.CoordinationChemistry
