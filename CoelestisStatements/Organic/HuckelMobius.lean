import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# OR-02 · Periodic and antiperiodic annulenes

The model has one orbital at each of `n+1 ≥ 3` sites, real uniform on-site energy `α`,
and uniform real nearest-neighbor hopping `β` up to a sign on the closing bond.
`twisted = false` gives the periodic Hückel ring and `twisted = true` gives a single
opposite-sign closing bond in the Möbius ring. This is a fixed, independent-electron
model with equal hopping magnitudes. Complex Fourier modes diagonalize the linear map:
the boundary sign selects the phase, and the two shifts contribute inverse phases.
For half filling, there are as many electrons as sites, the hopping is negative,
and two electrons occupy each spatial orbital in increasing energy order. Counting
levels below and at `α` distinguishes a filled shell from partial occupation of two
degenerate levels. The model does not address geometric relaxation or experimental
aromaticity.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Organic

open Module

/-- Sign on the bond closing the ring. -/
def closureSign (twisted : Bool) : ℂ := if twisted then -1 else 1

/-- The forward shift, with the boundary sign applied only at the last site. -/
def forwardShift (n : ℕ) (twisted : Bool) : End ℂ (Fin (n + 1) → ℂ) where
  toFun v := Fin.lastCases (closureSign twisted * v 0) (fun i => v i.succ)
  map_add' v w := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mul_left_comm]

/-- The backward shift, with the same boundary sign applied at site zero. -/
def backwardShift (n : ℕ) (twisted : Bool) : End ℂ (Fin (n + 1) → ℂ) where
  toFun v := Fin.cases (closureSign twisted * v (Fin.last n)) (fun i => v i.castSucc)
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]

/-- One-electron Hamiltonian of the signed cycle. -/
def ringHamiltonian (n : ℕ) (twisted : Bool) (α β : ℝ) :
    End ℂ (Fin (n + 1) → ℂ) :=
  (α : ℂ) • LinearMap.id + (β : ℂ) • (forwardShift n twisted + backwardShift n twisted)

/-- Allowed angles start at zero in the Hückel ring and at half a step in the Möbius ring. -/
def ringAngle (n : ℕ) (twisted : Bool) (k : Fin (n + 1)) : ℝ :=
  (2 * (k.val : ℝ) + (if twisted then 1 else 0)) * Real.pi / ((n : ℝ) + 1)

/-- Orbital energy of a Fourier mode. -/
def ringEnergy (n : ℕ) (twisted : Bool) (α β : ℝ) (k : Fin (n + 1)) : ℝ :=
  α + 2 * β * Real.cos (ringAngle n twisted k)

/-- OR-02.1. The orbital energies, including multiplicity, in either boundary condition. -/
theorem ring_eigenbasis (n : ℕ) (twisted : Bool) (α β : ℝ) (_hsize : 2 ≤ n) :
    ∃ b : Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ),
      ∀ k, (ringHamiltonian n twisted α β).HasEigenvector (ringEnergy n twisted α β k : ℂ)
        (b k) := by
  sorry

/-- Mode indices whose orbital energies are strictly below the on-site energy. -/
def bondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun k => ringEnergy n twisted α β k < α)).map Fin.valEmbedding

/-- Mode indices whose orbital energies equal the on-site energy. -/
def nonbondingIndices (n : ℕ) (twisted : Bool) (α β : ℝ) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun k => ringEnergy n twisted α β k = α)).map Fin.valEmbedding

/-- OR-02.2. A half-filled `4m` ring closes its shell in the Möbius model. The
periodic model has two orbitals at the on-site energy and one fewer below it. -/
theorem halfFilled_four_mul (n m : ℕ) (twisted : Bool) (α β : ℝ)
    (hsize : 2 ≤ n) (hcount : n + 1 = 4 * m) (hβ : β < 0) :
    (bondingIndices n twisted α β).card = (if twisted then 2 * m else 2 * m - 1) ∧
      (nonbondingIndices n twisted α β).card = (if twisted then 0 else 2) := by
  sorry

/-- OR-02.3. A half-filled `4m+2` ring closes its shell in the Hückel model. The
antiperiodic model has two orbitals at the on-site energy and one fewer below it. -/
theorem halfFilled_four_mul_add_two (n m : ℕ) (twisted : Bool) (α β : ℝ)
    (hsize : 2 ≤ n) (hcount : n + 1 = 4 * m + 2) (hβ : β < 0) :
    (bondingIndices n twisted α β).card = (if twisted then 2 * m else 2 * m + 1) ∧
      (nonbondingIndices n twisted α β).card = (if twisted then 2 else 0) := by
  sorry

end Coelestis.Organic
