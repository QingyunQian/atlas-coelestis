import Coelestis.Organic.HuckelMobius

/-!
# OR-02 · Signed annulene ring tests

Four- and six-site rings witness the hypotheses for both half-filled counts.
The four-site test checks the closing bond directly and the distinct orbital
energies of the first Fourier mode under the two boundary conditions.
-/

set_option autoImplicit false

namespace Coelestis.Organic.Test

open Module

example (v : Fin 4 → ℂ) :
    forwardShift 3 false v (Fin.last 3) = v 0 ∧
      forwardShift 3 true v (Fin.last 3) = -v 0 ∧
      backwardShift 3 true v 0 = -v (Fin.last 3) := by
  simp only [forwardShift, backwardShift, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_last,
    Fin.cases_zero, closureSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, and_self]

example : ringEnergy 3 false 0 (-1) 0 = -2 := by
  norm_num [ringEnergy, ringAngle]

example : ringEnergy 3 true 0 (-1) 0 = -Real.sqrt 2 := by
  norm_num [ringEnergy, ringAngle, Real.cos_pi_div_four]
  ring

example : ∃ b : Basis (Fin 4) ℂ (Fin 4 → ℂ), ∀ k,
    (ringHamiltonian 3 true 0 (-1)).HasEigenvector (ringEnergy 3 true 0 (-1) k : ℂ)
      (b k) :=
  ring_eigenbasis 3 true 0 (-1) (by decide)

example : (bondingIndices 3 false 0 (-1)).card = 1 ∧
    (nonbondingIndices 3 false 0 (-1)).card = 2 := by
  simpa using halfFilled_four_mul 3 1 false 0 (-1) (by decide) rfl (by norm_num)

example : (bondingIndices 3 true 0 (-1)).card = 2 ∧
    (nonbondingIndices 3 true 0 (-1)).card = 0 := by
  simpa using halfFilled_four_mul 3 1 true 0 (-1) (by decide) rfl (by norm_num)

example : (bondingIndices 5 false 0 (-1)).card = 3 ∧
    (nonbondingIndices 5 false 0 (-1)).card = 0 := by
  simpa using halfFilled_four_mul_add_two 5 1 false 0 (-1) (by decide) rfl (by norm_num)

example : (bondingIndices 5 true 0 (-1)).card = 2 ∧
    (nonbondingIndices 5 true 0 (-1)).card = 2 := by
  simpa using halfFilled_four_mul_add_two 5 1 true 0 (-1) (by decide) rfl (by norm_num)

end Coelestis.Organic.Test
