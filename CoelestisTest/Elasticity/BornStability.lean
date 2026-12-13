import Coelestis.Elasticity.BornStability

/-!
# Tests for EA-09 · Born stability criteria for a cubic crystal

1. **The hypotheses can hold together**: copper-like constants `C11 = 168`, `C12 = 121`,
   `C44 = 75` (GPa) satisfy the Born criteria, so the Voigt matrix is positive definite, the
   tensor form is stable and the bulk modulus `B = 410/3 ≈ 137` GPa is positive.
2. **Counterexample**: `C11 = 100`, `C12 = 150`, `C44 = 50` violates `C11 − C12 > 0`; the
   matrix is not positive definite and the tetragonal strain `(1, −1, 0, 0, 0, 0)` has energy
   `C11 − C12 = −50 < 0`.
3. **Known answer**: the energy of the uniform dilation `(1,1,1,0,0,0)` is
   `3 (C11 + 2 C12) / 2`, i.e. `615` for the copper-like constants.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Matrix

/-- Test 1: copper-like constants satisfy the Born criteria. -/
theorem copper_posDef : (cubicVoigt 168 121 75).PosDef :=
  (cubicVoigt_posDef_iff 168 121 75).mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- Test 1: the tensor form is stable for copper-like constants. -/
theorem copper_tensor_posDef :
    OMAI.PhyslibBridge.Elasticity.PosDef (OMAI.PhyslibBridge.Elasticity.cubic 168 121 75) :=
  (cubic_posDef_iff 168 121 75).mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- Test 1: the bulk modulus of the copper-like crystal is `410/3`. -/
theorem copper_bulk :
    OMAI.PhyslibBridge.Elasticity.voigtBulk (OMAI.PhyslibBridge.Elasticity.cubic 168 121 75) =
      410 / 3 ∧ (0 : ℝ) < 410 / 3 := by
  have h := bulkModulus_pos_of_posDef copper_posDef
  norm_num at h ⊢
  exact h

/-- Test 2: with `C12 > C11` the matrix is not positive definite. -/
theorem unstable_not_posDef : ¬ (cubicVoigt 100 150 50).PosDef := by
  rw [cubicVoigt_posDef_iff]
  norm_num

/-- Test 2: the tetragonal strain has energy `−50`. -/
theorem unstable_tetragonal_energy :
    voigtEnergy (cubicVoigt 100 150 50) ![1, -1, 0, 0, 0, 0] = -50 := by
  simp [voigtEnergy, cubicVoigt, dotProduct, mulVec, Fin.sum_univ_succ]
  norm_num

/-- Test 2: the general counterexample theorem applies. -/
example : voigtEnergy (cubicVoigt 100 150 50) ![1, -1, 0, 0, 0, 0] ≤ 0 :=
  (voigtEnergy_tetragonal_nonpos 50 (by norm_num)).2

/-- Test 3: energy of the uniform dilation for copper-like constants. -/
theorem copper_dilation_energy :
    voigtEnergy (cubicVoigt 168 121 75) ![1, 1, 1, 0, 0, 0] = 615 := by
  simp [voigtEnergy, cubicVoigt, dotProduct, mulVec, Fin.sum_univ_succ]
  norm_num

end Coelestis.Elasticity.Test
