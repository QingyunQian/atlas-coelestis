import Coelestis.SolidElectronic.NearlyFreeGap

/-!
# Tests for BS-03 · Nearly-free-electron gap `2|V_G|` at a Bragg plane

1. **The hypotheses can hold together**: the theorems take no hypotheses beyond real `ε₁, ε₂` and
   complex `V`; at the Bragg condition `ε₁ = ε₂ = 1` with `V = 1` the gap theorem applies and the
   Hamiltonian is Hermitian.
2. **Known answer**: `ε₁ = ε₂ = 1`, `V = 1` gives levels `0` and `2`, so the gap is `2 = 2|V|`.
3. **Known answer**: `ε₁ = 3`, `ε₂ = −3`, `V = 4` gives `√(3² + 4²) = 5`, levels `−5` and `5`, and
   a splitting `10 > 2|V| = 8` away from the Bragg plane.
4. **Known answer**: `V = 0` gives the uncoupled levels `ε₂` and `ε₁` when `ε₂ ≤ ε₁`.
-/

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic

/-- Test 1: the Bragg condition holds and the Hermiticity and gap theorems apply together. -/
example : (twoWaveHamiltonian 1 1 1).IsHermitian ∧
    upperBand 1 1 1 - lowerBand 1 1 1 = 2 * ‖(1 : ℂ)‖ :=
  ⟨twoWaveHamiltonian_isHermitian 1 1 1, (upperBand_sub_lowerBand_eq_iff 1 1 1).mpr rfl⟩

theorem halfSplitting_bragg : halfSplitting 1 1 1 = 1 := by
  simp [halfSplitting]

/-- Test 2: at the Bragg plane with `V = 1` the levels are `0` and `2`. -/
example : lowerBand 1 1 1 = 0 ∧ upperBand 1 1 1 = 2 := by
  simp only [lowerBand, upperBand, halfSplitting_bragg]; norm_num

theorem halfSplitting_345 : halfSplitting 3 (-3) 4 = 5 := by
  rw [halfSplitting, show ((3 : ℝ) - -3) / 2 = 3 by norm_num, show ‖(4 : ℂ)‖ = 4 by simp,
    show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 3: off the Bragg plane, levels `∓5` and splitting `10 > 8 = 2|V|`. -/
example : lowerBand 3 (-3) 4 = -5 ∧ upperBand 3 (-3) 4 = 5 ∧
    2 * ‖(4 : ℂ)‖ < upperBand 3 (-3) 4 - lowerBand 3 (-3) 4 := by
  simp only [lowerBand, upperBand, halfSplitting_345]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show ‖(4 : ℂ)‖ = 4 by simp]; norm_num

/-- Test 3, determinant form: `μ = 5` is a root of `det (H − μ)` for these numbers. -/
example : (twoWaveHamiltonian 3 (-3) 4 - (5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [det_sub_eq_zero_iff]
  right
  simp only [upperBand, halfSplitting_345]
  norm_num

/-- Test 4: with no coupling the levels are the free-electron energies `ε₂ ≤ ε₁`. -/
example : lowerBand 2 1 0 = 1 ∧ upperBand 2 1 0 = 2 := by
  have hs : halfSplitting 2 1 0 = 1 / 2 := by
    rw [halfSplitting, norm_zero, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
      show ((1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [lowerBand, upperBand, hs]; norm_num

end Coelestis.SolidElectronic.Test
