import Coelestis.Inorganic.AngularOverlap
import Mathlib.Tactic.FinCases

/-!
# Tests for IC-04 · Angular overlap model, σ-only

1. **The hypotheses can hold together** (the sum rule and the total-energy statement are not
   vacuous): every octahedral and every tetrahedral ligand direction is a unit vector, so
   `aomEnergy_sum` applies to both geometries.
2. **Known answers**: a single ligand on `ẑ` raises only `d_z²`, by `e_σ`; a single ligand on
   `(1, 1, 0)/√2` raises `d_xy` by `(3/4)e_σ` and `d_z²` by `(1/4)e_σ`, and leaves `d_x²−y²` at `0`.
3. **Cross-check of the sum rule**: the octahedral energies `3 + 3 + 0 + 0 + 0` add up to `6e_σ`,
   and the tetrahedral energies `0 + 0 + 4/3 + 4/3 + 4/3` add up to `4e_σ`, as `aomEnergy_sum`
   requires.
-/

namespace Coelestis.Inorganic.Test

open Coelestis.Inorganic

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem octahedral_unit (l : Fin 6) :
    octahedral l 0 ^ 2 + octahedral l 1 ^ 2 + octahedral l 2 ^ 2 = 1 := by
  fin_cases l <;> simp [octahedral]

theorem tetrahedral_unit (l : Fin 4) :
    tetrahedral l 0 ^ 2 + tetrahedral l 1 ^ 2 + tetrahedral l 2 ^ 2 = 1 := by
  have h3 : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, sqrt3_sq]; norm_num
  fin_cases l <;> simp [tetrahedral, h3] <;> norm_num

/-- Test 1: a unit ligand direction exists, so the sum rule is not vacuous. -/
example : ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 :=
  ⟨octahedral 4, octahedral_unit 4⟩

/-- Test 2a: one ligand on `ẑ` raises `d_z²` by `e_σ` and nothing else. -/
example (eσ : ℝ) :
    aomEnergy eσ (fun _ : Fin 1 => ![0, 0, 1]) .z2 = eσ ∧
      aomEnergy eσ (fun _ : Fin 1 => ![0, 0, 1]) .x2y2 = 0 ∧
      aomEnergy eσ (fun _ : Fin 1 => ![0, 0, 1]) .xy = 0 := by
  simp [aomEnergy, sigmaFactor]; norm_num

/-- Test 2b: one ligand on `(1, 1, 0)/√2`. -/
example (eσ : ℝ) :
    aomEnergy eσ (fun _ : Fin 1 => (1 / Real.sqrt 2) • ![1, 1, 0]) .xy = 3 / 4 * eσ ∧
      aomEnergy eσ (fun _ : Fin 1 => (1 / Real.sqrt 2) • ![1, 1, 0]) .z2 = 1 / 4 * eσ ∧
      aomEnergy eσ (fun _ : Fin 1 => (1 / Real.sqrt 2) • ![1, 1, 0]) .x2y2 = 0 := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp [aomEnergy, sigmaFactor, mul_pow, h2]
  norm_num [mul_comm]

/-- Test 3a: total octahedral energy `6e_σ`, from the sum rule. -/
example (eσ : ℝ) : ∑ i, aomEnergy eσ octahedral i = 6 * eσ := by
  rw [aomEnergy_sum eσ octahedral octahedral_unit]; norm_num

/-- Test 3b: total tetrahedral energy `4e_σ`, from the sum rule. -/
example (eσ : ℝ) : ∑ i, aomEnergy eσ tetrahedral i = 4 * eσ := by
  rw [aomEnergy_sum eσ tetrahedral tetrahedral_unit]; norm_num

/-- Test 3c: the octahedral orbital energies agree with that total (`3 + 3 + 0 + 0 + 0 = 6`). -/
example (eσ : ℝ) :
    aomEnergy eσ octahedral .z2 + aomEnergy eσ octahedral .x2y2 + aomEnergy eσ octahedral .xy +
      aomEnergy eσ octahedral .xz + aomEnergy eσ octahedral .yz = 6 * eσ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := aom_octahedral eσ
  rw [h1, h2, h3, h4, h5]; ring

/-- Test 3d: the tetrahedral orbital energies agree with that total (`3 · 4/3 = 4`). -/
example (eσ : ℝ) :
    aomEnergy eσ tetrahedral .z2 + aomEnergy eσ tetrahedral .x2y2 + aomEnergy eσ tetrahedral .xy +
      aomEnergy eσ tetrahedral .xz + aomEnergy eσ tetrahedral .yz = 4 * eσ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := aom_tetrahedral eσ
  rw [h1, h2, h3, h4, h5]; ring

end Coelestis.Inorganic.Test
