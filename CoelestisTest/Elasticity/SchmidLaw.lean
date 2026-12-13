import Coelestis.Elasticity.SchmidLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for EA-07 · Schmid law

Slip system: plane normal `n = e₂`, slip direction `s = e₁` (so `s·n = 0`).

1. **The hypotheses can hold together**: `s`, `n` are orthonormal and the `45°` axis
   `t₄₅ = (e₁ + e₂)/√2` is a unit vector with nonzero Schmid factor.
2. **Known answer** (`φ = λ = 45°`): `m = 1/2`, `σ_y = 2 τ_c`, and a load `σ = 10` resolves to
   `τ = 5`.
3. **Known answer** (`φ = 60°`, `λ = 30°`): `t = (√3/2, 1/2, 0)` has `t·n = cos 60°`,
   `t·s = cos 30°` and `m = √3/4`.
4. **Known answer** (`φ = 0`): loading along the plane normal gives `m = 0` (no resolved shear).
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Matrix

/-- Slip direction `s = e₁`. -/
def sDir : Fin 3 → ℝ := ![1, 0, 0]

/-- Slip-plane normal `n = e₂`. -/
def nDir : Fin 3 → ℝ := ![0, 1, 0]

/-- Loading axis at `45°` to both `s` and `n`. -/
noncomputable def t45 : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]

/-- Loading axis with `φ = 60°` (to `n`) and `λ = 30°` (to `s`). -/
noncomputable def t6030 : Fin 3 → ℝ := ![Real.sqrt 3 / 2, 1 / 2, 0]

theorem sDir_unit : sDir ⬝ᵥ sDir = 1 := by simp [sDir, dotProduct, Fin.sum_univ_three]
theorem nDir_unit : nDir ⬝ᵥ nDir = 1 := by simp [nDir, dotProduct, Fin.sum_univ_three]
theorem sDir_nDir : sDir ⬝ᵥ nDir = 0 := by simp [sDir, nDir, dotProduct, Fin.sum_univ_three]

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem t45_unit : t45 ⬝ᵥ t45 = 1 := by
  simp only [t45, dotProduct, Fin.sum_univ_three]
  simp
  field_simp
  rw [sqrt2_sq]; norm_num

theorem t45_dot_s : t45 ⬝ᵥ sDir = 1 / Real.sqrt 2 := by
  simp [t45, sDir, dotProduct, Fin.sum_univ_three]

theorem t45_dot_n : t45 ⬝ᵥ nDir = 1 / Real.sqrt 2 := by
  simp [t45, nDir, dotProduct, Fin.sum_univ_three]

/-- Test 2: `φ = λ = 45°` gives the maximal Schmid factor `1/2`. -/
theorem schmidFactor_t45 : schmidFactor t45 sDir nDir = 1 / 2 := by
  rw [schmidFactor, t45_dot_s, t45_dot_n, abs_of_pos (by positivity)]
  field_simp
  rw [sqrt2_sq]

/-- Test 1: all hypotheses of the bound and of the yield law hold together. -/
theorem hypotheses_consistent :
    t45 ⬝ᵥ t45 = 1 ∧ sDir ⬝ᵥ sDir = 1 ∧ nDir ⬝ᵥ nDir = 1 ∧ sDir ⬝ᵥ nDir = 0 ∧
      0 < schmidFactor t45 sDir nDir := by
  refine ⟨t45_unit, sDir_unit, nDir_unit, sDir_nDir, ?_⟩
  rw [schmidFactor_t45]; norm_num

/-- Test 2: at `45°` the yield stress is exactly `2 τ_c` (the lower bound is sharp). -/
theorem yieldStress_t45 (τc : ℝ) : yieldStress τc t45 sDir nDir = 2 * τc := by
  rw [yieldStress, schmidFactor_t45]; ring

/-- Test 2: `σ = 10` along `t₄₅` resolves to `τ = 5` on the slip system. -/
theorem resolvedShear_t45 :
    resolvedShearStress (uniaxialStress 10 t45) sDir nDir = 5 := by
  rw [resolvedShearStress_uniaxialStress, t45_dot_s, t45_dot_n]
  field_simp
  rw [sqrt2_sq]; norm_num

/-- Test 3: `t·n = cos 60°` and `t·s = cos 30°`. -/
theorem t6030_angles :
    t6030 ⬝ᵥ nDir = Real.cos (Real.pi / 3) ∧ t6030 ⬝ᵥ sDir = Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_three, Real.cos_pi_div_six]
  constructor <;> simp [t6030, nDir, sDir, dotProduct, Fin.sum_univ_three]

theorem t6030_unit : t6030 ⬝ᵥ t6030 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [t6030, dotProduct, Fin.sum_univ_three]
  simp
  nlinarith [h3]

/-- Test 3: `φ = 60°`, `λ = 30°` gives `m = √3/4`. -/
theorem schmidFactor_t6030 : schmidFactor t6030 sDir nDir = Real.sqrt 3 / 4 := by
  have hs : t6030 ⬝ᵥ sDir = Real.sqrt 3 / 2 := by
    simp [t6030, sDir, dotProduct, Fin.sum_univ_three]
  have hn : t6030 ⬝ᵥ nDir = 1 / 2 := by
    simp [t6030, nDir, dotProduct, Fin.sum_univ_three]
  rw [schmidFactor, hs, hn, abs_of_pos (by positivity)]
  ring

/-- Test 4: loading along the plane normal (`φ = 0`, `λ = 90°`) gives no resolved shear. -/
theorem schmidFactor_normal : schmidFactor nDir sDir nDir = 0 := by
  simp [schmidFactor, sDir, nDir, dotProduct, Fin.sum_univ_three]

end Coelestis.Elasticity.Test
