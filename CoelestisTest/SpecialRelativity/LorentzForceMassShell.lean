import Coelestis.SpecialRelativity.LorentzForceMassShell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for SR-07 · The Lorentz-force equation of motion preserves the mass shell

1. **The hypotheses can hold together** (the statements are not vacuous): with `c = m = q = 1`,
   `E⃗ = 0` and `B⃗ = (0, 0, -1)`, the circular motion `p(τ) = (√2, cos τ, sin τ, 0)` solves
   `dp/dτ = (q/m) F p` (gyration in a uniform magnetic field), and
   `⟪p(0), p(0)⟫ₘ = 2 - 1 = 1 = m²c²`.
   The main theorem then gives `⟪p(τ), p(τ)⟫ₘ = 1` for every `τ`.
2. **Known answer** (pure electric field): for `c = 2`, `E⃗ = (2, 0, 0)`, `B⃗ = 0`, the field tensor
   sends the time unit vector `(1, 0, 0, 0)` to `(0, E₁/c, 0, 0) = (0, 1, 0, 0)`.
3. **Known answer** (pure magnetic field): for `B⃗ = (0, 0, 1)`, `E⃗ = 0`, the field tensor sends
   `(0, 1, 0, 0)` to `(0, 0, -1, 0)`, i.e. `x̂ × ẑ = -ŷ`.
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-- A four-vector from its time component and its three space components. -/
def vec (t x y z : ℝ) : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => t) ![x, y, z] μ

theorem fieldTensor_apply (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) (x : Lorentz.Vector 3)
    (μ : Fin 1 ⊕ Fin 3) : fieldTensor c E B x μ = (fieldTensorMatrix c E B).mulVec x μ := rfl

/-- `B⃗ = (0, 0, -1)`. -/
noncomputable def Bdown : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]

/-- The gyrating four-momentum `p(τ) = (√2, cos τ, sin τ, 0)`. -/
noncomputable def pGyro (τ : ℝ) : Lorentz.Vector 3 :=
  vec (Real.sqrt 2) 0 0 0 + Real.cos τ • vec 0 1 0 0 + Real.sin τ • vec 0 0 1 0

/-- Test 1a: `p(τ)` solves `dp/dτ = (q/m) F p` with `q = m = c = 1`, `E⃗ = 0`, `B⃗ = (0, 0, -1)`. -/
theorem pGyro_eom (τ : ℝ) :
    HasDerivAt pGyro (((1 : ℝ) / 1) • fieldTensor 1 0 Bdown (pGyro τ)) τ := by
  have h := ((hasDerivAt_const τ (vec (Real.sqrt 2) 0 0 0)).add
    ((Real.hasDerivAt_cos τ).smul_const (vec 0 1 0 0))).add
    ((Real.hasDerivAt_sin τ).smul_const (vec 0 0 1 0))
  convert h using 1
  · funext s; rfl
  · apply Lorentz.Vector.eq_of_apply_eq
    rintro (i | i) <;> fin_cases i <;>
      simp [fieldTensor_apply, fieldTensorMatrix, Matrix.mulVec, dotProduct, pGyro, vec, Bdown,
        Fin.sum_univ_three]

/-- Test 1b: `p(0)` is on the mass shell `⟪p, p⟫ₘ = m²c² = 1`. -/
theorem pGyro_zero_shell : ⟪pGyro 0, pGyro 0⟫ₘ = (1 : ℝ) ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord]
  simp [pGyro, vec, Fin.sum_univ_three]
  norm_num

/-- Test 1c: the main theorem applies, so `p(τ)` stays on the mass shell. -/
theorem pGyro_shell (τ : ℝ) : ⟪pGyro τ, pGyro τ⟫ₘ = (1 : ℝ) ^ 2 * 1 ^ 2 :=
  lorentzForce_mass_shell_fields (E := fun _ => 0) (B := fun _ => Bdown) pGyro_eom
    pGyro_zero_shell τ

/-- Test 1d: direct check of test 1c, `2 - cos² τ - sin² τ = 1`. -/
example (τ : ℝ) : ⟪pGyro τ, pGyro τ⟫ₘ = 1 := by
  rw [minkowskiProduct_toCoord]
  simp [pGyro, vec, Fin.sum_univ_three]
  nlinarith [Real.cos_sq_add_sin_sq τ]

/-- Test 2: a pure electric field `E⃗ = (2, 0, 0)` with `c = 2` maps `(1, 0, 0, 0)` to
`(0, 1, 0, 0)`. -/
theorem fieldTensor_electric :
    fieldTensor 2 (WithLp.toLp 2 ![2, 0, 0]) 0 (vec 1 0 0 0) = vec 0 1 0 0 := by
  apply Lorentz.Vector.eq_of_apply_eq
  rintro (i | i) <;> fin_cases i <;>
    simp [fieldTensor_apply, fieldTensorMatrix, Matrix.mulVec, dotProduct, vec, Fin.sum_univ_three]

/-- Test 3: a pure magnetic field `B⃗ = (0, 0, 1)` maps `(0, 1, 0, 0)` to `(0, 0, -1, 0)`. -/
theorem fieldTensor_magnetic :
    fieldTensor 1 0 (WithLp.toLp 2 ![0, 0, 1]) (vec 0 1 0 0) = vec 0 0 (-1) 0 := by
  apply Lorentz.Vector.eq_of_apply_eq
  rintro (i | i) <;> fin_cases i <;>
    simp [fieldTensor_apply, fieldTensorMatrix, Matrix.mulVec, dotProduct, vec, Fin.sum_univ_three]

end Coelestis.SpecialRelativity.Test
