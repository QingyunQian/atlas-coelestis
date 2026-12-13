import Coelestis.MaterialsResponse.MassAction

/-!
# Tests for MR-12 · Law of mass action for carriers

1. **The hypotheses can hold together**: `N_c = N_v = 1`, `kT = 1` are positive, and the theorems
   apply to them.
2. **Known answer**: at `μ = E_c` the electron density equals `N_c`; with `N_c = 2`, `E_c = 1`,
   `kT = 1` it is `2`.
3. **Known answer**: for `N_c = N_v = 1`, `E_c = 1`, `E_v = −1`, `kT = 1` the intrinsic level is
   midgap, `μ_i = 0`, and `n_i = e^{−1}`, so `n_i² = e^{−2} = e^{−E_g/kT}` with `E_g = 2`.
4. **Known answer**: for `N_c = 1`, `N_v = 4`, `E_c = E_v = 0`, `kT = 2` the intrinsic level is
   shifted toward the band with fewer states, `μ_i = ln 4`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Test 1: the positivity hypotheses hold together, and the theorems apply. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos, one_pos⟩

example (μ : ℝ) :
    electronDensity 1 1 μ 1 * holeDensity 1 (-1) μ 1 = intrinsicDensity 1 1 1 (-1) 1 ^ 2 :=
  electronDensity_mul_holeDensity_eq_sq one_pos one_pos one_pos 1 (-1) μ

/-- Test 2: at `μ = E_c` the electron density is `N_c`. -/
example : electronDensity 2 1 1 1 = 2 := by
  simp [electronDensity]

/-- Test 3: symmetric bands give the midgap intrinsic level. -/
theorem intrinsicLevel_symmetric : intrinsicLevel 1 1 1 (-1) 1 = 0 := by
  simp [intrinsicLevel]

example : intrinsicDensity 1 1 1 (-1) 1 = Real.exp (-1) := by
  rw [intrinsicDensity, intrinsicLevel_symmetric]
  norm_num [electronDensity]

example : intrinsicDensity 1 1 1 (-1) 1 ^ 2 = Real.exp (-2) := by
  rw [intrinsicDensity_sq one_pos one_pos one_pos]
  norm_num

/-- At midgap `n = p` for the symmetric bands. -/
example : electronDensity 1 1 0 1 = holeDensity 1 (-1) 0 1 :=
  (electronDensity_eq_holeDensity_iff one_pos one_pos one_pos 1 (-1) 0).mpr
    intrinsicLevel_symmetric.symm

/-- Test 4: four times as many valence states put `μ_i` at `ln 4` above midgap when `kT = 2`. -/
example : intrinsicLevel 1 4 0 0 2 = Real.log 4 := by
  norm_num [intrinsicLevel]

/-- Away from `μ_i` the densities differ: `μ = 1` is not the intrinsic level of test 3. -/
example : electronDensity 1 1 1 1 ≠ holeDensity 1 (-1) 1 1 := by
  rw [Ne, electronDensity_eq_holeDensity_iff one_pos one_pos one_pos, intrinsicLevel_symmetric]
  norm_num

end Coelestis.MaterialsResponse.Test
