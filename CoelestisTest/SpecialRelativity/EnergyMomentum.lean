import Coelestis.SpecialRelativity.EnergyMomentum

/-!
# Tests for SR-06 · Energy–momentum relation

1. **The hypotheses can hold together** (the statements are not vacuous): with `c = 1`, the velocity
   `v⃗ = (3/5, 0, 0)` has `|v⃗| = 3/5 < c`.
2. **Known answer** (the 3-4-5 particle): for `m = 1`, `c = 1`, `v⃗ = (3/5, 0, 0)`, the Lorentz factor
   is `γ = 1/√(1 - 9/25) = 5/4`, so `E = 5/4` and `|p⃗| = 3/4`, and `E² = 25/16 = 9/16 + 1`.
3. **Known answer** (massless): the null four-vector `(1, 1, 0, 0)` has `⟨k, k⟩ = 0` and `E = |k⃗| c`.
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-- The velocity `(3/5, 0, 0)` in units with `c = 1`. -/
noncomputable def v35 : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • EuclideanSpace.single 0 1

theorem norm_v35 : ‖v35‖ = 3 / 5 := by
  rw [v35, norm_smul, EuclideanSpace.single, PiLp.norm_single]; norm_num

/-- Test 1: `|v⃗| < c` holds for `c = 1`. -/
theorem v35_subluminal : ‖v35‖ < 1 := by rw [norm_v35]; norm_num

/-- Test 2a: `γ = 5/4`. -/
theorem lorentzFactor_v35 : lorentzFactor 1 v35 = 5 / 4 := by
  rw [lorentzFactor, LorentzGroup.γ, norm_v35, div_one,
    show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 2b: `E = γ m c² = 5/4`. -/
theorem energy_v35 : energy 1 1 v35 = 5 / 4 := by
  rw [energy, lorentzFactor_v35]; norm_num

/-- Test 2c: `|p⃗| = γ m |v⃗| = 3/4`. -/
theorem norm_momentum_v35 : ‖momentum 1 1 v35‖ = 3 / 4 := by
  rw [momentum, norm_smul, lorentzFactor_v35, norm_v35]; norm_num

/-- Test 2d: the energy–momentum relation at the known values, `25/16 = 9/16 + 1`, agrees with
`energy_sq_eq`. -/
example : energy 1 1 v35 ^ 2 = ‖momentum 1 1 v35‖ ^ 2 * 1 ^ 2 + 1 ^ 2 * 1 ^ 4 := by
  rw [energy_v35, norm_momentum_v35]; norm_num

example : energy 1 1 v35 ^ 2 = ‖momentum 1 1 v35‖ ^ 2 * 1 ^ 2 + 1 ^ 2 * 1 ^ 4 :=
  energy_sq_eq one_pos v35_subluminal

/-- Test 2e: the energy exceeds the rest energy `mc² = 1`, as `v⃗ ≠ 0`. -/
example : (1 : ℝ) * 1 ^ 2 < energy 1 1 v35 := by rw [energy_v35]; norm_num

/-- A null four-vector: a photon of energy `1` moving along the first axis (`c = 1`). -/
def photon : Lorentz.Vector 3 := fun μ => Sum.elim (fun _ => 1) ![1, 0, 0] μ

theorem photon_null : ⟪photon, photon⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [photon]

/-- Test 3: for the photon, `E = |k⃗| c` (here both equal `1`). -/
example : (1 : ℝ) * photon.timeComponent = ‖photon.spatialPart‖ * 1 :=
  massless_energy_eq 1 photon photon_null (by simp [photon])

example : ‖photon.spatialPart‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [photon]

end Coelestis.SpecialRelativity.Test
