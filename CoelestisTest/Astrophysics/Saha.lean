import Coelestis.Astrophysics.Saha

/-!
# Tests for AC-04 · Saha ionization equation

All numbers are dimensionless test values, not astrophysical data.

1. **The hypotheses can hold together**: with `h = kT = 1`, unit heavy masses, unit densities and
   partition functions and `χ = 0`, an electron density `nₑ = 2 (2π mₑ kT/h²)^{3/2}` satisfies the
   Saha equation, so the species are in ionization equilibrium.
2. **Known answer**: when `2π m kT = h²` the thermal wavelength is `h` and the Saha factor is `1`;
   when `2π m kT/h² = 4` the Saha factor is `4^{3/2} = 8`.
3. **Known answer**: `s = S/n = 2` gives ionization fraction `x = √3 − 1`, and `s = 1/2` gives
   `x = 1/2`, which the uniqueness theorem confirms through `x²/(1 − x) = s`.
4. **Known answer**: `n = 4`, `x = 1/2` gives `nₑ n_p / n_H = 2`, that is `S/n = 1/2`.
-/

namespace Coelestis.Astrophysics.Test

open Real

/-- Test 1: the hypotheses of `saha_equation` hold together, and the equilibrium is attained. -/
example : ionizationEquilibrium 1 1 0 1 1 1 1 1 (2 * sahaFactor 1 1 1) 1 1 := by
  have hF : 0 < sahaFactor 1 1 1 := by unfold sahaFactor; positivity
  refine (saha_equation one_pos one_pos one_pos one_pos rfl one_pos one_pos (by linarith)
    one_pos one_pos).2 ?_
  simp

/-- Test 2a: when `2π m kT = h²`, the thermal wavelength equals `h`. -/
example : thermalWavelength 1 (1 / (2 * π)) 1 = 1 := by
  unfold thermalWavelength
  rw [show 2 * π * (1 / (2 * π)) * 1 = 1 by field_simp]
  simp

/-- Test 2b: when `2π m kT = h²`, the Saha factor is `1`. -/
example : sahaFactor 1 (1 / (2 * π)) 1 = 1 := by
  unfold sahaFactor
  rw [show 2 * π * (1 / (2 * π)) * 1 / (1 : ℝ) ^ (2 : ℕ) = 1 by field_simp]
  simp

/-- Test 2c: when `2π m kT/h² = 4`, the Saha factor is `4^{3/2} = 8`. -/
example : sahaFactor 1 (2 / π) 1 = 8 := by
  unfold sahaFactor
  rw [show 2 * π * (2 / π) * 1 / (1 : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 : ℝ) by
    rw [Real.rpow_two]; field_simp]
  rw [← Real.rpow_mul (by norm_num)]
  norm_num

/-- Test 3a: `s = 2` gives `x = √3 − 1`. -/
example : hydrogenIonizationFraction 2 = √3 - 1 := by
  unfold hydrogenIonizationFraction
  have h12 : √((2 : ℝ) ^ 2 + 4 * 2) = 2 * √3 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]; ring

/-- Test 3b: `x = √3 − 1` solves `x²/(1 − x) = 2`, so uniqueness identifies it. -/
example : √3 - 1 = hydrogenIonizationFraction 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine (hydrogenIonizationFraction_unique two_pos).2 _ (by linarith) (by linarith) ?_
  rw [div_eq_iff (by linarith)]
  linear_combination h3

/-- Test 3c: `s = 1/2` gives `x = 1/2`. -/
example : hydrogenIonizationFraction (1 / 2) = 1 / 2 := by
  unfold hydrogenIonizationFraction
  rw [show (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) = (3 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 4: `n = 4`, `x = 1/2` gives `nₑ n_p / n_H = 2`, equivalently `x²/(1 − x) = 1/2`. -/
example : (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) = 2 / 4 :=
  (hydrogen_saha_iff (n := 4) (by norm_num) (by norm_num)).1 (by norm_num)

/-- Test 5: the ionization fraction increases with `S/n`. -/
example : hydrogenIonizationFraction (1 / 2) < hydrogenIonizationFraction 2 :=
  hydrogenIonizationFraction_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num)

end Coelestis.Astrophysics.Test
