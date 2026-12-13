import Coelestis.MaterialsResponse.PNJunction

/-!
# Tests for MR-14 · Ideal p-n junction

1. **The hypotheses can hold together** (built-in potential): `N_c = N_v = 1`, `kT = q = 1`,
   p-side bands `E_c = 1`, `E_v = −1`, common Fermi level `μ = 0` and `V_bi = 1`. Then the n-side
   conduction edge sits at `0`, so `N_D = 1`, and `N_A = e^{−1}`; the theorem gives
   `V_bi = ln(N_A N_D / n_i²) = ln(e^{−1}/e^{−2}) = 1`, which is also checked by hand.
2. **Known answer**: `kT = 2`, `q = 1`, `N_A N_D / n_i² = e³` gives `V_bi = 6`.
3. **The hypotheses can hold together** (Shockley law): `q = kT = 1`, `V = ln 2`,
   `n_i² = N_A = N_D = D = L = 1`; the law of the junction gives edge densities `2`, excesses `1`,
   and the theorem gives `J = J_s (2 − 1) = 2` with `J_s = 2`.
4. **Known answers**: `J(0) = 0`, `J_s = 2` for unit parameters, `Δ(0) = Δ₀`, and the diffusion
   equation for `D = 4`, `τ = 1`, `L = 2`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Test 1: a consistent equilibrium junction, and the theorem's conclusion `V_bi = 1`. -/
example : (1 : ℝ) = builtInPotential 1 1 (Real.exp (-1)) 1 (junctionIntrinsicDensitySq 1 1 1 (-1) 1) :=
  builtInPotential_eq_of_equilibrium one_pos one_pos one_pos one_pos 1 (-1) 0 1 _ _
    (by norm_num [junctionElectronDensity]) (by norm_num [junctionHoleDensity])

/-- Test 1, by hand: `ln(e^{−1} · 1 / e^{−2}) = 1`. -/
example : builtInPotential 1 1 (Real.exp (-1)) 1 (junctionIntrinsicDensitySq 1 1 1 (-1) 1) = 1 := by
  have hRatio : Real.exp (-1) * 1 / (1 * 1 * Real.exp (-(1 - -1) / 1)) = Real.exp 1 := by
    rw [mul_one, one_mul, one_mul, ← Real.exp_sub]
    norm_num
  rw [builtInPotential, junctionIntrinsicDensitySq, hRatio, Real.log_exp]
  norm_num

/-- Test 1, Fermi-level form: isolated levels `μ_n = 1`, `μ_p = 0` on the same bands. -/
example : (1 : ℝ) = builtInPotential 1 1 (Real.exp (-1)) 1 (junctionIntrinsicDensitySq 1 1 1 (-1) 1) :=
  builtInPotential_eq_of_fermiLevels one_pos one_pos one_pos one_pos 1 (-1) 1 0 1 _ _
    (by norm_num [junctionElectronDensity]) (by norm_num [junctionHoleDensity]) (by norm_num)

/-- Test 2: `(2/1) ln(e³) = 6`. -/
example : builtInPotential 2 1 (Real.exp 3) 1 1 = 6 := by
  rw [builtInPotential, mul_one, div_one, div_one, Real.log_exp]
  norm_num

/-- Test 2, Boltzmann ratio: `N_D / (n_i²/N_A) = e^{q V_bi / kT}` for the same numbers. -/
example : (1 : ℝ) / (1 / Real.exp 3) = Real.exp (1 * builtInPotential 2 1 (Real.exp 3) 1 1 / 2) :=
  majority_div_minority_eq_exp two_pos one_pos (Real.exp_pos 3) one_pos one_pos

/-- Test 3: the Shockley hypotheses hold together and give `J = 2` at `V = ln 2`. -/
example : (2 : ℝ) = idealDiodeCurrent (idealDiodeSaturation 1 1 1 1 1 1 1 1) 1 (Real.log 2) 1 := by
  have hExp : Real.exp (1 * Real.log 2 / 1) = 2 := by
    rw [one_mul, div_one, Real.exp_log two_pos]
  refine shockley_diode_law 1 1 (Real.log 2) 1 1 1 1 1 1 1 1 1 2 2 1 1 2 (by norm_num)
    (by norm_num) (by rw [hExp]; norm_num) (by rw [hExp]; norm_num) (by norm_num) (by norm_num) ?_
  norm_num [minorityExcessSlope]

/-- Test 3, by hand: `J_s = 2` for unit parameters and `J = 2 (2 − 1) = 2`. -/
example : idealDiodeSaturation 1 1 1 1 1 1 1 1 = 2 := by
  norm_num [idealDiodeSaturation]

example : idealDiodeCurrent 2 1 (Real.log 2) 1 = 2 := by
  rw [idealDiodeCurrent, one_mul, div_one, Real.exp_log two_pos]
  norm_num

/-- Test 4: no current at zero bias. -/
example : idealDiodeCurrent 5 1 0 1 = 0 := idealDiodeCurrent_zero 5 1 1

/-- Test 4: the boundary value and decay of the excess. -/
example : minorityExcess 3 2 0 = 3 := (minorityExcess_boundary 3 two_pos).1

/-- Test 4: `D = 4`, `τ = 1` give `L = √4 = 2`, and `4 Δ/L² = Δ/1`. -/
example (x : ℝ) : 4 * (minorityExcess 3 2 x / 2 ^ 2) = minorityExcess 3 2 x / 1 := by
  have hL : (2 : ℝ) = Real.sqrt (4 * 1) := by
    rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  exact (minorityExcess_diffusion (by norm_num) one_pos hL 3 x).2.2

/-- The saturation current density is positive, so the diode law is strictly increasing. -/
example : StrictMono fun V => idealDiodeCurrent (idealDiodeSaturation 1 1 1 1 1 1 1 1) 1 V 1 :=
  idealDiodeCurrent_strictMono
    (idealDiodeSaturation_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos)
    one_pos one_pos

end Coelestis.MaterialsResponse.Test
