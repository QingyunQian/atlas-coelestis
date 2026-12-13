import Coelestis.MaterialsResponse.Drude

/-!
# Tests for MR-03 · Drude conductivity

1. **The hypotheses can hold together**: with `e = m = τ = 1`, `E = 1` the function
   `v(t) = −1 + 2 e^{−t}` solves the Drude equation (so `drude_relaxation` and
   `drude_tendsto_drift` are not vacuous), and the AC ansatz condition is met by the predicted
   amplitude.
2. **Known answer**: `σ₀ = n e² τ / m = 2·3²·5/10 = 9`; drift velocity `−eτE/m = −3·5·2/10 = −3`
   and current `−n e v = 18 = σ₀ E`.
3. **Known answer**: at `ωτ = 1`, `σ = σ₀ (1 + i)/2`: `Re σ = Im σ = σ₀/2`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Complex Filter Topology

/-- Test 1a: an explicit solution of the Drude equation with `e = m = τ = E = 1`. -/
theorem solution_exists :
    ∃ v : ℝ → ℝ, (∀ t, HasDerivAt v (drudeAccel 1 1 1 1 (v t)) t) ∧ v 0 = 1 := by
  refine ⟨fun s => drudeDrift 1 1 1 1 + 2 * Real.exp (-s / 1), fun t =>
    drude_relaxation_solves one_ne_zero one_ne_zero 1 2 t, ?_⟩
  simp [drudeDrift]; norm_num

/-- Test 1b: the predicted AC amplitude satisfies the ansatz condition. -/
theorem ac_solution_exists (ω : ℝ) (E₀ : ℂ) :
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => (-(1 * 1 * E₀) / (1 * (1 - I * ω * 1))) *
        cexp (-(I * ω * s)))
      ((-(((1:ℝ):ℂ) * (E₀ * cexp (-(I * ω * t)))) - ((1:ℝ):ℂ) *
        ((-(1 * 1 * E₀) / (1 * (1 - I * ω * 1))) * cexp (-(I * ω * t))) / ((1:ℝ):ℂ)) /
        ((1:ℝ):ℂ)) t := by
  have h := (drude_ac_ansatz_iff (e := 1) (m := 1) (τ := 1) one_ne_zero one_ne_zero ω E₀
    (-(((1:ℝ):ℂ) * ((1:ℝ):ℂ) * E₀) / (((1:ℝ):ℂ) * (1 - I * ω * ((1:ℝ):ℂ))))).mpr rfl
  simpa using h

/-- Test 2: `σ₀ = 2·3²·5/10 = 9`. -/
theorem sigma0_value : drudeSigma0 2 3 5 10 = 9 := by
  norm_num [drudeSigma0]

/-- Test 2: drift velocity `−3·5·2/10 = −3` and current `−2·3·(−3) = 18 = σ₀ · 2`. -/
theorem dc_values : drudeDrift 3 10 5 2 = -3 ∧ -(2 * 3) * drudeDrift 3 10 5 2 = 18 ∧
    drudeSigma0 2 3 5 10 * 2 = 18 := by
  norm_num [drudeDrift, drudeSigma0]

/-- Test 3: at `ω τ = 1` (`τ = 1`, `ω = 1`), `Re σ = Im σ = σ₀/2`. -/
theorem sigma_at_omega_tau_one :
    (drudeSigma 2 3 1 2 1).re = 9 / 2 ∧ (drudeSigma 2 3 1 2 1).im = 9 / 2 := by
  rw [drudeSigma_re, drudeSigma_im]
  norm_num [drudeSigma0]

/-- Test 3: `σ(0) = σ₀` for these numbers. -/
example : drudeSigma 2 3 5 10 0 = 9 := by
  rw [drudeSigma_zero, sigma0_value]; norm_num

end Coelestis.MaterialsResponse.Test
