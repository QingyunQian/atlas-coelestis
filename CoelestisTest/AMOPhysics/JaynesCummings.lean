import Coelestis.AMOPhysics.JaynesCummings

/-!
# Tests for AM-11 · Jaynes–Cummings model

1. **Known answer (resonant block).** For `ω_c = ω_a = g = 1` and `n = 0` the block is
   `[[1/2, 1], [1, 1/2]]`, the dressed energies are `3/2` and `−1/2`, and `(1, 1)` is an
   eigenvector for `3/2`.
2. **Known answer (detuned block).** For `ω_c = 0`, `ω_a = 3`, `g = 2`, `n = 0` the detuning is
   `Δ = 3`, `√(Δ² + 4g²) = 5`, and the dressed energies are `±5/2`.
3. **The hypotheses can hold together.** With `ω_c = ω_a = 0` and `g = 1`, the curve
   `ψ(t) = (cos t, −i sin t)` solves the Schrödinger equation on the vacuum block and starts in
   `|e, 0⟩`.
4. **Known answer (vacuum Rabi).** For that solution `vacuum_rabi` gives probability `1/2` in
   `|e, 0⟩` at `t = π/4` and complete transfer to `|g, 1⟩` at `t = π/2`.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics Matrix Complex

/-- Test 1: the resonant vacuum block with unit parameters. -/
example : jcBlock 1 1 1 0 = !![1 / 2, 1; 1, 1 / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jcBlock]

/-- Test 1: its dressed energies are `3/2` and `−1/2`. -/
example : dressedEnergy 1 1 1 0 1 = 3 / 2 ∧ dressedEnergy 1 1 1 0 (-1) = -1 / 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor <;> norm_num [dressedEnergy, h]

/-- Test 1: `(1, 1)` is an eigenvector for `E₊ = 3/2`. -/
example : jcBlock 1 1 1 0 *ᵥ ![1, 1] = (3 / 2 : ℝ) • ![1, 1] := by
  ext i; fin_cases i <;> norm_num [jcBlock, mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 2: the detuned block `Δ = 3`, `g = 2` has dressed energies `±5/2`. -/
example : dressedEnergy 0 3 2 0 1 = 5 / 2 ∧ dressedEnergy 0 3 2 0 (-1) = -5 / 2 := by
  have h : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor <;> norm_num [dressedEnergy, h]

/-- The explicit vacuum Rabi solution for `ω_c = ω_a = 0`, `g = 1`. -/
noncomputable def ψ₀ (t : ℝ) : Fin 2 → ℂ := ![Complex.cos t, -I * Complex.sin t]

/-- Test 3: `ψ₀` solves the Schrödinger equation on the vacuum block. -/
theorem ψ₀_schr (t : ℝ) :
    HasDerivAt ψ₀ (-I • ((jcBlock 0 0 1 0).map Complex.ofReal *ᵥ ψ₀ t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h : HasDerivAt (fun x : ℝ => ψ₀ x 0) _ t := (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
    refine h.congr_deriv ?_
    simp [ψ₀, jcBlock, mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp only [Complex.I_sq]; ring
  · have h : HasDerivAt (fun x : ℝ => ψ₀ x 1) _ t :=
      ((Complex.hasDerivAt_sin (t : ℂ)).const_mul (-I)).comp_ofReal
    refine h.congr_deriv ?_
    simp [ψ₀, jcBlock, mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 3: the hypotheses of `vacuum_rabi` hold together. -/
example : (0 : ℝ) = 0 ∧
    (∀ t, HasDerivAt ψ₀ (-I • ((jcBlock 0 0 1 0).map Complex.ofReal *ᵥ ψ₀ t)) t) ∧
    ψ₀ 0 = ![1, 0] :=
  ⟨rfl, ψ₀_schr, by funext i; fin_cases i <;> simp [ψ₀]⟩

/-- Test 4: at `t = π/4` the atom is still excited with probability `1/2`. -/
example : Complex.normSq (ψ₀ (Real.pi / 4) 0) = 1 / 2 := by
  rw [(vacuum_rabi 0 0 1 rfl ψ₀ ψ₀_schr (by funext i; fin_cases i <;> simp [ψ₀])
    (Real.pi / 4)).1]
  rw [one_mul, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Test 4: at `t = π/2` the photon has been emitted with certainty. -/
example : Complex.normSq (ψ₀ (Real.pi / 2) 1) = 1 := by
  rw [(vacuum_rabi 0 0 1 rfl ψ₀ ψ₀_schr (by funext i; fin_cases i <;> simp [ψ₀])
    (Real.pi / 2)).2]
  rw [one_mul, Real.sin_pi_div_two, one_pow]

end Coelestis.AMOPhysics.Test
