import Coelestis.Response.EnergyDerivatives
import CoelestisTest.Response.Polarizability

/-!
# Tests for RS-04 · Properties as energy derivatives

Two-level system of the RS-02 tests: energies `0` and `Δ > 0`, one field direction, transition
dipole `⟨0|μ|1⟩ = m` and no permanent dipole, so `H(F) = [[0, −F m], [−F m̄, Δ]]`.

0. **Definition check**: `fieldHamiltonian` is fqchem's `perturbedHamiltonian` at coupling `1`.
1. **The hypotheses can hold together** (non-vacuity): the RS-02 witnesses (`twoLevel_ground`,
   `twoLevel_hermitian`) satisfy every hypothesis of RS-04, and RS-04.3 then gives a definite
   derivative.
2. **Known answer for the exact energy**: `fieldGroundEnergy` is the closed-form lowest eigenvalue
   `E₀(F) = (Δ − √(Δ² + 4|m|²F²)) / 2`, proved here directly from the variational bounds of the
   proof module, independently of the RS-04 theorems.
3. **Known answer for the derivatives**: by ordinary calculus on this closed form,
   `E₀'(0) = 0 = −⟨0|μ|0⟩` and `E₀''(0) = −2|m|²/Δ = −α^SOS` (`twoLevel_alpha` of RS-02), so the
   closed form is twice differentiable at `0` with exactly the polarizability that RS-04.8 assigns.
4. **The RS-04 statements on the example**: the finite-field polarizability limit (RS-04.6)
   evaluates to `−2|m|²/Δ`, and `2|m|²/Δ` is the energy-derivative polarizability (RS-04.8).
-/

namespace Coelestis.Response.Test

open Matrix Filter
open scoped Topology

/-- The closed-form ground energy of the two-level system in the field `t`. -/
noncomputable def twoLevelE (Δ : ℝ) (m : ℂ) (t : ℝ) : ℝ :=
  (Δ - √(Δ ^ 2 + 4 * Complex.normSq m * t ^ 2)) / 2

/-- Definition check: `fieldHamiltonian` is fqchem's `perturbedHamiltonian` (QM-06) at coupling
`t = 1` with the dipole perturbation `V(F)`. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : ι → ℝ)
    (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) :
    fieldHamiltonian e μ F =
      FQChem.StatePrep.PerturbationTheory.perturbedHamiltonian e (dipoleCoupling μ F) 1 := by
  simp [fieldHamiltonian, FQChem.StatePrep.PerturbationTheory.perturbedHamiltonian]

/-- Test 1: all RS-04 hypotheses hold for the two-level system, and RS-04.3 gives the derivative
`F ↦ −⟨0|μ|0⟩ F = 0`. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    HasFDerivAt (fieldGroundEnergy (twoLevelEnergies Δ) (twoLevelDipole m))
      (-∑ a, permanentDipole (twoLevelDipole m) 0 a •
        (ContinuousLinearMap.proj a : (Fin 1 → ℝ) →L[ℝ] ℝ)) 0 :=
  hasFDerivAt_fieldGroundEnergy _ _ 0 (twoLevel_hermitian m) (twoLevel_ground hΔ)

private lemma twoLevel_qf (Δ : ℝ) (m : ℂ) (F : Fin 1 → ℝ) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ fieldHamiltonian (twoLevelEnergies Δ) (twoLevelDipole m) F *ᵥ v).re =
      Δ * Complex.normSq (v 1) - 2 * F 0 * (star (v 0) * m * v 1).re := by
  simp [fieldHamiltonian, dipoleCoupling, twoLevelEnergies, twoLevelDipole, dotProduct, mulVec,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Test 2: the exact two-level ground energy. -/
theorem twoLevel_fieldGroundEnergy {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) (F : Fin 1 → ℝ) :
    fieldGroundEnergy (twoLevelEnergies Δ) (twoLevelDipole m) F = twoLevelE Δ m (F 0) := by
  set H := fieldHamiltonian (twoLevelEnergies Δ) (twoLevelDipole m) F
  have hH : H.IsHermitian := fieldHamiltonian_isHermitian _ _ (twoLevel_hermitian m) F
  set c := |F 0| * ‖m‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = Complex.normSq m * F 0 ^ 2 := by
    rw [hc, mul_pow, sq_abs, Complex.normSq_eq_norm_sq]; ring
  set s := √(Δ ^ 2 + 4 * Complex.normSq m * F 0 ^ 2) with hs
  have hs2 : s ^ 2 = Δ ^ 2 + 4 * c ^ 2 := by
    rw [hs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
      (Complex.normSq_nonneg m)) (sq_nonneg _))), hc2]
    ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsΔ : Δ ≤ s := by nlinarith
  set l := twoLevelE Δ m (F 0) with hl
  have hl' : l = (Δ - s) / 2 := rfl
  have hquad : l ^ 2 - Δ * l - c ^ 2 = 0 := by rw [hl']; nlinarith
  apply le_antisymm
  · -- upper bound from an eigenvector
    by_cases hN : c = 0
    · have hsD : s = Δ := by nlinarith
      have h := groundEnergy_mul_le H hH (Pi.single 0 1)
      rw [twoLevel_qf] at h
      simp [Fin.sum_univ_two] at h
      change QM.Finite.groundEnergy H ≤ l
      rw [hl', hsD]; linarith
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hN)
      have hlneg : l < 0 := by rw [hl']; nlinarith
      set v : Fin 2 → ℂ := ![(F 0 : ℂ) * m, -(l : ℂ)]
      have h := groundEnergy_mul_le H hH v
      rw [twoLevel_qf] at h
      have hv0 : Complex.normSq (v 0) = c ^ 2 := by
        simp [v, Complex.normSq_mul, Complex.normSq_ofReal, hc2]; ring
      have hv1 : Complex.normSq (v 1) = l ^ 2 := by
        simp [v, Complex.normSq_neg, Complex.normSq_ofReal]; ring
      have hcross : (star (v 0) * m * v 1).re = -(F 0 * l * Complex.normSq m) := by
        simp [v, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring
      rw [Fin.sum_univ_two, hv0, hv1, hcross] at h
      have hF : F 0 ^ 2 * Complex.normSq m = c ^ 2 := by rw [hc2]; ring
      have hpos : 0 < c ^ 2 + l ^ 2 := by positivity
      change QM.Finite.groundEnergy H ≤ l
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_right hcon hpos
      nlinarith
  · -- lower bound: H − l is positive semidefinite
    apply le_groundEnergy_of_forall H hH
    intro v
    rw [twoLevel_qf, Fin.sum_univ_two]
    set x := ‖v 0‖
    set y := ‖v 1‖
    have hx : Complex.normSq (v 0) = x ^ 2 := Complex.normSq_eq_norm_sq _
    have hy : Complex.normSq (v 1) = y ^ 2 := Complex.normSq_eq_norm_sq _
    rw [hx, hy]
    have hcr : |2 * F 0 * (star (v 0) * m * v 1).re| ≤ 2 * c * x * y := by
      rw [abs_mul, abs_mul, abs_two]
      have := (Complex.abs_re_le_norm (star (v 0) * m * v 1)).trans_eq
        (by rw [norm_mul, norm_mul, norm_star])
      calc 2 * |F 0| * |(star (v 0) * m * v 1).re| ≤ 2 * |F 0| * (x * ‖m‖ * y) := by
            gcongr
        _ = 2 * c * x * y := by rw [hc]; ring
    have hB : 0 < Δ - l := by rw [hl']; linarith
    have hAB : (-l) * (Δ - l) = c ^ 2 := by linarith
    have hx0 : 0 ≤ x := norm_nonneg _
    have hy0 : 0 ≤ y := norm_nonneg _
    have key : 0 ≤ (Δ - l) * ((-l) * x ^ 2 + (Δ - l) * y ^ 2 - 2 * c * x * y) := by
      have : (Δ - l) * ((-l) * x ^ 2 + (Δ - l) * y ^ 2 - 2 * c * x * y) =
          ((Δ - l) * y - c * x) ^ 2 := by nlinarith
      rw [this]; positivity
    have key' : 0 ≤ (-l) * x ^ 2 + (Δ - l) * y ^ 2 - 2 * c * x * y :=
      (mul_nonneg_iff_of_pos_left hB).mp key
    have := (abs_le.mp hcr).2
    nlinarith

/-- First derivative of the closed form, `E₀'(t) = −2|m|² t / √(Δ² + 4|m|²t²)`. -/
noncomputable def twoLevelE' (Δ : ℝ) (m : ℂ) (t : ℝ) : ℝ :=
  -(2 * Complex.normSq m * t) / √(Δ ^ 2 + 4 * Complex.normSq m * t ^ 2)

private lemma twoLevel_rad_pos {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) (t : ℝ) :
    0 < Δ ^ 2 + 4 * Complex.normSq m * t ^ 2 := by
  have := Complex.normSq_nonneg m
  positivity

theorem hasDerivAt_twoLevelE {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) (t : ℝ) :
    HasDerivAt (twoLevelE Δ m) (twoLevelE' Δ m t) t := by
  have hu : HasDerivAt (fun t : ℝ => Δ ^ 2 + 4 * Complex.normSq m * t ^ 2)
      (4 * Complex.normSq m * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (4 * Complex.normSq m)).const_add (Δ ^ 2)
    simpa using this
  have hsq := hu.sqrt (twoLevel_rad_pos hΔ m t).ne'
  have := (hsq.const_sub Δ).div_const 2
  convert this using 1
  · rfl
  · have hr := Real.sqrt_pos.mpr (twoLevel_rad_pos hΔ m t)
    unfold twoLevelE'
    field_simp
    ring

/-- Test 3a: `E₀'(0) = 0 = −⟨0|μ|0⟩`: no permanent dipole. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    deriv (twoLevelE Δ m) 0 = -permanentDipole (twoLevelDipole m) 0 0 := by
  rw [(hasDerivAt_twoLevelE hΔ m 0).deriv]
  simp [twoLevelE', permanentDipole, twoLevelDipole]

/-- Test 3b: the closed-form energy is twice differentiable at `0`, with
`E₀''(0) = −2|m|²/Δ = −α^SOS` (the RS-02 sum-over-states value). -/
theorem twoLevel_second_derivative {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    HasDerivAt (deriv (twoLevelE Δ m))
      (-sosPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0 0 0) 0 := by
  have hd : deriv (twoLevelE Δ m) = twoLevelE' Δ m :=
    funext fun t => (hasDerivAt_twoLevelE hΔ m t).deriv
  rw [hd, twoLevel_alpha]
  have hu : HasDerivAt (fun t : ℝ => Δ ^ 2 + 4 * Complex.normSq m * t ^ 2)
      (4 * Complex.normSq m * (2 * 0)) 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (4 * Complex.normSq m)).const_add (Δ ^ 2)
    simpa using this
  have hsq := hu.sqrt (twoLevel_rad_pos hΔ m 0).ne'
  have hnum : HasDerivAt (fun t : ℝ => -(2 * Complex.normSq m * t)) (-(2 * Complex.normSq m)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Complex.normSq m)).neg.congr_deriv (by simp)
  have := hnum.div hsq (Real.sqrt_pos.mpr (twoLevel_rad_pos hΔ m 0)).ne'
  convert this using 1
  · funext t
    rfl
  · have hs : √(Δ ^ 2 + 4 * Complex.normSq m * 0 ^ 2) = Δ := by
      simp [Real.sqrt_sq hΔ.le]
    rw [hs]
    field_simp
    ring

/-- Test 4a: RS-04.6 on the example (`F = G = 1`): the finite-field second difference
`[E₀(2h) − 2E₀(0) + E₀(−2h)] / (4h²)` tends to `−2|m|²/Δ`. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    Tendsto (fun h : ℝ =>
        (twoLevelE Δ m (2 * h) - twoLevelE Δ m 0 - twoLevelE Δ m 0 + twoLevelE Δ m (-(2 * h))) /
          (4 * h ^ 2))
      (𝓝[≠] 0) (𝓝 (-(2 * Complex.normSq m / Δ))) := by
  have := tendsto_finiteField_polarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0
    (twoLevel_hermitian m) (twoLevel_ground hΔ) (fun _ => 1) (fun _ => 1)
  simp only [twoLevel_fieldGroundEnergy hΔ] at this
  convert this using 2
  · simp
    ring_nf
  · simp [dotProduct, mulVec, twoLevel_alpha]

/-- Test 4b: `2|m|²/Δ` is the energy-derivative polarizability of the two-level system (RS-04.8),
and no other `1 × 1` matrix is. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) (α : Matrix (Fin 1) (Fin 1) ℝ) :
    IsFieldPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) α ↔
      α = Matrix.of fun _ _ => 2 * Complex.normSq m / Δ := by
  rw [isFieldPolarizability_iff _ _ 0 (twoLevel_hermitian m) (twoLevel_ground hΔ)]
  constructor <;> rintro rfl <;> ext a b <;> simp [twoLevel_alpha]

end Coelestis.Response.Test
