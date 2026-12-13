import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Vineyard's classical harmonic transition-state rate (DD-14)

Use mass-weighted normal coordinates with unit kinetic mass. The minimum contributes
`n + 1` modes and the saddle's stable subspace contributes `n` modes. Both blocks are
positive definite. The dividing surface fixes the unstable coordinate at zero; its positive
normal momentum contributes a flux integral. Zero modes have been removed before forming
the blocks. For inverse thermal energy `β > 0` and potential barrier `ΔE`, the classical TST
model is the canonical one-way flux divided by the harmonic well population. The product
formula evaluates these integrals; identifying normal-mode frequencies as cycles per unit
time introduces the factor `2π`. The determinant of the reduced Hessian is the product of
its eigenvalues. The model assumes classical harmonic sampling and counts positive crossings
as jumps. It does not derive a dividing surface, control anharmonicity, or correct for recrossing
or quantum effects. Vibrational contributions are included via the mode products, with no
independent activation-entropy factor.
-/

open scoped BigOperators
open MeasureTheory Set

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- A unit-mass mode's unnormalized canonical phase weight, written as its independent momentum
and displacement integrals. The restoring curvature is `curvature`. -/
noncomputable def harmonicModeWeight (β curvature : ℝ) : ℝ :=
  (∫ p : ℝ, Real.exp (-(β / 2) * p ^ 2)) *
  (∫ q : ℝ, Real.exp (-(β * curvature / 2) * q ^ 2))

/-- One-way canonical flux through the normal coordinate at the dividing surface. -/
noncomputable def positiveCrossingWeight (β : ℝ) : ℝ :=
  ∫ p : ℝ in Ioi 0, p * Real.exp (-(β / 2) * p ^ 2)

/-- Cyclic frequencies from the eigenvalues of a mass-weighted Hessian on a stable subspace. -/
noncomputable def cyclicFrequency {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (i : Fin n) : ℝ :=
  Real.sqrt (hH.eigenvalues i) / (2 * Real.pi)

/-- The classical harmonic TST model in normal coordinates, per saddle and in one direction. -/
noncomputable def harmonicTSTRate {n : ℕ} {Hmin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Hstable : Matrix (Fin n) (Fin n) ℝ}
    (hMin : Hmin.IsHermitian) (hStable : Hstable.IsHermitian) (β ΔE : ℝ) : ℝ :=
  (positiveCrossingWeight β * (∏ j, harmonicModeWeight β (hStable.eigenvalues j))) /
    (∏ i, harmonicModeWeight β (hMin.eigenvalues i)) * Real.exp (-(β * ΔE))

/-- DD-14.1. The one-mode canonical phase weight is the inverse of `β` times the cyclic frequency. -/
theorem harmonicModeWeight_eq (β curvature : ℝ) (hβ : 0 < β) (hcurvature : 0 < curvature) :
    harmonicModeWeight β curvature = 1 / (β * (Real.sqrt curvature / (2 * Real.pi))) := by
  have harg : Real.pi / (β * curvature / 2) = (Real.pi / (β / 2)) / curvature := by
    field_simp
  rw [harmonicModeWeight, integral_gaussian, integral_gaussian, harg,
    Real.sqrt_div (by positivity : 0 ≤ Real.pi / (β / 2))]
  have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ Real.pi / (β / 2))
  rw [← mul_div_assoc, hsq]
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hpi := Real.pi_pos
  field_simp

private theorem positiveCrossingWeight_eq (β : ℝ) (hβ : 0 < β) :
    positiveCrossingWeight β = β⁻¹ := by
  have h := integral_mul_cexp_neg_mul_sq (b := ((β / 2 : ℝ) : ℂ)) (by simpa using half_pos hβ)
  unfold positiveCrossingWeight
  apply Complex.ofReal_injective
  have hscale : (2 : ℂ) * ((β / 2 : ℝ) : ℂ) = β := by push_cast; ring
  rw [Complex.ofReal_inv]
  calc
    _ = ∫ p : ℝ in Ioi 0, ((p * Real.exp (-(β / 2) * p ^ 2) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (f := fun p => p * Real.exp (-(β / 2) * p ^ 2))).symm
    _ = _ := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
        hscale] using h

private theorem harmonicWeightProduct_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (β : ℝ) (hβ : 0 < β) :
    (∏ i, harmonicModeWeight β (hH.isHermitian.eigenvalues i)) =
      (β ^ n * ∏ i, cyclicFrequency hH.isHermitian i)⁻¹ := by
  simp_rw [harmonicModeWeight_eq _ _ hβ (hH.eigenvalues_pos _)]
  change (∏ i, 1 / (β * cyclicFrequency hH.isHermitian i)) = _
  simp only [one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem cyclicFrequency_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (i : Fin n) : 0 < cyclicFrequency hH.isHermitian i := by
  exact div_pos (Real.sqrt_pos.2 (hH.eigenvalues_pos i)) (by positivity)


/-- DD-14.2. The classical harmonic rate equals the cyclic-frequency ratio times the Boltzmann
factor for the potential-energy barrier. -/
theorem vineyardRate_eq_frequencyRatio {n : ℕ}
    {Hmin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Hstable : Matrix (Fin n) (Fin n) ℝ}
    (hMin : Hmin.PosDef) (hStable : Hstable.PosDef) (β ΔE : ℝ) (hβ : 0 < β) :
    harmonicTSTRate hMin.isHermitian hStable.isHermitian β ΔE =
      ((∏ i, cyclicFrequency hMin.isHermitian i) /
        (∏ j, cyclicFrequency hStable.isHermitian j)) * Real.exp (-(β * ΔE)) := by
  rw [harmonicTSTRate, positiveCrossingWeight_eq β hβ, harmonicWeightProduct_eq hStable β hβ,
    harmonicWeightProduct_eq hMin β hβ, pow_succ]
  have hStableProd : 0 < ∏ j, cyclicFrequency hStable.isHermitian j :=
    Finset.prod_pos (fun j _ => cyclicFrequency_pos hStable j)
  field_simp

/-- DD-14.3. The equivalent determinant expression uses only the stable saddle Hessian. -/
theorem vineyardRate_eq_determinantRatio {n : ℕ}
    {Hmin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Hstable : Matrix (Fin n) (Fin n) ℝ}
    (hMin : Hmin.PosDef) (hStable : Hstable.PosDef) (β ΔE : ℝ) (hβ : 0 < β) :
    harmonicTSTRate hMin.isHermitian hStable.isHermitian β ΔE =
      (Real.sqrt (Hmin.det / Hstable.det) / (2 * Real.pi)) * Real.exp (-(β * ΔE)) := by
  rw [vineyardRate_eq_frequencyRatio hMin hStable β ΔE hβ]
  congr 1
  unfold cyclicFrequency
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hMin.isHermitian.det_eq_prod_eigenvalues, hStable.isHermitian.det_eq_prod_eigenvalues,
    RCLike.ofReal_real_eq_id]
  simp only [id_eq]
  rw [Real.sqrt_div (Finset.prod_nonneg (fun i _ => (hMin.eigenvalues_pos i).le)),
    Real.sqrt_prod _ (fun i _ => (hMin.eigenvalues_pos i).le),
    Real.sqrt_prod _ (fun i _ => (hStable.eigenvalues_pos i).le), pow_succ]
  have hStableProd : 0 < ∏ j, Real.sqrt (hStable.isHermitian.eigenvalues j) :=
    Finset.prod_pos (fun j _ => Real.sqrt_pos.2 (hStable.eigenvalues_pos j))
  have hτ : 0 < 2 * Real.pi := by positivity
  field_simp

end Coelestis.DefectsDiffusion
