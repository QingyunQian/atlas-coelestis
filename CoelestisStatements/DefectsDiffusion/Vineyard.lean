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
as jumps. The algebraic result allows any real `ΔE`; interpreting it as an activation barrier
requires the physically appropriate energy ordering, usually `ΔE ≥ 0`. It does not derive a dividing surface, control anharmonicity, or correct for recrossing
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
  sorry

/-- DD-14.2. The classical harmonic rate equals the cyclic-frequency ratio times the Boltzmann
factor for the potential-energy barrier. -/
theorem vineyardRate_eq_frequencyRatio {n : ℕ}
    {Hmin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Hstable : Matrix (Fin n) (Fin n) ℝ}
    (hMin : Hmin.PosDef) (hStable : Hstable.PosDef) (β ΔE : ℝ) (hβ : 0 < β) :
    harmonicTSTRate hMin.isHermitian hStable.isHermitian β ΔE =
      ((∏ i, cyclicFrequency hMin.isHermitian i) /
        (∏ j, cyclicFrequency hStable.isHermitian j)) * Real.exp (-(β * ΔE)) := by
  sorry

/-- DD-14.3. The equivalent determinant expression uses only the stable saddle Hessian. -/
theorem vineyardRate_eq_determinantRatio {n : ℕ}
    {Hmin : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Hstable : Matrix (Fin n) (Fin n) ℝ}
    (hMin : Hmin.PosDef) (hStable : Hstable.PosDef) (β ΔE : ℝ) (hβ : 0 < β) :
    harmonicTSTRate hMin.isHermitian hStable.isHermitian β ΔE =
      (Real.sqrt (Hmin.det / Hstable.det) / (2 * Real.pi)) * Real.exp (-(β * ΔE)) := by
  sorry

end Coelestis.DefectsDiffusion
