import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite-oscillator Casimir–Polder integral (IM-04)

In atomic units, take scalar imaginary-frequency polarizabilities of two isotropic
systems in finite oscillator-sum form. Every transition frequency is strictly positive,
including when two frequencies coincide. The strengths are real coefficients. The
integration is with respect to Lebesgue measure on the positive real frequency axis.
These statements identify the nonretarded dipole coefficient within this model and
do not derive transition strengths, anisotropic coefficients, or retardation effects.
-/

open MeasureTheory Set

namespace Coelestis.Intermolecular

/-- The scalar model polarizability evaluated at imaginary frequency iω. -/
noncomputable def oscillatorPolarizability {n : ℕ} (frequency strength : Fin n → ℝ)
    (ω : ℝ) : ℝ :=
  ∑ i, strength i / (frequency i ^ 2 + ω ^ 2)

/-- A pair of positive frequencies gives the elementary Casimir–Polder kernel integral. -/
theorem integral_oscillatorKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ ω in Ioi (0 : ℝ), ((a ^ 2 + ω ^ 2) * (b ^ 2 + ω ^ 2))⁻¹) =
      Real.pi / (2 * a * b * (a + b)) := by
  sorry

/-- For finite positive-frequency spectra, the Casimir–Polder expression for C₆ equals
the corresponding London double sum. Positivity of the frequencies ensures integrability. -/
theorem casimir_polder_eq_london_sum {m n : ℕ}
    (frequencyA strengthA : Fin m → ℝ) (frequencyB strengthB : Fin n → ℝ)
    (hFrequencyA : ∀ i, 0 < frequencyA i) (hFrequencyB : ∀ j, 0 < frequencyB j) :
    (3 / Real.pi) *
      (∫ ω in Ioi (0 : ℝ), oscillatorPolarizability frequencyA strengthA ω *
        oscillatorPolarizability frequencyB strengthB ω) =
      (3 / 2) * ∑ i, ∑ j,
        strengthA i * strengthB j /
          (frequencyA i * frequencyB j * (frequencyA i + frequencyB j)) := by
  sorry

end Coelestis.Intermolecular
