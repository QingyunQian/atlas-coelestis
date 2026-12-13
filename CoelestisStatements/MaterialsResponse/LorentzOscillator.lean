import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# MR-06 · Lorentz oscillator dielectric function and optical f-sum

A scalar bound oscillator with natural angular frequency `ω₀ > 0`, constant damping `γ > 0`,
oscillator strength `S = ω_p² ≥ 0`, and unit background relative permittivity. In units where
`D = E + P`, the linear equation is `P'' + γP' + ω₀² P = S E`. We take the harmonic ansatz
with `exp(-iωt)` and a nonzero complex drive amplitude. Loss means `Im ε(ω)`. The optical f-sum
asserts integrability and gives the first frequency moment of this loss on `(0, ∞)`.
This version covers a single positively damped resonance and its harmonic response.
-/

namespace Coelestis.MaterialsResponse

open Complex MeasureTheory Set

/-- Relative permittivity for one Lorentz resonance with unit background. -/
noncomputable def lorentzEps (ω₀ γ S ω : ℝ) : ℂ :=
  1 + (S : ℂ) / ((ω₀ : ℂ) ^ 2 - (ω : ℂ) ^ 2 - I * γ * ω)

/-- Complex drive or polarization with harmonic time dependence. -/
noncomputable def lorentzHarmonic (ω : ℝ) (A : ℂ) (t : ℝ) : ℂ :=
  A * cexp (-(I * ω * (t : ℂ)))

/-- The harmonic polarization with amplitude `(ε − 1) E₀` solves the driven oscillator
exactly when `ε` is the Lorentz relative permittivity. -/
theorem lorentz_ode_iff {ω₀ γ : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) (S ω : ℝ)
    {E₀ : ℂ} (hE : E₀ ≠ 0) (ε : ℂ) :
    (∀ t : ℝ, HasDerivAt (deriv (lorentzHarmonic ω ((ε - 1) * E₀)))
      ((S : ℂ) * lorentzHarmonic ω E₀ t -
        (γ : ℂ) * deriv (lorentzHarmonic ω ((ε - 1) * E₀)) t -
        (ω₀ : ℂ) ^ 2 * lorentzHarmonic ω ((ε - 1) * E₀) t) t) ↔
      ε = lorentzEps ω₀ γ S ω := by
  sorry

/-- Loss of a single Lorentz resonance with positive damping and nonnegative strength. -/
theorem lorentz_loss {ω₀ γ S ω : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hS : 0 ≤ S) (hω : 0 ≤ ω) :
    (lorentzEps ω₀ γ S ω).im = S * γ * ω / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) ∧
    0 ≤ (lorentzEps ω₀ γ S ω).im := by
  sorry

/-- Optical f-sum of one Lorentz oscillator: the integrated weighted loss is `π S / 2`. -/
theorem lorentz_f_sum {ω₀ γ S : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ) (hS : 0 ≤ S) :
    IntegrableOn (fun ω : ℝ => ω * (lorentzEps ω₀ γ S ω).im) (Ioi 0) ∧
      (∫ ω : ℝ in Ioi 0, ω * (lorentzEps ω₀ γ S ω).im) = Real.pi * S / 2 := by
  sorry

end Coelestis.MaterialsResponse
