import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# TH-06 · Thermodynamic Maxwell relations

For a simple compressible system at fixed composition, each potential is locally `C²` in
its two real natural coordinates. The standard differential of each potential is a hypothesis:
near the state of interest, its two partial derivatives are the indicated signed conjugate
fields. Symmetry of the second Fréchet derivative gives the four Maxwell relations.

The potentials are treated separately in their respective coordinate charts. No construction of
the potentials by Legendre transformation or assertion across non-smooth phase boundaries is
made.
-/

namespace Coelestis.Thermodynamics

open Filter
open scoped Topology

/-- Partial derivative in the first coordinate with the second held fixed. -/
noncomputable def maxwellPartial₁ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0)

/-- Partial derivative in the second coordinate with the first held fixed. -/
noncomputable def maxwellPartial₂ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (0, 1)

variable {x : ℝ × ℝ}

/-- In `(S,V)` coordinates, `dU = T dS - P dV` yields `(∂T/∂V)ₛ = -(∂P/∂S)ᵥ`. -/
theorem maxwell_internalEnergy {U T P : ℝ × ℝ → ℝ} (hU : ContDiffAt ℝ 2 U x)
    (hTemperature : maxwellPartial₁ U =ᶠ[𝓝 x] T)
    (hPressure : maxwellPartial₂ U =ᶠ[𝓝 x] fun y => -P y) :
    maxwellPartial₂ T x = -maxwellPartial₁ P x := by
  sorry

/-- In `(S,P)` coordinates, `dH = T dS + V dP` yields `(∂T/∂P)ₛ = (∂V/∂S)ₚ`. -/
theorem maxwell_enthalpy {H T V : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ 2 H x)
    (hTemperature : maxwellPartial₁ H =ᶠ[𝓝 x] T)
    (hVolume : maxwellPartial₂ H =ᶠ[𝓝 x] V) :
    maxwellPartial₂ T x = maxwellPartial₁ V x := by
  sorry

/-- In `(T,V)` coordinates, `dF = -S dT - P dV` yields `(∂S/∂V)ₜ = (∂P/∂T)ᵥ`. -/
theorem maxwell_helmholtz {F S P : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hEntropy : maxwellPartial₁ F =ᶠ[𝓝 x] fun y => -S y)
    (hPressure : maxwellPartial₂ F =ᶠ[𝓝 x] fun y => -P y) :
    maxwellPartial₂ S x = maxwellPartial₁ P x := by
  sorry

/-- In `(T,P)` coordinates, `dG = -S dT + V dP` yields `(∂S/∂P)ₜ = -(∂V/∂T)ₚ`. -/
theorem maxwell_gibbs {G S V : ℝ × ℝ → ℝ} (hG : ContDiffAt ℝ 2 G x)
    (hEntropy : maxwellPartial₁ G =ᶠ[𝓝 x] fun y => -S y)
    (hVolume : maxwellPartial₂ G =ᶠ[𝓝 x] V) :
    maxwellPartial₂ S x = -maxwellPartial₁ V x := by
  sorry

end Coelestis.Thermodynamics
