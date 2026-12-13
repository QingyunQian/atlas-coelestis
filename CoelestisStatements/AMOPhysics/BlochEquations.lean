import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# AM-10 · Bloch equations: precession and relaxation of the Bloch vector (statement)

**Theory.** Bloch's phenomenological equations for a magnetization (or Bloch) vector
`M = (M_x, M_y, M_z)` in a magnetic field `B`, with gyromagnetic ratio `γ`, longitudinal
relaxation time `T₁`, transverse relaxation time `T₂` and equilibrium magnetization `M₀ ẑ`:
* `dM_x/dt = γ (M × B)_x − M_x / T₂`,
* `dM_y/dt = γ (M × B)_y − M_y / T₂`,
* `dM_z/dt = γ (M × B)_z − (M_z − M₀) / T₁`.

**Setting.** `M : ℝ → Fin 3 → ℝ` with Mathlib's cross product `⨯₃` on `Fin 3 → ℝ`; the
components `0, 1, 2` are `x, y, z`. The equations are explicit `HasDerivAt` hypotheses for all
real `t`; the right-hand side is the definition `blochRHS`. Sign convention: `dM/dt = γ M × B`, so
for `γ B₀ > 0` the transverse part rotates clockwise about `+ẑ`, `M_x + i M_y ∝ e^{−i ω₀ t}`
with `ω₀ = γ B₀`.

**Results.**
* (a) Without relaxation, `M' = γ M × B(t)` for an arbitrary field `B(t)`: `M ⬝ M` is constant.
  For a constant field, `M ⬝ B` is also constant.
* (b) In the constant field `B₀ ẑ` every solution is the explicit one,
  `M_z(t) = M₀ + (M_z(0) − M₀) e^{−t/T₁}` and
  `M_x + i M_y = (M_x(0) + i M_y(0)) e^{(−iω₀ − 1/T₂) t}`, stated componentwise and in complex
  form. Uniqueness is part of the statement. The algebraic formula permits arbitrary real `T₁`,
  `T₂` with Lean's totalized division; at zero the corresponding inverse is zero. Physical
  relaxation times require `T₁ > 0` and `T₂ > 0`.
* (c) For `T₁, T₂ > 0`, `M(t) → (0, 0, M₀)` as `t → ∞`.

**Not covered here.** The rotating frame and resonant driving (AM-09), inhomogeneous broadening
and `T₂*`, spin echoes, time-dependent fields in the relaxing case, the derivation of the Bloch
equations from the density matrix of a two-level system (QM-10), and the physical constraint
`T₂ ≤ 2 T₁`. Free precession is stated as its own hypothesis (no relaxation terms), not as a limit
`T₁, T₂ → ∞`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/BlochEquations.lean` under the same names.
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

/-- Right-hand side of the Bloch equations for gyromagnetic ratio `γ`, relaxation times `T₁`
(longitudinal) and `T₂` (transverse), equilibrium magnetization `M₀ ẑ`, field `B` and
magnetization `M`, written componentwise:
`(γ (M × B)_x − M_x / T₂, γ (M × B)_y − M_y / T₂, γ (M × B)_z − (M_z − M₀) / T₁)`. -/
noncomputable def blochRHS (γ T₁ T₂ M₀ : ℝ) (B M : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![γ * (M ⨯₃ B) 0 - M 0 / T₂, γ * (M ⨯₃ B) 1 - M 1 / T₂, γ * (M ⨯₃ B) 2 - (M 2 - M₀) / T₁]

/-- The explicit solution in the constant field `B₀ ẑ` from the initial vector `m`, with
`ω₀ = γ B₀`: the transverse part `(m_x, m_y)` rotated by the angle `−ω₀ t` and damped by
`e^{−t/T₂}`, and `M_z = M₀ + (m_z − M₀) e^{−t/T₁}`. -/
noncomputable def blochSolution (γ T₁ T₂ M₀ B₀ : ℝ) (m : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (-t / T₂) * (m 0 * Real.cos (γ * B₀ * t) + m 1 * Real.sin (γ * B₀ * t)),
    Real.exp (-t / T₂) * (m 1 * Real.cos (γ * B₀ * t) - m 0 * Real.sin (γ * B₀ * t)),
    M₀ + (m 2 - M₀) * Real.exp (-t / T₁)]

/-- **Free precession conserves the length.** If `M' = γ M × B(t)` with no relaxation and an
arbitrary time-dependent field `B`, then `|M(t)|² = M(t) ⬝ M(t)` is constant. -/
theorem precession_dot_self_const (γ : ℝ) (B M : ℝ → Fin 3 → ℝ)
    (hPrec : ∀ t, HasDerivAt M (γ • (M t ⨯₃ B t)) t) (t : ℝ) :
    M t ⬝ᵥ M t = M 0 ⬝ᵥ M 0 := by
  sorry

/-- **Free precession in a constant field conserves the projection on the field.** If
`M' = γ M × B` with `B` constant and no relaxation, then `M(t) ⬝ B` is constant. -/
theorem precession_dot_field_const (γ : ℝ) (B : Fin 3 → ℝ) (M : ℝ → Fin 3 → ℝ)
    (hPrec : ∀ t, HasDerivAt M (γ • (M t ⨯₃ B)) t) (t : ℝ) :
    M t ⬝ᵥ B = M 0 ⬝ᵥ B := by
  sorry

/-- **Solution of the Bloch equations in a constant field `B₀ ẑ`.** Every solution equals the
explicit `blochSolution`: longitudinal relaxation `M_z(t) = M₀ + (M_z(0) − M₀) e^{−t/T₁}` and
transverse precession at `ω₀ = γ B₀` with decay `e^{−t/T₂}`. -/
theorem bloch_constant_field_solution (γ T₁ T₂ M₀ B₀ : ℝ)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t)
    (t : ℝ) :
    M t = blochSolution γ T₁ T₂ M₀ B₀ (M 0) t := by
  sorry

/-- **Transverse part in complex form.** With `ω₀ = γ B₀`, every solution satisfies
`M_x(t) + i M_y(t) = (M_x(0) + i M_y(0)) e^{(−i ω₀ − 1/T₂) t}`. -/
theorem bloch_transverse_complex (γ T₁ T₂ M₀ B₀ : ℝ)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t)
    (t : ℝ) :
    (M t 0 : ℂ) + M t 1 * Complex.I =
      (M 0 0 + M 0 1 * Complex.I) * Complex.exp ((-Complex.I * (γ * B₀) - 1 / T₂) * t) := by
  sorry

/-- **Approach to equilibrium.** For `T₁, T₂ > 0`, every solution in the constant field `B₀ ẑ`
tends to the equilibrium magnetization `(0, 0, M₀)` as `t → ∞`. -/
theorem bloch_tendsto (γ T₁ T₂ M₀ B₀ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (M : ℝ → Fin 3 → ℝ) (hBloch : ∀ t, HasDerivAt M (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] (M t)) t) :
    Tendsto M atTop (𝓝 ![0, 0, M₀]) := by
  sorry

end Coelestis.AMOPhysics
