import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# QD-05 · McLachlan's variational principle and its equivalence with Dirac–Frenkel (statement)

**Theory.** A trial state `ψ(t)` is restricted to a manifold of states; at the current state `ψ` its
tangent space is `T`. The exact Schrödinger velocity `ψ̇ = −i H ψ` (ħ = 1) usually does not lie in
`T`, so a variational principle picks a velocity `v ∈ T` instead. With the residual
`r(v) = i v − H ψ` of the Schrödinger equation:

* **McLachlan (1964):** `v` minimizes `‖i v − H ψ‖` over `T`. Its stationarity condition is
  `Im ⟪w, r(v)⟫ = 0` for all `w ∈ T`.
* **Action principle (stationary `∫ ⟪ψ, (i∂ₜ − H) ψ⟫ dt`):** `Re ⟪w, r(v)⟫ = 0` for all `w ∈ T`.
* **Dirac–Frenkel (QD-04):** the full complex inner product vanishes, `⟪w, r(v)⟫ = 0` for all `w ∈ T`.

Mathlib's inner product `⟪x, y⟫_ℂ` is conjugate-linear in the first slot, as in physics.
In general `T` is only a real vector space. When `T` is closed under multiplication by `i` (the
tangent space of a complex manifold: Slater determinants, MCTDH products, complex Gaussians),
replacing `w` by `i w` exchanges the real and imaginary parts, and the three principles give the
same velocity (Broeckhove, Lathouwers, Kesteloot and Van Leuven 1988).

**Setting.** Pointwise in time, at one fixed state `ψ`. `V` is a complex inner product space (finite
dimensional where existence is claimed), `H : V →ₗ[ℂ] V` is any complex-linear map, and the tangent
space is a real subspace `T : Submodule ℝ V` (using the real structure of `V`), or the real subspace
`T.restrictScalars ℝ` underlying a complex subspace `T : Submodule ℂ V`. Self-adjointness of `H` is
not needed for the equivalences, the existence, uniqueness or the counterexample; it is assumed only
in the norm-conservation statement.

**Statements.**
* QD-05.2 `isMcLachlanVelocity_iff_stationary`: for any real subspace `T` and `v ∈ T`, `v` minimizes
  the residual norm over `T` iff `Im ⟪w, r(v)⟫ = 0` for all `w ∈ T`.
* QD-05.3 `mcLachlan_tfae`: for a complex subspace `T` and `v ∈ T`, the four conditions
  (McLachlan minimizer, McLachlan stationarity, action stationarity, Dirac–Frenkel) are equivalent.
* QD-05.4 `diracFrenkel_projection`: in finite dimension and for complex `T`, the velocity
  `v = −i P_T (H ψ)` (`P_T` the orthogonal projection onto `T`) lies in `T` and satisfies both the
  Dirac–Frenkel and the McLachlan conditions.
* QD-05.5 `existsUnique_mcLachlan_velocity`: in finite dimension and for complex `T`, the McLachlan
  velocity exists and is unique.
* QD-05.6 `mcLachlan_not_diracFrenkel_realLine`: the complex-linearity hypothesis cannot be dropped.
  For `V = ℂ`, the real line `T = ℝ` (which does not contain `i`), the self-adjoint `H = id` and
  `ψ = 1`, the McLachlan velocity is `v = 0`; it does not satisfy the action condition, and no
  `v ∈ T` satisfies the Dirac–Frenkel condition.
* QD-05.7 `re_inner_eq_zero_of_mcLachlanStationary`: if `H` is self-adjoint (`IsSymmetric`) and
  `ψ ∈ T` for a real subspace `T`, a McLachlan-stationary velocity has `Re ⟪ψ, v⟫ = 0`, so
  `d/dt ‖ψ‖² = 2 Re ⟪ψ, ψ̇⟫ = 0` along such a flow.
* QD-05.8 `re_inner_H_eq_zero_of_actionStationary`: an action-stationary velocity `v ∈ T` has
  `Re ⟪H ψ, v⟫ = 0`; for self-adjoint, time-independent `H` this is `d/dt ⟪ψ, H ψ⟫ = 0`
  (energy conservation of the action principle).

QD-05.1 (fqchem's `mcLachlanProjection`: an orthogonal residual minimizes the residual norm over a
real subspace) gives the "stationary ⇒ minimizer" half of QD-05.2.

**Not covered here.** The dynamics in time: no manifold, no parametrization `ψ(z)`, no equations of
motion for parameters `ż` and no existence of trajectories; everything is a statement about one
tangent space at one instant (QD-05.7/05.8 state only the pointwise identities behind norm and
energy conservation). Infinite-dimensional (continuum) Hilbert spaces, singular or
redundant parametrizations, and partial complex structure are not treated. Existence of the
McLachlan velocity for a general real subspace is not stated (only for complex `T`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumDynamics/McLachlanDiracFrenkel.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QD-05
(propositions QD-05.2–QD-05.8).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The residual `r(v) = i v − H ψ` of the Schrödinger equation `i ψ̇ = H ψ` (ħ = 1) for a trial
velocity `v` at the state `ψ`. -/
def residual (H : V →ₗ[ℂ] V) (ψ v : V) : V := Complex.I • v - H ψ

/-- **McLachlan's principle.** `v` is a McLachlan velocity on the tangent space `T` if `v ∈ T` and
it minimizes the residual norm `‖i v − H ψ‖` over `T`. -/
def IsMcLachlanVelocity (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) (ψ v : V) : Prop :=
  v ∈ T ∧ ∀ w ∈ T, ‖residual H ψ v‖ ≤ ‖residual H ψ w‖

/-- McLachlan stationarity: `Im ⟪w, i v − H ψ⟫ = 0` for every tangent vector `w ∈ T`. -/
def McLachlanStationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) (ψ v : V) : Prop :=
  ∀ w ∈ T, (⟪w, residual H ψ v⟫_ℂ).im = 0

/-- Stationarity of the action `∫ ⟪ψ, (i∂ₜ − H) ψ⟫ dt`: `Re ⟪w, i v − H ψ⟫ = 0` for every tangent
vector `w ∈ T`. -/
def ActionStationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) (ψ v : V) : Prop :=
  ∀ w ∈ T, (⟪w, residual H ψ v⟫_ℂ).re = 0

/-- **Dirac–Frenkel condition.** The residual is orthogonal to `T` in the complex inner product:
`⟪w, i v − H ψ⟫ = 0` for every `w ∈ T`. -/
def DiracFrenkel (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) (ψ v : V) : Prop :=
  ∀ w ∈ T, ⟪w, residual H ψ v⟫_ℂ = 0

/-- **QD-05.2.** On any real tangent space `T`, a velocity `v ∈ T` minimizes the residual norm
`‖i v − H ψ‖` over `T` iff `Im ⟪w, i v − H ψ⟫ = 0` for all `w ∈ T`. -/
theorem isMcLachlanVelocity_iff_stationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) {ψ v : V}
    (hv : v ∈ T) : IsMcLachlanVelocity T H ψ v ↔ McLachlanStationary T H ψ v := by
  sorry

/-- **QD-05.3. McLachlan = action principle = Dirac–Frenkel on complex tangent spaces.** If the
tangent space is a complex subspace `T` (closed under multiplication by `i`), then for `v ∈ T` the
following are equivalent: `v` is the McLachlan minimizer; McLachlan stationarity; action
stationarity; the Dirac–Frenkel condition. -/
theorem mcLachlan_tfae (T : Submodule ℂ V) (H : V →ₗ[ℂ] V) {ψ v : V} (hv : v ∈ T) :
    List.TFAE [IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ v,
      McLachlanStationary (T.restrictScalars ℝ) H ψ v,
      ActionStationary (T.restrictScalars ℝ) H ψ v,
      DiracFrenkel (T.restrictScalars ℝ) H ψ v] := by
  sorry

/-- **QD-05.4.** In finite dimension, for a complex tangent space `T`, the velocity
`v = −i P_T (H ψ)` (with `P_T = T.starProjection` the orthogonal projection onto `T`) lies in `T`
and satisfies the Dirac–Frenkel and the McLachlan conditions. -/
theorem diracFrenkel_projection [FiniteDimensional ℂ V] (T : Submodule ℂ V) (H : V →ₗ[ℂ] V)
    (ψ : V) :
    -(Complex.I • T.starProjection (H ψ)) ∈ T ∧
      DiracFrenkel (T.restrictScalars ℝ) H ψ (-(Complex.I • T.starProjection (H ψ))) ∧
      IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ (-(Complex.I • T.starProjection (H ψ))) := by
  sorry

/-- **QD-05.5.** In finite dimension, for a complex tangent space `T`, there is exactly one
McLachlan velocity (equivalently, by QD-05.3, exactly one Dirac–Frenkel velocity in `T`). -/
theorem existsUnique_mcLachlan_velocity [FiniteDimensional ℂ V] (T : Submodule ℂ V)
    (H : V →ₗ[ℂ] V) (ψ : V) :
    ∃! v, IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ v := by
  sorry

/-- The real line `ℝ ⊆ ℂ`, a real subspace of `ℂ` that is not closed under multiplication by `i`. -/
noncomputable def realLine : Submodule ℝ ℂ := Submodule.span ℝ {(1 : ℂ)}

/-- **QD-05.6. The equivalence fails for real tangent spaces.** Take `V = ℂ`, the real line
`T = ℝ` (it does not contain `i`), the self-adjoint `H = id` and `ψ = 1`. Then `v = 0` is the
McLachlan velocity, it is not action-stationary, and no `v ∈ T` satisfies Dirac–Frenkel. -/
theorem mcLachlan_not_diracFrenkel_realLine :
    Complex.I ∉ realLine ∧ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).IsSymmetric ∧
      IsMcLachlanVelocity realLine LinearMap.id 1 0 ∧
      ¬ ActionStationary realLine LinearMap.id 1 0 ∧
      ∀ v ∈ realLine, ¬ DiracFrenkel realLine LinearMap.id 1 v := by
  sorry

/-- **QD-05.7. Norm conservation.** If `H` is self-adjoint and the state lies in its own real tangent
space (`ψ ∈ T`), then a McLachlan-stationary velocity satisfies `Re ⟪ψ, v⟫ = 0`, so
`d/dt ‖ψ‖² = 2 Re ⟪ψ, ψ̇⟫` vanishes when `ψ̇ = v`. -/
theorem re_inner_eq_zero_of_mcLachlanStationary (T : Submodule ℝ V) {H : V →ₗ[ℂ] V}
    (hH : H.IsSymmetric) {ψ v : V} (hψ : ψ ∈ T) (hstat : McLachlanStationary T H ψ v) :
    (⟪ψ, v⟫_ℂ).re = 0 := by
  sorry

/-- **QD-05.8. Energy conservation of the action principle.** An action-stationary velocity `v ∈ T`
satisfies `Re ⟪H ψ, v⟫ = 0`; for self-adjoint, time-independent `H`,
`d/dt ⟪ψ, H ψ⟫ = 2 Re ⟪H ψ, ψ̇⟫` therefore vanishes when `ψ̇ = v`. -/
theorem re_inner_H_eq_zero_of_actionStationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) {ψ v : V}
    (hv : v ∈ T) (hstat : ActionStationary T H ψ v) : (⟪H ψ, v⟫_ℂ).re = 0 := by
  sorry

end Coelestis.QuantumDynamics
