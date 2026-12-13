import FQChem.Dynamics.RealTimePropagation.VariationalEvolution
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# QD-05 · McLachlan's variational principle and its equivalence with Dirac–Frenkel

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

**Proof sketch.** Write `r(v) = i (v − e)` with `e = −i H ψ`; then `‖r(v)‖ = ‖v − e‖` and
`Im ⟪w, r(v)⟫ = Re ⟪w, v − e⟫`, the real inner product. Minimizer ⇒ stationary: if
`a = Re ⟪w, v − e⟫ ≠ 0`, moving to `v − (a/‖w‖²) w` lowers the squared norm by `a²/‖w‖²`.
Stationary ⇒ minimizer: fqchem's `mcLachlanProjection` (QD-05.1) applied in the real inner product
space `InnerProductSpace.complexToReal`. For complex `T`, `Re ⟪i w, r⟫ = Im ⟪w, r⟫`. Existence:
`starProjection_inner_eq_zero`; uniqueness: two Dirac–Frenkel velocities `u, v` give
`⟪u − v, i (u − v)⟫ = 0`. The counterexample and the conservation laws are direct computations.

Catalogue id QD-05 (propositions QD-05.2–QD-05.8).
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

/-- With the exact velocity `e = −i H ψ`, the residual is `i (v − e)`. -/
private lemma residual_eq (H : V →ₗ[ℂ] V) (ψ v : V) :
    residual H ψ v = Complex.I • (v - (-(Complex.I • H ψ))) := by
  unfold residual
  rw [smul_sub, smul_neg, smul_smul, Complex.I_mul_I]; simp [sub_eq_add_neg]

private lemma norm_residual (H : V →ₗ[ℂ] V) (ψ v : V) :
    ‖residual H ψ v‖ = ‖-(Complex.I • H ψ) - v‖ := by
  rw [residual_eq, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]

private lemma im_inner_residual (H : V →ₗ[ℂ] V) (ψ v w : V) :
    (⟪w, residual H ψ v⟫_ℂ).im = (⟪w, v - (-(Complex.I • H ψ))⟫_ℂ).re := by
  rw [residual_eq, inner_smul_right]; simp

/-- **QD-05.2.** On any real tangent space `T`, a velocity `v ∈ T` minimizes the residual norm
`‖i v − H ψ‖` over `T` iff `Im ⟪w, i v − H ψ⟫ = 0` for all `w ∈ T`. -/
theorem isMcLachlanVelocity_iff_stationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) {ψ v : V}
    (hv : v ∈ T) : IsMcLachlanVelocity T H ψ v ↔ McLachlanStationary T H ψ v := by
  set e : V := -(Complex.I • H ψ)
  constructor
  · rintro ⟨-, hmin⟩ w hw
    rw [im_inner_residual]
    by_contra hne
    set a := (⟪w, v - e⟫_ℂ).re
    have hw0 : w ≠ 0 := by rintro rfl; simp [a] at hne
    have hwn : 0 < ‖w‖ ^ 2 := by positivity
    set t : ℝ := a / ‖w‖ ^ 2
    have hmem : v - t • w ∈ T := T.sub_mem hv (T.smul_mem t hw)
    have h := hmin _ hmem
    rw [norm_residual, norm_residual] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hexp : e - (v - t • w) = (e - v) + (t : ℂ) • w := by
      rw [← Complex.coe_smul]; abel
    rw [hexp, @norm_add_sq ℂ, inner_smul_right, norm_smul] at h2
    have hre : (⟪e - v, w⟫_ℂ).re = -a := by
      rw [← inner_conj_symm, Complex.conj_re, ← neg_sub, inner_neg_right, Complex.neg_re]
    simp only [Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      RCLike.re_to_complex] at h2
    rw [hre] at h2
    have key : 2 * (t * -a) + t ^ 2 * ‖w‖ ^ 2 = - (a ^ 2 / ‖w‖ ^ 2) := by
      simp only [t]; field_simp; ring
    have ha2 : 0 < a ^ 2 / ‖w‖ ^ 2 := by positivity
    nlinarith
  · intro hstat
    refine ⟨hv, fun w hw => ?_⟩
    let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
    have horth : ∀ u ∈ T, ⟪e - v, u⟫_ℝ = 0 := by
      intro u hu
      rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re, ← neg_sub,
        inner_neg_right, Complex.neg_re, ← im_inner_residual, hstat u hu, neg_zero]
    have h := FQChem.Dynamics.mcLachlanProjection T e v hv horth w hw
    rw [norm_residual, norm_residual]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private lemma inner_residual_I_smul (H : V →ₗ[ℂ] V) (ψ v w : V) :
    (⟪Complex.I • w, residual H ψ v⟫_ℂ).re = (⟪w, residual H ψ v⟫_ℂ).im := by
  rw [inner_smul_left]; simp

/-- **QD-05.3. McLachlan = action principle = Dirac–Frenkel on complex tangent spaces.** If the
tangent space is a complex subspace `T` (closed under multiplication by `i`), then for `v ∈ T` the
following are equivalent: `v` is the McLachlan minimizer; McLachlan stationarity; action
stationarity; the Dirac–Frenkel condition. -/
theorem mcLachlan_tfae (T : Submodule ℂ V) (H : V →ₗ[ℂ] V) {ψ v : V} (hv : v ∈ T) :
    List.TFAE [IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ v,
      McLachlanStationary (T.restrictScalars ℝ) H ψ v,
      ActionStationary (T.restrictScalars ℝ) H ψ v,
      DiracFrenkel (T.restrictScalars ℝ) H ψ v] := by
  have hv' : v ∈ T.restrictScalars ℝ := hv
  have h23 : McLachlanStationary (T.restrictScalars ℝ) H ψ v ↔
      ActionStationary (T.restrictScalars ℝ) H ψ v := by
    constructor
    · intro h w hw
      have hiw : Complex.I • w ∈ T := T.smul_mem _ hw
      have h1 := inner_residual_I_smul H ψ v (Complex.I • w)
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left, Complex.neg_re] at h1
      linarith [h _ hiw]
    · intro h w hw
      have hiw : Complex.I • w ∈ T := T.smul_mem _ hw
      rw [← inner_residual_I_smul]
      exact h _ hiw
  have h34 : ActionStationary (T.restrictScalars ℝ) H ψ v ↔
      DiracFrenkel (T.restrictScalars ℝ) H ψ v := by
    constructor
    · intro h w hw
      exact Complex.ext (h w hw) ((h23.2 h) w hw)
    · intro h w hw
      rw [h w hw, Complex.zero_re]
  tfae_have 1 ↔ 2 := isMcLachlanVelocity_iff_stationary _ H hv'
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- **QD-05.4.** In finite dimension, for a complex tangent space `T`, the velocity
`v = −i P_T (H ψ)` (with `P_T = T.starProjection` the orthogonal projection onto `T`) lies in `T`
and satisfies the Dirac–Frenkel and the McLachlan conditions. -/
theorem diracFrenkel_projection [FiniteDimensional ℂ V] (T : Submodule ℂ V) (H : V →ₗ[ℂ] V)
    (ψ : V) :
    -(Complex.I • T.starProjection (H ψ)) ∈ T ∧
      DiracFrenkel (T.restrictScalars ℝ) H ψ (-(Complex.I • T.starProjection (H ψ))) ∧
      IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ (-(Complex.I • T.starProjection (H ψ))) := by
  have hmem : -(Complex.I • T.starProjection (H ψ)) ∈ T :=
    T.neg_mem (T.smul_mem _ (T.starProjection_apply_mem _))
  have hDF : DiracFrenkel (T.restrictScalars ℝ) H ψ (-(Complex.I • T.starProjection (H ψ))) := by
    intro w hw
    have h0 := T.starProjection_inner_eq_zero (H ψ) w hw
    have hr : residual H ψ (-(Complex.I • T.starProjection (H ψ))) =
        -(H ψ - T.starProjection (H ψ)) := by
      unfold residual
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, neg_sub]
    rw [hr, inner_neg_right, inner_eq_zero_symm.1 h0, neg_zero]
  exact ⟨hmem, hDF, ((mcLachlan_tfae T H hmem).out 1 4).2 hDF⟩

/-- **QD-05.5.** In finite dimension, for a complex tangent space `T`, there is exactly one
McLachlan velocity (equivalently, by QD-05.3, exactly one Dirac–Frenkel velocity in `T`). -/
theorem existsUnique_mcLachlan_velocity [FiniteDimensional ℂ V] (T : Submodule ℂ V)
    (H : V →ₗ[ℂ] V) (ψ : V) :
    ∃! v, IsMcLachlanVelocity (T.restrictScalars ℝ) H ψ v := by
  obtain ⟨-, -, hMc⟩ := diracFrenkel_projection T H ψ
  refine ⟨_, hMc, fun u hu => ?_⟩
  set v := -(Complex.I • T.starProjection (H ψ))
  have hvT : v ∈ T := hMc.1
  have huT : u ∈ T := hu.1
  have hDFu := ((mcLachlan_tfae T H huT).out 1 4).1 hu
  have hDFv := ((mcLachlan_tfae T H hvT).out 1 4).1 hMc
  have hd : u - v ∈ T := T.sub_mem huT hvT
  have h1 := hDFu _ hd
  have h2 := hDFv _ hd
  have h3 : ⟪u - v, Complex.I • (u - v)⟫_ℂ = 0 := by
    have : Complex.I • (u - v) = residual H ψ u - residual H ψ v := by
      unfold residual; rw [smul_sub]; abel
    rw [this, inner_sub_right, h1, h2, sub_zero]
  rw [inner_smul_right, mul_eq_zero, inner_self_eq_zero] at h3
  rcases h3 with h | h
  · exact absurd h Complex.I_ne_zero
  · exact sub_eq_zero.1 h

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
  have hmem : ∀ z : ℂ, z ∈ realLine ↔ z.im = 0 := by
    intro z
    rw [realLine, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; simp
    · intro h; exact ⟨z.re, by apply Complex.ext <;> simp [h]⟩
  have h1 : (1 : ℂ) ∈ realLine := (hmem 1).2 (by simp)
  refine ⟨fun h => by simpa using (hmem _).1 h, fun x y => rfl, ⟨(hmem 0).2 rfl, ?_⟩, ?_, ?_⟩
  · intro w hw
    have hw' := (hmem w).1 hw
    have : residual (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 w = ⟨-1, w.re⟩ := by
      apply Complex.ext <;> simp [residual, hw']
    rw [this]
    simp only [residual, smul_zero, LinearMap.id_apply, zero_sub, norm_neg, norm_one]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Real.one_le_sqrt]
    nlinarith [sq_nonneg w.re]
  · intro h
    have := h 1 h1
    simp [residual] at this
  · intro v hv h
    have := congrArg Complex.re (h 1 h1)
    simp [residual, (hmem v).1 hv] at this

/-- **QD-05.7. Norm conservation.** If `H` is self-adjoint and the state lies in its own real tangent
space (`ψ ∈ T`), then a McLachlan-stationary velocity satisfies `Re ⟪ψ, v⟫ = 0`, so
`d/dt ‖ψ‖² = 2 Re ⟪ψ, ψ̇⟫` vanishes when `ψ̇ = v`. -/
theorem re_inner_eq_zero_of_mcLachlanStationary (T : Submodule ℝ V) {H : V →ₗ[ℂ] V}
    (hH : H.IsSymmetric) {ψ v : V} (hψ : ψ ∈ T) (hstat : McLachlanStationary T H ψ v) :
    (⟪ψ, v⟫_ℂ).re = 0 := by
  have h := hstat ψ hψ
  have hreal : (⟪ψ, H ψ⟫_ℂ).im = 0 := by
    have h1 := hH ψ ψ
    rw [← inner_conj_symm] at h1
    exact Complex.conj_eq_iff_im.1 h1
  simp only [residual, inner_sub_right, inner_smul_right, Complex.sub_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h
  linarith

/-- **QD-05.8. Energy conservation of the action principle.** An action-stationary velocity `v ∈ T`
satisfies `Re ⟪H ψ, v⟫ = 0`; for self-adjoint, time-independent `H`,
`d/dt ⟪ψ, H ψ⟫ = 2 Re ⟪H ψ, ψ̇⟫` therefore vanishes when `ψ̇ = v`. -/
theorem re_inner_H_eq_zero_of_actionStationary (T : Submodule ℝ V) (H : V →ₗ[ℂ] V) {ψ v : V}
    (hv : v ∈ T) (hstat : ActionStationary T H ψ v) : (⟪H ψ, v⟫_ℂ).re = 0 := by
  have h := hstat v hv
  rw [← inner_conj_symm, Complex.conj_re]
  simp only [residual, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
  have h0 : (⟪v, v⟫_ℂ).im = 0 := by simpa using inner_self_im (𝕜 := ℂ) v
  linarith

end Coelestis.QuantumDynamics
