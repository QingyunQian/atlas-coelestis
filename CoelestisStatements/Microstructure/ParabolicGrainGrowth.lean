import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue


/-!
# MK-07 · Parabolic grain growth `d² − d₀² = k t` (statement)

**Theory.** Burke and Turnbull (1952): in a single-phase polycrystal the grain boundaries migrate
under the pressure of their own curvature, so the mean grain size grows. A mean-field description
follows one representative grain of mean radius `R(t)`. Two model laws enter as stated
assumptions, not derived here:

* the driving pressure on the boundary is proportional to its mean curvature,
  `P = α γ / R` (`drivingPressure α γ R`), with boundary energy `γ > 0` and a dimensionless
  geometric constant `α > 0`;
* the boundary moves with velocity proportional to the pressure, `v = M P`
  (`boundaryVelocity M P`), with boundary mobility `M > 0`.

These are the curvature-driven motion law of MK-09 (still todo in the catalogue, taken as input),
applied to the mean radius. Together they give the ODE `dR/dt = M · α γ / R = α M γ / R` with
`R(0) = R₀ > 0`.

**Statements.**
1. *Existence* (MK-07.1–MK-07.3): `R(t) = √(R₀² + 2 α M γ t)` (`parabolicRadius`) satisfies
   `R(0) = R₀`, `R(t) > 0` and `HasDerivAt R (M · αγ / R(t)) t` for every `t ≥ 0`.
2. *Parabolic law / uniqueness* (MK-07.4, MK-07.5): any `R : ℝ → ℝ` continuous on `[0, T]`, positive
   and solving the ODE on `(0, T)`, with `R(0) = R₀`, satisfies `R(t)² − R₀² = 2 α M γ t` on
   `[0, T]`; if it is positive on `[0, T]` it equals `parabolicRadius` there.
3. *Diameter form* (MK-07.6, MK-07.7): with `d = 2R`, `d₀ = 2R₀`, `d² − d₀² = k t` with
   `k = 8 α M γ`, both for an arbitrary solution and for `parabolicRadius`.
4. *Growth exponent* (MK-07.8): `R(t) / √t → √(2 α M γ)` as `t → ∞`, i.e. `R ∼ t^(1/2)`.

**Proof sketch.** Chain rule for `√`. For the parabolic law, `g(t) = R(t)² − 2αMγ t` has
derivative `2 R · αMγ / R − 2αMγ = 0` on `(0, T)`, so by the mean value theorem it is constant on
`[0, T]`; no Picard–Lindelöf argument is needed. The limit uses
`R(t)/√t = √(R₀²/t + 2αMγ)` for `t > 0`.

**Not covered.** The grain-size distribution (Hillert, Lifshitz–Slyozov–Wagner); the derivation of
the mean-field rate and of `α` from boundary topology or from MK-08; pinning by particles (MK-02,
Zener) and solute drag, which give exponents below `1/2`; anisotropic `γ` or `M`; the physical
derivation of `P ∝ γ/R` and `v = M P` (MK-09); abnormal grain growth.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Microstructure/ParabolicGrainGrowth.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id MK-07
(propositions MK-07.1 to MK-07.8).
-/

namespace Coelestis.Microstructure

open Real Set Filter Topology

/-- Driving pressure on a curved boundary of mean radius `R` with energy `γ` and geometric
constant `α`: `P = α γ / R` (model input). -/
noncomputable def drivingPressure (α γ R : ℝ) : ℝ := α * γ / R
/-- Boundary velocity proportional to the driving pressure, `v = M P`, with mobility `M`
(model input; MK-09). -/
def boundaryVelocity (M P : ℝ) : ℝ := M * P
/-- The parabolic mean grain radius `R(t) = √(R₀² + 2 α M γ t)`. -/
noncomputable def parabolicRadius (α M γ R₀ t : ℝ) : ℝ := Real.sqrt (R₀ ^ 2 + 2 * α * M * γ * t)

/-- The mean-field growth rate: `M · (α γ / R) = α M γ / R`. -/
theorem meanField_rate (α M γ R : ℝ) :
    boundaryVelocity M (drivingPressure α γ R) = α * M * γ / R := by
  sorry

/-- **Initial value (MK-07.1).** `R(0) = R₀` for `R₀ > 0`. -/
theorem parabolicRadius_zero {R₀ : ℝ} (α M γ : ℝ) (hR₀ : 0 < R₀) :
    parabolicRadius α M γ R₀ 0 = R₀ := by
  sorry

/-- **Positivity (MK-07.2).** The parabolic radius is positive for `t ≥ 0`. -/
theorem parabolicRadius_pos {α M γ R₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hR₀ : 0 < R₀) (ht : 0 ≤ t) : 0 < parabolicRadius α M γ R₀ t := by
  sorry

/-- **Existence (MK-07.3).** For `t ≥ 0` the parabolic radius solves the curvature-driven
growth law `dR/dt = M · (α γ / R)`. -/
theorem parabolicRadius_hasDerivAt {α M γ R₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hR₀ : 0 < R₀) (ht : 0 ≤ t) :
    HasDerivAt (parabolicRadius α M γ R₀)
      (boundaryVelocity M (drivingPressure α γ (parabolicRadius α M γ R₀ t))) t := by
  sorry

/-- `R(t)² − R₀² = 2 α M γ t` for the parabolic radius. -/
theorem parabolicRadius_sq_sub {α M γ R₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hR₀ : 0 < R₀) (ht : 0 ≤ t) :
    parabolicRadius α M γ R₀ t ^ 2 - R₀ ^ 2 = 2 * α * M * γ * t := by
  sorry

/-- **Parabolic law (MK-07.4).** Any positive solution of `dR/dt = M · (α γ / R)` on `(0, T)`,
continuous on `[0, T]` with `R(0) = R₀`, satisfies `R(t)² − R₀² = 2 α M γ t` on `[0, T]`. -/
theorem grain_radius_sq_linear {α M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (boundaryVelocity M (drivingPressure α γ (R t))) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t ^ 2 - R₀ ^ 2 = 2 * α * M * γ * t := by
  sorry

/-- **Uniqueness (MK-07.5).** A solution that is positive on `[0, T]` equals the parabolic radius
there. -/
theorem grain_radius_eq_parabolicRadius {α M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (boundaryVelocity M (drivingPressure α γ (R t))) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t = parabolicRadius α M γ R₀ t := by
  sorry

/-- **Burke–Turnbull law, diameter form (MK-07.6).** With `d = 2R`, any such solution satisfies
`d² − d₀² = k t` on `[0, T]` with `k = 8 α M γ`. -/
theorem parabolic_grain_growth {α M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (boundaryVelocity M (drivingPressure α γ (R t))) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, (2 * R t) ^ 2 - (2 * R₀) ^ 2 = 8 * α * M * γ * t := by
  sorry

/-- **Diameter form of the explicit solution (MK-07.7).** `(2R(t))² − (2R₀)² = 8 α M γ t`. -/
theorem parabolicRadius_diameter {α M γ R₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hR₀ : 0 < R₀) (ht : 0 ≤ t) :
    (2 * parabolicRadius α M γ R₀ t) ^ 2 - (2 * R₀) ^ 2 = 8 * α * M * γ * t := by
  sorry

/-- **Growth exponent 1/2 (MK-07.8).** `R(t) / √t → √(2 α M γ)` as `t → ∞`. -/
theorem parabolicRadius_div_sqrt_tendsto {α M γ R₀ : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ) :
    Tendsto (fun t => parabolicRadius α M γ R₀ t / Real.sqrt t) atTop
      (𝓝 (Real.sqrt (2 * α * M * γ))) := by
  sorry

end Coelestis.Microstructure
