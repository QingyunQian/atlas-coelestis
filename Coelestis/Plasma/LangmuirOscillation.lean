import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# PL-03 · Langmuir plasma oscillations

**Theory.** In a cold electron fluid over a uniform immobile ion background, a small density
perturbation `δn` oscillates at the plasma frequency `ω_p² = n₀ e² / (ε₀ m)`, independently of
its wavelength (Tonks–Langmuir 1929).

**Setting.** One spatial dimension. Fields `δn x t` (electron density perturbation), `u x t`
(electron velocity) and `E x t` (electric field), linearized about `n = n₀`, `u = 0`, `E = 0`.
Partial derivatives are `deriv` of the one-variable sections. The hypotheses are
* continuity `∂ₜ δn + n₀ ∂ₓ u = 0`,
* momentum `m ∂ₜ u = −e E`,
* Gauss `∂ₓ E = −e δn / ε₀`,
* Schwarz symmetry of the mixed partials of `u`, `∂ₜ ∂ₓ u = ∂ₓ ∂ₜ u` (true for `C²` fields),
* positivity of `n₀`, `e`, `ε₀`, `m`, and, for the closed-form solution, twice
  differentiability of `δn` in `t`.

The elimination gives `∂ₜ² δn = −ω_p² δn` pointwise in `x`: no spatial derivative of `δn`
appears, so the oscillation has no dispersion. Its unique solution with given initial data is
`δn(t) = δn(0) cos ω_p t + (δṅ(0)/ω_p) sin ω_p t`; uniqueness uses the conserved oscillator
energy `ẏ² + ω² y²`.

**Not covered.** Thermal corrections (Bohm–Gross, PL-09, which this entry approximates for
`k v_th ≪ ω_p`), Landau damping, ion motion, nonlinear effects, three dimensions.

**Proof sketch.** Differentiate continuity in `t` (constant factors need no differentiability),
swap the mixed partials, insert momentum and then Gauss. For the ODE, the trigonometric
solution is checked by differentiation; for uniqueness, the energy of the difference of two
solutions has zero derivative, hence vanishes, so the difference has zero derivative and zero
initial value.

Catalogue id: PL-03.
-/

namespace Coelestis.Plasma

/-- The squared electron plasma frequency `ω_p² = n₀ e² / (ε₀ m)`. -/
noncomputable def plasmaFreqSq (n₀ e ε₀ m : ℝ) : ℝ := n₀ * e ^ 2 / (ε₀ * m)

/-- The electron plasma frequency `ω_p = √(n₀ e² / (ε₀ m))`. -/
noncomputable def plasmaFreq (n₀ e ε₀ m : ℝ) : ℝ := Real.sqrt (plasmaFreqSq n₀ e ε₀ m)

/-- The oscillator energy `ẏ² + ω² y²` (twice the mechanical energy per unit mass). -/
def oscillatorEnergy (ω y v : ℝ) : ℝ := v ^ 2 + ω ^ 2 * y ^ 2

/-- **Langmuir oscillation equation.** The linearized cold-fluid equations imply
`∂ₜ² δn = −ω_p² δn` at every point. -/
theorem density_second_deriv (n₀ e ε₀ m : ℝ) (δn u E : ℝ → ℝ → ℝ)
    (hm : m ≠ 0)
    (hCont : ∀ x t, deriv (fun t => δn x t) t + n₀ * deriv (fun x => u x t) x = 0)
    (hMom : ∀ x t, m * deriv (fun t => u x t) t = -e * E x t)
    (hGauss : ∀ x t, deriv (fun x => E x t) x = -e * δn x t / ε₀)
    (hSwap : ∀ x t, deriv (fun t => deriv (fun x => u x t) x) t =
      deriv (fun x => deriv (fun t => u x t) t) x) :
    ∀ x t, deriv (fun t => deriv (fun t => δn x t) t) t =
      -plasmaFreqSq n₀ e ε₀ m * δn x t := by
  intro x t
  have hδ : (fun t => deriv (fun t => δn x t) t) = fun t => -n₀ * deriv (fun x => u x t) x := by
    funext s; linarith [hCont x s]
  have hu : ∀ s, (fun x => deriv (fun t => u x t) s) = fun x => (-e / m) * E x s := by
    intro s; funext y; field_simp; linarith [hMom y s]
  rw [hδ, deriv_const_mul_field, hSwap, hu, deriv_const_mul_field, hGauss, plasmaFreqSq]
  field_simp

/-- **Explicit solution.** `A cos ωt + B sin ωt` solves `ÿ = −ω² y`. -/
theorem cos_sin_solution (ω A B : ℝ) (t : ℝ) :
    HasDerivAt (fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t))
        (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t ∧
      HasDerivAt (fun t => -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t))
        (-ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t))) t := by
  have hl : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hc := (Real.hasDerivAt_cos (ω * t)).comp t hl
  have hs := (Real.hasDerivAt_sin (ω * t)).comp t hl
  constructor
  · convert (hc.const_mul A).add (hs.const_mul B) using 1
    · funext s; simp
    · ring
  · convert (hs.const_mul (-A * ω)).add (hc.const_mul (B * ω)) using 1
    · funext s; simp
    · ring

/-- **Energy conservation.** Along a solution of `ÿ = −ω² y` the energy `ẏ² + ω² y²` is
constant. -/
theorem oscillatorEnergy_const (ω : ℝ) (y v : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (-ω ^ 2 * y t) t) (t : ℝ) :
    oscillatorEnergy ω (y t) (v t) = oscillatorEnergy ω (y 0) (v 0) := by
  have hE : ∀ s, HasDerivAt (fun s => oscillatorEnergy ω (y s) (v s)) 0 s := by
    intro s
    have := ((hv s).pow 2).add (((hy s).pow 2).const_mul (ω ^ 2))
    convert this using 1
    · funext r; simp [oscillatorEnergy]
    · simp; ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv)
  exact hc t 0

/-- **Uniqueness.** Two solutions of `ÿ = −ω² y` with the same initial position and velocity
coincide. -/
theorem oscillator_unique (ω : ℝ) (y v z w : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (-ω ^ 2 * y t) t)
    (hz : ∀ t, HasDerivAt z (w t) t) (hw : ∀ t, HasDerivAt w (-ω ^ 2 * z t) t)
    (hPos : y 0 = z 0) (hVel : v 0 = w 0) :
    ∀ t, y t = z t := by
  have hd : ∀ t, HasDerivAt (fun t => y t - z t) (v t - w t) t := fun t => (hy t).sub (hz t)
  have hdd : ∀ t, HasDerivAt (fun t => v t - w t) (-ω ^ 2 * (y t - z t)) t := by
    intro t; convert (hv t).sub (hw t) using 1; ring
  have hE := oscillatorEnergy_const ω _ _ hd hdd
  have hvel : ∀ t, v t - w t = 0 := by
    intro t
    have h := hE t
    simp only [oscillatorEnergy, hPos, hVel, sub_self] at h
    nlinarith [sq_nonneg (v t - w t), sq_nonneg (ω * (y t - z t))]
  have hc := is_const_of_deriv_eq_zero (f := fun t => y t - z t)
    (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv, hvel t])
  intro t
  have := hc t 0
  simp only [hPos, sub_self] at this
  linarith

/-- **Langmuir oscillation.** Under the linearized cold-fluid equations, every density
perturbation oscillates at `ω_p`:
`δn x t = δn x 0 cos ω_p t + (∂ₜ δn x 0 / ω_p) sin ω_p t`. -/
theorem langmuir_oscillation (n₀ e ε₀ m : ℝ) (δn u E : ℝ → ℝ → ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hm : 0 < m)
    (hCont : ∀ x t, deriv (fun t => δn x t) t + n₀ * deriv (fun x => u x t) x = 0)
    (hMom : ∀ x t, m * deriv (fun t => u x t) t = -e * E x t)
    (hGauss : ∀ x t, deriv (fun x => E x t) x = -e * δn x t / ε₀)
    (hSwap : ∀ x t, deriv (fun t => deriv (fun x => u x t) x) t =
      deriv (fun x => deriv (fun t => u x t) t) x)
    (hDiff : ∀ x t, DifferentiableAt ℝ (fun t => δn x t) t)
    (hDiff₂ : ∀ x t, DifferentiableAt ℝ (fun t => deriv (fun t => δn x t) t) t) :
    ∀ x t, δn x t = δn x 0 * Real.cos (plasmaFreq n₀ e ε₀ m * t) +
      deriv (fun t => δn x t) 0 / plasmaFreq n₀ e ε₀ m * Real.sin (plasmaFreq n₀ e ε₀ m * t) := by
  intro x t
  set ω := plasmaFreq n₀ e ε₀ m with hω
  have hsq : ω ^ 2 = plasmaFreqSq n₀ e ε₀ m := by
    rw [hω, plasmaFreq, Real.sq_sqrt]; unfold plasmaFreqSq; positivity
  have hωpos : 0 < ω := by
    rw [hω, plasmaFreq, Real.sqrt_pos]; unfold plasmaFreqSq; positivity
  have hode := density_second_deriv n₀ e ε₀ m δn u E hm.ne' hCont hMom hGauss hSwap x
  set A := δn x 0
  set B := deriv (fun t => δn x t) 0 / ω
  have hsol := cos_sin_solution ω A B
  have key := oscillator_unique ω (fun t => δn x t) (fun t => deriv (fun t => δn x t) t)
    (fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t))
    (fun t => -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t))
    (fun t => (hDiff x t).hasDerivAt)
    (fun t => by rw [hsq, ← hode t]; exact (hDiff₂ x t).hasDerivAt)
    (fun t => (hsol t).1) (fun t => (hsol t).2)
    (by simp [A]) (by simp [B]; field_simp) t
  exact key

end Coelestis.Plasma
