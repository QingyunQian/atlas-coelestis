import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MK-04 · Read–Shockley energy of a low-angle grain boundary

**Theory.** A symmetric low-angle tilt boundary with misorientation `θ` (radians) is a wall of edge
dislocations with spacing `D = b / θ`. Each dislocation stores elastic line energy
`τ ln(R / r₀) + E_core` with `τ = μ b² / (4π(1 − ν))`, where the stress field of the wall is
screened beyond a distance `R` proportional to `D`. Per unit boundary area this gives the
Read–Shockley formula

  `γ(θ) = E₀ θ (A − ln θ)`,  `E₀ = μ b / (4π(1 − ν))`,  `A = ln(α b / r₀) + E_core / τ`.

**Setting.** Real calculus on the function `readShockley E₀ A θ = E₀ θ (A − ln θ)` with `E₀ > 0`
and `A` an arbitrary real constant, considered for `θ > 0`. The dislocation-wall derivation
(MK-04.10) is an algebraic identity under stated hypotheses: the cut-off radius `R = α D` with a
constant `α > 0`, the line-energy form `τ ln(R / r₀) + E_core` (the screw/edge line energy of EA-05,
taken here as an assumption, not derived from elasticity), `D = b / θ`, and `μ > 0`, `ν < 1`.

Statements: positivity for `0 < θ < e^A` and negativity beyond; the derivative
`γ'(θ) = E₀ (A − 1 − ln θ)`; strict increase on `(0, θ_m]` and strict decrease on `[θ_m, ∞)` with
`θ_m = e^{A−1}`; `θ_m` is the unique global maximiser on `(0, ∞)`; `γ(θ_m) = E₀ θ_m`; the
normalised form `γ/γ_m = (θ/θ_m)(1 − ln(θ/θ_m))`; `γ → 0` as `θ → 0⁺`; and the derivation from the
dislocation wall.

**Proof sketch.** `γ'` from the product rule and `(ln θ)' = 1/θ`; monotonicity from the sign of
`γ'` (strict monotonicity on convex sets from the derivative sign in Mathlib). The value at
`θ_m` uses `ln θ_m = A − 1`; the normalised form is `ln θ − (A − 1) = ln(θ/θ_m)`. The limit uses
continuity of `x ↦ x ln x` (Mathlib, with `ln 0 = 0`).

**Not covered.** The validity range of the model (it is a low-angle theory; the physical domain is
roughly `θ ≲ 15°`, and the formula is not claimed to describe high-angle boundaries, where `γ`
saturates and shows cusps); twist and mixed boundaries and boundaries with several Burgers vectors;
the elastic derivation of the line energy and of the screening length `R ∝ D` (EA-05 is still
open); any value of the core constant `A` for a real material.

The statements were reviewed in `CoelestisStatements/Microstructure/ReadShockley.lean`; this file
proves them under the same names. Catalogue id MK-04 (propositions MK-04.1 to MK-04.10).
-/

namespace Coelestis.Microstructure

open Real Set Filter Topology

/-- Read–Shockley boundary energy per unit area `γ(θ) = E₀ θ (A − ln θ)` for misorientation `θ`
(radians), energy scale `E₀` and core constant `A`. -/
noncomputable def readShockley (E₀ A θ : ℝ) : ℝ := E₀ * θ * (A - Real.log θ)

/-- **Positivity (MK-04.1).** For `E₀ > 0` the Read–Shockley energy is positive for
`0 < θ < e^A`. -/
theorem readShockley_pos {E₀ A θ : ℝ} (hE₀ : 0 < E₀) (hθ : 0 < θ) (hθA : θ < exp A) :
    0 < readShockley E₀ A θ := by
  have hlog : Real.log θ < A := (Real.log_lt_iff_lt_exp hθ).2 hθA
  unfold readShockley
  have := mul_pos hE₀ hθ
  nlinarith

/-- **Sign change at `e^A` (MK-04.2).** For `E₀ > 0` the formula becomes negative for
`θ > e^A`, which marks the end of its physical range. -/
theorem readShockley_neg {E₀ A θ : ℝ} (hE₀ : 0 < E₀) (hθA : exp A < θ) :
    readShockley E₀ A θ < 0 := by
  have hθ : 0 < θ := (exp_pos A).trans hθA
  have hlog : A < Real.log θ := (Real.lt_log_iff_exp_lt hθ).2 hθA
  unfold readShockley
  have := mul_pos hE₀ hθ
  nlinarith

/-- **Derivative (MK-04.3).** For `θ > 0`, `γ'(θ) = E₀ (A − 1 − ln θ)`. -/
theorem hasDerivAt_readShockley (E₀ A : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (readShockley E₀ A) (E₀ * (A - 1 - Real.log θ)) θ := by
  have h := ((hasDerivAt_id θ).const_mul E₀).mul ((hasDerivAt_const θ A).sub (Real.hasDerivAt_log hθ.ne'))
  have hf : readShockley E₀ A = fun x => E₀ * id x * (A - Real.log x) := rfl
  rw [hf]
  convert h using 1
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Increase below the maximum (MK-04.4).** For `E₀ > 0`, `γ` is strictly increasing on
`(0, e^{A−1}]`. -/
theorem readShockley_strictMonoOn {E₀ : ℝ} (A : ℝ) (hE₀ : 0 < E₀) :
    StrictMonoOn (readShockley E₀ A) (Ioc 0 (exp (A - 1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (hasDerivAt_readShockley E₀ A hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_readShockley E₀ A hx.1).deriv]
    have : Real.log x < A - 1 := (Real.log_lt_iff_lt_exp hx.1).2 hx.2
    have : 0 < A - 1 - Real.log x := by linarith
    positivity

/-- **Decrease above the maximum (MK-04.5).** For `E₀ > 0`, `γ` is strictly decreasing on
`[e^{A−1}, ∞)`. -/
theorem readShockley_strictAntiOn {E₀ : ℝ} (A : ℝ) (hE₀ : 0 < E₀) :
    StrictAntiOn (readShockley E₀ A) (Ici (exp (A - 1))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (hasDerivAt_readShockley E₀ A ((exp_pos _).trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (exp_pos _).trans hx
    rw [(hasDerivAt_readShockley E₀ A hx0).deriv]
    have : A - 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).2 hx
    have : A - 1 - Real.log x < 0 := by linarith
    exact mul_neg_of_pos_of_neg hE₀ this

/-- **Unique global maximum (MK-04.6).** For `E₀ > 0` and every `θ > 0` other than
`θ_m = e^{A−1}`, `γ(θ) < γ(θ_m)`. -/
theorem readShockley_lt_max {E₀ A θ : ℝ} (hE₀ : 0 < E₀) (hθ : 0 < θ) (hne : θ ≠ exp (A - 1)) :
    readShockley E₀ A θ < readShockley E₀ A (exp (A - 1)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact readShockley_strictMonoOn A hE₀ ⟨hθ, hlt.le⟩ ⟨exp_pos _, le_rfl⟩ hlt
  · exact readShockley_strictAntiOn A hE₀ (mem_Ici.2 le_rfl) (mem_Ici.2 hgt.le) hgt

/-- **Maximum value (MK-04.7).** `γ_m = γ(θ_m) = E₀ θ_m` with `θ_m = e^{A−1}`. -/
theorem readShockley_max_eq (E₀ A : ℝ) :
    readShockley E₀ A (exp (A - 1)) = E₀ * exp (A - 1) := by
  unfold readShockley
  rw [Real.log_exp]
  ring

/-- **Normalised Read–Shockley form (MK-04.8).** For `E₀ ≠ 0` and `θ > 0`,
`γ(θ) / γ_m = (θ / θ_m)(1 − ln(θ / θ_m))` with `θ_m = e^{A−1}`, `γ_m = γ(θ_m)`. -/
theorem readShockley_div_max {E₀ A θ : ℝ} (hE₀ : E₀ ≠ 0) (hθ : 0 < θ) :
    readShockley E₀ A θ / readShockley E₀ A (exp (A - 1)) =
      θ / exp (A - 1) * (1 - Real.log (θ / exp (A - 1))) := by
  rw [readShockley_max_eq, Real.log_div hθ.ne' (exp_pos _).ne', Real.log_exp]
  unfold readShockley
  have := (exp_pos (A - 1)).ne'
  field_simp
  ring

/-- **Vanishing at zero misorientation (MK-04.9).** `γ(θ) → 0` as `θ → 0⁺`. -/
theorem tendsto_readShockley_zero (E₀ A : ℝ) :
    Tendsto (readShockley E₀ A) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (readShockley E₀ A) := by
    have : readShockley E₀ A = fun x => E₀ * (A * x - x * Real.log x) := by
      funext x; unfold readShockley; ring
    rw [this]
    exact continuous_const.mul ((continuous_const.mul continuous_id).sub Real.continuous_mul_log)
  have h0 : readShockley E₀ A 0 = 0 := by simp [readShockley]
  have := hc.tendsto 0
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Derivation from the dislocation wall (MK-04.10).** Assume a tilt boundary of misorientation
`θ > 0` is a wall of dislocations with Burgers vector `b > 0` at spacing `D = b / θ`, each storing
energy per unit length `τ ln(R / r₀) + E_core` with `τ = μ b² / (4π(1 − ν))`, `μ > 0`, `ν < 1`,
core radius `r₀ > 0` and screening radius `R = α D`, `α > 0`. Then the energy per unit area,
`(1 / D)(τ ln(α D / r₀) + E_core)`, is the Read–Shockley energy with
`E₀ = μ b / (4π(1 − ν))` and `A = ln(α b / r₀) + E_core / τ`. -/
theorem readShockley_of_dislocation_wall {μ ν b r₀ α E_core θ : ℝ} (hμ : 0 < μ) (hν : ν < 1)
    (hb : 0 < b) (hr₀ : 0 < r₀) (hα : 0 < α) (hθ : 0 < θ) :
    let D := b / θ
    let τ := μ * b ^ 2 / (4 * π * (1 - ν))
    1 / D * (τ * Real.log (α * D / r₀) + E_core) =
      readShockley (μ * b / (4 * π * (1 - ν))) (Real.log (α * b / r₀) + E_core / τ) θ := by
  intro D τ
  have hν' : 0 < 1 - ν := by linarith
  have hτ : τ ≠ 0 := by simp only [τ]; positivity
  have hlog : Real.log (α * D / r₀) = Real.log (α * b / r₀) - Real.log θ := by
    simp only [D]
    rw [← Real.log_div (by positivity) hθ.ne']
    congr 1
    field_simp
  rw [hlog]
  unfold readShockley
  simp only [D, τ] at hτ ⊢
  field_simp
  ring

end Coelestis.Microstructure
