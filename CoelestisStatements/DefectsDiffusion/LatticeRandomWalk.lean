import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lattice random walk: ⟨r²⟩ = 2 d D t with D = Γ a²/(2d) (DD-05)

An atom (an interstitial, or a vacancy treated as an independent particle) jumps on the simple
cubic lattice `a ℤ^d`, embedded in `ℝ^d = EuclideanSpace ℝ (Fin d)`, `d ≥ 1`. Each jump is to one
of the `2d` nearest neighbours, i.e. by one of the vectors `±a eᵢ` (`nnJump d a`, indexed by
`(i, sign) : Fin d × Bool`). These vectors sum to zero (`sum_nnJump`) and have length `|a|`
(`norm_nnJump`).

**Discrete time.** After `n` jumps, each direction chosen independently and with equal
probability `1/(2d)`, the displacement is `Xₙ = ∑ₖ e(σₖ)`. Averaging over the `(2d)^n` equally
likely jump sequences σ gives `⟨Xₙ⟩ = 0` and `⟨|Xₙ|²⟩ = n a²` (`latticeWalk_average`), and along
each axis `⟨xᵢ²⟩ = n a²/d` (`latticeWalk_axisMeanSq`). The same `⟨|Xₙ|²⟩ = n a²` holds on any
probability space for jumps that are nearest-neighbour vectors almost surely, pairwise
independent and inversion-symmetric in law, `−rₖ ∼ rₖ` (`latticeWalk_of_indep`; this also
covers unequal jump probabilities along different axes, but then the per-axis result fails).

**Continuous time.** The atom jumps at total rate `Γ` (all `2d` directions together), so the
number of jumps in time `t` is Poisson with mean `Γ t` (Mathlib's `poissonMeasure (Γ * t)`,
whose mean is `Γ t`: `poissonMeasure_mean`), independent of the directions. The mean-square
displacement at time `t` is therefore the Poisson average of the `n`-jump result,
`⟨r²⟩(t) = ∑ₙ P(N = n) ⟨|Xₙ|²⟩` (`poissonMeanSq`), and equals
`Γ a² t = 2 d D t` with `D = Γ a²/(2d)` (`poissonWalk_meanSq`); per axis,
`⟨xᵢ²⟩(t) = 2 D t` (`poissonWalk_axisMeanSq`). This uses a Poisson number of jumps, not the
deterministic count `n = Γ t`.

Assumptions (all explicit): simple cubic lattice with jumps only to the `2d` nearest
neighbours, all equally likely; successive jumps uncorrelated (independent of each other and,
in continuous time, of the Poisson jump count); `Γ, t ≥ 0` (`ℝ≥0`).

Not covered: correlated jumps and the tracer correlation factor `f` (DD-10), non-cubic lattices
(fcc, bcc; only the general direction-set theorem PS-07.5 applies to them, without the per-axis
formula), anisotropic jump rates for the per-axis result, the Gaussian / central-limit form of
the displacement distribution, and the continuum limit to Fick's law.

Catalogue id: DD-05 (depends on PS-05).
-/

namespace Coelestis.DefectsDiffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

set_option autoImplicit false

/-- The `2d` nearest-neighbour jump vectors `±a eᵢ` of the simple cubic lattice in `ℝ^d`:
`(i, true) ↦ +a eᵢ` and `(i, false) ↦ −a eᵢ`. -/
noncomputable def nnJump (d : ℕ) (a : ℝ) (p : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single p.1 (if p.2 then a else -a)

/-- Mean displacement after `n` jumps: the average of `Xₙ = ∑ₖ e(σₖ)` over the `(2d)^n`
equally likely jump sequences `σ`. -/
noncomputable def walkMean (d : ℕ) (a : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((2 * d : ℝ) ^ n)⁻¹ • ∑ σ : Fin n → Fin d × Bool, ∑ k, nnJump d a (σ k)

/-- Mean-square displacement `⟨|Xₙ|²⟩` after `n` jumps, averaged over the `(2d)^n` equally
likely jump sequences. -/
noncomputable def walkMeanSq (d : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ σ : Fin n → Fin d × Bool, ‖∑ k, nnJump d a (σ k)‖ ^ 2) / (2 * d : ℝ) ^ n

/-- Mean-square displacement `⟨xᵢ²⟩` along axis `i` after `n` jumps. -/
noncomputable def walkAxisMeanSq (d : ℕ) (a : ℝ) (n : ℕ) (i : Fin d) : ℝ :=
  (∑ σ : Fin n → Fin d × Bool, ((∑ k, nnJump d a (σ k)) i) ^ 2) / (2 * d : ℝ) ^ n

/-- Diffusion coefficient `D = Γ a²/(2d)` of a walk with total jump rate `Γ` and jump length `a`
in `d` dimensions. -/
noncomputable def diffusionCoeff (d : ℕ) (Γ a : ℝ) : ℝ := Γ * a ^ 2 / (2 * d)

/-- Mean-square displacement at time `t` for total jump rate `Γ`: the `n`-jump value
`walkMeanSq d a n` averaged over a Poisson number `n` of jumps with mean `Γ t`. -/
noncomputable def poissonMeanSq (d : ℕ) (a : ℝ) (Γ t : ℝ≥0) : ℝ :=
  ∫ n, walkMeanSq d a n ∂(poissonMeasure (Γ * t))

/-- Per-axis mean-square displacement at time `t`, Poisson-averaged as in `poissonMeanSq`. -/
noncomputable def poissonAxisMeanSq (d : ℕ) (a : ℝ) (Γ t : ℝ≥0) (i : Fin d) : ℝ :=
  ∫ n, walkAxisMeanSq d a n i ∂(poissonMeasure (Γ * t))

/-- **The nearest-neighbour jump vectors sum to zero**: `∑ₚ e(p) = 0`. -/
theorem sum_nnJump (d : ℕ) (a : ℝ) : ∑ p, nnJump d a p = 0 := by
  sorry

/-- **Every nearest-neighbour jump has length `|a|`.** -/
theorem norm_nnJump (d : ℕ) (a : ℝ) (p : Fin d × Bool) : ‖nnJump d a p‖ = |a| := by
  sorry

/-- **Discrete-time walk: `⟨Xₙ⟩ = 0` and `⟨|Xₙ|²⟩ = n a²`.** For `d ≥ 1`, averaged over the
`(2d)^n` equally likely sequences of `n` nearest-neighbour jumps. -/
theorem latticeWalk_average {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    walkMean d a n = 0 ∧ walkMeanSq d a n = n * a ^ 2 := by
  sorry

/-- **Discrete-time walk, per axis: `⟨xᵢ²⟩ = n a²/d`.** -/
theorem latticeWalk_axisMeanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) (i : Fin d) :
    walkAxisMeanSq d a n i = n * a ^ 2 / d := by
  sorry

/-- **Independent nearest-neighbour jumps on a probability space: `⟨Xₙ⟩ = 0`, `⟨|Xₙ|²⟩ = n a²`.**
The `n` jumps `rₖ` are a.e. strongly measurable, almost surely one of the vectors `±a eᵢ`,
pairwise independent, and each distributed symmetrically under inversion `r ↦ −r`. -/
theorem latticeWalk_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} (a : ℝ) (r : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ k, AEStronglyMeasurable (r k) μ)
    (hjump : ∀ k, ∀ᵐ ω ∂μ, r k ω ∈ Set.range (nnJump d a))
    (hsymm : ∀ k, μ.map (r k) = μ.map (fun ω => -r k ω))
    (hindep : Pairwise fun k l => IndepFun (r k) (r l) μ) :
    ∫ ω, ∑ k, r k ω ∂μ = 0 ∧ ∫ ω, ‖∑ k, r k ω‖ ^ 2 ∂μ = n * a ^ 2 := by
  sorry

/-- **Mean of the Poisson distribution**: `∫ n d Po(r) = r`. -/
theorem poissonMeasure_mean (r : ℝ≥0) : ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  sorry

/-- **Continuous-time walk: `⟨r²⟩ = Γ a² t = 2 d D t` with `D = Γ a²/(2d)`.** For `d ≥ 1`,
total jump rate `Γ` and a Poisson number of jumps in time `t`. -/
theorem poissonWalk_meanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (Γ t : ℝ≥0) :
    poissonMeanSq d a Γ t = Γ * a ^ 2 * t ∧
      poissonMeanSq d a Γ t = 2 * d * diffusionCoeff d Γ a * t := by
  sorry

/-- **Continuous-time walk, per axis: `⟨xᵢ²⟩ = 2 D t`.** -/
theorem poissonWalk_axisMeanSq {d : ℕ} (hd : 0 < d) (a : ℝ) (Γ t : ℝ≥0) (i : Fin d) :
    poissonAxisMeanSq d a Γ t i = 2 * diffusionCoeff d Γ a * t := by
  sorry

end Coelestis.DefectsDiffusion
