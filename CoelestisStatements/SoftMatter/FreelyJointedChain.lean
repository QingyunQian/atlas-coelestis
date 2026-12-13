import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# PS-07 · Ideal chain statistics: freely jointed and freely rotating chains (statement)

**Theory.** An ideal polymer chain of `N` bonds is described by its bond vectors `r₀, …, r_{N-1}`;
the end-to-end vector is `R = ∑ᵢ rᵢ`. Interactions between monomers far apart along the chain
(excluded volume) are ignored. In the *freely jointed chain* (Kuhn 1934) the bonds have fixed
length `b` and independent, uniformly random orientations, which gives `⟨R⟩ = 0` and
`⟨R²⟩ = N b²`. In the *freely rotating chain* consecutive bonds keep a fixed angle and rotate
freely about the previous bond, so that the bond correlations decay geometrically,
`⟨rᵢ · rⱼ⟩ = b² c^|i-j|` with `c = cos θ` (θ the angle between successive bond vectors); then
`⟨R²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²` exactly, and the characteristic ratio
`C_N = ⟨R²⟩/(N b²)` tends to `C_∞ = (1 + c)/(1 - c)`.

**Setting.** Bond vectors take values in any real inner product space `E` (physically
`EuclideanSpace ℝ (Fin 3)`), and averages `⟨·⟩` are Bochner integrals `∫ ω, · ∂μ` over a measure
space `(Ω, μ)` (a probability space where the result needs one). The statements are:

* `endToEnd_mean_eq_zero`: zero-mean integrable bonds give `⟨R⟩ = 0`.
* `endToEnd_meanSq_eq_sum_correlations`: `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩` (the general identity).
* `freelyJointed_meanSq`: uncorrelated bonds of mean-square length `b²` give `⟨‖R‖²⟩ = N b²`.
* `freelyJointed_of_indep`: the freely jointed chain itself, from explicit hypotheses — bonds of
  length `b` almost surely, pairwise independent, each with a distribution symmetric under
  `r ↦ -r` (implied by, and weaker than, uniform orientation) — gives `⟨R⟩ = 0` and
  `⟨‖R‖²⟩ = N b²`.
* `latticeChain_average`: the discrete freely jointed chain on a lattice (bond directions from a
  finite set of vectors of length `b` summing to zero, e.g. the 6 cubic-lattice directions), all
  `|D|^N` conformations equally weighted: mean `R` is `0`, mean `‖R‖²` is `N b²`, as finite sums.
* `freelyRotating_meanSq`: with the correlation law `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` (`c ≠ 1`) as
  hypothesis, the exact finite-`N` formula above.
* `freelyRotating_characteristicRatio`: for an infinite bond sequence with that correlation law,
  `b ≠ 0` and `|c| < 1`, `⟨‖R_N‖²⟩/(N b²) → (1 + c)/(1 - c)`.

**Not covered here.** The derivation of the correlation law `⟨rᵢ · rⱼ⟩ = b² cos^|i-j| θ` from the
geometry of fixed bond angles with free (uniform) torsion is not formalized: it enters
`freelyRotating_*` as a hypothesis. The Gaussian limit of the end-to-end distribution (central
limit theorem), the radius of gyration, hindered rotation and excluded-volume (real-chain)
statistics, and the uniform measure on the sphere itself (only its inversion symmetry is used) are
not covered.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/FreelyJointedChain.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-07
(propositions PS-07.1–PS-07.7).
-/

namespace Coelestis.SoftMatter

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mean end-to-end vector vanishes.** If every bond vector `r i` of a chain of `N` bonds is
integrable with mean zero, the end-to-end vector `R = ∑ᵢ rᵢ` has mean zero: `⟨R⟩ = 0`. -/
theorem endToEnd_mean_eq_zero [CompleteSpace E] {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i, Integrable (r i) μ) (hmean : ∀ i, ∫ ω, r i ω ∂μ = 0) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 := by
  sorry

/-- **Mean-square end-to-end distance as a sum of bond correlations.** For any chain of `N` bonds
whose pair products `⟪rᵢ, rⱼ⟫` are integrable, `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. -/
theorem endToEnd_meanSq_eq_sum_correlations {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = ∑ i, ∑ j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ := by
  sorry

/-- **Freely jointed chain, `⟨R²⟩ = N b²` (uncorrelated bonds).** If the bond correlations are
`⟨⟪rᵢ, rⱼ⟫⟩ = b²` for `i = j` and `0` for `i ≠ j`, then `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  sorry

/-- **Freely jointed chain from independent, randomly oriented bonds.** On a probability space,
let the `N` bond vectors be a.e. strongly measurable, of length `b` almost surely, pairwise
independent, and each distributed symmetrically under inversion `r ↦ -r` (as for a uniformly
oriented bond). Then `⟨R⟩ = 0` and `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_of_indep [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (r i) μ)
    (hlen : ∀ i, ∀ᵐ ω ∂μ, ‖r i ω‖ = b)
    (hsymm : ∀ i, μ.map (r i) = μ.map (fun ω => -r i ω))
    (hindep : Pairwise fun i j => IndepFun (r i) (r j) μ) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 ∧ ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  sorry

/-- **Freely rotating chain, exact finite-`N` result.** If the bond correlations decay as
`⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` with `c ≠ 1` (for the freely rotating chain `c = cos θ`), then
`⟨‖R‖²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²`. -/
theorem freelyRotating_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b c : ℝ)
    (hc : c ≠ 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + c) / (1 - c) - 2 * b ^ 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  sorry

/-- **Freely rotating chain, characteristic ratio `C_∞ = (1 + c)/(1 - c)`.** For an infinite
sequence of bonds with `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|`, `b ≠ 0` and `|c| < 1`, the characteristic ratio
`C_N = ⟨‖R_N‖²⟩/(N b²)` of the first `N` bonds tends to `(1 + c)/(1 - c)` as `N → ∞`. -/
theorem freelyRotating_characteristicRatio {μ : Measure Ω} (r : ℕ → Ω → E) (b c : ℝ)
    (hb : b ≠ 0) (hc : |c| < 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j : ℕ, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    Tendsto (fun N : ℕ => (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2))
      atTop (𝓝 ((1 + c) / (1 - c))) := by
  sorry

/-- **Discrete freely jointed chain (lattice model).** Each bond takes one of finitely many
directions `e d` (`d : D`), all of length `b` and summing to zero (e.g. the six directions
`±b x̂, ±b ŷ, ±b ẑ` of the simple cubic lattice). Averaged with equal weight over all `|D|^N`
conformations of `N` bonds, the end-to-end vector has mean `0` and mean square `N b²`. -/
theorem latticeChain_average {D : Type*} [Fintype D] [Nonempty D] (e : D → E) (b : ℝ)
    (hsum : ∑ d, e d = 0) (hlen : ∀ d, ‖e d‖ = b) (N : ℕ) :
    ((Fintype.card D : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → D, ∑ i, e (σ i) = 0 ∧
      (∑ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2) / (Fintype.card D : ℝ) ^ N = N * b ^ 2 := by
  sorry

end Coelestis.SoftMatter
