import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# BC-06 · Metabolic control analysis summation theorems (statements)

There are finitely many independently scalable reaction capacities.
The instantaneous rate in channel `i` is `e i * turnover x i` at concentration `x`.
The steady state solves the fixed stoichiometric balance on a fixed admissible set
(for instance, one stoichiometric compatibility class). At activities near the
reference point, the chosen state exists and is unique in this set. The measured
steady-state flux or concentration must be differentiable and nonzero at the reference
point. The normalized coefficient is the scaled coordinate derivative.

Uniform scaling of enzyme capacities scales the entire balance, so uniqueness keeps
the steady concentration fixed. The steady flux then scales by the same factor.
Differentiating along the uniform scaling direction and expanding it into coordinate
directions gives the flux sum of one and concentration sum of zero.

Existence, uniqueness and differentiability are hypotheses. The statements are for
steady states of this rate law and do not assume dynamic stability or derive
connectivity theorems.
-/

namespace Coelestis.Biochemistry

open Filter
open scoped BigOperators Topology

noncomputable section

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι]

/-- Instantaneous reaction rates at capacities `e` and concentrations `x`. -/
def metabolicRates (turnover : (μ → ℝ) → ι → ℝ) (e : ι → ℝ) (x : μ → ℝ) : ι → ℝ :=
  fun i => e i * turnover x i

/-- The selector gives the unique balanced state in the fixed admissible set
for all activities sufficiently near `e`. -/
def IsMetabolicSteadyBranch (N : Matrix μ ι ℝ) (turnover : (μ → ℝ) → ι → ℝ)
    (admissible : Set (μ → ℝ)) (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) : Prop :=
  ∀ᶠ a in 𝓝 e, steady a ∈ admissible ∧
    ∀ x ∈ admissible, N.mulVec (metabolicRates turnover a x) = 0 ↔ x = steady a

/-- Relative sensitivity to changing just the capacity of reaction `i`, for a real observable
`f` of the capacity vector. The normalization assumes `f e ≠ 0`. -/
def metabolicControlCoefficient (f : (ι → ℝ) → ℝ) (e : ι → ℝ) (i : ι) : ℝ :=
  (e i / f e) * fderiv ℝ f e (Pi.single i 1)

/-- **Flux summation.** Controls of a nonzero steady reaction flux sum to one. -/
theorem metabolic_flux_control_sum (N : Matrix μ ι ℝ) (turnover : (μ → ℝ) → ι → ℝ)
    (admissible : Set (μ → ℝ)) (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (j : ι)
    (hBranch : IsMetabolicSteadyBranch N turnover admissible steady e)
    (hDiff : DifferentiableAt ℝ (fun a => metabolicRates turnover a (steady a) j) e)
    (hFlux : metabolicRates turnover e (steady e) j ≠ 0) :
    ∑ i, metabolicControlCoefficient (fun a => metabolicRates turnover a (steady a) j) e i = 1 := by
  sorry

/-- **Concentration summation.** Controls of a nonzero steady concentration sum to zero. -/
theorem metabolic_concentration_control_sum (N : Matrix μ ι ℝ)
    (turnover : (μ → ℝ) → ι → ℝ) (admissible : Set (μ → ℝ))
    (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (k : μ)
    (hBranch : IsMetabolicSteadyBranch N turnover admissible steady e)
    (hDiff : DifferentiableAt ℝ (fun a => steady a k) e) (_hConc : steady e k ≠ 0) :
    ∑ i, metabolicControlCoefficient (fun a => steady a k) e i = 0 := by
  sorry

end

end Coelestis.Biochemistry
