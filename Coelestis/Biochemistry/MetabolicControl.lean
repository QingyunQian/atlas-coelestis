import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# BC-06 · Metabolic control analysis summation theorems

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

omit [Fintype ι] [DecidableEq ι] in
private theorem metabolicRates_smul (turnover : (μ → ℝ) → ι → ℝ)
    (e : ι → ℝ) (x : μ → ℝ) (t : ℝ) :
    metabolicRates turnover (t • e) x = t • metabolicRates turnover e x := by
  ext i
  simp [metabolicRates, mul_assoc]

omit [DecidableEq ι] in
private theorem steady_eq_on_ray {N : Matrix μ ι ℝ} {turnover : (μ → ℝ) → ι → ℝ}
    {admissible : Set (μ → ℝ)} {steady : (ι → ℝ) → μ → ℝ} {e : ι → ℝ}
    (hBranch : IsMetabolicSteadyBranch N turnover admissible steady e) :
    ∀ᶠ t : ℝ in 𝓝 1, steady (t • e) = steady e := by
  have hRay : Tendsto (fun t : ℝ => t • e) (𝓝 1) (𝓝 e) := by
    have hContinuous : Continuous (fun t : ℝ => t • e) := continuous_id.smul continuous_const
    simpa only [one_smul] using (hContinuous.continuousAt (x := (1 : ℝ))).tendsto
  have hBase := hBranch.self_of_nhds
  have hBalance := (hBase.2 (steady e) hBase.1).mpr rfl
  refine (hRay.eventually hBranch).mono fun t hScaled => ?_
  symm
  apply (hScaled.2 (steady e) hBase.1).mp
  rw [metabolicRates_smul, Matrix.mulVec_smul, hBalance, smul_zero]

/-- Euler's calculation along one ray, used for both degrees of homogeneity. -/
private theorem control_sum_of_ray {f : (ι → ℝ) → ℝ} {e : ι → ℝ} {d : ℝ}
    (hDiff : DifferentiableAt ℝ f e)
    (hRay : (fun t : ℝ => f (t • e)) =ᶠ[𝓝 1] (fun t => t * d + (f e - d))) :
    ∑ i, metabolicControlCoefficient f e i = d / f e := by
  have hScale : HasDerivAt (fun t : ℝ => t • e) e 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const e
  have hChain :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 1 hScale (one_smul ℝ e).symm
  have hAffine : HasDerivAt (fun t : ℝ => t * d + (f e - d)) d 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const d).add_const (f e - d)
  have hEuler : fderiv ℝ f e e = d :=
    (hChain.congr_of_eventuallyEq hRay.symm).unique hAffine
  have hCoordinates : (∑ i, e i • Pi.single i (1 : ℝ)) = e := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  unfold metabolicControlCoefficient
  simp_rw [div_mul_eq_mul_div₀, ← Finset.sum_div, ← smul_eq_mul, ← map_smul, ← map_sum,
    hCoordinates, hEuler]

/-- **Flux summation.** Controls of a nonzero steady reaction flux sum to one. -/
theorem metabolic_flux_control_sum (N : Matrix μ ι ℝ) (turnover : (μ → ℝ) → ι → ℝ)
    (admissible : Set (μ → ℝ)) (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (j : ι)
    (hBranch : IsMetabolicSteadyBranch N turnover admissible steady e)
    (hDiff : DifferentiableAt ℝ (fun a => metabolicRates turnover a (steady a) j) e)
    (hFlux : metabolicRates turnover e (steady e) j ≠ 0) :
    ∑ i, metabolicControlCoefficient (fun a => metabolicRates turnover a (steady a) j) e i = 1 := by
  have hSum := control_sum_of_ray hDiff (d := metabolicRates turnover e (steady e) j) (by
    refine (steady_eq_on_ray hBranch).mono fun t ht => ?_
    simp [ht, metabolicRates_smul])
  exact hSum.trans (div_self hFlux)

/-- **Concentration summation.** Controls of a nonzero steady concentration sum to zero.
The nonzero hypothesis makes normalization by the concentration physically meaningful.
It is not needed by this algebraic proof: division by zero is defined in Lean, where
the resulting expression would not represent the usual normalized control coefficient. -/
theorem metabolic_concentration_control_sum (N : Matrix μ ι ℝ)
    (turnover : (μ → ℝ) → ι → ℝ) (admissible : Set (μ → ℝ))
    (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (k : μ)
    (hBranch : IsMetabolicSteadyBranch N turnover admissible steady e)
    (hDiff : DifferentiableAt ℝ (fun a => steady a k) e) (_hConc : steady e k ≠ 0) :
    ∑ i, metabolicControlCoefficient (fun a => steady a k) e i = 0 := by
  have hSum := control_sum_of_ray hDiff (d := 0) (by
    refine (steady_eq_on_ray hBranch).mono fun t ht => ?_
    simp [ht])
  rw [hSum, zero_div]

end

end Coelestis.Biochemistry
