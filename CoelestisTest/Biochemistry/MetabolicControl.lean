import Coelestis.Biochemistry.MetabolicControl
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# BC-06 tests

A two-step pathway feeds one metabolite at rate `e₀` and consumes it at rate
`e₁ x`. At the reference capacities `(1, 1)`, it has concentration and flux
one. The steady-state selector is valid near this reference point. The flux
controls are checked independently from the derivative of the inflow.
-/

namespace Coelestis.Biochemistry.Test

open Filter
open scoped BigOperators Topology

noncomputable section

private def stoichiometry : Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ i => if i = 0 then 1 else -1

private def turnover (x : Fin 1 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 else x 0

private def steady (e : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ => e 0 / e 1

private def reference : Fin 2 → ℝ := fun _ => 1

private theorem branch :
    IsMetabolicSteadyBranch stoichiometry turnover Set.univ steady reference := by
  have hCapacity : ∀ᶠ e in 𝓝 reference, e (1 : Fin 2) ≠ 0 :=
    (continuous_apply (1 : Fin 2)).continuousAt.eventually_ne
      (show reference 1 ≠ 0 by norm_num [reference])
  refine hCapacity.mono fun e he => ⟨Set.mem_univ _, fun x _ => ?_⟩
  have hBalance : ∀ k, stoichiometry.mulVec (metabolicRates turnover e x) k =
      e 0 - e 1 * x 0 := by
    intro k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometry, turnover,
      metabolicRates, sub_eq_add_neg]
  constructor
  · intro h
    have hz : e 0 - e 1 * x 0 = 0 := by simpa only [hBalance, Pi.zero_apply] using congrFun h 0
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    rw [hk]
    exact (eq_div_iff he).mpr (by linarith)
  · rintro rfl
    funext k
    rw [hBalance]
    change e 0 - e 1 * (e 0 / e 1) = 0
    rw [mul_comm (e 1), div_mul_cancel₀ _ he, sub_self]

private theorem flux_derivative :
    HasFDerivAt (𝕜 := ℝ) (fun e => metabolicRates turnover e (steady e) 0)
      (ContinuousLinearMap.proj 0) reference := by
  simpa [metabolicRates, turnover] using (hasFDerivAt_apply (𝕜 := ℝ) 0 reference)

-- Both sets of theorem hypotheses can hold in the same nontrivial pathway.
example :
    (∑ i, metabolicControlCoefficient (fun e => metabolicRates turnover e (steady e) 0)
      reference i) = 1 ∧
    (∑ i, metabolicControlCoefficient (fun e => steady e 0) reference i) = 0 := by
  refine ⟨metabolic_flux_control_sum _ _ _ _ _ _ branch flux_derivative.differentiableAt
    (by norm_num [reference, metabolicRates, turnover]), ?_⟩
  apply metabolic_concentration_control_sum _ _ _ _ _ _ branch
  · simp only [steady, div_eq_mul_inv]
    have hInv : DifferentiableAt ℝ (fun x : ℝ => x⁻¹) (reference 1) :=
      differentiableAt_inv_iff.mpr (by norm_num [reference])
    exact (hasFDerivAt_apply (𝕜 := ℝ) 0 reference).differentiableAt.mul
      (hInv.comp reference (hasFDerivAt_apply (𝕜 := ℝ) 1 reference).differentiableAt)
  · norm_num [steady, reference]

-- The first capacity controls the full inflow, and the second has no inflow control.
example : metabolicControlCoefficient (fun e => metabolicRates turnover e (steady e) 0)
    reference 0 = 1 := by
  unfold metabolicControlCoefficient
  rw [flux_derivative.fderiv]
  simp [reference, metabolicRates, turnover]

example : metabolicControlCoefficient (fun e => metabolicRates turnover e (steady e) 0)
    reference 1 = 0 := by
  unfold metabolicControlCoefficient
  rw [flux_derivative.fderiv]
  simp [reference, metabolicRates, turnover]

end

end Coelestis.Biochemistry.Test
