import Coelestis.ClassicalMechanics.EulerRigidBody

/-!
# CM-02 · Known answers for torque-free Euler dynamics

For moments `(3, 4, 6)`, the steady intermediate-axis spin `(0, 3, 0)`
satisfies the solution hypothesis and has the transverse eigenpair
`λ = 1`, `v = (-2, 0, 1)`. Away from the axes, the state `(1, 2, 3)`
gives a nonzero Euler derivative and known values of both invariants.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix
open scoped Matrix

private def moments : Fin 3 → ℝ := ![3, 4, 6]

example : (0 : ℝ) < moments 0 ∧ moments 0 < moments 1 ∧ moments 1 < moments 2 := by
  norm_num [moments]

example (i : Fin 3) : moments i ≠ 0 := by
  fin_cases i <;> norm_num [moments]

example (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (![0, 3, 0] : Fin 3 → ℝ))
      (eulerRigidBodyRHS moments ![0, 3, 0]) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [eulerRigidBodyRHS] using (hasDerivAt_const t (0 : ℝ))
  · simpa [eulerRigidBodyRHS] using (hasDerivAt_const t (3 : ℝ))
  · simpa [eulerRigidBodyRHS] using (hasDerivAt_const t (0 : ℝ))

example : eulerRigidBodyRHS moments ![1, 2, 3] = ![-4, 9 / 4, -1 / 3] := by
  funext i
  fin_cases i <;> norm_num [eulerRigidBodyRHS, eulerCoefficients, moments]

example : rigidRotationalEnergy moments ![1, 2, 3] = 73 / 2 := by
  norm_num [rigidRotationalEnergy, moments, Fin.sum_univ_three]

example : rigidAngularMomentumSq moments ![1, 2, 3] = 397 := by
  norm_num [rigidAngularMomentumSq, rigidAngularMomentum, moments, Fin.sum_univ_three]

example : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
    (eulerRigidBodyJacobian moments (rigidPrincipalSpin 1 3)) *ᵥ v = v := by
  refine ⟨![-2, 0, 1], ?_, ?_⟩
  · intro h
    have hThird := congrFun h (2 : Fin 3)
    norm_num at hThird
  · funext i
    fin_cases i <;> norm_num [eulerRigidBodyJacobian, rigidPrincipalSpin,
      eulerCoefficients, moments, mulVec, dotProduct, Fin.sum_univ_three]

end Coelestis.ClassicalMechanics.Test
