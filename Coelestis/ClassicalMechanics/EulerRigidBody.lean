import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# CM-02 · Torque-free Euler equations in principal axes (proof)

We work in a right-handed body-fixed principal-axis basis with constant moments
`I₁, I₂, I₃` and no external torque. The angular momentum is `Lᵢ = Iᵢ ωᵢ`.
In these coordinates the body-frame angular-momentum balance is `L̇ = L × ω`,
which gives the Euler equations by dividing by the nonzero moments of inertia.

The rotational energy and squared angular-momentum magnitude are constant on any
differentiable solution on the real time line. Principal-axis rotations are equilibria
of the angular-velocity equation. With `0 < I₁ < I₂ < I₃` and nonzero spin, the
linearized transverse modes are a real pair of opposite sign at the intermediate axis
and a purely imaginary pair at either extreme axis. Each full linearization also has a
longitudinal zero mode. The statements concern the reduced angular-velocity equation
and its spectrum. They do not establish existence of solutions for arbitrary data,
nonlinear Lyapunov stability, or the inertial-frame attitude trajectory.

**Proof sketch.** Expand the cross product, differentiate the two quadratic functions,
and cancel the cubic terms. Differentiate the vector field componentwise. At a principal
axis the derivative reduces to a transverse 2×2 block with off-diagonal entries and a
zero longitudinal row and column. The product of the transverse off-diagonal entries
sets the type of the two roots.
-/

namespace Coelestis.ClassicalMechanics

open Matrix
open scoped Matrix

/-- Cyclic differences of principal moments divided by the corresponding moment. -/
noncomputable def eulerCoefficients (I : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(I 1 - I 2) / I 0, (I 2 - I 0) / I 1, (I 0 - I 1) / I 2]

/-- Body-frame angular momentum in principal-axis coordinates. -/
def rigidAngularMomentum (I ω : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => I i * ω i

/-- Right-hand side of the torque-free Euler equations for angular velocity. -/
noncomputable def eulerRigidBodyRHS (I ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![eulerCoefficients I 0 * ω 1 * ω 2,
    eulerCoefficients I 1 * ω 2 * ω 0,
    eulerCoefficients I 2 * ω 0 * ω 1]

/-- Rotational kinetic energy about the centre of mass. -/
noncomputable def rigidRotationalEnergy (I ω : Fin 3 → ℝ) : ℝ :=
  (∑ i, I i * (ω i)^2) / 2

/-- Squared magnitude of the angular momentum about the centre of mass. -/
noncomputable def rigidAngularMomentumSq (I ω : Fin 3 → ℝ) : ℝ :=
  ∑ i, (rigidAngularMomentum I ω i)^2

/-- Matrix of the angular-velocity derivative of the Euler vector field. -/
noncomputable def eulerRigidBodyJacobian (I ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, eulerCoefficients I 0 * ω 2, eulerCoefficients I 0 * ω 1;
     eulerCoefficients I 1 * ω 2, 0, eulerCoefficients I 1 * ω 0;
     eulerCoefficients I 2 * ω 1, eulerCoefficients I 2 * ω 0, 0]

/-- Rotation with angular speed `Ω` about coordinate axis `k`. Indices start at zero. -/
noncomputable def rigidPrincipalSpin (k : Fin 3) (Ω : ℝ) : Fin 3 → ℝ :=
  fun i => if i = k then Ω else 0

/-- The torque-free body-frame balance `Iω̇ = (Iω) × ω` yields the Euler equations. -/
theorem eulerRHS_eq_iff_angularMomentumBalance (I ω dω : Fin 3 → ℝ)
    (hInertia : ∀ i, I i ≠ 0) :
    dω = eulerRigidBodyRHS I ω ↔
      rigidAngularMomentum I dω = rigidAngularMomentum I ω ⨯₃ ω := by
  have h : rigidAngularMomentum I (eulerRigidBodyRHS I ω) =
      rigidAngularMomentum I ω ⨯₃ ω := by
    funext i
    fin_cases i <;>
      simp [rigidAngularMomentum, eulerRigidBodyRHS, eulerCoefficients, cross_apply] <;>
      field_simp [hInertia]
  constructor
  · rintro rfl
    exact h
  · intro hBalance
    funext i
    have hi := congrFun (hBalance.trans h.symm) i
    exact mul_left_cancel₀ (hInertia i) hi

private theorem eulerWeightedSquare_const (I w : Fin 3 → ℝ) (ω : ℝ → Fin 3 → ℝ)
    (hEuler : ∀ t, HasDerivAt ω (eulerRigidBodyRHS I (ω t)) t)
    (hCancel : w 0 * eulerCoefficients I 0 + w 1 * eulerCoefficients I 1
      + w 2 * eulerCoefficients I 2 = 0) (t : ℝ) :
    (∑ i, w i * (ω t i)^2) = ∑ i, w i * (ω 0 i)^2 := by
  have hDeriv (s : ℝ) : HasDerivAt (fun u => ∑ i, w i * (ω u i)^2) 0 s := by
    have hω := hasDerivAt_pi.mp (hEuler s)
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((hω i).pow 2).const_mul (w i))).congr_deriv ?_
    simp [Fin.sum_univ_three, eulerRigidBodyRHS]
    linear_combination 2 * ω s 0 * ω s 1 * ω s 2 * hCancel
  exact is_const_of_deriv_eq_zero (fun s => (hDeriv s).differentiableAt)
    (fun s => (hDeriv s).deriv) t 0

/-- Rotational kinetic energy is constant along a torque-free solution. -/
theorem euler_rotationalEnergy_const (I : Fin 3 → ℝ) (ω : ℝ → Fin 3 → ℝ)
    (hInertia : ∀ i, I i ≠ 0)
    (hEuler : ∀ t, HasDerivAt ω (eulerRigidBodyRHS I (ω t)) t) (t : ℝ) :
    rigidRotationalEnergy I (ω t) = rigidRotationalEnergy I (ω 0) := by
  unfold rigidRotationalEnergy
  congr 1
  apply eulerWeightedSquare_const I I ω hEuler
  simp [eulerCoefficients]
  field_simp [hInertia 0, hInertia 1, hInertia 2]
  ring

/-- The angular-momentum magnitude squared is constant along a torque-free solution. -/
theorem euler_angularMomentumSq_const (I : Fin 3 → ℝ) (ω : ℝ → Fin 3 → ℝ)
    (hInertia : ∀ i, I i ≠ 0)
    (hEuler : ∀ t, HasDerivAt ω (eulerRigidBodyRHS I (ω t)) t) (t : ℝ) :
    rigidAngularMomentumSq I (ω t) = rigidAngularMomentumSq I (ω 0) := by
  have hCancel (a b : ℝ) (ha : a ≠ 0) : a ^ 2 * (b / a) = a * b := by
    rw [pow_two, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ b ha]
  have h := eulerWeightedSquare_const I (fun i => (I i)^2) ω hEuler (by
    simp [eulerCoefficients, hCancel, hInertia]
    ring) t
  simpa [rigidAngularMomentumSq, rigidAngularMomentum, mul_pow, Pi.pow_apply] using h

/-- Every principal-axis rotation is an equilibrium of the torque-free Euler equations. -/
theorem euler_principalSpin_equilibrium (I : Fin 3 → ℝ) (k : Fin 3) (Ω : ℝ) :
    eulerRigidBodyRHS I (rigidPrincipalSpin k Ω) = 0 := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [eulerRigidBodyRHS, rigidPrincipalSpin]

/-- The Euler Jacobian gives the Fréchet derivative of the angular-velocity equation. -/
theorem eulerRHS_hasFDerivAt (I ω : Fin 3 → ℝ) :
    HasFDerivAt (eulerRigidBodyRHS I)
      (eulerRigidBodyJacobian I ω).toLin'.toContinuousLinearMap ω := by
  rw [hasFDerivAt_pi']
  intro i
  have h₁ := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) ω
  have h₂ := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) ω
  have h₃ := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) ω
  fin_cases i
  · refine ((h₂.const_mul (eulerCoefficients I 0)).mul h₃).congr_fderiv ?_
    ext v
    simp [eulerRigidBodyJacobian, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((h₃.const_mul (eulerCoefficients I 1)).mul h₁).congr_fderiv ?_
    ext v
    simp [eulerRigidBodyJacobian, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((h₁.const_mul (eulerCoefficients I 2)).mul h₂).congr_fderiv ?_
    ext v
    simp [eulerRigidBodyJacobian, dotProduct, Fin.sum_univ_three]
    ring

/-- Product of the off-diagonal entries in the transverse 2×2 block. -/
private noncomputable def axisRateSquared (I : Fin 3 → ℝ) (Ω : ℝ) (k : Fin 3) : ℝ :=
  ![eulerCoefficients I 1 * eulerCoefficients I 2,
    eulerCoefficients I 0 * eulerCoefficients I 2,
    eulerCoefficients I 0 * eulerCoefficients I 1] k * Ω ^ 2

private theorem axisSpectrum (I : Fin 3 → ℝ) (Ω : ℝ) (k : Fin 3) (z : ℂ)
    (hz : z ^ 2 = (axisRateSquared I Ω k : ℂ)) :
    spectrum ℂ ((eulerRigidBodyJacobian I (rigidPrincipalSpin k Ω)).map Complex.ofReal) =
      {0, z, -z} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hDet :
      (Matrix.scalar (Fin 3) μ -
        (eulerRigidBodyJacobian I (rigidPrincipalSpin k Ω)).map Complex.ofReal).det =
          μ * (μ ^ 2 - (axisRateSquared I Ω k : ℂ)) := by
    fin_cases k <;>
      norm_num [Matrix.det_fin_three, Matrix.scalar_apply, Matrix.sub_apply,
        Matrix.map_apply, eulerRigidBodyJacobian, rigidPrincipalSpin, axisRateSquared] <;>
      ring
  rw [hDet, ← hz]
  simp [mul_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

private theorem imaginaryModes (I : Fin 3 → ℝ) (Ω : ℝ) (k : Fin 3)
    (hNeg : axisRateSquared I Ω k < 0) :
    spectrum ℂ ((eulerRigidBodyJacobian I (rigidPrincipalSpin k Ω)).map Complex.ofReal) =
      {0, (Real.sqrt (-axisRateSquared I Ω k) : ℂ) * Complex.I,
        -((Real.sqrt (-axisRateSquared I Ω k) : ℂ) * Complex.I)} := by
  apply axisSpectrum
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hNeg.le)]
  simp

/-- The complete linearized spectra of the three principal-axis rotations for
strictly ordered positive moments. Axis 2 (index 1) has a positive real eigenvalue.
Axes 1 and 3 have nonzero purely imaginary pairs. Each also has a longitudinal zero mode. -/
theorem euler_principalSpin_spectra (I : Fin 3 → ℝ) (Ω : ℝ)
    (hI₁ : 0 < I 0) (hI₁₂ : I 0 < I 1) (hI₂₃ : I 1 < I 2) (hSpin : Ω ≠ 0) :
    ∃ r₁ r₂ r₃ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
      spectrum ℂ ((eulerRigidBodyJacobian I (rigidPrincipalSpin 0 Ω)).map Complex.ofReal) =
        {0, (r₁ : ℂ) * Complex.I, -((r₁ : ℂ) * Complex.I)} ∧
      spectrum ℂ ((eulerRigidBodyJacobian I (rigidPrincipalSpin 1 Ω)).map Complex.ofReal) =
        {0, (r₂ : ℂ), -(r₂ : ℂ)} ∧
      spectrum ℂ ((eulerRigidBodyJacobian I (rigidPrincipalSpin 2 Ω)).map Complex.ofReal) =
        {0, (r₃ : ℂ) * Complex.I, -((r₃ : ℂ) * Complex.I)} := by
  have hI₂ := hI₁.trans hI₁₂
  have hI₃ := hI₂.trans hI₂₃
  have hc₁ : eulerCoefficients I 0 < 0 := by
    simp only [eulerCoefficients, Matrix.cons_val_zero]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hI₂₃) hI₁
  have hc₂ : 0 < eulerCoefficients I 1 := by
    change 0 < (I 2 - I 0) / I 1
    exact div_pos (sub_pos.mpr (hI₁₂.trans hI₂₃)) hI₂
  have hc₃ : eulerCoefficients I 2 < 0 := by
    change (I 0 - I 1) / I 2 < 0
    exact div_neg_of_neg_of_pos (sub_neg.mpr hI₁₂) hI₃
  have hΩ : 0 < Ω ^ 2 := sq_pos_of_ne_zero hSpin
  have hq₁ : axisRateSquared I Ω 0 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc₂ hc₃) hΩ
  have hq₂ : 0 < axisRateSquared I Ω 1 :=
    mul_pos (mul_pos_of_neg_of_neg hc₁ hc₃) hΩ
  have hq₃ : axisRateSquared I Ω 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc₁ hc₂) hΩ
  exact ⟨_, _, _, Real.sqrt_pos_of_pos (neg_pos.mpr hq₁), Real.sqrt_pos_of_pos hq₂,
    Real.sqrt_pos_of_pos (neg_pos.mpr hq₃), imaginaryModes I Ω 0 hq₁,
    axisSpectrum I Ω 1 _ (by exact_mod_cast Real.sq_sqrt hq₂.le),
    imaginaryModes I Ω 2 hq₃⟩

end Coelestis.ClassicalMechanics
