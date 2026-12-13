import Coelestis.Nonequilibrium.MoriZwanzig
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for NE-12 · Mori–Zwanzig projection identity

A rank-one projection and a noncommuting square-zero generator give a
constant Dyson integrand with integral equal to the elapsed time times
the generator. For the same projection and the exchange generator,
the Langevin memory integrand at the initial point is the projection.
-/

namespace Coelestis.Nonequilibrium.Test

open NormedSpace
open scoped Matrix.Norms.Operator

private def retainedProjection : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

private def shearGenerator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

private def exchangeGenerator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private theorem retainedProjection_idem :
    retainedProjection * retainedProjection = retainedProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [retainedProjection, Matrix.mul_apply, Fin.sum_univ_two]

example : retainedProjection * shearGenerator ≠ shearGenerator * retainedProjection := by
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [retainedProjection, shearGenerator, Matrix.mul_apply, Fin.sum_univ_two] at hEntry

example (t : ℝ) :
    retainedProjection * (exp (t • ((1 - retainedProjection) * exchangeGenerator)) *
      ((1 - retainedProjection) * exchangeGenerator)) = 0 :=
  mori_zwanzig_force_in_kernel exchangeGenerator retainedProjection retainedProjection_idem t

example (t : ℝ) :
    (∫ s in (0 : ℝ)..t, exp ((t - s) • shearGenerator) * (retainedProjection * shearGenerator) *
      exp (s • ((1 - retainedProjection) * shearGenerator))) = t • shearGenerator := by
  have hRetained : retainedProjection * shearGenerator = shearGenerator := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [retainedProjection, shearGenerator, Matrix.mul_apply, Fin.sum_univ_two]
  have hComplement : (1 - retainedProjection) * shearGenerator = 0 := by
    simp [sub_mul, hRetained]
  have hSquare : shearGenerator * shearGenerator = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearGenerator, Matrix.mul_apply, Fin.sum_univ_two]
  have hConstant (u : ℝ) : exp (u • shearGenerator) * shearGenerator = shearGenerator := by
    have hComm : Commute (exp (u • shearGenerator)) shearGenerator :=
      ((Commute.refl shearGenerator).smul_left u).exp_left
    have hSemi :
        SemiconjBy shearGenerator (u • shearGenerator) (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change shearGenerator * (u • shearGenerator) = 0 * shearGenerator
      simp [hSquare]
    have hResult := hSemi.exp_right.eq
    rw [exp_zero, one_mul] at hResult
    rw [hComm.eq]
    convert hResult using 1
    rfl
  simp [hRetained, hComplement, hConstant, intervalIntegral.integral_const]

example :
    exp ((0 : ℝ) • exchangeGenerator) * (retainedProjection * exchangeGenerator) *
        exp ((0 : ℝ) • ((1 - retainedProjection) * exchangeGenerator)) *
        ((1 - retainedProjection) * exchangeGenerator) = retainedProjection := by
  simp only [zero_smul, exp_zero, one_mul, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [retainedProjection, exchangeGenerator, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Fin.sum_univ_two]

end Coelestis.Nonequilibrium.Test
