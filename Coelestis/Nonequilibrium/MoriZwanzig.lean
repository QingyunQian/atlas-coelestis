import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NE-12 · Mori–Zwanzig projection identity

The setting is an arbitrary finite complex matrix generator `L`, a matrix `P`,
and its complement `Q = 1 - P`. Time is real and the integrals are oriented
Bochner interval integrals. The Dyson identity and the generalized Langevin
equation use only the decomposition `L = PL + QL`. An idempotence hypothesis
`P * P = P` ensures that the fluctuating force lies in the kernel of `P`.
Continuum generators, stochastic interpretations and fluctuation–dissipation
relations are outside this finite-dimensional version.

Differentiate `exp ((t - s) • L) * exp (s • (Q * L))` in `s` and integrate.
In the derivative of the full propagator, split the generator and apply the
Dyson identity to the factor immediately to the left of `Q * L`.
-/

namespace Coelestis.Nonequilibrium

open NormedSpace
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ordered Dyson identity for the split `L = P * L + (1 - P) * L`. -/
theorem mori_zwanzig_dyson (L P : Matrix n n ℂ) (t : ℝ) :
    exp (t • L) =
      exp (t • ((1 - P) * L)) +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • L) * (P * L) * exp (s • ((1 - P) * L)) := by
  let B := (1 - P) * L
  have hSplit : L - B = P * L := by
    simp [B, sub_mul]
  have hDeriv (s : ℝ) : HasDerivAt (fun u : ℝ => -(exp ((t - u) • L) * exp (u • B)))
      (exp ((t - s) • L) * (P * L) * exp (s • B)) s := by
    have hFull := (hasDerivAt_exp_smul_const L (t - s)).scomp s
      ((hasDerivAt_id s).const_sub t)
    have hComplement := hasDerivAt_exp_smul_const' B s
    refine ((hFull.mul hComplement).neg).congr_deriv ?_
    rw [← hSplit]
    simp only [Function.comp_apply, neg_smul, one_smul, neg_mul, mul_sub, sub_mul, ← mul_assoc]
    abel
  have hContinuous : Continuous
      (fun s : ℝ => exp ((t - s) • L) * (P * L) * exp (s • B)) :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp
      (continuous_const.sub continuous_id)).mul continuous_const).mul
        (differentiable_exp_smul_const ℝ B).continuous
  change exp (t • L) =
    exp (t • B) + ∫ s in (0 : ℝ)..t, exp ((t - s) • L) * (P * L) * exp (s • B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hDeriv s) (hContinuous.intervalIntegrable 0 t)]
  simp only [sub_self, sub_zero, zero_smul, exp_zero, one_mul, mul_one]
  abel

/-- The finite-matrix generalized Langevin equation, with instantaneous,
fluctuating-force and memory terms in that order. -/
theorem mori_zwanzig_langevin (L P : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • L))
      (exp (t • L) * (P * L) +
        exp (t • ((1 - P) * L)) * ((1 - P) * L) +
        ∫ s in (0 : ℝ)..t,
          exp ((t - s) • L) * (P * L) * exp (s • ((1 - P) * L)) * ((1 - P) * L)) t := by
  let B := (1 - P) * L
  let kernel (s : ℝ) := exp ((t - s) • L) * (P * L) * exp (s • B)
  have hSplit : P * L + B = L := by
    simp [B, sub_mul]
  have hContinuous : Continuous kernel :=
    (((differentiable_exp_smul_const ℝ L).continuous.comp
      (continuous_const.sub continuous_id)).mul continuous_const).mul
        (differentiable_exp_smul_const ℝ B).continuous
  have hIntegral : (∫ s in (0 : ℝ)..t, kernel s * B) =
      (∫ s in (0 : ℝ)..t, kernel s) * B := by
    simpa using (((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip B).intervalIntegral_comp_comm
      (hContinuous.intervalIntegrable 0 t))
  have hComplement : exp (t • L) * B =
      exp (t • B) * B + ∫ s in (0 : ℝ)..t, kernel s * B := by
    have hDyson : exp (t • L) = exp (t • B) + ∫ s in (0 : ℝ)..t, kernel s :=
      mori_zwanzig_dyson L P t
    rw [hIntegral, hDyson, add_mul]
  change HasDerivAt (fun u : ℝ => exp (u • L))
    (exp (t • L) * (P * L) + exp (t • B) * B + ∫ s in (0 : ℝ)..t, kernel s * B) t
  apply (hasDerivAt_exp_smul_const L t).congr_deriv
  rw [add_assoc, ← hComplement, ← mul_add, hSplit]
  rfl

/-- The fluctuating force is annihilated by the retained projection. -/
theorem mori_zwanzig_force_in_kernel (L P : Matrix n n ℂ) (hProj : P * P = P) (t : ℝ) :
    P * (exp (t • ((1 - P) * L)) * ((1 - P) * L)) = 0 := by
  let B := (1 - P) * L
  have hComplement : P * B = 0 := by
    rw [show B = (1 - P) * L from rfl, ← mul_assoc, mul_sub, mul_one, hProj,
      sub_self, zero_mul]
  have hComm : Commute (exp (t • B)) B := ((Commute.refl B).smul_left t).exp_left
  change P * (exp (t • B) * B) = 0
  rw [hComm.eq, ← mul_assoc, hComplement, zero_mul]

end Coelestis.Nonequilibrium
