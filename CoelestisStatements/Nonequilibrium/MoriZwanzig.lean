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
  sorry

/-- The finite-matrix generalized Langevin equation, with instantaneous,
fluctuating-force and memory terms in that order. -/
theorem mori_zwanzig_langevin (L P : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • L))
      (exp (t • L) * (P * L) +
        exp (t • ((1 - P) * L)) * ((1 - P) * L) +
        ∫ s in (0 : ℝ)..t,
          exp ((t - s) • L) * (P * L) * exp (s • ((1 - P) * L)) * ((1 - P) * L)) t := by
  sorry

/-- The fluctuating force is annihilated by the retained projection. -/
theorem mori_zwanzig_force_in_kernel (L P : Matrix n n ℂ) (hProj : P * P = P) (t : ℝ) :
    P * (exp (t • ((1 - P) * L)) * ((1 - P) * L)) = 0 := by
  sorry

end Coelestis.Nonequilibrium
