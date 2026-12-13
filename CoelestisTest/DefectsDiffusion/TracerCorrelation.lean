import Coelestis.DefectsDiffusion.TracerCorrelation

/-!
# Tests for DD-10 · Tracer correlation factor

The model admits alternating correlation at successive lags. With parameter −1/2,
the three-jump factor is 1/2 by direct evaluation, and the limiting formula gives 1/3.
With zero positive-lag correlations the factor is one.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- A nonzero and negative parameter satisfies the geometric model assumptions. -/
example : ∃ lag : ℕ → ℝ,
    (∀ k : ℕ, lag (k + 1) = (-1 / 2 : ℝ) ^ (k + 1)) ∧ |(-1 / 2 : ℝ)| < 1 :=
  ⟨fun k => (-1 / 2 : ℝ) ^ k, fun _ => rfl, by norm_num⟩

/-- The finite factor counts two first-lag pairs and one second-lag pair. -/
example : finiteTracerCorrelationFactor (fun k => (-1 / 2 : ℝ) ^ k) 3 = 1 / 2 := by
  norm_num [finiteTracerCorrelationFactor, Finset.sum_range_succ]

/-- Zero lag correlations recover the uncorrelated normalization. -/
example : tracerCorrelationFactor (fun _ => 0) = 1 := by
  simp [tracerCorrelationFactor]

/-- The infinite factor is reduced by negative successive-jump correlation. -/
example : tracerCorrelationFactor (fun k => (-1 / 2 : ℝ) ^ k) = 1 / 3 := by
  rw [(tracerCorrelationFactor_eq_of_geometric _ (-1 / 2) (fun _ => rfl) (by norm_num)).2]
  norm_num

end Coelestis.DefectsDiffusion.Test
