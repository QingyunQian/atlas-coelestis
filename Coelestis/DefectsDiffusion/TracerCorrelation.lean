import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# Tracer correlation factor under geometric lag correlations (DD-10)

For discrete tracer jumps of one nonzero length `a`, assume that the mean cosine between
two jumps depends only on their separation `k`. Write `cₖ` for this mean at positive lag
and let `ρ` be the mean cosine between successive jumps. The geometric model assumes
`cₖ = ρ^k` for every `k > 0` and `|ρ| < 1`. Applying this lag law to a given vacancy
mechanism and lattice requires a separate physical justification.

Expanding the mean-square displacement for `n` jumps gives `n` diagonal terms of size
`a²`. Jump `j` (counting from zero) contributes two cross terms for each of its `j`
earlier jumps, with normalized value `cₖ` for the pair at lag `k`. For `n > 0`, the
normalized mean-square displacement is therefore the average over `0 ≤ j < n` of
one plus twice the sum of `cₖ` from `k = 1` through `j`. This file starts from that
scalar pair count. The geometric-series identity gives the infinite factor and the
Cesàro theorem gives the limit of the finite factors. The diagonal contribution is
included separately, so the supplied value `c₀` is unused. The model takes `ρ` as
input and indexes observations by tracer jump count.
-/

namespace Coelestis.DefectsDiffusion

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

/-- The diagonal contribution plus twice the positive-lag correlation sum. -/
noncomputable def tracerCorrelationFactor (lag : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, lag (k + 1)

/-- Normalized diagonal and pair contributions for the first `n` jumps, with `n > 0`.
At `n = 0` Lean's inverse gives the auxiliary value zero. -/
noncomputable def finiteTracerCorrelationFactor (lag : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 + 2 * ∑ k ∈ Finset.range j, lag (k + 1))

/-- Geometric positive-lag correlations converge absolutely and give the closed-form factor. -/
theorem tracerCorrelationFactor_eq_of_geometric (lag : ℕ → ℝ) (ρ : ℝ)
    (hlag : ∀ k : ℕ, lag (k + 1) = ρ ^ (k + 1)) (hρ : |ρ| < 1) :
    Summable (fun k : ℕ => |lag (k + 1)|) ∧
      tracerCorrelationFactor lag = (1 + ρ) / (1 - ρ) := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs] using hρ
  have hGeom : Summable (fun k : ℕ => ρ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hnorm)
  have hρne : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hρ).2)
  refine ⟨?_, ?_⟩
  · simpa only [hlag] using hGeom.abs
  · simp only [tracerCorrelationFactor, hlag]
    rw [geom_series_succ ρ hnorm, geom_series_eq_inverse ρ hnorm, Ring.inverse_eq_inv]
    field_simp [hρne]
    ring

/-- The normalized finite-jump pair sum tends to the same factor in the geometric model. -/
theorem tendsto_finiteTracerCorrelationFactor_of_geometric (lag : ℕ → ℝ) (ρ : ℝ)
    (hlag : ∀ k : ℕ, lag (k + 1) = ρ ^ (k + 1)) (hρ : |ρ| < 1) :
    Tendsto (finiteTracerCorrelationFactor lag) atTop (𝓝 ((1 + ρ) / (1 - ρ))) := by
  obtain ⟨hSum, hFactor⟩ := tracerCorrelationFactor_eq_of_geometric lag ρ hlag hρ
  have hPartial := hSum.of_abs.hasSum.tendsto_sum_nat
  have hRows := (tendsto_const_nhds (x := (1 : ℝ))).add (hPartial.const_mul (2 : ℝ))
  rw [← hFactor]
  exact hRows.cesaro

end Coelestis.DefectsDiffusion
