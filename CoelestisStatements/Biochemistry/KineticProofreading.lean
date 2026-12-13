import Mathlib
/-! BC-07: idealized irreversible selection with a fixed per-stage flux survival ratio.
This is a conditional sequential flux result, not a general kinetic proofreading network. -/
namespace Coelestis.Biochemistry

theorem sequential_selection_ratio (r : ℝ) (right wrong survival : ℕ → ℝ)
    (h0 : wrong 0 = r * right 0)
    (hr : ∀ n, right (n + 1) = survival n * right n)
    (hw : ∀ n, wrong (n + 1) = (r * survival n) * wrong n) :
    ∀ n, wrong n = r ^ (n + 1) * right n := by
  sorry

theorem sequential_selection_flux_ratio (r : ℝ) (right wrong survival : ℕ → ℝ)
    (h0 : wrong 0 = r * right 0)
    (hr : ∀ n, right (n + 1) = survival n * right n)
    (hw : ∀ n, wrong (n + 1) = (r * survival n) * wrong n)
    (n : ℕ) (hne : right n ≠ 0) :
    wrong n / right n = r ^ (n + 1) := by
  sorry
end Coelestis.Biochemistry
