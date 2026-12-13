import Mathlib

/-!
# BC-07 · Sequential discriminatory survival

An ideal irreversible multistage selection model with right and wrong fluxes.
The per-stage survival probability for the wrong substrate is `r` times the
right-substrate survival probability. The initial binding flux ratio is `r`.
This proves an exact flux-ratio law under those strong assumptions; it does not
prove that arbitrary Hopfield networks, finite-rate steady states, or a given
free-energy difference have these survival probabilities.
-/
namespace Coelestis.Biochemistry

theorem sequential_selection_ratio (r : ℝ) (right wrong survival : ℕ → ℝ)
    (h0 : wrong 0 = r * right 0)
    (hr : ∀ n, right (n + 1) = survival n * right n)
    (hw : ∀ n, wrong (n + 1) = (r * survival n) * wrong n) :
    ∀ n, wrong n = r ^ (n + 1) * right n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      rw [hw n, ih, hr n, pow_succ]
      ring

/-- If the right flux is nonzero, the observable wrong/right flux ratio is r^(n+1). -/
theorem sequential_selection_flux_ratio (r : ℝ) (right wrong survival : ℕ → ℝ)
    (h0 : wrong 0 = r * right 0)
    (hr : ∀ n, right (n + 1) = survival n * right n)
    (hw : ∀ n, wrong (n + 1) = (r * survival n) * wrong n)
    (n : ℕ) (hne : right n ≠ 0) :
    wrong n / right n = r ^ (n + 1) := by
  rw [sequential_selection_ratio r right wrong survival h0 hr hw n, mul_div_cancel_right₀ _ hne]

end Coelestis.Biochemistry
