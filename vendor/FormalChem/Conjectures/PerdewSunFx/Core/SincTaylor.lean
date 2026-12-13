import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory Set
open scoped Interval BigOperators

noncomputable section

private def coeff (j : ℕ) : ℝ := (-1 : ℝ)^j / (2*j).factorial
private def cosPoly (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (n+1), coeff j * x^(2*j)

private theorem monomial_integral (d : ℕ) (c x : ℝ) :
    (∫ t in (0:ℝ)..x, c*t^d) = c / (d+1) * x^(d+1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp; ring

private theorem cosPoly_rec (n : ℕ) (x : ℝ) :
    cosPoly (n+1) x = 1 - ∫ u in (0:ℝ)..x, ∫ t in (0:ℝ)..u, cosPoly n t := by
  have h (u : ℝ) : (∫ t in (0:ℝ)..u, cosPoly n t) =
      ∑ j ∈ Finset.range (n+1), coeff j / ((2*j:ℕ)+1) * u^(2*j+1) := by
    unfold cosPoly
    rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
    exact Finset.sum_congr rfl fun j _ => monomial_integral (2*j) (coeff j) u
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [monomial_integral]
  unfold cosPoly
  rw [Finset.sum_range_succ', sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [coeff, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [add_comm 1]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2*(j+1) = (2*j+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ (-1:ℝ)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem cos_double_integral (x : ℝ) :
    Real.cos x = 1 - ∫ u in (0:ℝ)..x, ∫ t in (0:ℝ)..u, Real.cos t := by
  simp [integral_cos, integral_sin]

private theorem double_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 ≤ t → f t ≤ g t) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (0:ℝ)..x, ∫ t in (0:ℝ)..u, f t) ≤ ∫ u in (0:ℝ)..x, ∫ t in (0:ℝ)..u, g t := by
  apply intervalIntegral.integral_mono_on hx
    ((continuous_iff_continuousAt.2 fun u => (hf.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt).intervalIntegrable _ _)
    ((continuous_iff_continuousAt.2 fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt).intervalIntegrable _ _)
  intro u hu
  exact intervalIntegral.integral_mono_on hu.1 (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun t ht => h t ht.1)

private theorem cosPoly_bounds (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    cosPoly (2*n+1) x ≤ Real.cos x ∧ Real.cos x ≤ cosPoly (2*n) x := by
  have hc (j) : Continuous (cosPoly j) := by unfold cosPoly; fun_prop
  have down (j : ℕ) (h : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosPoly j x) (x : ℝ) (hx : 0 ≤ x) :
      cosPoly (j+1) x ≤ Real.cos x := by
    rw [cosPoly_rec, cos_double_integral x]
    exact sub_le_sub_left (double_mono Real.continuous_cos (hc j) h hx) 1
  have up (j : ℕ) (h : ∀ x : ℝ, 0 ≤ x → cosPoly j x ≤ Real.cos x) (x : ℝ) (hx : 0 ≤ x) :
      Real.cos x ≤ cosPoly (j+1) x := by
    rw [cosPoly_rec, cos_double_integral x]
    exact sub_le_sub_left (double_mono (hc j) Real.continuous_cos h hx) 1
  induction n with
  | zero =>
    have h (x : ℝ) (_ : 0 ≤ x) : Real.cos x ≤ cosPoly 0 x := by simpa [cosPoly,coeff] using Real.cos_le_one x
    exact fun x hx => ⟨down 0 h x hx,h x hx⟩
  | succ n ih =>
    have h := up (2*n+1) (fun x hx => (ih x hx).1)
    have h' := down _ h
    simpa only [Nat.mul_succ, Nat.add_assoc] using (fun x hx => And.intro (h' x hx) (h x hx))

/-- Taylor polynomial of the sine integral with the angular frequency left unscaled. -/
def sincPrimTaylor (n : ℕ) (k x : ℝ) : ℝ := ∑ j ∈ Finset.range (n+1),
    ((-1 : ℝ)^j / (2*j).factorial * k^(2*j) / ((2*j:ℕ)+1) / ((2*j:ℕ)+1)) * x^(2*j+1)

private theorem poly_mean (n : ℕ) (k u : ℝ) :
    (∫ t in (0:ℝ)..1, cosPoly n (k*u*t)) = ∑ j ∈ Finset.range (n+1),
       (coeff j * k^(2*j) / ((2*j:ℕ)+1)) * u^(2*j) := by
  unfold cosPoly
  rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_pow, ← mul_assoc, monomial_integral]
  simp; ring

private theorem sinc_mean (a : ℝ) : Real.sinc a = ∫ t in (0:ℝ)..1, Real.cos (a*t) := by
  by_cases h : a = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h, intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos]
  simp [div_eq_mul_inv, mul_comm]

/-- Arbitrary-order alternating lower and upper brackets on the full positive half-axis. -/
theorem sinc_integral_taylor_bounds (n : ℕ) {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    sincPrimTaylor (2*n+1) k x ≤ (∫ u in (0:ℝ)..x, Real.sinc (k*u)) ∧
      (∫ u in (0:ℝ)..x, Real.sinc (k*u)) ≤ sincPrimTaylor (2*n) k x := by
  let P (j : ℕ) (u : ℝ) := ∑ i ∈ Finset.range (j+1), (coeff i * k^(2*i) / ((2*i:ℕ)+1)) * u^(2*i)
  have cont (j : ℕ) : Continuous (P j) := by unfold P; fun_prop
  have eq (j : ℕ) : sincPrimTaylor j k x = ∫ u in (0:ℝ)..x, P j u := by
    unfold P sincPrimTaylor
    rw [intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [monomial_integral, coeff]
  have h (u : ℝ) (hu : 0 ≤ u) : P (2*n+1) u ≤ Real.sinc (k*u) ∧ Real.sinc (k*u) ≤ P (2*n) u := by
    simp only [P, ← poly_mean, sinc_mean]
    have cont' (j : ℕ) : Continuous (fun t : ℝ => cosPoly j (k*u*t)) := by unfold cosPoly; fun_prop
    constructor
    · apply intervalIntegral.integral_mono_on zero_le_one ((cont' _).intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop)
      exact fun t ht => (cosPoly_bounds n _ (mul_nonneg (mul_nonneg hk hu) ht.1)).1
    · apply intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
        ((cont' _).intervalIntegrable _ _)
      exact fun t ht => (cosPoly_bounds n _ (mul_nonneg (mul_nonneg hk hu) ht.1)).2
  rw [eq,eq]
  have hi : IntervalIntegrable (fun u : ℝ => Real.sinc (k*u)) volume 0 x :=
    (by fun_prop : Continuous (fun u : ℝ => Real.sinc (k*u))).intervalIntegrable _ _
  exact ⟨intervalIntegral.integral_mono_on hx ((cont _).intervalIntegrable _ _) hi (fun u hu => (h u hu.1).1),
    intervalIntegral.integral_mono_on hx hi ((cont _).intervalIntegrable _ _) (fun u hu => (h u hu.1).2)⟩

end
end PerdewSunFx
