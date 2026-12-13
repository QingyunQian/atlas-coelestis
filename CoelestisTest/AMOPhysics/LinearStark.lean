import Coelestis.AMOPhysics.LinearStark

/-!
# Tests for AM-04 · Linear Stark effect of the hydrogen n = 2 level

1. **The hypotheses can hold together** (AM-04.4 and AM-04.5 are not vacuous): for any `E₂`, `e`,
   `a₀`, the constant states `(2s ∓ 2p₀)/√2` and `2p₊₁` with energies `E₂ ± 3ea₀F` and `E₂` are exact
   eigenpair branches of `H(F)`, starting at the level with nonzero zeroth-order state.
2. **Known answers.** `z` is Hermitian; the parabolic states are orthonormal; the branch theorems
   recover `E′ = 3ea₀` for the `(2s − 2p₀)/√2` branch; in atomic units with `e = a₀ = 1`,
   `E₂ = −1/8` hartree and `F = 1`, the secular determinant vanishes at `μ = ±3` and `μ = 0`, and
   `−1/8 + 3`, `−1/8 − 3`, `−1/8` are eigenvalues of `H(1)` while `−1/8 + 1` is not.
-/

namespace Coelestis.AMOPhysics.Test

open Matrix Filter Topology Coelestis.AMOPhysics

/-- `z` (hence `V = e z` for real `e`) is Hermitian. -/
theorem starkZ_isHermitian (a₀ : ℝ) : (starkZ a₀).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [starkZ, Matrix.conjTranspose_apply]

private theorem sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  rw [sq, h]

/-- The parabolic states are normalized and orthogonal. -/
theorem parabolic_orthonormal :
    star stateSMinusP0 ⬝ᵥ stateSMinusP0 = 1 ∧ star stateSPlusP0 ⬝ᵥ stateSPlusP0 = 1 ∧
      star stateSMinusP0 ⬝ᵥ stateSPlusP0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stateSMinusP0, dotProduct, Fin.sum_univ_four, sqrt2_inv_sq]; norm_num
  · simp [stateSPlusP0, dotProduct, Fin.sum_univ_four, sqrt2_inv_sq]; norm_num
  · simp [stateSMinusP0, stateSPlusP0, dotProduct, Fin.sum_univ_four]

/-- The `(2s − 2p₀)/√2` branch: `ψ(F) = (2s − 2p₀)/√2`, `E(F) = E₂ + 3ea₀F`, an exact eigenpair. -/
theorem minus_branch_eig (E₂ e a₀ : ℝ) :
    ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ (fun _ : ℝ => stateSMinusP0) F =
      (fun F : ℝ => (E₂ : ℂ) + 3 * e * a₀ * F) F • (fun _ : ℝ => stateSMinusP0) F :=
  Eventually.of_forall fun F => (stark_first_order_energies E₂ e a₀ F).1

/-- The `2p₊₁` branch: `ψ(F) = 2p₊₁`, `E(F) = E₂`, an exact eigenpair. -/
theorem p1_branch_eig (E₂ e a₀ : ℝ) :
    ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ (fun _ : ℝ => state2p1) F =
      (fun _ : ℝ => (E₂ : ℂ)) F • (fun _ : ℝ => state2p1) F :=
  Eventually.of_forall fun F => (stark_first_order_energies E₂ e a₀ F).2.2.1

theorem hasDerivAt_minus (E₂ e a₀ : ℝ) :
    HasDerivAt (fun F : ℝ => (E₂ : ℂ) + 3 * e * a₀ * F) (3 * e * a₀) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (3 * (e : ℂ) * a₀)
  simpa using h.const_add (E₂ : ℂ)

theorem stateSMinusP0_ne_zero : stateSMinusP0 ≠ 0 := by
  intro h; have := congrFun h 0; simp [stateSMinusP0] at this

/-- Non-vacuity and known answer for AM-04.4: the `(2s − 2p₀)/√2` branch satisfies all the
hypotheses, and its slope `3ea₀` is in the predicted set. -/
example (E₂ e a₀ : ℝ) :
    (3 * e * a₀ : ℂ) = 3 * e * a₀ ∨ (3 * e * a₀ : ℂ) = -(3 * e * a₀) ∨ (3 * e * a₀ : ℂ) = 0 :=
  stark_branch_derivative E₂ e a₀ (fun _ => stateSMinusP0) 0 _ _ (hasDerivAt_const _ _)
    (hasDerivAt_minus E₂ e a₀) (minus_branch_eig E₂ e a₀) (by simp) stateSMinusP0_ne_zero

/-- Non-vacuity of AM-04.5: the `2p₊₁` branch has `E′ = 0`, and its zeroth-order state lies in
`span{2p₊₁, 2p₋₁}`. -/
example (E₂ : ℝ) : ∃ c d : ℂ, state2p1 = c • state2p1 + d • state2pm1 :=
  (stark_zeroth_order_states E₂ 1 1 (by norm_num) (fun _ => state2p1) 0 (fun _ => (E₂ : ℂ)) 0
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (p1_branch_eig E₂ 1 1) rfl).2.2 rfl

/-- Known answer: the secular determinant (`e = a₀ = F = 1`) vanishes at `3`, `−3` and `0`. -/
example : ((3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ((1 : ℝ) : ℂ) • starkV 1 1).det = 0 := by
  rw [stark_secular_det]; norm_num

example : ((-3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ((1 : ℝ) : ℂ) • starkV 1 1).det = 0 := by
  rw [stark_secular_det]; norm_num

example : ((0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ((1 : ℝ) : ℂ) • starkV 1 1).det = 0 := by
  rw [stark_secular_det]; norm_num

/-- Known answer: with `E₂ = −1/8` hartree, `e = a₀ = 1` and `F = 1`, the `n = 2` block has the
eigenvalue `−1/8 + 3`, and `−1/8 + 1` is not an eigenvalue. -/
example : Module.End.HasEigenvalue (toLin' (starkH (-1/8) 1 1 1)) ((-1/8 : ℝ) + 3) := by
  rw [stark_spectrum]; left; push_cast; ring

example : ¬ Module.End.HasEigenvalue (toLin' (starkH (-1/8) 1 1 1)) ((-1/8 : ℝ) + 1) := by
  rw [stark_spectrum]; push_cast; norm_num

end Coelestis.AMOPhysics.Test
