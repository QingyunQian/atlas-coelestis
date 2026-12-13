import Coelestis.MeanField.Stability

/-!
# Tests for MF-07 · Hartree–Fock stability conditions

One rotation parameter (`ι = Fin 1`), so `A`, `B` are `1 × 1` matrices.

1. **The hypotheses can hold together**: `A = (2)`, `B = (1)` are symmetric, and `A + B = (3)`,
   `A − B = (1)` are positive definite, so the stability matrix is positive definite.
2. **Known answer**: for those blocks the stability matrix is `[[2, 1], [1, 2]]`, the real-rotation
   energy at `κ = 1` is `A + B = 3`, and the general form at `(x, y) = (1, 0)` is `½ · 2 = 1`.
3. **Known answer, real → complex instability**: `A = (1)`, `B = (2)` give `A + B = (3) ⪰ 0`
   (stable against real rotations) but `A − B = (−1)`; the complex direction `u = 0`, `v = 1`,
   i.e. `(x, y) = (1, −1)`, has second-order energy `−1`, so the stability matrix is not positive
   semidefinite.
-/

namespace Coelestis.MeanField.Test

open Matrix Coelestis.MeanField

/-- Stable blocks `A = (2)`. -/
def A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
/-- Stable blocks `B = (1)`. -/
def B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem A₁_isHermitian : A₁.IsHermitian := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem B₁_isHermitian : B₁.IsHermitian := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- A `1 × 1` real matrix with a positive entry is positive definite. -/
theorem posDef_of_pos {c : ℝ} (hc : 0 < c) : (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx => ?_⟩
  have hx0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i; exact h)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, of_apply, cons_val',
    cons_val_fin_one, empty_val']
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
    (mul_pos hc (mul_self_pos.mpr hx0))

/-- Test 1: the hypotheses of `stabilityMatrix_posDef_iff` hold together, and its conclusion
gives a positive definite stability matrix. -/
example : A₁.IsHermitian ∧ B₁.IsHermitian ∧ (stabilityMatrix A₁ B₁).PosDef := by
  refine ⟨A₁_isHermitian, B₁_isHermitian, ?_⟩
  rw [stabilityMatrix_posDef_iff A₁ B₁ A₁_isHermitian B₁_isHermitian]
  constructor
  · have : A₁ + B₁ = !![3] := by ext i j; fin_cases i; fin_cases j; norm_num [A₁, B₁]
    rw [this]; exact posDef_of_pos (by norm_num)
  · have : A₁ - B₁ = !![1] := by ext i j; fin_cases i; fin_cases j; norm_num [A₁, B₁]
    rw [this]; exact posDef_of_pos (by norm_num)

/-- Test 2a: the stability matrix of `A = (2)`, `B = (1)` is `[[2, 1], [1, 2]]`. -/
example : stabilityMatrix A₁ B₁ (Sum.inl 0) (Sum.inl 0) = 2 ∧
    stabilityMatrix A₁ B₁ (Sum.inl 0) (Sum.inr 0) = 1 ∧
    stabilityMatrix A₁ B₁ (Sum.inr 0) (Sum.inl 0) = 1 ∧
    stabilityMatrix A₁ B₁ (Sum.inr 0) (Sum.inr 0) = 2 := by
  simp [stabilityMatrix, A₁, B₁]

/-- Test 2b: the real-rotation energy at `κ = 1` is `A + B = 3`. -/
example : secondOrderEnergy A₁ B₁ ![1] ![1] = 3 := by
  simp [secondOrderEnergy, stabilityMatrix, dotProduct, mulVec, A₁, B₁]
  norm_num

/-- Test 2c: the general form at `(x, y) = (1, 0)` is `½ · A = 1`. -/
example : secondOrderEnergy A₁ B₁ ![1] ![0] = 1 := by
  simp [secondOrderEnergy, stabilityMatrix, dotProduct, mulVec, A₁, B₁]

/-- Real-stable but complex-unstable blocks `A = (1)`, `B = (2)`. -/
def A₂ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
/-- Real-stable but complex-unstable blocks `A = (1)`, `B = (2)`. -/
def B₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- Test 3a: the complex direction `(x, y) = (1, −1)` lowers the energy by `1`. -/
theorem complex_direction : secondOrderEnergy A₂ B₂ ![1] ![-1] = -1 := by
  simp [secondOrderEnergy, stabilityMatrix, dotProduct, mulVec, A₂, B₂]
  norm_num

/-- Test 3b: real rotations are stable (`A + B = (3)`), yet the stability matrix is not positive
semidefinite. -/
example : (∀ κ : Fin 1 → ℝ, 0 ≤ secondOrderEnergy A₂ B₂ κ κ) ∧
    ¬ (stabilityMatrix A₂ B₂).PosSemidef := by
  have hA : A₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; rfl
  have hB : B₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; rfl
  constructor
  · rw [real_stability_iff A₂ B₂ hA hB]
    have : A₂ + B₂ = !![3] := by ext i j; fin_cases i; fin_cases j; norm_num [A₂, B₂]
    rw [this]; exact (posDef_of_pos (by norm_num)).posSemidef
  · intro hM
    rw [posSemidef_iff_dotProduct_mulVec] at hM
    have h := hM.2 (Sum.elim ![1] ![-1])
    have hE := complex_direction
    rw [secondOrderEnergy, star_trivial] at *
    linarith

end Coelestis.MeanField.Test
