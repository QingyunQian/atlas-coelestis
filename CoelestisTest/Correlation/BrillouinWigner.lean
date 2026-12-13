import Coelestis.Correlation.BrillouinWigner

/-!
# Tests for CR-06 · Brillouin–Wigner perturbation theory

1. **The hypotheses can hold together** (the statements are not vacuous): for the two-level model
   `H₀ = diag(0, 3)`, `V = [[0, 2], [2, 0]]` on `Unit ⊕ Fin 1`, `H₀` is Hermitian, `|0⟩` is an
   eigenvector of `H₀` with `E₀ = 0`, `QH₀Q = diag(3)`, `QVQ = 0`, and `E = −1` is not an
   eigenvalue of `QHQ = 3`.
2. **Known answers.**
   * `H = H₀ + V = [[0, 2], [2, 3]]` has the eigenvalues `−1` and `4`. The second-order BW
     expression is `E₀ + V₀₀ + |V₁₀|² / (E − E₁⁽⁰⁾) = 4 / (E − 3)`, and indeed
     `4 / (−1 − 3) = −1`, `4 / (4 − 3) = 4`: by CR-06.9 both are exact eigenvalues with
     intermediate-normalized eigenvectors, and the BW wavefunction at `E = −1` is `(1, −1/2)`.
   * The 2×2 known answer CR-06.12 for `[[a, b], [b, d]] = [[0, 2], [2, 3]]`: `E = −1` solves
     `E = a + b² / (E − d)`, so it is an eigenvalue.
   * Replacing `E` by `E₀ = 0` gives the Rayleigh–Schrödinger second-order energy
     `4 / (0 − 3) = −4/3`, which differs from the exact ground-state energy `−1`.
-/

namespace Coelestis.Correlation.Test

open Matrix

/-- `H₀ = diag(0, 3)` on `Unit ⊕ Fin 1`. -/
noncomputable abbrev H₀bw : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ :=
  fromBlocks 0 0 0 (diagonal ![3])

/-- `V = [[0, 2], [2, 0]]` on `Unit ⊕ Fin 1`. -/
noncomputable abbrev Vbw : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ :=
  fromBlocks 0 (of fun _ _ => 2) (of fun _ _ => 2) 0

theorem H₀bw_isHermitian : H₀bw.IsHermitian := by
  ext (i | i) (j | j) <;> simp [fromBlocks, diagonal, Fin.fin_one_eq_zero]

theorem Vbw_isHermitian : Vbw.IsHermitian := by
  ext (i | i) (j | j) <;> simp [fromBlocks]

/-- `|0⟩` is an eigenvector of `H₀` with `E₀ = 0`. -/
theorem H₀bw_ref : H₀bw *ᵥ refState (Fin 1) = (0 : ℂ) • refState (Fin 1) := by
  ext (i | i) <;> simp [mulVec, dotProduct, refState, fromBlocks, Fintype.sum_sum_type]

theorem H₀bw_QQ : H₀bw.toBlocks₂₂ = diagonal ![3] := by
  simp [H₀bw]

theorem Vbw_QQ : Vbw.toBlocks₂₂ = 0 := by
  simp [Vbw]

/-- Test 1: `E = −1` is not an eigenvalue of `QHQ = 3`. -/
theorem bw_det_neg_one :
    ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (H₀bw + Vbw).toBlocks₂₂).det ≠ 0 := by
  have : (H₀bw + Vbw).toBlocks₂₂ = H₀bw.toBlocks₂₂ + Vbw.toBlocks₂₂ := rfl
  rw [this, H₀bw_QQ, Vbw_QQ, add_zero, det_unique]
  norm_num

/-- Test 2a: the second-order BW expression at `E = −1` is `4 / (−1 − 3) = −1`. -/
theorem bw2_neg_one : bwSecondOrder 0 ![3] Vbw (-1) = -1 := by
  simp [bwSecondOrder, fromBlocks]
  norm_num

/-- Test 2b: the second-order BW expression at `E = 4` is `4 / (4 − 3) = 4`. -/
theorem bw2_four : bwSecondOrder 0 ![3] Vbw 4 = 4 := by
  simp [bwSecondOrder, fromBlocks]
  norm_num

/-- Test 1/2c: by CR-06.9, `E = −1` is an exact eigenvalue of `H₀ + V` with an
intermediate-normalized eigenvector. -/
example : ∃ Ψ : Unit ⊕ Fin 1 → ℂ, (H₀bw + Vbw) *ᵥ Ψ = (-1 : ℂ) • Ψ ∧ Ψ (Sum.inl ()) = 1 :=
  (bw_secondOrder_exact H₀bw Vbw H₀bw_isHermitian 0 H₀bw_ref ![3] H₀bw_QQ Vbw_QQ (-1)
    (fun n => by fin_cases n; norm_num)).mpr bw2_neg_one.symm

/-- Test 2d: likewise `E = 4`. -/
example : ∃ Ψ : Unit ⊕ Fin 1 → ℂ, (H₀bw + Vbw) *ᵥ Ψ = (4 : ℂ) • Ψ ∧ Ψ (Sum.inl ()) = 1 :=
  (bw_secondOrder_exact H₀bw Vbw H₀bw_isHermitian 0 H₀bw_ref ![3] H₀bw_QQ Vbw_QQ 4
    (fun n => by fin_cases n; norm_num)).mpr bw2_four.symm

/-- Test 2e: the exact BW equation (CR-06.2) holds at the eigenvalue `−1`, for the explicit
eigenvector `(1, −1/2)`. -/
example : (-1 : ℂ) = 0 + Vbw (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀bw Vbw (-1) := by
  refine bw_energy H₀bw Vbw H₀bw_isHermitian 0 H₀bw_ref (-1) bw_det_neg_one
    (Sum.elim (fun _ => 1) ![-1 / 2]) ?_ rfl
  ext (i | i) <;> simp [mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, diagonal,
    Fin.fin_one_eq_zero] <;> norm_num

/-- Test 2f: the 2×2 known answer (CR-06.12): `E = −1` solves `E = a + b b̄ / (E − d)` for
`[[0, 2], [2, 3]]`, so it is an eigenvalue. -/
example : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ !![0, 2; star 2, 3] *ᵥ v = (-1 : ℂ) • v := by
  rw [bw_two_level 0 2 3 (-1) (by norm_num)]
  norm_num

/-- Test 2g: the 2×2 known answer fails away from the eigenvalues: `E = 1` is not one. -/
example : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ !![0, 2; star 2, 3] *ᵥ v = (1 : ℂ) • v := by
  rw [bw_two_level 0 2 3 1 (by norm_num)]
  norm_num

/-- Test 2h: Rayleigh–Schrödinger second order (CR-06.11): `4 / (0 − 3) = −4/3`. -/
example : bwSecondOrder 0 ![3] Vbw 0 = -4 / 3 := by
  rw [bwSecondOrder_at_E₀]
  simp [rsSecondOrder, fromBlocks]
  norm_num

end Coelestis.Correlation.Test
