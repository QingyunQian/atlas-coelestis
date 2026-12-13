import Coelestis.ExcitedStates.NonCrossing

/-!
# Tests for ES-05 · von Neumann–Wigner non-crossing rule (two-level form)

1. **The hypotheses can hold together**: the theorems have no hypotheses beyond the matrix
   entries; the degeneracy conditions themselves are satisfiable (`a = d = 1`, `b = 0` in both
   cases), and the scalar form `1 • 1` is attained.
2. **Known answer, real case**: `[[1, 2], [2, 1]]` has eigenvalues `−1` and `3` and gap `4`, so it
   is not degenerate.
3. **Known answer, Hermitian case**: `[[0, i], [−i, 0]]` (the Pauli matrix `σ_y`) has eigenvalues
   `−1` and `1`; it has `a = d` and `Re b = 0` but `Im b = 1`, so the third condition alone keeps
   it nondegenerate — the condition the real case does not have.
4. **Known answer**: `[[2, 0], [0, 2]]` has spectrum `{2}` in the real form and is scalar in
   the Hermitian form.
-/

namespace Coelestis.ExcitedStates.Test

open Coelestis.ExcitedStates

/-- Test 1: the real degeneracy conditions hold together at `a = d = 1`, `b = 0`. -/
example : ∃ E : ℝ, spectrum ℝ (realTwoLevel 1 0 1) = {E} :=
  (realTwoLevel_degenerate_iff 1 0 1).mpr ⟨rfl, rfl⟩

/-- Test 1: the Hermitian degeneracy conditions hold together at `a = d = 1`, `b = 0`. -/
example : ∃ E : ℂ, spectrum ℂ (hermTwoLevel 1 1 0) = {E} :=
  (hermTwoLevel_degenerate_iff 1 1 0).mpr ⟨rfl, rfl, rfl⟩

/-- Test 2: `[[1, 2], [2, 1]]` has eigenvalues `−1` and `3`. -/
example : realLower 1 2 1 = -1 ∧ realUpper 1 2 1 = 3 := by
  have h : √((1 - 1 : ℝ) ^ 2 + 4 * 2 ^ 2) = 4 := by
    rw [show (1 - 1 : ℝ) ^ 2 + 4 * 2 ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold realLower realUpper
  rw [h]
  norm_num

/-- Test 2: so `3 ∈ spectrum`, the gap is `4`, and the matrix is not degenerate. -/
example : (3 : ℝ) ∈ spectrum ℝ (realTwoLevel 1 2 1) := by
  rw [realTwoLevel_spectrum]
  right
  have h : √((1 - 1 : ℝ) ^ 2 + 4 * 2 ^ 2) = 4 := by
    rw [show (1 - 1 : ℝ) ^ 2 + 4 * 2 ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold realUpper
  rw [h]
  norm_num

example : ¬ ∃ E : ℝ, spectrum ℝ (realTwoLevel 1 2 1) = {E} := by
  rw [realTwoLevel_degenerate_iff]
  norm_num

/-- Test 3: `σ_y` has eigenvalues `−1` and `1`. -/
example : hermLower 0 0 Complex.I = -1 ∧ hermUpper 0 0 Complex.I = 1 := by
  have h : √((0 - 0 : ℝ) ^ 2 + 4 * Complex.normSq Complex.I) = 2 := by
    rw [Complex.normSq_I, show (0 - 0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold hermLower hermUpper
  rw [h]
  norm_num

/-- Test 3: `σ_y` meets two of the three conditions but is not degenerate. -/
example : (0 : ℝ) = 0 ∧ Complex.I.re = 0 ∧
    ¬ ∃ E : ℂ, spectrum ℂ (hermTwoLevel 0 0 Complex.I) = {E} := by
  refine ⟨rfl, Complex.I_re, ?_⟩
  rw [hermTwoLevel_degenerate_iff]
  simp

/-- Test 4: `2 • 1` is degenerate, as a scalar matrix and with spectrum `{2}`. -/
example : ∃ c : ℝ, hermTwoLevel 2 2 0 = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  (hermTwoLevel_scalar_iff 2 2 0).mpr ⟨rfl, rfl, rfl⟩

example : spectrum ℝ (realTwoLevel 2 0 2) = {2} := by
  ext E
  rw [realTwoLevel_spectrum, Set.mem_singleton_iff]
  unfold realLower realUpper
  norm_num

end Coelestis.ExcitedStates.Test
