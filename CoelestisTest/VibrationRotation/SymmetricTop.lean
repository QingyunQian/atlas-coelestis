import Coelestis.VibrationRotation.SymmetricTop

/-!
# Tests for VR-06 · Symmetric-top energy levels

1. **The hypotheses can hold together**: `J = 1` with `I_A = 1/4`, `I_B = 1/2` gives
   `A = 2 > B = 1`, so `1 ≤ J` and `B < A` hold together (a prolate top); swapping the moments
   gives `A < B` (an oblate top).
2. **Known answers for the definitions**: `K = i − J` runs over `−1, 0, 1` for `J = 1`;
   `A = 1/(2 I_A) = 2`; `E(1, ±1) = B·2 + (A − B)·1 = 3` and `E(1, 0) = 2`;
   the ladder coefficient `⟨0|J₊|−1⟩ = √2`, and `J₊|1,−1⟩ = √2 |1,0⟩`; `J₊|J,J⟩ = 0`.
3. **Known answer through the main theorem**: `H |1,1⟩ = 3 |1,1⟩` for that prolate top.
-/

namespace Coelestis.VibrationRotation.Test

open Coelestis.VibrationRotation

/-- Test 1: the rotational constants of `I_A = 1/4`, `I_B = 1/2`. -/
theorem rotConst_A : symTopRotConst (1 / 4) = 2 := by norm_num [symTopRotConst]

theorem rotConst_B : symTopRotConst (1 / 2) = 1 := by norm_num [symTopRotConst]

/-- Test 1: the hypotheses of `symTop_prolate_iff` hold together with `B < A`. -/
example : 1 ≤ (1 : ℕ) ∧ symTopRotConst (1 / 2) < symTopRotConst (1 / 4) := by
  rw [rotConst_A, rotConst_B]; norm_num

/-- Test 1: the oblate case with the moments swapped, `I_A = 1/2`, `I_B = 1/4`: `A = 1 < B = 2`,
so the hypotheses of `symTop_oblate_iff` hold together with `A < B`. -/
example : 1 ≤ (1 : ℕ) ∧ symTopRotConst (1 / 2) < symTopRotConst (1 / 4) := by
  rw [rotConst_A, rotConst_B]; norm_num

/-- Test 1: the oblate ordering for that top, through the main theorem. -/
example : ∀ i j : Fin (2 * 1 + 1), |symTopK 1 i| < |symTopK 1 j| →
    symTopEnergy 1 2 1 (symTopK 1 j) < symTopEnergy 1 2 1 (symTopK 1 i) :=
  (symTop_oblate_iff 1 2 1 le_rfl).2 (by norm_num)

/-- Test 2: the `K` labels for `J = 1`. -/
example : symTopK 1 0 = -1 ∧ symTopK 1 1 = 0 ∧ symTopK 1 2 = 1 := by decide

/-- Test 2: term values `E(1,±1) = 3`, `E(1,0) = 2` for `A = 2`, `B = 1`. -/
example : symTopEnergy 2 1 1 1 = 3 ∧ symTopEnergy 2 1 1 (-1) = 3 ∧ symTopEnergy 2 1 1 0 = 2 := by
  norm_num [symTopEnergy]

/-- Test 2: the ladder coefficient `⟨1,0|J₊|1,−1⟩ = √2`. -/
example : symTopLadder 1 (-1) = Real.sqrt 2 := by norm_num [symTopLadder]

/-- Test 2: `J₊ |1,−1⟩ = √2 |1,0⟩`. -/
example : symTopJplus 1 (Pi.single 0 1) = Real.sqrt 2 • Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp [symTopJplus, symTopLadder, symTopK]; norm_num

/-- Test 2: `J₊ |1,1⟩ = 0`, the top of the ladder. -/
example : symTopJplus 1 (Pi.single 2 1) = 0 := by
  funext i
  fin_cases i <;> simp [symTopJplus, symTopLadder, symTopK]

/-- Test 3: `H |1,1⟩ = 3 |1,1⟩` for `I_A = 1/4`, `I_B = 1/2`. -/
example : symTopHamiltonian (1 / 4) (1 / 2) 1 (Pi.single 2 1) = (3 : ℝ) • Pi.single 2 1 := by
  rw [symTopHamiltonian_single, rotConst_A, rotConst_B]
  norm_num [symTopEnergy, symTopK]

/-- Test 3: the prolate ordering for this top, through the main theorem. -/
example : ∀ i j : Fin (2 * 1 + 1), |symTopK 1 i| < |symTopK 1 j| →
    symTopEnergy 2 1 1 (symTopK 1 i) < symTopEnergy 2 1 1 (symTopK 1 j) :=
  (symTop_prolate_iff 2 1 1 le_rfl).2 (by norm_num)

end Coelestis.VibrationRotation.Test
