import Coelestis.MaterialsResponse.HeisenbergExchange

/-!
# Tests for MR-07 · Heisenberg exchange on two spins

1. **The hypotheses can hold together**: `|↑↑⟩` is exchange-symmetric and
   `|↑↓⟩ − |↓↑⟩` is exchange-antisymmetric, and both are nonzero.
2. **Known answer**: the entries of `σ₁ · σ₂`: `⟨↑↑|σ₁·σ₂|↑↑⟩ = 1`, `⟨↑↓|σ₁·σ₂|↑↓⟩ = −1`,
   `⟨↑↓|σ₁·σ₂|↓↑⟩ = 2`.
3. **Known answer**: `S₁ · S₂` is `1/4` on `|↑↑⟩` and `−3/4` on the singlet.
4. **Known answer**: with `Es = 1`, `Et = 0` the Hamiltonian is `(1/2) 1 − (1/2) P = 1/4 − S₁ · S₂`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Matrix

/-- `|↑↑⟩`. -/
def upUp : TwoSpin → ℂ := fun p => if p = (0, 0) then 1 else 0

/-- The (unnormalized) singlet `|↑↓⟩ − |↓↑⟩`. -/
def singlet : TwoSpin → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem upUp_symm : swapOp *ᵥ upUp = upUp := by
  rw [swapOp_mulVec]; funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [upUp]

theorem singlet_antisymm : swapOp *ᵥ singlet = -singlet := by
  rw [swapOp_mulVec]; funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [singlet]

/-- Test 1: a nonzero triplet vector and a nonzero singlet vector exist. -/
example : (swapOp *ᵥ upUp = upUp ∧ upUp ≠ 0) ∧ (swapOp *ᵥ singlet = -singlet ∧ singlet ≠ 0) := by
  refine ⟨⟨upUp_symm, fun h => ?_⟩, ⟨singlet_antisymm, fun h => ?_⟩⟩
  · simpa [upUp] using congrFun h (0, 0)
  · simpa [singlet] using congrFun h (0, 1)

/-- Test 2: entries of `σ₁ · σ₂`. -/
example : sigmaDot (0, 0) (0, 0) = 1 ∧ sigmaDot (0, 1) (0, 1) = -1 ∧
    sigmaDot (0, 1) (1, 0) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sigmaDot, pauliX, pauliY, pauliZ, kroneckerMap_apply]
  norm_num

/-- Test 3: `S₁ · S₂` is `1/4` on the triplet `|↑↑⟩` and `−3/4` on the singlet. -/
example : spinDot *ᵥ upUp = (1 / 4 : ℂ) • upUp ∧
    spinDot *ᵥ singlet = (-3 / 4 : ℂ) • singlet := by
  refine ⟨?_, ?_⟩
  · rw [spinDot, smul_mulVec, sigmaDot_mulVec_of_symm upUp upUp_symm]
  · rw [spinDot, smul_mulVec, sigmaDot_mulVec_of_antisymm singlet singlet_antisymm, smul_smul]
    norm_num

/-- Test 4: `Es = 1`, `Et = 0` gives `J = 1`. -/
example : ((1 + 0) / 2 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) + ((0 - 1) / 2 : ℝ) • swapOp =
    ((1 + 3 * 0) / 4 : ℝ) • (1 : Matrix TwoSpin TwoSpin ℂ) - ((1 : ℝ) - 0) • spinDot :=
  exchange_eq_heisenberg 1 0

end Coelestis.MaterialsResponse.Test
