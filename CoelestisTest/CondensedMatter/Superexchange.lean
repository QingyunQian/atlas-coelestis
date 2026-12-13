import Coelestis.CondensedMatter.Superexchange

/-!
# Tests for CD-08 · Superexchange in the two-site Hubbard model

1. **The hypotheses can hold together**: `t = 1`, `U = 4` satisfy `t ≠ 0` and `U > 0`.
2. **Known answer**: `t = 1`, `U = 3` give `√(9 + 16) = 5`, so `E₀ = −1` and `J_exact = 1`,
   below `4t²/U = 4/3`. The free dimer `t = 3/2`, `U = 0` has `E₀ = −3 = −2|t|`, the bonding
   orbital doubly occupied.
3. **Known answer**: the explicit matrix of `hubbard 1 3` and its singlet vector `(2, −2, 1, 1)`.
4. **Known answer**: the `S_z = 0` block of `S₁·S₂` and `H_eff = (4t²/U)(S₁·S₂ − 1/4)` at
   `t = 1`, `U = 2`: `H_eff = [[−1, 1], [1, −1]]`.
-/

namespace Coelestis.CondensedMatter.Test

open Coelestis.CondensedMatter Matrix

/-- Test 1: the hypotheses `t ≠ 0` and `U > 0` hold together, and every theorem applies. -/
example : (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 4 := ⟨one_ne_zero, by norm_num⟩

example : 0 < exactJ 1 4 := exactJ_pos 1 4 one_ne_zero

example : |exactJ 1 4 - 4 * 1 ^ 2 / 4| ≤ 16 * 1 ^ 4 / 4 ^ 3 := abs_exactJ_sub_le 1 4 (by norm_num)

private theorem sqrt25 : Real.sqrt ((3 : ℝ) ^ 2 + 16 * 1 ^ 2) = 5 := by
  rw [show (3 : ℝ) ^ 2 + 16 * 1 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 2: `t = 1`, `U = 3` give `E₀ = −1`. -/
example : singletEnergy 1 3 = -1 := by
  rw [singletEnergy, sqrt25]; norm_num

/-- Test 2: `J_exact = 1` for `t = 1`, `U = 3`, below `4t²/U = 4/3`. -/
example : exactJ 1 3 = 1 ∧ exactJ 1 3 ≤ 4 * 1 ^ 2 / 3 := by
  refine ⟨?_, exactJ_le 1 3 (by norm_num)⟩
  rw [exactJ_eq, sqrt25]; norm_num

/-- Test 2: the free dimer `U = 0`, `t = 3/2` has `E₀ = −3`. -/
example : singletEnergy (3 / 2) 0 = -3 := by
  rw [singletEnergy, show (0 : ℝ) ^ 2 + 16 * (3 / 2) ^ 2 = 6 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 3: the explicit matrix at `t = 1`, `U = 3`, in the order `|↑,↓⟩, |↓,↑⟩, |D₁⟩, |D₂⟩`. -/
example : hubbard 1 3 (Sum.inl 0) (Sum.inr 1) = -1 ∧ hubbard 1 3 (Sum.inl 1) (Sum.inr 0) = 1 ∧
    hubbard 1 3 (Sum.inr 0) (Sum.inr 0) = 3 ∧ hubbard 1 3 (Sum.inr 0) (Sum.inr 1) = 0 ∧
    hubbard 1 3 (Sum.inl 0) (Sum.inl 1) = 0 := by
  simp [hubbard, hopping, fromBlocks]

/-- Test 3: the singlet vector at `t = 1`, `U = 3` is `(2, −2, 1, 1)` with eigenvalue `−1`. -/
example : singletVec 1 3 = Sum.elim ![2, -2] ![1, 1] ∧
    hubbard 1 3 *ᵥ Sum.elim ![2, -2] ![1, 1] = (-1 : ℝ) • Sum.elim ![2, -2] ![1, 1] := by
  have hE : singletEnergy 1 3 = -1 := by rw [singletEnergy, sqrt25]; norm_num
  have hv : singletVec 1 3 = Sum.elim ![2, -2] ![1, 1] := by
    funext i; rcases i with i | i <;> fin_cases i <;> simp [singletVec, hE]
  refine ⟨hv, ?_⟩
  rw [← hv, ← hE]; exact hubbard_mulVec_singlet 1 3

/-- Test 4: the `S_z = 0` block of `S₁·S₂` has `⟨↑↓|S₁·S₂|↑↓⟩ = −1/4`, `⟨↑↓|S₁·S₂|↓↑⟩ = 1/2`. -/
example : spinDot.submatrix covalentSpin covalentSpin 0 0 = -1 / 4 ∧
    spinDot.submatrix covalentSpin covalentSpin 0 1 = 1 / 2 := by
  constructor <;>
    simp [covalentSpin, spinDot, pauliX, pauliY, pauliZ, kroneckerMap_apply] <;> norm_num

/-- Test 4: at `t = 1`, `U = 2`, `H_eff = [[−1, 1], [1, −1]]`, i.e. `J = 2`. -/
example : effExchange 1 2 = !![-1, 1; 1, -1] := by
  rw [effExchange_eq 1 2 (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [covSwap]

end Coelestis.CondensedMatter.Test
