import Coelestis.CondensedMatter.KitaevChain

/-!
# Tests for CD-16 · Kitaev chain Majorana zero modes

1. **The hypotheses can hold together**: `μ = 0`, `Δ = t = 1` on a two-site chain (`N = 1`).
2. **Known answers for the definition**: on a two-site chain with `μ = 1/2`, `t = 1`, `Δ = 3`,
   the on-site entry is `A_{(0,0),(0,1)} = −μ = −1/2`, the bond entries are
   `A_{(0,1),(1,0)} = t + Δ = 4` and `A_{(0,0),(1,1)} = Δ − t = 2`, and the transposed entry is
   `A_{(1,0),(0,1)} = −4`.
3. **Known answer at the sweet spot**: for `t = 1` the only bond entry is `A_{(0,1),(1,0)} = 2`,
   so `2t = 2` is the bulk gap; the bulk Majorana `(0,1)` satisfies `A² e = −4 e`.
4. **The hypotheses matter**: with `μ = 1` on a single site the left end Majorana is *not* a zero
   mode, because the on-site term couples it to `(0,1)`.
-/

namespace Coelestis.CondensedMatter.Test

open Matrix

/-- Test 1: the hypotheses of the zero-mode theorems hold together on a two-site chain. -/
example : kitaevMatrix 1 0 1 1 *ᵥ Pi.single (leftEnd 1) 1 = 0 ∧
    kitaevMatrix 1 0 1 1 *ᵥ Pi.single (rightEnd 1) 1 = 0 :=
  ⟨kitaevMatrix_mulVec_leftEnd 1 rfl rfl, kitaevMatrix_mulVec_rightEnd 1 rfl rfl⟩

/-- Test 2: on-site entry `−μ`. -/
example : kitaevMatrix 1 (1 / 2) 1 3 (0, 0) (0, 1) = -1 / 2 := by
  norm_num [kitaevMatrix, kitaevBond]

/-- Test 2: bond entry `t + Δ`. -/
example : kitaevMatrix 1 (1 / 2) 1 3 (0, 1) (1, 0) = 4 := by
  norm_num [kitaevMatrix, kitaevBond]

/-- Test 2: bond entry `Δ − t`. -/
example : kitaevMatrix 1 (1 / 2) 1 3 (0, 0) (1, 1) = 2 := by
  norm_num [kitaevMatrix, kitaevBond]

/-- Test 2: the transposed entry has the opposite sign. -/
example : kitaevMatrix 1 (1 / 2) 1 3 (1, 0) (0, 1) = -4 := by
  norm_num [kitaevMatrix, kitaevBond]

/-- Test 3: at the sweet spot with `t = 1` the bond entry is `2t = 2`. -/
example : kitaevMatrix 1 0 1 1 (0, 1) (1, 0) = 2 := by
  norm_num [kitaevMatrix, kitaevBond]

/-- Test 3: the bulk Majorana `(0,1)` of a two-site chain has `A² e = −(2t)² e = −4 e`. -/
example : kitaevMatrix 1 0 1 1 *ᵥ (kitaevMatrix 1 0 1 1 *ᵥ Pi.single ((0, 1) : Majorana 1) 1) =
    (-4 : ℝ) • Pi.single ((0, 1) : Majorana 1) 1 := by
  rw [kitaevMatrix_sq_mulVec_bulk 1 rfl rfl _ (by simp [leftEnd]) (by simp [rightEnd])]
  norm_num

/-- Test 4: away from `μ = 0` the left end is not a zero mode (single site, `μ = t = Δ = 1`). -/
example : kitaevMatrix 0 1 1 1 *ᵥ Pi.single (leftEnd 0) 1 ≠ 0 := by
  intro h
  have h01 := congrFun h (0, 1)
  simp [mulVec_single, leftEnd, kitaevMatrix, kitaevBond] at h01

end Coelestis.CondensedMatter.Test
