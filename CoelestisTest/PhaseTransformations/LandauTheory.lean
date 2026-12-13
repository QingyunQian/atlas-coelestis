import Coelestis.PhaseTransformations.LandauTheory

/-!
# Tests for PT-07 · Landau theory

1. **The hypotheses can hold together**: `c = 1`, `b₀ = 2`, `d = 2` are positive, and a choice
   `η*(b)` of global minimizers of the cubic model exists for every `b` (so the discontinuity
   theorem is not vacuous).
2. **Known answers, quartic model**: for `a = 0`, `b = −2`, `c = 1` the minimizer is
   `√(−b/(2c)) = 1` with `F(1) = −1 = a − b²/(4c)`, and `F(0) = 0` is higher. With `b₀ = 2`,
   `T_c = 1`, `c = 1`: `η_eq(0) = 1`, `η_eq(2) = 0`, `F_min(0) = −1`, and the specific-heat jump
   `T_c b₀²/(2c)` is `2`.
3. **Known answers, cubic model**: for `a = 0`, `c = 1`, `d = 2`: `b₁ = d²/(4c) = 1`,
   `η₁ = d/(2c) = 1`, `G(1) = 1 − 2 + 1 = 0 = G(0)`; the spinodal is `9d²/(32c) = 9/8`. At
   `b = 0` the global minimizer of `η⁴ − 2η³` is `3/2` (value `−27/16`), above `η₁ = 1`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set Filter Topology

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 := ⟨one_pos, two_pos, two_pos⟩

/-- Test 1: a selection of global minimizers of the cubic model exists, and the theorem applies
to it. -/
example : ∃ ηstar : ℝ → ℝ, (∀ b, IsMinOn (landauCubicFreeEnergy 0 b 1 2) univ (ηstar b)) ∧
    ¬ ContinuousAt ηstar ((2 : ℝ) ^ 2 / (4 * 1)) := by
  choose ηstar hη using fun b => exists_isMinOn_landauCubicFreeEnergy 0 b 1 2 one_pos
  exact ⟨ηstar, hη, not_continuousAt_landauCubic_minimizer one_pos two_pos ηstar hη⟩

/-- Test 2: `√(−b/(2c)) = 1` for `b = −2`, `c = 1`. -/
theorem sqrt_neg_two : √(-(-2 : ℝ) / (2 * 1)) = 1 := by norm_num

/-- Test 2: direct evaluation `F(1) = −1` and `F(0) = 0` for `a = 0`, `b = −2`, `c = 1`. -/
example : landauFreeEnergy 0 (-2) 1 1 = -1 := by norm_num [landauFreeEnergy]

example : landauFreeEnergy 0 (-2) 1 0 = 0 := by norm_num [landauFreeEnergy]

/-- Test 2 checked against the theorems: the value is `a − b²/(4c) = −1` and `η = 1` is a global
minimizer. -/
example : landauFreeEnergy 0 (-2) 1 (√(-(-2 : ℝ) / (2 * 1))) = -1 := by
  rw [landauFreeEnergy_sqrt one_pos (by norm_num)]; norm_num

example : IsMinOn (landauFreeEnergy 0 (-2) 1) univ 1 := by
  rw [landauFreeEnergy_isMinOn_iff_of_neg one_pos (by norm_num), sqrt_neg_two]; left; rfl

/-- Test 2: `η = 0` is not a global minimizer for `b = −2`, and it is the only one for `b = 3`. -/
example : ¬ IsMinOn (landauFreeEnergy 0 (-2) 1) univ 0 := by
  rw [landauFreeEnergy_isMinOn_iff_of_neg one_pos (by norm_num), sqrt_neg_two]; norm_num

example : IsMinOn (landauFreeEnergy 0 3 1) univ 0 :=
  (landauFreeEnergy_isMinOn_iff_of_nonneg one_pos (by norm_num)).mpr rfl

/-- Test 2: `η_eq(0) = 1` and `η_eq(2) = 0` for `b₀ = 2`, `T_c = 1`, `c = 1`. -/
example : landauOrderParameter 2 1 1 0 = 1 := by norm_num [landauOrderParameter]

example : landauOrderParameter 2 1 1 2 = 0 :=
  (landauOrderParameter_eq_zero_iff one_pos two_pos).mpr (by norm_num)

/-- Test 2: `F_min(0) = −1` for `a = 0`, `b₀ = 2`, `T_c = 1`, `c = 1`, by direct evaluation and
by the closed form. -/
example : landauMinFreeEnergy 0 2 1 1 0 = -1 := by
  norm_num [landauMinFreeEnergy, landauOrderParameter, landauFreeEnergy]

example : landauMinFreeEnergy 0 2 1 1 0 = -1 := by
  rw [landauMinFreeEnergy_eq one_pos two_pos]; norm_num

/-- Test 2: the specific-heat jump for `b₀ = 2`, `T_c = 1`, `c = 1` is `2`. -/
example : Tendsto (fun T => -T * deriv (deriv (landauMinFreeEnergy 0 2 1 1)) T) (𝓝[<] 1)
    (𝓝 2) := by
  have h := (tendsto_specificHeat_landauMinFreeEnergy (a := 0) (Tc := 1) one_pos two_pos).1
  rwa [show (1 : ℝ) * 2 ^ 2 / (2 * 1) = 2 by norm_num] at h

/-- Test 3: degenerate point for `a = 0`, `c = 1`, `d = 2`: `G(1) = 0 = G(0)` at `b = 1`. -/
example : landauCubicFreeEnergy 0 1 1 2 1 = 0 := by norm_num [landauCubicFreeEnergy]

example : landauCubicFreeEnergy 0 1 1 2 0 = 0 := by norm_num [landauCubicFreeEnergy]

example : IsMinOn (landauCubicFreeEnergy 0 ((2 : ℝ) ^ 2 / (4 * 1)) 1 2) univ 1 :=
  (landauCubicFreeEnergy_isMinOn_iff_of_eq one_pos).mpr (Or.inr (by norm_num))

/-- Test 3: at `b = 0` the point `η = 3/2` has `G = −27/16 < 0 = G(0)`, consistent with the
theorem that every global minimizer lies above `η₁ = 1`. -/
example : landauCubicFreeEnergy 0 0 1 2 (3 / 2) = -27 / 16 := by
  norm_num [landauCubicFreeEnergy]

example (η : ℝ) (h : IsMinOn (landauCubicFreeEnergy 0 0 1 2) univ η) : 1 < η := by
  have := landauCubicFreeEnergy_isMinOn_gt one_pos two_pos (by norm_num) h
  norm_num at this
  exact this

/-- Test 3: the spinodal for `c = 1`, `d = 2` is `9/8`: a nonzero stationary point exists at
`b = 9/8` (it is `η = 3/4`) and not at `b = 2`. -/
example : HasDerivAt (landauCubicFreeEnergy 0 (9 / 8) 1 2) 0 (3 / 4) := by
  have hd : HasDerivAt (landauCubicFreeEnergy 0 (9 / 8) 1 2)
      (3 / 4 * (4 * 1 * (3 / 4) ^ 2 - 3 * 2 * (3 / 4) + 2 * (9 / 8))) (3 / 4) := by
    have hp : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) (n * (3 / 4 : ℝ) ^ (n - 1)) (3 / 4) :=
      fun n => hasDerivAt_pow n _
    have h := ((((hp 2).const_mul (9 / 8 : ℝ)).const_add (0 : ℝ)).sub
      ((hp 3).const_mul (2 : ℝ))).add ((hp 4).const_mul (1 : ℝ))
    convert h using 1 <;> [rfl; norm_num]
  convert hd using 1
  norm_num

example : ¬ ∃ η, η ≠ 0 ∧ HasDerivAt (landauCubicFreeEnergy 0 2 1 2) 0 η := by
  rw [exists_ne_zero_hasDerivAt_landauCubic_iff one_pos two_pos]; norm_num

end Coelestis.PhaseTransformations.Test
