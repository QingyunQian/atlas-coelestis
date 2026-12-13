import Coelestis.AMOPhysics.BreitRabi

/-!
# Tests for AM-08 · Breit–Rabi formula (J = 1/2)

1. **Known answer (spin-1/2 ladder).** `⟨+1/2| J₊ |−1/2⟩ = √(3/4 + 1/4) = 1`.
2. **Known answer (zero-field block, hydrogen-like).** For `A = 1`, `I = 1/2`, `B = 0`, `m = 0`
   the block is `[[−1/4, 1/2], [1/2, −1/4]]`. The Breit–Rabi energies are `1/4` (the `F = 1`
   level `A/4`) and `−3/4` (the `F = 0` level `−3A/4`), and `(1, 1)` is an eigenvector for
   `1/4`.
3. **The hypotheses can hold together.** `A = 1`, `I = 1/2`, `m = 0` satisfy `A ≠ 0` and
   `|m| < I + 1/2`, so `breitRabiBlock_hasEigenvector` applies.
4. **Known answer (stretched state).** For `A = 1`, `I = 1/2`, `g_J μ_B = 2`, `g_I μ_N = 0`,
   `B = 1`, `σ = 1`, the state `|m_I = 1/2, m_J = 1/2⟩` has energy `1/4 + 1 = 5/4`. The formula
   gives the same: `x = 2`, `−1/4 + (1/2) √(1 + 4 + 4) = 5/4`.
5. **Agreement with Stoodfast.** At `h = ν = 1` and `A(I + 1/2) = 1` the theorem
   `breitRabiEnergy_eq_stoodfast` applies.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics Matrix

/-- Test 1: the spin-1/2 ladder element is `1`. -/
example : ladderUp (1 / 2) (-1 / 2) = 1 := by
  norm_num [ladderUp]

/-- Test 2: the zero-field block for `I = 1/2`, `m = 0`. -/
example (gJ μB gI μN : ℝ) :
    breitRabiBlock 1 (1 / 2) gJ μB gI μN 0 0 = !![-1 / 4, 1 / 2; 1 / 2, -1 / 4] := by
  have h : ladderUp (1 / 2) (-(1 / 2)) = 1 := by norm_num [ladderUp]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [breitRabiBlock, h]

/-- Test 2: the zero-field Breit–Rabi energies are `A/4` and `−3A/4`. -/
example (gJ μB gI μN : ℝ) :
    breitRabiEnergy 1 (1 / 2) gJ μB gI μN 0 0 1 = 1 / 4 ∧
      breitRabiEnergy 1 (1 / 2) gJ μB gI μN 0 0 (-1) = -3 / 4 := by
  constructor <;> norm_num [breitRabiEnergy, breitRabiX, hfsSplitting]

/-- Test 2: `(1, 1)` is an eigenvector of the zero-field block with eigenvalue `1/4`. -/
example (gJ μB gI μN : ℝ) :
    breitRabiBlock 1 (1 / 2) gJ μB gI μN 0 0 *ᵥ ![1, 1] = (1 / 4 : ℝ) • ![1, 1] := by
  have h : ladderUp (1 / 2) (-(1 / 2)) = 1 := by norm_num [ladderUp]
  ext i; fin_cases i <;>
    norm_num [breitRabiBlock, h, mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 3: the hypotheses hold together and the theorem produces an eigenvector. -/
example (gJ μB gI μN B : ℝ) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ breitRabiBlock 1 (1 / 2) gJ μB gI μN B 0 *ᵥ v =
      breitRabiEnergy 1 (1 / 2) gJ μB gI μN B 0 1 • v :=
  breitRabiBlock_hasEigenvector 1 (1 / 2) gJ μB gI μN B 0 1 one_ne_zero (by norm_num)
    (Or.inl rfl)

/-- Test 4: the stretched-state energy, directly. -/
example : stretchedEnergy 1 (1 / 2) 2 1 0 0 1 1 = 5 / 4 := by
  norm_num [stretchedEnergy]

/-- Test 4: the upper Breit–Rabi branch at `m = I + 1/2` gives the same value. -/
example : breitRabiEnergy 1 (1 / 2) 2 1 0 0 1 1 1 = 5 / 4 := by
  have h : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [breitRabiEnergy, breitRabiX, hfsSplitting, h]

/-- Test 4: the stretched-state theorem applies with these parameters. -/
example : stretchedEnergy 1 (1 / 2) 2 1 0 0 1 1 =
      breitRabiEnergy 1 (1 / 2) 2 1 0 0 1 (1 * (1 / 2 + 1 / 2)) 1 ∨
    stretchedEnergy 1 (1 / 2) 2 1 0 0 1 1 =
      breitRabiEnergy 1 (1 / 2) 2 1 0 0 1 (1 * (1 / 2 + 1 / 2)) (-1) :=
  stretchedEnergy_eq_breitRabi 1 (1 / 2) 2 1 0 0 1 1 one_ne_zero (by norm_num) (Or.inl rfl)

/-- Test 5: agreement with Stoodfast's definition at `h = ν = 1`, `A = 1`, `I = 1/2`. -/
example (gJ μB gI B m : ℝ) :
    breitRabiEnergy 1 (1 / 2) gJ μB gI μB B m 1 =
      Stoodfast.Fields.Quantum.breitRabi 1 1 (1 / 2) gJ gI μB m B :=
  breitRabiEnergy_eq_stoodfast 1 (1 / 2) gJ μB gI B m 1 1 (by norm_num [hfsSplitting])

end Coelestis.AMOPhysics.Test
