import Coelestis.SolidElectronic.MonkhorstPack

/-!
# Tests for BS-13 · Fourier averages on Monkhorst–Pack grids

Enumerate the two-point grid directly to check the first mode and the first alias.
Also instantiate the low-mode theorem on a non-square product grid with a negative coordinate.
-/

namespace Coelestis.SolidElectronic.Test

open scoped BigOperators

private theorem coordinate_two_zero : monkhorstPackCoordinate 2 0 = -(1 / 4) := by
  norm_num [monkhorstPackCoordinate, monkhorstPackShift]

private theorem coordinate_two_one : monkhorstPackCoordinate 2 1 = 1 / 4 := by
  norm_num [monkhorstPackCoordinate, monkhorstPackShift]

/-- The phases on the two-point grid are −i and i for the first mode. -/
example : (∑ j : Fin 2, latticeFourierMode 1 (monkhorstPackCoordinate 2 j)) / (2 : ℂ) = 0 := by
  rw [Fin.sum_univ_two, coordinate_two_zero, coordinate_two_one]
  unfold latticeFourierMode
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * 1 * -(1 / 4)) =
      -(Real.pi : ℂ) / 2 * Complex.I by ring,
    show (2 * (Real.pi : ℂ) * Complex.I * 1 * (1 / 4)) =
      (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_neg_pi_div_two_mul_I, Complex.exp_pi_div_two_mul_I]
  simp

/-- Both phases are −1 for the first aliased mode on the same grid. -/
example : (∑ j : Fin 2, latticeFourierMode 2 (monkhorstPackCoordinate 2 j)) / (2 : ℂ) = -1 := by
  rw [Fin.sum_univ_two, coordinate_two_zero, coordinate_two_one]
  unfold latticeFourierMode
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * 2 * -(1 / 4)) =
      -((Real.pi : ℂ) * Complex.I) by ring,
    show (2 * (Real.pi : ℂ) * Complex.I * 2 * (1 / 4)) =
      (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  norm_num

/-- A 2-by-3 grid and a nonzero mode in its low-frequency box witness the hypotheses. -/
example : monkhorstPackAverage 2 ![2, 3] ![1, -2] = 0 := by
  have hq (i : Fin 2) : 0 < (![2, 3] : Fin 2 → ℕ) i := by
    fin_cases i <;> decide
  have hlow (i : Fin 2) : ((![1, -2] : Fin 2 → ℤ) i).natAbs < (![2, 3] : Fin 2 → ℕ) i := by
    fin_cases i <;> decide
  have hmode : (![1, -2] : Fin 2 → ℤ) ≠ 0 := by
    intro h
    have hfirst := congrFun h 0
    simp at hfirst
  rw [monkhorstPack_average_low _ _ hq _ hlow, ite_eq_right hmode]

end Coelestis.SolidElectronic.Test
