import Coelestis.Biochemistry.MonodWymanChangeux

/-!
# Tests for BC-05 · Monod–Wyman–Changeux model

1. **Non-vacuity**: `n = 2`, `L = 1`, `c = 1/2`, `α = 1` satisfy every hypothesis of
   `mwc_hill_coefficient_gt_one` with finite positive dissociation-constant ratio.
2. **Known answers in the limiting `c = 0` case**, computed directly from the site-counting
   definitions: `P = 1 + 2 + 1 + 1 = 5`, mean bound sites `= 0·1 + 1·2 + 2·1 = 4`, so
   `Ȳ = 4/(2·5) = 2/5`; the Hill coefficient is `1 + 1/(2·3) = 7/6`. The positive `c = 1/2`
   dimer above is only the non-vacuity witness.
-/

namespace Coelestis.Biochemistry.Test

open Coelestis.Biochemistry

/-- Test 1: the hypotheses of the positive-cooperativity theorem hold together. -/
example : 1 < mwcHillCoefficient 2 1 (1 / 2) 1 :=
  mwc_hill_coefficient_gt_one 2 le_rfl 1 (1 / 2) 1 one_pos (by norm_num) (by norm_num) one_pos

/-- Known answer in the limiting `c = 0` case: site-counting binding polynomial of the dimer. -/
example : mwcPartition 2 1 0 1 = 5 := by
  simp [mwcPartition, Finset.sum_range_succ, Nat.choose]
  norm_num

/-- Known answer in the limiting `c = 0` case: saturation `2/5`, from the definitions. -/
example : mwcSaturation 2 1 0 1 = 2 / 5 := by
  simp [mwcSaturation, mwcPartition, mwcBoundSites, Finset.sum_range_succ, Nat.choose]
  norm_num

/-- Known answer in the limiting `c = 0` case: Hill coefficient `7/6`. -/
example : mwcHillCoefficient 2 1 0 1 = 7 / 6 := by
  rw [mwc_hill_coefficient_eq 2 (by norm_num) 1 0 1 zero_le_one le_rfl one_pos]
  norm_num

/-- One site: Hill coefficient `1` and the Langmuir constant `K = (1+Lc)/(1+L)`. -/
example : mwcHillCoefficient 1 3 (1 / 3) 2 = 1 :=
  mwc_hill_coefficient_one 3 (1 / 3) 2 (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Biochemistry.Test
