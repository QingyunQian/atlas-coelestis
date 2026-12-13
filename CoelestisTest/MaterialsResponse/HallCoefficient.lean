import Coelestis.MaterialsResponse.HallCoefficient
import Mathlib.Tactic.NormNum

/-!
# MR-02 · A nonzero-current Hall configuration and its signed coefficient

Take `n = 2`, `e = 3`, `m = 4`, `τ = 2`, `B = 5` and `v = (−2, 0)`.
The fields `Eₓ = 4/3` and `Eᵧ = −10` satisfy both force equations. The conventional
current is `(12, 0)`, giving `Eᵧ/(jₓ B) = −1/6`.
-/

namespace Coelestis.MaterialsResponse.Test

private theorem hallSteadyWitness : DrudeHallSteadyState 3 4 2 5 (4 / 3) (-10) (-2) 0 := by
  constructor <;> norm_num

private theorem hallOpenWitness : drudeHallCurrent 2 3 0 = 0 := by
  norm_num [drudeHallCurrent]

private theorem hallCurrentWitness : drudeHallCurrent 2 3 (-2) = 12 := by
  norm_num [drudeHallCurrent]

example : (-10 : ℝ) / (drudeHallCurrent 2 3 (-2) * 5) = -1 / 6 := by
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    drude_hall_coefficient (by norm_num) (by norm_num) hallSteadyWitness
      hallOpenWitness (by rw [hallCurrentWitness]; norm_num) (by norm_num)

end Coelestis.MaterialsResponse.Test
