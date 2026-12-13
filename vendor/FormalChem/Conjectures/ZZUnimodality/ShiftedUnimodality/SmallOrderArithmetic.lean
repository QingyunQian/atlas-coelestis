import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

namespace ZZUnimodalityProof

abbrev chooseFast := Nat.fast_choose

/-- Coefficient of (1+2t)^ν (1+t)^(n-2ν). -/
def matchingCoeff (n ν j : Nat) : Nat :=
  ((List.range (min ν j + 1)).map fun i => chooseFast ν i * 2^i * chooseFast (n-2*ν) (j-i)).sum

/-- Coefficient of (1+x)^j (2+x)^m. -/
def fiberCoeff (j m k : Nat) : Nat :=
  ((List.range (min j k + 1)).map fun i => chooseFast j i * chooseFast m (k-i) * 2^(m-(k-i))).sum

theorem choose_fast_eq (n k : ℕ) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

end ZZUnimodalityProof
