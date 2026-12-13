import Conjectures.ZZUnimodality.ShiftedUnimodality.TiltedMoments
import Mathlib.Data.Rat.Cast.Order

namespace ZZCatacondensedUnimod

structure RankBox where
  k : ℕ
  lo : ℚ
  hi : ℚ
  A : ℚ
  d : ℚ
  e : ℚ
  w : ℚ
  cut : ℕ
  deriving DecidableEq

namespace RankBox

def muLo (b : RankBox) := b.k * b.hi / (b.hi - 1)
def muHi (b : RankBox) := b.k * b.lo / (b.lo - 1)
def numerator (b : RankBox) (i : ℕ) : ℚ :=
  i.choose b.k - b.w * i.choose (b.k-1) - (1-b.w) * i.choose (b.k+1)
def upper (b : RankBox) (i : ℕ) :=
  max (b.d * (i-b.muLo)) (b.d * (i-b.muHi)) +
    b.e * (b.A*b.muHi - (max 0 (max (b.muLo-i) (i-b.muHi)))^2)
def lower (b : RankBox) (i : ℕ) :=
  b.numerator i / (if 0 ≤ b.numerator i then b.hi else b.lo)^i
def tailLower (b : RankBox) (i : ℕ) : ℚ :=
  -((i.choose (b.k-1) : ℚ) + i.choose (b.k+1)) / b.lo^i

def Valid (b : RankBox) : Prop :=
  1 < b.lo ∧ b.lo ≤ b.hi ∧ 0 ≤ b.A ∧ 0 ≤ b.e ∧ 0 ≤ b.w ∧ b.w ≤ 1 ∧
  b.k+1 ≤ b.cut ∧ b.muHi ≤ b.cut ∧ b.d ≤ 2*b.e*(b.cut-b.muHi) ∧
  (b.cut+1 : ℚ) ≤ b.lo*(b.cut-b.k) ∧ b.upper b.cut < b.tailLower b.cut ∧
  ∀ i : Fin b.cut, b.upper i < b.lower i
instance (b : RankBox) : Decidable b.Valid := by unfold Valid; infer_instance

end RankBox
end ZZCatacondensedUnimod
