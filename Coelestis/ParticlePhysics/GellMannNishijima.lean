import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PP-02 · Light-flavour Gell-Mann–Nishijima relation

The three light quark flavours carry independently specified electric charge `Q` (in units of
the elementary charge), third component of flavour isospin `I₃`, baryon number `B` and
strangeness `S`. Antiquarks reverse these signed labels. With the light-flavour convention
`Y = B + S`, the relation is `Q = I₃ + Y / 2`. Each composite label is its constituent sum.

Proof sketch: check the rational table for the six constituents, then add the identities by list
induction. The setting includes valence flavour assignments for mesons and baryons. It excludes
heavier flavours, electroweak hypercharge, and the existence or dynamics of bound states.
Catalogue propositions PP-02.1 and PP-02.2.
-/

namespace Coelestis.ParticlePhysics

/-- The three light quark flavours. -/
inductive LightFlavour where
  | up | down | strange

/-- A light quark or antiquark with a specified flavour. -/
inductive LightConstituent where
  | quark (flavour : LightFlavour)
  | antiquark (flavour : LightFlavour)

namespace LightConstituent

/-- A signed additive label on an antiquark is the negative of the corresponding quark label. -/
def signed (label : LightFlavour → ℚ) : LightConstituent → ℚ
  | .quark flavour => label flavour
  | .antiquark flavour => -label flavour

/-- The electric charge in units of the elementary charge. -/
def electricCharge : LightConstituent → ℚ := signed fun
  | .up => 2 / 3
  | .down | .strange => -1 / 3

/-- The third component of flavour isospin. -/
def isospinThird : LightConstituent → ℚ := signed fun
  | .up => 1 / 2
  | .down => -1 / 2
  | .strange => 0

/-- The baryon number, one third for a quark and minus one third for an antiquark. -/
def baryonNumber : LightConstituent → ℚ := signed fun _ => 1 / 3

/-- The strangeness, minus one for a strange quark and plus one for its antiquark. -/
def strangeness : LightConstituent → ℚ := signed fun
  | .up | .down => 0
  | .strange => -1

/-- Additive quantum numbers of a finite constituent list. -/
def total (label : LightConstituent → ℚ) (constituents : List LightConstituent) : ℚ :=
  (constituents.map label).sum

end LightConstituent

open LightConstituent

/-- PP-02.1: The six light quark and antiquark assignments satisfy Gell-Mann–Nishijima. -/
theorem gellMannNishijima_constituent (q : LightConstituent) :
    electricCharge q = isospinThird q + (baryonNumber q + strangeness q) / 2 := by
  cases q with
  | quark flavour =>
      cases flavour <;> norm_num [electricCharge, isospinThird, baryonNumber, strangeness, signed]
  | antiquark flavour =>
      cases flavour <;> norm_num [electricCharge, isospinThird, baryonNumber, strangeness, signed]

/-- PP-02.2: Additivity gives Gell-Mann–Nishijima for each finite light-flavour composition. -/
theorem gellMannNishijima_composite (constituents : List LightConstituent) :
    total electricCharge constituents = total isospinThird constituents +
      (total baryonNumber constituents + total strangeness constituents) / 2 := by
  induction constituents with
  | nil => simp [total]
  | cons q constituents ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [gellMannNishijima_constituent q, ih]
      ring

end Coelestis.ParticlePhysics
