import Coelestis.Bonding.LCAOHydrogenMolecularIon

/-!
# Tests for CB-01 · Minimal-basis LCAO secular problem for H₂⁺

Use a nonzero overlap `S = 1/2`. With `α = β = -3`, the in-phase and
out-of-phase values are `-4` and `0`. If `β = αS`, both values are `α`.
-/

namespace Coelestis.Bonding.Test

open scoped Matrix

/-- The overlap bounds hold together, and a nonzero vector realizes the energy `-4`. -/
example : ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ lcaoTwoSiteMatrix (-3) (-3) *ᵥ c =
    (-4 : ℝ) • (lcaoTwoSiteMatrix 1 (1 / 2) *ᵥ c) := by
  apply (lcao_h2plus_energy_iff (-3) (-3) (1 / 2) (-4) (by norm_num) (by norm_num)).mpr
  left
  norm_num

/-- With a nonzero overlap, the two coefficient vectors give different energies. -/
example : lcaoTwoSiteMatrix (-3) (-3) *ᵥ ![1, 1] =
      (-4 : ℝ) • (lcaoTwoSiteMatrix 1 (1 / 2) *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix (-3) (-3) *ᵥ ![1, -1] =
      (0 : ℝ) • (lcaoTwoSiteMatrix 1 (1 / 2) *ᵥ ![1, -1]) := by
  have hEven : (-3 + -3 : ℝ) / (1 + 1 / 2) = -4 := by norm_num
  have hOdd : (-3 - -3 : ℝ) / (1 - 1 / 2) = 0 := by norm_num
  simpa only [hEven, hOdd] using lcao_h2plus_eigenpairs (-3) (-3) (1 / 2)
    (by norm_num) (by norm_num)

/-- When the levels coincide, the generalized eigenvalue is unique. -/
example (E : ℝ) : (∃ c : Fin 2 → ℝ, c ≠ 0 ∧ lcaoTwoSiteMatrix (-3) (-3 / 2) *ᵥ c =
    E • (lcaoTwoSiteMatrix 1 (1 / 2) *ᵥ c)) ↔ E = -3 := by
  have hEven : (-3 + -3 / 2 : ℝ) / (1 + 1 / 2) = -3 := by norm_num
  have hOdd : (-3 - -3 / 2 : ℝ) / (1 - 1 / 2) = -3 := by norm_num
  rw [lcao_h2plus_energy_iff (-3) (-3 / 2) (1 / 2) E (by norm_num) (by norm_num),
    hEven, hOdd, or_self]

end Coelestis.Bonding.Test
