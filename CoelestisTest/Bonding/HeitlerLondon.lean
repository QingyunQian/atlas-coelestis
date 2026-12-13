import Coelestis.Bonding.HeitlerLondon

/-! Independent numerical check of the two symmetry energies and ordering. -/
namespace Coelestis.Bonding
open scoped Matrix
example : ((0:ℝ)^2 < 1) ∧ ((2:ℝ) + (-1)) / (1 + 0^2) = 1 ∧
    ((2:ℝ) - (-1)) / (1 - 0^2) = 3 := by norm_num
example : ((2:ℝ) + (-1)) / (1 + 0^2) < ((2:ℝ) - (-1)) / (1 - 0^2) := by norm_num

/-- Instantiate both symmetry eigenpairs at the same known-answer parameters. -/
example : lcaoTwoSiteMatrix 2 (-1) *ᵥ ![1, 1] =
    (1 : ℝ) • (lcaoTwoSiteMatrix 1 0 *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix 2 (-1) *ᵥ ![1, -1] =
    (3 : ℝ) • (lcaoTwoSiteMatrix 1 0 *ᵥ ![1, -1]) := by
  have h := heitler_london_eigenpairs 2 (-1) 0 (by norm_num)
  norm_num at h ⊢
  exact h

example : ((2 : ℝ) + (-1)) / (1 + 0^2) < ((2 : ℝ) - (-1)) / (1 - 0^2) := by
  apply (heitler_london_order 2 (-1) 0 (by norm_num)).2
  norm_num
end Coelestis.Bonding
