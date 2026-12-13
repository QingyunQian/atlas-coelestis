import CoelestisStatements.Bonding.LCAOHydrogenMolecularIon

/-! CB-02: fixed-geometry two-configuration real Heitler–London secular model.
The exchange symmetry and matrix integrals are inputs; no molecular integral is evaluated. -/
namespace Coelestis.Bonding
open scoped Matrix

theorem heitler_london_eigenpairs (J K S : ℝ) (hS : S ^ 2 < 1) :
    lcaoTwoSiteMatrix J K *ᵥ ![1, 1] =
      ((J + K) / (1 + S ^ 2)) • (lcaoTwoSiteMatrix 1 (S ^ 2) *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix J K *ᵥ ![1, -1] =
      ((J - K) / (1 - S ^ 2)) • (lcaoTwoSiteMatrix 1 (S ^ 2) *ᵥ ![1, -1]) := by
  sorry

theorem heitler_london_order (J K S : ℝ) (hS : S ^ 2 < 1) :
    (J + K) / (1 + S ^ 2) < (J - K) / (1 - S ^ 2) ↔ K < S ^ 2 * J := by
  sorry
end Coelestis.Bonding
