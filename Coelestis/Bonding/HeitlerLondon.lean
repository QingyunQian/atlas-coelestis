import Coelestis.Bonding.LCAOHydrogenMolecularIon

/-!
# CB-02 · Two-configuration Heitler–London secular model

At fixed nuclear positions, the two covalent configurations have Hamiltonian
entries J and K and overlap S². The real projected model assumes |S| < 1.
The symmetric spatial energy and antisymmetric spatial energy are respectively
(J + K)/(1 + S²) and (J - K)/(1 - S²). Spin antisymmetry associates them
with singlet and triplet states; that association and the integrals are inputs,
not derived here. This does not prove a molecular ground-state ordering.
-/
namespace Coelestis.Bonding
open scoped Matrix

theorem heitler_london_eigenpairs (J K S : ℝ) (hS : S ^ 2 < 1) :
    lcaoTwoSiteMatrix J K *ᵥ ![1, 1] =
      ((J + K) / (1 + S ^ 2)) • (lcaoTwoSiteMatrix 1 (S ^ 2) *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix J K *ᵥ ![1, -1] =
      ((J - K) / (1 - S ^ 2)) • (lcaoTwoSiteMatrix 1 (S ^ 2) *ᵥ ![1, -1]) := by
  exact lcao_h2plus_eigenpairs J K (S ^ 2) (by nlinarith [sq_nonneg S]) hS

theorem heitler_london_order (J K S : ℝ) (hS : S ^ 2 < 1) :
    (J + K) / (1 + S ^ 2) < (J - K) / (1 - S ^ 2) ↔ K < S ^ 2 * J := by
  have hp : 0 < 1 + S ^ 2 := by positivity
  have hm : 0 < 1 - S ^ 2 := by linarith
  rw [div_lt_div_iff₀ hp hm]
  constructor <;> intro h <;> nlinarith
end Coelestis.Bonding
