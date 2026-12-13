import Mathlib.Analysis.Matrix.Spectrum
import ChemPaperLib.QuantumChemistry.VariationalPrinciple

/-!
# QM-02 · Rayleigh–Ritz variational principle (proof)

Proofs of the statements in `CoelestisStatements/QuantumFoundations/Variational.lean`, under the same
names. They reuse FormalChem's `ChemPaperLib.QuantumChemistry.VariationalPrinciple`
(registry id `M3-VariationalPrinciple`), whose `groundEnergy` is `Finset.univ.inf'` of the
eigenvalues; the only work here is to identify that with `⨅ i, hH.eigenvalues i`.
-/

namespace Coelestis.QuantumFoundations

open ChemPaperLib.QuantumChemistry.VariationalPrinciple

/-- FormalChem's `groundEnergy` is the least eigenvalue written as an infimum. -/
private theorem groundEnergy_eq_iInf {n : ℕ} [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    groundEnergy H hH = ⨅ i, hH.eigenvalues i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  refine le_antisymm (le_ciInf fun i => Finset.inf'_le _ (Finset.mem_univ i)) ?_
  rw [groundEnergy, hj]
  exact ciInf_le (Set.finite_range _).bddBelow j

theorem rayleigh_ritz {n : ℕ} [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    (⨅ i, hH.eigenvalues i) ≤ (inner ℂ ψ (H.toEuclideanLin ψ)).re / ‖ψ‖ ^ 2 := by
  rw [← groundEnergy_eq_iInf]
  exact rayleigh_ge_groundEnergy H hH ψ hψ

theorem rayleigh_ritz_attained {n : ℕ} [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 ∧
      (inner ℂ ψ (H.toEuclideanLin ψ)).re = ⨅ i, hH.eigenvalues i := by
  obtain ⟨ψ, hnorm, hψ⟩ := groundEnergy_attained H hH
  refine ⟨ψ, hnorm, ?_⟩
  rw [← groundEnergy_eq_iInf, ← hψ]
  simp [rayleigh, hermOp, hnorm]

end Coelestis.QuantumFoundations
