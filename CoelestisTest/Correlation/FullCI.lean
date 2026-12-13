import Coelestis.Correlation.FullCI

/-!
# Tests for CR-01 · Full configuration interaction

1. **The hypotheses can hold together** (the statements are not vacuous): the identity orbital
   matrix is unitary, there are determinants when `N ≤ K`, and a number-conserving Hamiltonian
   (here `N̂` itself) maps the `N`-electron space into itself.
2. **Known answers**: two electrons in four spin-orbitals give `C(4, 2) = 6` determinants and a
   six-dimensional `N`-electron space; the FCI matrix of `H = 1` is the identity (the determinants
   are orthonormal), so its eigenvalues, and the FCI energy, are all `1`.
-/

namespace Coelestis.Correlation.Test

open Matrix QM.ManyBody

/-- Test 1a: the identity orbital matrix is unitary. -/
theorem one_unitary {K : ℕ} : (1 : Matrix (Fin K) (Fin K) ℂ) ∈ unitaryGroup (Fin K) ℂ :=
  one_mem _

/-- Test 1b: the hypotheses of `fci_ground_state` / `fci_spectrum` are satisfiable:
`N̂` commutes with itself, so it maps the `N`-electron space into itself. -/
example : ∃ (u : Matrix (Fin 4) (Fin 4) ℂ) (H : FockOp 4), u ∈ unitaryGroup (Fin 4) ℂ ∧
    H.IsHermitian ∧ (2 ≤ 4) ∧ ∀ Ψ ∈ numSector 4 2, toFockCLM H Ψ ∈ numSector 4 2 :=
  ⟨1, numTot, one_unitary, numTot_isHermitian, by norm_num, numSector_invariant (Commute.refl _)⟩

/-- Test 2a: two electrons in four spin-orbitals: `C(4, 2) = 6` determinants. -/
example : Fintype.card (Conf 4 2) = 6 := by
  rw [Fintype.card_finset_len]
  rfl

/-- Test 2b: the two-electron space of four spin-orbitals is six-dimensional. -/
example : Module.finrank ℂ (numSector 4 2) = 6 := by
  rw [finrank_numSector]
  rfl

/-- Test 2c: the FCI matrix of `H = 1` is the identity, for any orthonormal orbitals. -/
theorem fciMatrix_one {K N : ℕ} {u : Matrix (Fin K) (Fin K) ℂ} (hu : u ∈ unitaryGroup (Fin K) ℂ) :
    fciMatrix N u (1 : FockOp K) = 1 := by
  ext S T
  have h := orthonormal_iff_ite.mp (slaterState_orthonormal (N := N) hu) S T
  simp only [fciMatrix, Matrix.of_apply, map_one, one_apply_eq_self, h]
  exact (Matrix.one_apply).symm

/-- Test 2d: for `H = 1` the FCI energy is `1` whenever there is a determinant. -/
example {K N : ℕ} [Nonempty (Conf K N)] {u : Matrix (Fin K) (Fin K) ℂ}
    (hu : u ∈ unitaryGroup (Fin K) ℂ) (hCI : (fciMatrix N u (1 : FockOp K)).IsHermitian) :
    (⨅ i, hCI.eigenvalues i) = 1 := by
  have hev : ∀ i, hCI.eigenvalues i = 1 := fun i => by
    have h : hCI.eigenvalues i ∈ spectrum ℝ (fciMatrix N u (1 : FockOp K)) :=
      hCI.eigenvalues_mem_spectrum_real i
    have h1 : spectrum ℝ (fciMatrix N u (1 : FockOp K)) = {1} := by
      rw [fciMatrix_one hu, spectrum.one_eq]
    rw [h1, Set.mem_singleton_iff] at h
    exact h
  simp [hev]

end Coelestis.Correlation.Test
