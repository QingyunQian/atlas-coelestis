import Coelestis.ExcitedStates.ConfigurationInteractionSingles

/-!
# Tests for ES-01 · Configuration interaction singles

With one electron in two spin orbitals, take the occupied reference orbital to have energy
one and the other orbital to have energy zero. The reference is stationary and its coupling
to the single is zero. The single nevertheless has lower energy.
-/

namespace Coelestis.ExcitedStates.Test

open Matrix QM.ManyBody
open scoped ComplexOrder

private abbrev reference : Finset (Fin 2) := {0}

private noncomputable def orbitalHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1

private noncomputable def singleConfiguration : SingleConfiguration reference :=
  ⟨⟨{1}, by simp [reference]⟩, 0, by simp [reference], 1, by decide, by simp [reference]⟩

private theorem hamiltonian_hermitian : (ham orbitalHamiltonian 0).IsHermitian := by
  have hh : ham orbitalHamiltonian 0 = (cre (0 : Fin 2) * ann 0) := by
    simp [ham, twoBody, orbitalHamiltonian, oneBody_single]
  rw [hh, ann]
  exact isHermitian_mul_conjTranspose_self _

private theorem stationary : HFStationary orbitalHamiltonian 0 1 reference := by
  apply (hfStationary_iff_singleCouplings_zero orbitalHamiltonian 0 (one_mem _)
    reference hamiltonian_hermitian).mpr
  intro i hi a ha
  rw [slaterState_one, slaterState_one, slaterCondon_single _ _ hi ha]
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  have ha0 : a ≠ 0 := fun e => ha (Finset.mem_singleton.mpr e)
  simp [orbitalHamiltonian, hi0, Ne.symm ha0]

example : (ham orbitalHamiltonian 0).IsHermitian ∧
    HFStationary orbitalHamiltonian 0 1 reference :=
  ⟨hamiltonian_hermitian, stationary⟩

private theorem reference_energy :
    referenceEnergy reference 1 (ham orbitalHamiltonian 0) = 1 := by
  change inner ℂ (slaterState 1 reference)
    (toFockCLM (ham orbitalHamiltonian 0) (slaterState 1 reference)) = 1
  rw [slaterState_one, slaterCondon_diag]
  simp [reference, orbitalHamiltonian]

private theorem single_energy :
    cisMatrix reference 1 (ham orbitalHamiltonian 0) singleConfiguration singleConfiguration = 0 := by
  change inner ℂ (slaterState 1 ({1} : Finset (Fin 2)))
    (toFockCLM (ham orbitalHamiltonian 0) (slaterState 1 ({1} : Finset (Fin 2)))) = 0
  rw [slaterState_one, slaterCondon_diag]
  norm_num [orbitalHamiltonian, Matrix.single]

example : ¬ (referenceSinglesMatrix reference 1 (ham orbitalHamiltonian 0) -
    referenceEnergy reference 1 (ham orbitalHamiltonian 0) • 1).PosSemidef := by
  intro hPos
  have hDiag := hPos.diag_nonneg (i := Sum.inr singleConfiguration)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hDiag
  change 0 ≤ cisMatrix reference 1 (ham orbitalHamiltonian 0) singleConfiguration singleConfiguration -
    referenceEnergy reference 1 (ham orbitalHamiltonian 0) at hDiag
  rw [single_energy, reference_energy] at hDiag
  norm_num at hDiag

end Coelestis.ExcitedStates.Test
