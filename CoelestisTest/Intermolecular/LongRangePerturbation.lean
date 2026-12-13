import Coelestis.Intermolecular.LongRangePerturbation

/-!
# Tests for IM-02 · Long-range intermolecular perturbation theory

Each monomer has two levels, with excitation gaps 2 and 3. A Hermitian
perturbation has unit ground-state diagonal and unit transition elements
from the ground state to each of the other three product states. This
exercises all sectors of the quadratic shift with distinct denominators.
-/

namespace Coelestis.Intermolecular.Test

open FQChem.StatePrep.PerturbationTheory

private def energyA : Fin 2 → ℝ := ![0, 2]

private def energyB : Fin 2 → ℝ := ![0, 3]

private def ground : Fin 2 × Fin 2 := (0, 0)

private def interaction : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q ↦ if p = ground ∨ q = ground then 1 else 0

private theorem groundA_lt (a : Fin 2) (ha : a ≠ 0) : energyA 0 < energyA a := by
  fin_cases a <;> simp_all [energyA]

private theorem groundB_lt (b : Fin 2) (hb : b ≠ 0) : energyB 0 < energyB b := by
  fin_cases b <;> simp_all [energyB]

private theorem interaction_hermitian : interaction.IsHermitian := by
  ext p q
  by_cases h : p = ground ∨ q = ground
  · simp [interaction, Matrix.conjTranspose_apply, h, Or.symm h]
  · have h' : ¬(q = ground ∨ p = ground) := fun h' ↦ h (Or.symm h')
    simp [interaction, Matrix.conjTranspose_apply, h, h']

private theorem excitedLabel : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  decide

/-- Single excitations give induction on A and B. The double excitation contributes
only to dispersion, with the sum of both gaps in its denominator. -/
private theorem sector_values :
    inductionEnergyA energyA energyB interaction 0 0 = -(1 / 2) ∧
    inductionEnergyB energyA energyB interaction 0 0 = -(1 / 3) ∧
    dispersionEnergy energyA energyB interaction 0 0 = -(1 / 5) := by
  norm_num [inductionEnergyA, inductionEnergyB, dispersionEnergy, excitedLabel,
    longRangeTerm, productEnergy, interaction, ground, energyA, energyB]

/-- A non-vacuity witness with both claimed energy coefficients checked. -/
example : ∃ a b, CoefficientEquations (productEnergy energyA energyB) interaction ground
    a b 1 (-(31 / 30)) := by
  obtain ⟨⟨a, b, E₁, E₂, hCoeff⟩, hEnergy⟩ :=
    longRangePerturbation_coefficients energyA energyB interaction 0 0
      groundA_lt groundB_lt interaction_hermitian
  obtain ⟨hLinear, hQuadratic⟩ := hEnergy a b E₁ E₂ hCoeff
  obtain ⟨hA, hB, hDisp⟩ := sector_values
  have hFirst : E₁ = 1 := by simpa [interaction, ground] using hLinear
  have hSecond : E₂ = -(31 / 30) := by
    rw [hQuadratic, hA, hB, hDisp]
    push_cast
    ring
  exact ⟨a, b, hFirst ▸ hSecond ▸ hCoeff⟩

end Coelestis.Intermolecular.Test
