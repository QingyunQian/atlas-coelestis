import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Thermodynamics.OpenThermodynamics

namespace ChemPaperLib.Thermodynamics.StoichiometryBridge

open ChemPaperLib.Foundations
open Matrix

variable {X Y R ε : Type*} [Fintype X] [Fintype Y] [Fintype R]

/-- The internal species, reservoir species and electron row of an open system. -/
def openFullMatrix (N : OpenStoichiometry X Y R) : Matrix (X ⊕ (Y ⊕ Unit)) R ℤ :=
  Stoichiometry.fullStoichMatrix N.nuX N.nuY N.nuElectron

def openInternalMatrix (N : OpenStoichiometry X Y R) : Matrix X R ℤ := N.nuX

theorem internal_mulVec_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    Stoichiometry.castReal (openInternalMatrix N) *ᵥ v = blockFlux N.nuX v := rfl

theorem fullMatrix_internal_flux_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) ∘ Sum.inl = blockFlux N.nuX v := rfl

theorem fullMatrix_reservoir_flux_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) ∘ Sum.inr ∘ Sum.inl =
      blockFlux N.nuY v := rfl

variable (N : OpenStoichiometry X Y R) {E_full : Matrix ε (X ⊕ (Y ⊕ Unit)) ℤ}

theorem openSystem_full_element_conservation
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N)) (v : R → ℝ) :
    Stoichiometry.castReal E_full *ᵥ (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) = 0 :=
  (Stoichiometry.elementBalanced_iff_range_le_ker E_full _).mp h ⟨v, rfl⟩

theorem openSystem_full_element_conservation_on_compatClass
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N)) {x c : X ⊕ (Y ⊕ Unit) → ℝ}
    (hx : x - c ∈ Stoichiometry.stoichSubspace (Stoichiometry.castReal (openFullMatrix N))) :
    Stoichiometry.castReal E_full *ᵥ x = Stoichiometry.castReal E_full *ᵥ c :=
  Stoichiometry.element_conservation_on_compatClass h hx

/-- With both exchange blocks zero, the internal columns of the full element matrix
balance every reaction. -/
theorem internal_conservation_of_closed_reservoir_and_electron
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N))
    (hY : N.nuY = 0) (he : N.nuElectron = 0) :
    Stoichiometry.ElementBalanced (fun e i => E_full e (.inl i)) N.nuX := by
  intro e r
  have hb := h e r
  simp only [Fintype.sum_sum_type] at hb
  change (∑ i, E_full e (.inl i) * N.nuX i r) +
    ((∑ j, E_full e (.inr (.inl j)) * N.nuY j r) +
      ∑ u : Unit, E_full e (.inr (.inr u)) * N.nuElectron r) = 0 at hb
  simpa [hY, he] using hb

end ChemPaperLib.Thermodynamics.StoichiometryBridge
