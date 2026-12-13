import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Kinetics.Network

namespace ChemPaperLib.Kinetics

open ChemPaperLib.Foundations Matrix

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

namespace StoichiometryBridge

/-- The affine stoichiometric compatibility class through `c`. -/
def CompatClass (c : S → ℝ) : Set (S → ℝ) := {x | x - c ∈ N.stoichSubspace}

end StoichiometryBridge

namespace ReactionNetwork
export StoichiometryBridge (CompatClass)
end ReactionNetwork

namespace StoichiometryBridge

/-- The integer net change of each species in each reaction. This map is forward-only:
adding the same species counts on both sides preserves the column, so the original
reactant and product complexes cannot be recovered from it. -/
def netStoichMatrix : Matrix S R ℤ :=
  Matrix.of fun s r => (N.complexVec (N.target r) s : ℤ) - (N.complexVec (N.source r) s : ℤ)

theorem castReal_netStoichMatrix_col_eq_rxnVec (r : R) :
    (Stoichiometry.castReal (netStoichMatrix N)).col r = N.rxnVec r := by
  funext s
  simp [Matrix.col, netStoichMatrix, ReactionNetwork.rxnVec]

theorem stoichSubspace_netStoichMatrix_eq :
    Stoichiometry.stoichSubspace (Stoichiometry.castReal (netStoichMatrix N)) = N.stoichSubspace := by
  rw [Stoichiometry.stoichSubspace_eq_span_cols, ReactionNetwork.stoichSubspace,
    funext (castReal_netStoichMatrix_col_eq_rxnVec N)]

theorem conservation_on_compatClass {x c y : S → ℝ} (hx : x ∈ N.CompatClass c)
    (hy : y ∈ Stoichiometry.conservationSubspace (Stoichiometry.castReal (netStoichMatrix N))) :
    dotProduct y x = dotProduct y c := by
  apply Stoichiometry.conservation_on_compatClass _ hy
  rwa [stoichSubspace_netStoichMatrix_eq]

theorem conservation_on_posCompatClass {x c y : S → ℝ} (hx : N.PosCompatClass c x)
    (hy : y ∈ Stoichiometry.conservationSubspace (Stoichiometry.castReal (netStoichMatrix N))) :
    dotProduct y x = dotProduct y c :=
  conservation_on_compatClass N hx.2 hy

theorem elementBalanced_conservation_on_compatClass {ε : Type*} {E : Stoichiometry.ElementMatrix ε S}
    {x c : S → ℝ} (h : Stoichiometry.ElementBalanced E (netStoichMatrix N))
    (hx : x ∈ N.CompatClass c) : Stoichiometry.castReal E *ᵥ x = Stoichiometry.castReal E *ᵥ c := by
  apply Stoichiometry.element_conservation_on_compatClass h
  rwa [stoichSubspace_netStoichMatrix_eq]

theorem rank_netStoichMatrix_eq_finrank_stoichSubspace :
    Matrix.rank (Stoichiometry.castReal (netStoichMatrix N)) = Module.finrank ℝ N.stoichSubspace := by
  rw [← stoichSubspace_netStoichMatrix_eq N]
  exact (Matrix.finrank_range_mulVecLin _).symm

theorem finrank_conservationSubspace_add_stoichRank :
    Module.finrank ℝ (Stoichiometry.conservationSubspace (Stoichiometry.castReal (netStoichMatrix N))) +
      Module.finrank ℝ N.stoichSubspace = Fintype.card S := by
  rw [← rank_netStoichMatrix_eq_finrank_stoichSubspace N]
  exact Stoichiometry.finrank_conservationSubspace_add_rank _

end StoichiometryBridge
end ChemPaperLib.Kinetics
