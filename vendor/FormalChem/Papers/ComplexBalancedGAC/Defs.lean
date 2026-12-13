import ChemPaperLib.Kinetics.MassAction
import ChemPaperLib.Dynamics.Flow

namespace Papers.ComplexBalancedGAC

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics

open scoped BigOperators Topology
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

abbrev ComplexBalancedGACAt (N : ReactionNetwork S C R) (k : Rates R) (x₀ : S → ℝ) : Prop :=
  ChemPaperLib.Dynamics.ComplexBalancedGACAt N k x₀

/-- The stoichiometric space of one merged embedded linkage class (Wiuf Section 3). -/
def embeddedClassStoich (N : ReactionNetwork S C R) (σ : Finset S)
    (L : (N.embeddedNetwork σ).LinkageClass) : Submodule ℝ (σ → ℝ) :=
  (N.embeddedNetwork σ).linkageStoichSubspace L

/-- Wiuf's condition (b), including minimal singleton classes with only loops.
Minimality is over all active embedded complexes, not over the original classes. -/
def WiufDiamondCondition (N : ReactionNetwork S C R) (σ : Finset S) : Prop :=
  ∀ L : (N.embeddedNetwork σ).LinkageClass,
    N.IsMinimalActiveEmbeddedClass σ L →
      ∃ v : σ → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧ v ∈ embeddedClassStoich N σ L

end
end Papers.ComplexBalancedGAC
