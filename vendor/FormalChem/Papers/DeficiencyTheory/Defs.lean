import ChemPaperLib.Kinetics.MassAction
import ChemPaperLib.Dynamics.Flow

namespace Papers.DeficiencyTheory

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics

open scoped BigOperators

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  (k : Rates R)

/-- A global forward mass-action trajectory that stays positive and repeats after
some strictly positive period at every nonnegative time. -/
def IsPositivePeriodicSolution (x : ℝ → S → ℝ) : Prop :=
  IsGlobalForwardSolution (N.massActionVF k) (x 0) x ∧
  (∀ t ≥ 0, IsPos (x t)) ∧ ∃ T > 0, ∀ t ≥ 0, x (t + T) = x t

/-- The network admits a positive periodic trajectory, including a constant one
at a positive equilibrium. -/
def HasPositivePeriodicSolution : Prop :=
  ∃ x, IsPositivePeriodicSolution N k x

/-- One positive periodic trajectory takes distinct values at two forward times. -/
def HasNonconstantPositivePeriodicSolution : Prop :=
  ∃ x, IsPositivePeriodicSolution N k x ∧
    ∃ t₁ t₂, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ x t₁ ≠ x t₂

/-- Each linkage class has deficiency at most one, their deficiencies add to the
network deficiency, and each linkage class contains exactly one terminal strong
linkage class. Containment is witnessed by a complex representing both classes. -/
def DeficiencyOneHypotheses : Prop := by
  classical
  exact (∀ L : N.LinkageClass, N.linkageDeficiency L ≤ 1) ∧
    (∑ L : N.LinkageClass, N.linkageDeficiency L) = N.deficiency ∧
    ∀ L : N.LinkageClass, ∃! K : N.StrongLinkageClass,
      N.IsTerminalStrongLinkageClass K ∧
      ∃ a : C, N.linkageClassOf a = L ∧ N.strongClassOf a = K

end Papers.DeficiencyTheory
