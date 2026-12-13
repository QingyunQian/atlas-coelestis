import ChemPaperLib.Kinetics.MassAction
import ChemPaperLib.Dynamics.Flow
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Papers.NonIdealCRNT

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics

open scoped BigOperators Matrix

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- Interaction quadratic form `v ⬝ (G v)`. -/
def interQuad (G : Matrix S S ℝ) (v : S → ℝ) : ℝ := v ⬝ᵥ (G *ᵥ v)

/-- Logarithm of the activity of species `i`. -/
def activityLog (G : Matrix S S ℝ) (x : S → ℝ) (i : S) : ℝ :=
  Real.log (x i) + (G *ᵥ x) i

/-- Non-ideal activity of a complex: ideal monomial times the lateral-interaction
Boltzmann factor `exp (Σ_i y_{ci} (G x)_i)`. -/
def nonIdealActivity (N : ReactionNetwork S C R) (G : Matrix S S ℝ) (x : S → ℝ)
    (c : C) : ℝ :=
  monomial (N.complexVec c) x *
    Real.exp (∑ i, (N.complexVec c i : ℝ) * (G *ᵥ x) i)

/-- Non-ideal complex balance: complex inflow equals complex outflow in activities. -/
def IsNonIdealComplexBalanced (N : ReactionNetwork S C R) (G : Matrix S S ℝ)
    (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ N.laplacian k (nonIdealActivity N G x) = 0

/-- The non-ideal reaction vector field. -/
def nonIdealVF (N : ReactionNetwork S C R) (G : Matrix S S ℝ) (k : Rates R)
    (x : S → ℝ) : S → ℝ :=
  N.complexMap (N.laplacian k (nonIdealActivity N G x))

/-- Relative free energy of `x` with respect to the reference state `c`:
ideal Horn–Jackson entropy plus the lateral-interaction energy. For symmetric G on the
positive orthant, the Hessian adds G to the ideal diagonal curvature. Its
positivity is the analogue of the Helmholtz criterion in LegendreStability. -/
def generalizedFreeEnergy (G : Matrix S S ℝ) (c x : S → ℝ) : ℝ :=
  hornJacksonEnergy c x + (1 / 2) * interQuad G (x - c)

/-- Ratio of complex activities relative to the reference concentration. -/
def activityRatio (N : ReactionNetwork S C R) (G : Matrix S S ℝ) (c x : S → ℝ)
    (j : C) : ℝ := nonIdealActivity N G x j / nonIdealActivity N G c j

/-- Reversible first-order exchange A ⇄ B, with complexes in species order. -/
def exchangeNetwork : ReactionNetwork (Fin 2) (Fin 2) (Fin 2) where
  complexVec := ![![1, 0], ![0, 1]]
  source := ![0, 1]
  target := ![1, 0]

/-- Model hypotheses for the non-ideal complex-balanced system. -/
structure ModelAssumptions (N : ReactionNetwork S C R) (G : Matrix S S ℝ) (k : Rates R) : Prop where
  symmetric : Gᵀ = G
  psd : ∀ v, 0 ≤ interQuad G v
  posRates : PosRates k
  existsBalanced : ∃ c, IsPos c ∧ IsNonIdealComplexBalanced N G k c

end

end Papers.NonIdealCRNT
