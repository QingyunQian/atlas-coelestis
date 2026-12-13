import Conjectures.CatalysisHopfERK.ERK.Stoichiometry
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]
abbrev Network (R : Type) [Fintype R] [DecidableEq R] := ReactionNetwork (Fin 12) ComplexLabel R

def monomialDerivative (a : Fin 12 → ℕ) (x : State) : State →L[ℝ] ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, x j ^ a j) •
    ((a i • x i ^ (a i - 1)) • ContinuousLinearMap.proj (R := ℝ) i)

theorem hasFDerivAt_monomial (a : Fin 12 → ℕ) (x : State) :
    HasFDerivAt (monomial a) (monomialDerivative a x) x :=
  HasFDerivAt.finsetProd fun i _ => (hasFDerivAt_apply i x).pow (a i)

def erkFDeriv (N : Network R) (k : Rates R) (x : State) : State →L[ℝ] State :=
  ∑ r, (k r • monomialDerivative (N.complexVec (N.source r)) x).smulRight (N.rxnVec r)

theorem hasFDerivAt_erk (N : Network R) (k : Rates R) (x : State) :
    HasFDerivAt (N.massActionVF k) (erkFDeriv N k x) x := by
  simp_rw [funext (N.massActionVF_eq_sum k)]
  exact HasFDerivAt.fun_sum fun r _ =>
    ((hasFDerivAt_monomial _ x).const_mul (k r)).smul_const (N.rxnVec r)

theorem erkFDeriv_mem (N : Network R) (k : Rates R) (x v : State) :
    erkFDeriv N k x v ∈ N.stoichSubspace := by
  simp only [erkFDeriv, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩)

def stoichEquiv (N : Network R) (hN : N.stoichSubspace = LinearMap.ker conservationMap) :
    (Fin 9 → ℝ) ≃ₗ[ℝ] N.stoichSubspace where
  toFun v := ⟨liftCoords v, by
    rw [hN, LinearMap.mem_ker]
    change totals _ = _
    rw [liftCoords_apply]
    ext <;> simp [totals,totalSubstrate,totalKinase,totalPhosphatase] <;> ring⟩
  invFun v := tailCoords v.val
  left_inv := tail_lift
  right_inv v := Subtype.ext (lift_tail (hN ▸ v.property))
  map_add' v w := Subtype.ext (map_add liftCoords v w)
  map_smul' a v := Subtype.ext (map_smul liftCoords a v)

def stoichBasis (N : Network R) (hN : N.stoichSubspace = LinearMap.ker conservationMap) :
    Module.Basis (Fin 9) ℝ N.stoichSubspace :=
  (Pi.basisFun ℝ (Fin 9)).map (stoichEquiv N hN)

def reducedJacMat (N : Network R) (k : Rates R) (x : State) : Matrix (Fin 9) (Fin 9) ℝ :=
  LinearMap.toMatrix' (tailCoords.comp ((erkFDeriv N k x).toLinearMap.comp liftCoords))

theorem reducedJacMat_conjugacy (N : Network R) (hN : N.stoichSubspace = LinearMap.ker conservationMap)
    (k : Rates R) (x : State) (v : Fin 9 → ℝ) :
    (stoichEquiv N hN ((reducedJacMat N k x).mulVec v)).val =
      erkFDeriv N k x (stoichEquiv N hN v).val := by
  rw [reducedJacMat, LinearMap.toMatrix'_mulVec]
  exact lift_tail (hN ▸ erkFDeriv_mem N k x _)

def IsHurwitzStable (N : Network R) (k : Rates R) (x : State) : Prop :=
  N.IsPosEquilibrium k x ∧ ∀ (ev : ℂ) (v : Fin 9 → ℂ), v ≠ 0 →
    ((reducedJacMat N k x).map Complex.ofReal).mulVec v = ev • v → ev.re < 0

end
end CatalysisHopfERK.ERK
