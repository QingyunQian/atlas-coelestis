import ChemPaperLib.Kinetics.MassAction
import Mathlib

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Filter
open scoped Topology Matrix
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

structure IsIsolatedIntermediateMotif (Y : S) (f r o : R) : Prop where
  distinct : f ≠ r ∧ f ≠ o ∧ r ≠ o
  intermediate : N.complexVec (N.target f) = Pi.single Y 1
  endpoints : N.source r = N.target f ∧ N.source o = N.target f ∧ N.target r = N.source f
  absent : N.complexVec (N.source f) Y = 0 ∧ N.complexVec (N.target o) Y = 0
  isolated : ∀ c ≠ N.target f, N.complexVec c Y = 0

/-- Additional hypothesis when all channels outside the motif avoid its intermediate. -/
def OnlyIntermediateChannels (f r o : R) : Prop :=
  ∀ j, (N.source j = N.target f ∨ N.target j = N.target f) → j = f ∨ j = r ∨ j = o

def removeReaction (r : R) : ReactionNetwork S C {j : R // j ≠ r} where
  complexVec := N.complexVec
  source j := N.source j.val
  target j := N.target j.val

def monomialD (y : S → ℕ) (x : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, x j ^ y j) •
    ((y i • x i ^ (y i - 1)) • ContinuousLinearMap.proj i)

theorem hasFDerivAt_monomial (y : S → ℕ) (x : S → ℝ) :
    HasFDerivAt (monomial y) (monomialD y x) x :=
  HasFDerivAt.finsetProd (fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).hasFDerivAt).pow (y i))

def fieldD (k : Rates R) (x : S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ r, N.rxnVec r i •
    (k r • monomialD (N.complexVec (N.source r)) x)

def massActionJac (k : Rates R) (x : S → ℝ) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fieldD N k x).toLinearMap

theorem hasFDerivAt_massActionVF (k : Rates R) (x : S → ℝ) :
    HasFDerivAt (N.massActionVF k)
      ((Matrix.toLin' (massActionJac N k x)).toContinuousLinearMap) x := by
  rw [massActionJac, Matrix.toLin'_toMatrix']
  change HasFDerivAt _ (fieldD N k x) x
  apply hasFDerivAt_pi.mpr
  intro i
  simp_rw [ReactionNetwork.massActionVF_apply]
  exact HasFDerivAt.fun_sum fun r _ =>
    ((hasFDerivAt_monomial (N.complexVec (N.source r)) x).const_mul (k r)).mul_const (N.rxnVec r i)

theorem massActionJac_apply (k : Rates R) (x : S → ℝ) (i j : S) :
    massActionJac N k x i j = ∑ r, N.rxnVec r i * (k r *
      ((∏ l ∈ Finset.univ.erase j, x l ^ N.complexVec (N.source r) l) *
      ((N.complexVec (N.source r) j : ℝ) * x j ^ (N.complexVec (N.source r) j - 1)))) := by
  classical
  simp [massActionJac, LinearMap.toMatrix'_apply, fieldD, monomialD, Pi.single_apply,
    mul_ite, eq_comm]

def complexStoich := Submodule.span ℂ (Set.range (fun r i => (N.rxnVec r i : ℂ)))

def IsStoichEigenvalue (k : Rates R) (x : S → ℝ) (z : ℂ) : Prop :=
  ∃ v ∈ complexStoich N, v ≠ 0 ∧ (massActionJac N k x).map Complex.ofReal *ᵥ v = z • v

def HasPurelyImaginaryStoichEigenvalue (k : Rates R) (x : S → ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ IsStoichEigenvalue N k x (w * Complex.I)

def flux (k : Rates R) (x : S → ℝ) (r : R) :=
  k r * monomial (N.complexVec (N.source r)) x

theorem flux_pos {k : Rates R} {x : S → ℝ} (hk : PosRates k) (hx : IsPos x) (r : R) :
    0 < flux N k x r :=
  mul_pos (hk r) (Finset.prod_pos fun i _ => pow_pos (hx i) _)

theorem jac_flux {k : Rates R} {x : S → ℝ} (hx : IsPos x) (i j : S) :
    massActionJac N k x i j = ∑ r, N.rxnVec r i * flux N k x r *
      N.complexVec (N.source r) j / x j := by
  rw [massActionJac_apply]
  apply Finset.sum_congr rfl
  intro r _
  let y := N.complexVec (N.source r)
  change _ = N.rxnVec r i * (k r * (∏ l, x l ^ y l)) * y j / x j
  rw [← Finset.prod_erase_mul Finset.univ (fun l => x l ^ y l) (Finset.mem_univ j)]
  change N.rxnVec r i * (k r * ((∏ l ∈ Finset.univ.erase j, x l ^ y l) *
    ((y j : ℝ) * x j ^ (y j - 1)))) = _
  cases h : y j with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [(hx j).ne']

theorem equilibrium_balance {k : Rates R} {x : S → ℝ} (he : N.IsPosEquilibrium k x) (i : S) :
    ∑ r, flux N k x r * N.rxnVec r i = 0 := by
  simp only [flux, ← ReactionNetwork.massActionVF_apply, he.2, Pi.zero_apply]

theorem eigen_charpoly {k : Rates R} {x : S → ℝ} {z : ℂ}
    (h : IsStoichEigenvalue N k x z) :
    ((massActionJac N k x).map Complex.ofReal).charpoly.IsRoot z := by
  obtain ⟨v, _, hv, he⟩ := h
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩)

end
end CatalysisHopfERK.FeliuKaihnsa
