import ChemPaperLib.Kinetics.Network

namespace ChemPaperLib.Kinetics

open scoped BigOperators
noncomputable section

abbrev Rates (R : Type*) := R → ℝ

def PosRates {R : Type*} (k : Rates R) : Prop := ∀ r, 0 < k r

def monomial {S : Type*} [Fintype S] (y : S → ℕ) (x : S → ℝ) : ℝ := ∏ i, x i ^ y i

namespace ReactionNetwork

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

def sourceFluxMap (k : Rates R) : (C → ℝ) →ₗ[ℝ] (R → ℝ) :=
  LinearMap.pi (fun r => k r • LinearMap.proj (φ := fun _ : C => ℝ) (N.source r))

def laplacian (k : Rates R) := N.incidenceMap.comp (N.sourceFluxMap k)

theorem sum_laplacian (k : Rates R) (z : C → ℝ) : ∑ c, N.laplacian k z c = 0 :=
  N.sum_incidenceMap (N.sourceFluxMap k z)

def massActionVF (k : Rates R) (x : S → ℝ) :=
  N.complexMap (N.laplacian k (fun c => monomial (N.complexVec c) x))

theorem massActionVF_eq_sum (k : Rates R) (x : S → ℝ) :
    N.massActionVF k x = ∑ r, (k r * monomial (N.complexVec (N.source r)) x) • N.rxnVec r := by
  change N.complexMap (∑ r, (k r * monomial (N.complexVec (N.source r)) x) •
    N.incidenceColumn r) = _
  simp

theorem massActionVF_apply (k : Rates R) (x : S → ℝ) (i : S) :
    N.massActionVF k x i = ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i := by
  simp [massActionVF_eq_sum, Finset.sum_apply]

def IsPosEquilibrium (k : Rates R) (x : S → ℝ) : Prop := IsPos x ∧ N.massActionVF k x = 0

def IsComplexBalanced (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ N.laplacian k (fun c => monomial (N.complexVec c) x) = 0

theorem IsComplexBalanced.isPosEquilibrium {k : Rates R} {x : S → ℝ}
    (h : N.IsComplexBalanced k x) : N.IsPosEquilibrium k x :=
  ⟨h.1, by simp [massActionVF, h.2]⟩

def pairFlux (k : Rates R) (x : S → ℝ) (a b : C) :=
  ∑ r : R, if N.source r = a ∧ N.target r = b then k r * monomial (N.complexVec a) x else 0

/-- Detailed balance of the induced complex-pair fluxes (parallel channels add). -/
def IsDetailedBalanced (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ ∀ a b, N.pairFlux k x a b = N.pairFlux k x b a

/-- Microscopic detailed balance when reverse channels have specified labels. -/
def IsChannelDetailedBalanced (rev : R → R) (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ Function.Involutive rev ∧ ∀ r, N.source (rev r) = N.target r ∧
    N.target (rev r) = N.source r ∧ k r * monomial (N.complexVec (N.source r)) x =
      k (rev r) * monomial (N.complexVec (N.target r)) x

/-- Freeze the surviving species before evaluating mass action in the embedded network. -/
def embeddedRates (σ : Finset S) (k : Rates R) (b : {i : S // i ∉ σ} → ℝ) : Rates R :=
  fun r => k r * ∏ i, b i ^ N.complexVec (N.source r) i.val

end ReactionNetwork
end
end ChemPaperLib.Kinetics
