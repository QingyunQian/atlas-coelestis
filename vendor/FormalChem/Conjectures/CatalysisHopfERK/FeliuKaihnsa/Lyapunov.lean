import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Defs

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

def complexVF (k : Rates R) (x : S → ℂ) (i : S) : ℂ :=
  ∑ r, (k r : ℂ) * (∏ j, x j ^ N.complexVec (N.source r) j) * (N.rxnVec r i : ℂ)

theorem complexVF_real (k : Rates R) (x : S → ℝ) (i : S) :
    complexVF N k (fun j => (x j : ℂ)) i = (N.massActionVF k x i : ℂ) := by
  simp [complexVF,ReactionNetwork.massActionVF_apply,ChemPaperLib.Kinetics.monomial]

abbrev CV (n : ℕ) := Fin n → ℂ

def polarTwo {n} (Q : CV n → CV n) (a b : CV n) := Q (a+b)-Q a-Q b
def polarThree {n} (T : CV n → CV n) (a b c : CV n) :=
  T (a+b+c)-T (a+b)-T (a+c)-T (b+c)+T a+T b+T c

/-- Radial Taylor expansion at a translated equilibrium, with a polynomial remainder. -/
def CubicJet {n} (F : CV n → CV n) (A : Matrix (Fin n) (Fin n) ℂ) (Q T : CV n → CV n) :=
  ∀ u i, ∃ p : ℂ[X], ∀ z : ℂ, F (z • u) i =
    z*(A *ᵥ u) i+z^2*Q u i+z^3*T u i+z^4*p.eval z

/-- Kuznetsov's coefficient for frequency one, with right eigenvector normalized at index zero. -/
def FirstLyapunovAtOne {n : ℕ} [NeZero n] (F : CV n → CV n) (l : ℝ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℂ) (Q T : CV n → CV n) (q row h11 h20 : CV n),
    CubicJet F A Q T ∧ q 0 = 1 ∧ A *ᵥ q = Complex.I • q ∧
    row ᵥ* A = Complex.I • row ∧ row ⬝ᵥ q = 1 ∧
    A.det ≠ 0 ∧ ((2*Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)-A).det ≠ 0 ∧
    A *ᵥ h11 = polarTwo Q q (star q) ∧
    (2*Complex.I) • h20 - A *ᵥ h20 = polarTwo Q q q ∧
    (row ⬝ᵥ (polarThree T q q (star q) - (2:ℂ) • polarTwo Q q h11 +
      polarTwo Q (star q) h20)).re / 2 = l

end
end CatalysisHopfERK.FeliuKaihnsa
