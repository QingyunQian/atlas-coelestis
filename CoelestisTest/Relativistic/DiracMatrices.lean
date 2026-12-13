import PhyslibAlpha.Relativity.Fermions.Dirac.MinimalDimension

/-! Regression checks for the imported Dirac matrices (RQ-01). -/

open Fermion.Dirac

-- A concrete witness for the set of positive sizes in the minimality theorem.
example : 4 ≠ (0 : ℕ) ∧ ∃ γ : Fin 1 ⊕ Fin 3 → Matrix (Fin 4) (Fin 4) ℂ,
    IsCliffordFamily γ :=
  ⟨by decide, fun μ => endEquivMatrix (gamma μ), isCliffordFamily_gamma⟩

-- Every nonempty complex Clifford family in this signature has dimension at least four.
example (n : ℕ) (hn : n ≠ 0)
    (γ : Fin 1 ⊕ Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hγ : IsCliffordFamily γ) : 4 ≤ n :=
  isLeast_size_isCliffordFamily.2 ⟨hn, γ, hγ⟩

-- Compute a spatial gamma square from the explicit chiral entries.
example :
    let γ := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inr 1))
    γ * γ = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  dsimp only
  rw [gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.I_mul_I]
