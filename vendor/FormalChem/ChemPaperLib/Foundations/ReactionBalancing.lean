import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Foundations.Farkas

/-!
# Reaction balancing and steady-state fluxes

Gordan's and Stiemke's alternatives give certificates for the absence of
nontrivial or strictly positive natural coefficients. A reaction uses opposite
signs for the reactant and product columns. A network uses its stoichiometric
matrix directly.
-/

namespace ChemPaperLib.Foundations.ReactionBalancing

open Matrix Stoichiometry
open scoped BigOperators

section Reaction

variable {ε R P : Type*} (ER : ElementMatrix ε R) (EP : ElementMatrix ε P)

/-- The rows count elements or charge, with product columns subtracted. -/
def signedReactionMatrix : Matrix ε (R ⊕ P) ℤ := fromCols ER (-EP)

private theorem signed_weight_inl [Fintype ε] (w : ε → ℝ) (r : R) :
    ((castReal (signedReactionMatrix ER EP))ᵀ *ᵥ w) (.inl r) =
      ((castReal ER)ᵀ *ᵥ w) r := rfl

private theorem signed_weight_inr [Fintype ε] (w : ε → ℝ) (p : P) :
    ((castReal (signedReactionMatrix ER EP))ᵀ *ᵥ w) (.inr p) =
      -((castReal EP)ᵀ *ᵥ w) p := by
  simp [mulVec, dotProduct, signedReactionMatrix, ← Finset.sum_neg_distrib]

variable [Fintype R] [Fintype P]

/-- The coefficients give the same total for each row on both sides. -/
def IsBalancedReaction (a : R → ℕ) (b : P → ℕ) : Prop :=
  ∀ e, ∑ r, ER e r * (a r : ℤ) = ∑ p, EP e p * (b p : ℤ)

private theorem signed_rows_iff (k : R ⊕ P → ℕ) :
    (∀ e, ∑ j, signedReactionMatrix ER EP e j * (k j : ℤ) = 0) ↔
      IsBalancedReaction ER EP (fun r => k (.inl r)) (fun p => k (.inr p)) := by
  simp only [IsBalancedReaction, Fintype.sum_sum_type, signedReactionMatrix,
    fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, sub_eq_zero]

theorem isBalancedReaction_iff_mulVec_eq_zero (a : R → ℕ) (b : P → ℕ) :
    IsBalancedReaction ER EP a b ↔
      signedReactionMatrix ER EP *ᵥ (fun j => ((Sum.elim a b j : ℕ) : ℤ)) = 0 := by
  rw [funext_iff]
  exact (signed_rows_iff ER EP (Sum.elim a b)).symm

variable [Fintype ε]

/-- A nontrivial balancing exists exactly when no weighting is strictly positive
on every reactant and strictly negative on every product. -/
theorem exists_nontrivial_balancing_iff :
    (∃ (a : R → ℕ) (b : P → ℕ), ((∃ r, 0 < a r) ∨ (∃ p, 0 < b p)) ∧
      IsBalancedReaction ER EP a b) ↔
      ¬ ∃ w : ε → ℝ, (∀ r, 0 < ((castReal ER)ᵀ *ᵥ w) r) ∧
        (∀ p, ((castReal EP)ᵀ *ᵥ w) p < 0) := by
  have h := Farkas.gordan_int (signedReactionMatrix ER EP)
  rw [Sum.exists_sum, ← castReal] at h
  simpa only [signed_rows_iff, Sum.exists, Sum.forall, signed_weight_inl,
    signed_weight_inr, neg_pos] using h

/-- Strict positivity on all participants is equivalent to the absence of a
weakly separating weighting with a strict sign on at least one participant. -/
theorem exists_pos_balancing_iff :
    (∃ (a : R → ℕ) (b : P → ℕ), (∀ r, 0 < a r) ∧ (∀ p, 0 < b p) ∧
      IsBalancedReaction ER EP a b) ↔
      ¬ ∃ w : ε → ℝ, ((∀ r, 0 ≤ ((castReal ER)ᵀ *ᵥ w) r) ∧
        (∀ p, ((castReal EP)ᵀ *ᵥ w) p ≤ 0)) ∧
        ((∃ r, 0 < ((castReal ER)ᵀ *ᵥ w) r) ∨ (∃ p, ((castReal EP)ᵀ *ᵥ w) p < 0)) := by
  have h := Farkas.stiemke_int (signedReactionMatrix ER EP)
  rw [Sum.exists_sum, ← castReal] at h
  simpa only [signed_rows_iff, Sum.forall, Sum.exists, signed_weight_inl,
    signed_weight_inr, neg_nonneg, neg_pos, and_assoc] using h

theorem not_exists_pos_balancing_of_weight (w : ε → ℝ)
    (hR : ∀ r, 0 ≤ ((castReal ER)ᵀ *ᵥ w) r) (hP : ∀ p, ((castReal EP)ᵀ *ᵥ w) p ≤ 0)
    (hs : (∃ r, 0 < ((castReal ER)ᵀ *ᵥ w) r) ∨ (∃ p, ((castReal EP)ᵀ *ᵥ w) p < 0)) :
    ¬ ∃ (a : R → ℕ) (b : P → ℕ), (∀ r, 0 < a r) ∧ (∀ p, 0 < b p) ∧
      IsBalancedReaction ER EP a b :=
  fun h => (exists_pos_balancing_iff ER EP).mp h ⟨w, ⟨hR, hP⟩, hs⟩

/-- One imbalanced element or charge row suffices as a certificate. -/
theorem not_exists_pos_balancing_of_row
    (h : ∃ e, (∀ r, 0 ≤ ER e r) ∧ (∀ p, EP e p ≤ 0) ∧
      ((∃ r, 0 < ER e r) ∨ (∃ p, EP e p < 0))) :
    ¬ ∃ (a : R → ℕ) (b : P → ℕ), (∀ r, 0 < a r) ∧ (∀ p, 0 < b p) ∧
      IsBalancedReaction ER EP a b := by
  classical
  obtain ⟨e, hR, hP, hs⟩ := h
  apply not_exists_pos_balancing_of_weight ER EP (Pi.single e 1)
  all_goals simp only [mulVec_single_one, col_apply, transpose_apply, castReal_apply]
  · exact_mod_cast hR
  · exact_mod_cast hP
  · exact_mod_cast hs

end Reaction

section Network

variable {ι κ : Type*} [Fintype κ] (S : StoichMatrix ι κ)

/-- At steady state the reaction fluxes produce zero net change in each species. -/
def IsSteadyStateFlux (k : κ → ℕ) : Prop :=
  ∀ i, ∑ r, S i r * (k r : ℤ) = 0

theorem isSteadyStateFlux_iff_mulVec_eq_zero (k : κ → ℕ) :
    IsSteadyStateFlux S k ↔ castReal S *ᵥ (fun r => (k r : ℝ)) = 0 := by
  rw [funext_iff]
  change (∀ i, ∑ r, S i r * (k r : ℤ) = 0) ↔ ∀ i, ∑ r, (S i r : ℝ) * (k r : ℝ) = 0
  constructor <;> intro h i <;> exact_mod_cast h i

variable [Fintype ι]

theorem exists_nat_steadyStateFlux_of_real (v : κ → ℝ)
    (hv : ∀ r, 0 ≤ v r) (hSv : castReal S *ᵥ v = 0) :
    ∃ k : κ → ℕ, (∀ r, 0 < k r ↔ 0 < v r) ∧ IsSteadyStateFlux S k :=
  Farkas.exists_nat_kernel_pos_of_real S v hv hSv

theorem exists_nontrivial_steadyStateFlux_iff :
    (∃ k : κ → ℕ, (∃ r, 0 < k r) ∧ IsSteadyStateFlux S k) ↔
      ¬ ∃ y : ι → ℝ, ∀ r, 0 < ((castReal S)ᵀ *ᵥ y) r :=
  Farkas.gordan_int S

theorem exists_pos_steadyStateFlux_iff :
    (∃ k : κ → ℕ, (∀ r, 0 < k r) ∧ IsSteadyStateFlux S k) ↔
      ¬ ∃ y : ι → ℝ, (∀ r, 0 ≤ ((castReal S)ᵀ *ᵥ y) r) ∧
        (∃ r, 0 < ((castReal S)ᵀ *ᵥ y) r) :=
  Farkas.stiemke_int S

/-- In the presence of a strictly positive steady-state flux, a potential that
is nondecreasing on all reactions is conserved on each reaction. -/
theorem mem_conservationSubspace_of_pos_steadyStateFlux
    (hk : ∃ k : κ → ℕ, (∀ r, 0 < k r) ∧ IsSteadyStateFlux S k)
    (y : ι → ℝ) (hy : ∀ r, 0 ≤ ((castReal S)ᵀ *ᵥ y) r) :
    y ∈ conservationSubspace (castReal S) := by
  change (castReal S)ᵀ *ᵥ y = 0
  funext r
  exact le_antisymm (le_of_not_gt fun hr => (exists_pos_steadyStateFlux_iff S).mp hk
    ⟨y, hy, r, hr⟩) (hy r)

end Network

end ChemPaperLib.Foundations.ReactionBalancing
