import ComparatorChallenges.ComplexBalancedGAC
import Conjectures.ComplexBalancedGAC
import Papers.ComplexBalancedGAC.GeneralGAC

namespace Papers.ComplexBalancedGAC.ComparatorAdapter

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open ComparatorChallenges.ComplexBalancedGAC
open scoped BigOperators
noncomputable section

theorem conjectures_complexBalancedGAC
    (S C R : Type*) [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] :
    Conjectures.ComplexBalancedGAC S C R := by
  rintro N k hk ⟨c, hc⟩ x₀ hx₀
  exact GeneralGAC.general_complex_balanced_gac N k x₀ hk ⟨c, hc.1, hc⟩ hx₀

variable {d n : ℕ} (N : Network d n)

private def reactionEndpoints : Finset (Complex d) :=
  Finset.univ.image N.source ∪ Finset.univ.image N.target

private def toReactionNetwork : ReactionNetwork (Fin d) ↥(reactionEndpoints N) (Fin n) where
  complexVec := Subtype.val
  source r := ⟨N.source r,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
  target r := ⟨N.target r,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩

private theorem laplacian_apply (k : Fin n → ℝ) (x : State d) (y : ↥(reactionEndpoints N)) :
    (toReactionNetwork N).laplacian k (fun c => monomial ((toReactionNetwork N).complexVec c) x) y =
      (∑ r, if N.target r = y.val then flux N k x r else 0) -
      ∑ r, if N.source r = y.val then flux N k x r else 0 := by
  simp only [Core.laplacian_apply, Core.BalancedFlux.div, Finset.sum_filter,
    ← Subtype.val_inj, Core.flux]
  rfl

private theorem balanced_iff (k : Fin n → ℝ) (x : State d) :
    Balanced N k x ↔ (toReactionNetwork N).IsComplexBalanced k x := by
  constructor
  · intro h
    refine ⟨h.1, funext fun y => ?_⟩
    rw [laplacian_apply, Pi.zero_apply, sub_eq_zero]
    exact (h.2 y.val).symm
  · intro h
    refine ⟨h.1, fun y => ?_⟩
    by_cases hy : y ∈ reactionEndpoints N
    · have hzero := congrFun h.2 (⟨y, hy⟩ : ↥(reactionEndpoints N))
      rw [laplacian_apply, Pi.zero_apply, sub_eq_zero] at hzero
      exact hzero.symm
    · have hs (r : Fin n) : N.source r ≠ y := by
        rintro rfl
        exact hy ((toReactionNetwork N).source r).property
      have ht (r : Fin n) : N.target r ≠ y := by
        rintro rfl
        exact hy ((toReactionNetwork N).target r).property
      simp [hs, ht]

private theorem field_eq (k : Fin n → ℝ) : field N k = (toReactionNetwork N).massActionVF k := by
  funext x
  exact ((toReactionNetwork N).massActionVF_eq_sum k x).symm

private theorem stoichSubspace_eq :
    Submodule.span ℝ (Set.range (netChange N)) = (toReactionNetwork N).stoichSubspace :=
  rfl

private theorem forwardSolution_iff (k : Fin n → ℝ) (x₀ : State d) (u : ℝ → State d) :
    ForwardSolution N k x₀ u ↔
      IsGlobalForwardSolution ((toReactionNetwork N).massActionVF k) x₀ u := by
  rw [isGlobalForwardSolution_iff_ici, ForwardSolution, field_eq N k]
  rfl

theorem comparator_globalAttractor (k : Fin n → ℝ) :
    GlobalAttractor N k := by
  simp only [GlobalAttractor, balanced_iff, stoichSubspace_eq, forwardSolution_iff]
  rintro hk ⟨c, hc⟩ x₀ hx₀
  obtain ⟨xStar, ⟨hclass, hbalanced⟩, hunique, hexists, hconverges, hagree⟩ :=
    GeneralGAC.general_complex_balanced_gac (toReactionNetwork N) k x₀ hk ⟨c, hc.1, hc⟩ hx₀
  exact ⟨xStar, ⟨hbalanced, hclass.2⟩,
    fun y hy hyclass => hunique y ⟨⟨hy.1, hyclass⟩, hy⟩, hexists, hconverges, hagree⟩

end
end Papers.ComplexBalancedGAC.ComparatorAdapter
