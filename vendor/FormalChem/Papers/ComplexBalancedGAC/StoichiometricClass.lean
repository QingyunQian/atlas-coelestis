import Mathlib
import ChemPaperLib.Dynamics.Flow

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

theorem vf_mem (k : Rates R) (x : S → ℝ) : N.massActionVF k x ∈ N.stoichSubspace := by
  rw [N.massActionVF_eq_sum]
  exact N.stoichSubspace.sum_mem (fun r _ =>
    N.stoichSubspace.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩))

theorem trajectory_mem {k : Rates R} {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hs : IsForwardSolutionIci (N.massActionVF k) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t - x₀ ∈ N.stoichSubspace := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  let F : (S → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  have hd (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt (fun v => F (x v)) 0 (Set.Ici 0) u := by
    have h := F.hasFDerivAt.comp_hasDerivWithinAt u (hs.2 u hu)
    have hz : F (N.massActionVF k (x u)) = 0 :=
      ((Submodule.mem_dualAnnihilator L).mp hL) _ (vf_mem N k (x u))
    simpa only [Function.comp_def, hz] using h
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun _ _ => by simp) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht
  change ‖F (x t) - F (x 0)‖ ≤ 0 * ‖t - 0‖ at h
  rw [map_sub, ← hs.1]
  exact norm_le_zero_iff.mp (by simpa using h : ‖F (x t) - F (x 0)‖ ≤ 0)

theorem affineClass_closed (x₀ : S → ℝ) :
    IsClosed {x | x - x₀ ∈ N.stoichSubspace} :=
  N.stoichSubspace.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

end
end Papers.ComplexBalancedGAC.Core
