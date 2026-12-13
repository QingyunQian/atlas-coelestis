import Papers.ComplexBalancedGAC.NetworkNormalization
import Papers.ComplexBalancedGAC.Defs
import GAC.Persistence.BoundedPersistence

namespace Papers.ComplexBalancedGAC.Core

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Set
open scoped BigOperators
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

theorem smooth_vf (k : Rates R) : ContDiff ℝ 1 (N.massActionVF k) := by
  have h : N.massActionVF k = fun x i =>
      ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i :=
    funext fun x => funext fun i => N.massActionVF_apply k x i
  rw [h]
  unfold monomial
  fun_prop

theorem forward_unique {k : Rates R} {z : S → ℝ} {x y : ℝ → S → ℝ}
    (hx : IsGlobalForwardSolution (N.massActionVF k) z x)
    (hy : IsGlobalForwardSolution (N.massActionVF k) z y) : EqOn x y (Ici 0) := by
  intro t ht
  exact GAC.Persistence.eqOn_Icc_of_locallyLipschitz_ode (smooth_vf N k).locallyLipschitz ht
    (fun u hu => ((hx.1.2 u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun u hu => hx.2 u hu.1)
    (fun u hu => ((hy.1.2 u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun u hu => hy.2 u hu.1) (hx.1.1.trans hy.1.1.symm) ⟨ht, le_rfl⟩

/-- A single forward trajectory in a compact positive box, including the empty species case. -/
theorem persistent_solution {k : Rates R} {z : S → ℝ} (hk : PosRates k)
    (hw : N.IsWeaklyReversible) (hz : IsPos z) :
    ∃ (x : ℝ → S → ℝ) (K : Set (S → ℝ)), IsGlobalForwardSolution (N.massActionVF k) z x ∧
      IsCompact K ∧ (∀ y ∈ K, IsPos y) ∧ ∀ t ≥ 0, x t ∈ K := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h =>
    refine ⟨fun _ => z, {z}, (isGlobalForwardSolution_iff_ici ..).2 ⟨rfl, ?_⟩,
      isCompact_singleton, fun _ _ i => isEmptyElim i, fun _ _ => mem_singleton _⟩
    intro t _
    rw [Subsingleton.elim (N.massActionVF k z) 0]
    exact (hasDerivAt_const t z).hasDerivWithinAt
  | inr h =>
    let e := (Fintype.equivFin S).symm
    let P := Normalization.network N e
    let κ := Normalization.rate N e k
    obtain ⟨ε, hε, _, ⟨u, hu⟩, hb⟩ :=
      GAC.Persistence.bounded_persistent_of_weaklyReversible _ P κ Fintype.card_pos
        (Normalization.weaklyReversible N e hw) (Normalization.rate_pos N e hk)
        (z ∘ e) (fun i => hz (e i))
    let x (t : ℝ) := u t ∘ e.symm
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (N.massActionVF k (x t)) t := by
      apply hasDerivAt_pi.mpr
      intro i
      have he : x t ∘ e = u t := by ext j; simp [x, Function.comp_def]
      have hv := Normalization.massAction N e k (x t)
      rw [he] at hv
      have hi := hasDerivAt_pi.mp (hu.2 t ht) (e.symm i)
      rw [hv] at hi
      simpa [x] using hi
    refine ⟨x, Icc (fun _ => ε) (fun _ => ε⁻¹), (isGlobalForwardSolution_iff_ici ..).2
      ⟨?_, fun t ht => (hd t ht).hasDerivWithinAt⟩, isCompact_Icc,
      fun y hy i => hε.trans_le (hy.1 i), ?_⟩
    · ext i
      simp [x, hu.1]
    · intro t ht
      exact ⟨fun i => (hb u hu t ht (e.symm i)).1, fun i => (hb u hu t ht (e.symm i)).2⟩

end
end Papers.ComplexBalancedGAC.Core
