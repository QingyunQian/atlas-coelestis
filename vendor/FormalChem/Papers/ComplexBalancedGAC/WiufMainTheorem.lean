import Papers.ComplexBalancedGAC.WiufBoundaryFiniteness
import Papers.ComplexBalancedGAC.WiufExclusion
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Papers.ComplexBalancedGAC.WiufMainTheorem

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Set Filter Metric
open WiufBoundaryFiniteness
open scoped BigOperators Topology NNReal
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

section Continuation

variable {F : (S → ℝ) → S → ℝ} {z : S → ℝ}

omit [DecidableEq S] in
private theorem agree_on_segment {L : ℝ≥0} (hL : LipschitzWith L F) {T : ℝ}
    {x y : ℝ → S → ℝ} (hx : IsForwardSolutionSegment F z x T)
    (hy : IsForwardSolutionSegment F z y T) : EqOn x y (Icc 0 T) := by
  have right {g : ℝ → S → ℝ} (hg : IsForwardSolutionSegment F z g T)
      (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt g (F (g t)) (Ici t) t :=
    (hg.2 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique (v := fun _ => F) (fun _ => hL)
    (fun t ht => (hx.2 t ht).continuousWithinAt) (right hx)
    (fun t ht => (hy.2 t ht).continuousWithinAt) (right hy) (hx.1.trans hy.1.symm)

omit [DecidableEq S] in
private theorem restrict_segment {T U : ℝ} {x : ℝ → S → ℝ}
    (hx : IsForwardSolutionSegment F z x T) (h : U ≤ T) : IsForwardSolutionSegment F z x U :=
  ⟨hx.1, fun t ht => (hx.2 t (Icc_subset_Icc_right h ht)).mono (Icc_subset_Icc_right h)⟩

omit [DecidableEq S] in
/-- Picard–Lindelöf on intervals of arbitrary length, glued by uniqueness. -/
private theorem global_of_bounded_lipschitz {L : ℝ≥0} (hL : LipschitzWith L F)
    {M : ℝ} (hM : ∀ y, ‖F y‖ ≤ M) (z : S → ℝ) : ∃ x, IsGlobalForwardSolution F z x := by
  let bound : ℝ≥0 := ⟨M, (norm_nonneg _).trans (hM z)⟩
  let T (t : ℝ) := |t| + 1
  have hT (t : ℝ) : 0 < T t := by dsimp [T]; positivity
  have hlt (t : ℝ) : t < T t := (le_abs_self t).trans_lt (lt_add_one _)
  have seg (t : ℝ) : ∃ x, IsForwardSolutionSegment F z x (T t) := by
    let t₀ : Icc (0 : ℝ) (T t) := ⟨0, le_rfl, (hT t).le⟩
    have hpic : IsPicardLindelof (fun _ => F) t₀ z (bound * ⟨T t, (hT t).le⟩) 0 bound L :=
      IsPicardLindelof.of_time_independent (fun y _ => hM y) hL.lipschitzOnWith
        (by simp [t₀, (hT t).le]; exact le_rfl)
    exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose x hx using seg
  let g (t : ℝ) := x t t
  refine ⟨g, (isGlobalForwardSolution_iff_ici ..).2 ⟨(hx 0).1, ?_⟩⟩
  intro t ht
  have hI : Icc 0 (T t) ∈ 𝓝[Ici 0] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hlt t)))
  have he : g =ᶠ[𝓝[Ici 0] t] x t := by
    filter_upwards [hI] with u hu
    exact agree_on_segment hL (restrict_segment (hx u) (hlt u).le)
      (restrict_segment (hx t) hu.2) ⟨hu.1, le_rfl⟩
  exact ((hx t).2 t ⟨ht, (hlt t).le⟩).mono_of_mem_nhdsWithin hI
    |>.congr_of_eventuallyEq_of_mem he ht

omit [DecidableEq S] in
private theorem open_positive : IsOpen {y : S → ℝ | IsPos y} := by
  change IsOpen {y : S → ℝ | ∀ i, 0 < y i}
  simpa only [ofPred_forall] using isOpen_iInter_of_finite (fun i : S =>
    (isOpen_lt continuous_const (continuous_apply i) : IsOpen {y : S → ℝ | 0 < y i}))

/-- A Lipschitz field pointing into the nonnegative orthant at every zero
coordinate obeys the coordinatewise Grönwall lower bound there. -/
private theorem coordinate_lower_bound {L : ℝ≥0} (hL : LipschitzWith L F)
    (hwall : ∀ y : S → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ F y i)
    {y : S → ℝ} (hy : ∀ i, 0 ≤ y i) (i : S) : -(L : ℝ) * y i ≤ F y i := by
  let a := y - Pi.single i (y i)
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    by_cases h : j = i
    · subst j
      simp [a]
    · simpa [a, Pi.single_eq_of_ne h] using hy j
  have hzero : a i = 0 := by simp [a]
  have hdist : dist y a = y i := by
    rw [dist_eq_norm]
    simp [a, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg (hy i)]
  have h := (norm_le_pi_norm (F y - F a) i).trans (by
    simpa only [dist_eq_norm] using hL.dist_le_mul y a)
  rw [← dist_eq_norm, hdist] at h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
  linarith [h.1, hwall a ha i hzero]

private theorem positive_of_wall {L : ℝ≥0} (hL : LipschitzWith L F)
    (hwall : ∀ y : S → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ F y i)
    {x : ℝ → S → ℝ} (hx : IsGlobalForwardSolution F z x) (hz : IsPos z) :
    ∀ t ≥ 0, IsPos (x t) := by
  have hprefix (t : ℝ) (ht : 0 ≤ t) (hn : MapsTo x (Icc 0 t) (Ici 0)) : IsPos (x t) := by
    intro i
    let g (s : ℝ) := Real.exp ((L : ℝ) * s) * x s i
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivWithinAt g (Real.exp ((L : ℝ) * s) * ((L : ℝ) * x s i + F (x s) i))
          (Icc 0 t) s := by
      have he := (((hasDerivWithinAt_id s (Icc 0 t)).const_mul (L : ℝ)).exp)
      have hx' : HasDerivWithinAt (fun u => x u i) (F (x s) i) (Icc 0 t) s :=
        hasDerivWithinAt_pi.mp ((hx.1.2 s hs.1).mono Icc_subset_Ici_self) i
      have hprod := he.mul hx'
      change HasDerivWithinAt g
        (Real.exp ((L : ℝ) * s) * ((L : ℝ) * 1) * x s i + Real.exp ((L : ℝ) * s) * F (x s) i)
          (Icc 0 t) s at hprod
      convert hprod using 1
      ring
    have hmon : MonotoneOn g (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun s hs => (hd s hs).continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
        (fun s hs => mul_nonneg (Real.exp_pos _).le (by
          have h := coordinate_lower_bound hL hwall (hn (interior_subset hs)) i
          linarith))
    have hbound := hmon ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hpos : 0 < g t := by
      apply (hz i).trans_le
      simpa [g, hx.1.1] using hbound
    exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
  intro T hT
  have hcontinuous : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hclosed := hcontinuous.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : S → ℝ)))
  rw [inter_comm] at hclosed
  have hzero : (0 : ℝ) ∈ x ⁻¹' Ici 0 := by
    change (0 : S → ℝ) ≤ x 0
    rw [hx.1.1]
    exact fun i => (hz i).le
  have hall := hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hzero (by
    intro t ht hprev
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hp := hprefix t ht.1 hprev
    have hright : Icc 0 T ∈ 𝓝[>] t :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2) (fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩)
    apply (hcontinuous t htT).mono_of_mem_nhdsWithin hright
    exact mem_of_superset (open_positive.mem_nhds hp) (fun y hy i => (hy i).le))
  exact hprefix T hT hall

end Continuation

variable (N : ReactionNetwork S C R)

private theorem wall_nonneg {k : Rates R} (hk : PosRates k) {y : S → ℝ}
    (hy : ∀ j, 0 ≤ y j) (i : S) (hi : y i = 0) : 0 ≤ N.massActionVF k y i := by
  rw [N.massActionVF_apply]
  exact Finset.sum_nonneg fun r _ => WiufFrozenBalance.reaction_term_nonneg_at_zero N hk hy r i hi

/-- A smooth cutoff gives a global Lipschitz equation. Positivity and entropy
descent confine its solution to the box where the cutoff is one. -/
private theorem positive_forward_solution {k : Rates R} {c x₀ : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hx₀ : IsPos x₀) :
    ∃ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x ∧
      (∀ t ≥ 0, IsPos (x t)) ∧ ∀ t ≥ 0, x t ∈ Icc 0 (energyBox c x₀) := by
  let K := Icc 0 (energyBox c x₀)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : S → ℝ)
  let bump : ContDiffBump (0 : S → ℝ) := ⟨r, r + 1, hr, lt_add_one _⟩
  let W (y : S → ℝ) := bump y • N.massActionVF k y
  have hW : ContDiff ℝ 1 W := bump.contDiff.smul (smooth_vf N k)
  have hsupport : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := hW.lipschitzWith_of_hasCompactSupport hsupport (by norm_num)
  obtain ⟨M, hM⟩ := hsupport.exists_bound_of_continuous hW.continuous
  obtain ⟨x, hx⟩ := global_of_bounded_lipschitz hL hM x₀
  have hp : ∀ t ≥ 0, IsPos (x t) := positive_of_wall hL
    (fun y hy i hi => mul_nonneg (bump.nonneg' y) (wall_nonneg N hk hy i hi)) hx hx₀
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (hornJacksonEnergy c ∘ x) (bump (x t) * -Core.dissipation N k c (x t))
        (Ici 0) t := by
    have h := energy_derivative hc.1 (hp t ht) (hx.1.2 t ht)
    have heq : (∑ i, Real.log (x t i / c i) * W (x t) i) =
        bump (x t) * -Core.dissipation N k c (x t) := by
      rw [← Core.entropy_identity N hc (hp t ht), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ * (bump (x t) * _) = _
      ring
    rwa [heq] at h
  have hanti : AntitoneOn (hornJacksonEnergy c ∘ x) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos bump.nonneg
        (neg_nonpos.mpr (Core.dissipation_nonneg N hk hc.1 (hp t (interior_subset ht)))))
  have hbound (t : ℝ) (ht : 0 ≤ t) : x t ∈ K :=
    mem_energyBox hc.1 (hp t ht) (by
      simpa only [Function.comp_apply, hx.1.1] using hanti (mem_Ici.mpr le_rfl) ht ht)
  refine ⟨x, (isGlobalForwardSolution_iff_ici ..).2 ⟨hx.1.1, ?_⟩, hp, hbound⟩
  intro t ht
  have heq : W (x t) = N.massActionVF k (x t) := by
    change bump (x t) • N.massActionVF k (x t) = _
    rw [bump.one_of_mem_closedBall (ball_subset_closedBall (hKr (hbound t ht))), one_smul]
  exact heq ▸ hx.1.2 t ht

private theorem forward_unique (k : Rates R) {x₀ : S → ℝ} {x y : ℝ → S → ℝ}
    (hx : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hy : IsGlobalForwardSolution (N.massActionVF k) x₀ y) : EqOn x y (Ici 0) := by
  intro T hT
  have hxc : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 T) :=
    fun t ht => (hy.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hcompact := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨B, hB⟩ := hcompact.isBounded.subset_closedBall (0 : S → ℝ)
  obtain ⟨L, hL⟩ := (smooth_vf N k).contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall (0 : S → ℝ) B) (isCompact_closedBall (0 : S → ℝ) B)
  have heq : EqOn x y (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => N.massActionVF k) (s := fun _ => closedBall (0 : S → ℝ) B)
    (fun _ _ => hL) hxc
    (fun t ht => (hx.1.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => hB (mem_union_left _ (mem_image_of_mem x ⟨ht.1, ht.2.le⟩)))
    hyc (fun t ht => (hy.1.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => hB (mem_union_right _ (mem_image_of_mem y ⟨ht.1, ht.2.le⟩)))
    (hx.1.1.trans hy.1.1.symm)
  exact heq ⟨hT, le_rfl⟩

/-- Wiuf's global convergence theorem under the two conditions on realisable siphons. -/
theorem wiuf_2026_complex_balanced_gac
    (k : Rates R) (x₀ : S → ℝ)
    (hk : PosRates k) (hwr : N.IsWeaklyReversible)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀)
    (hfaces : ∀ σ : Finset S, N.RealisableSiphon x₀ σ →
      N.S0Subspace σ = N.SblindSubspace σ ∧ WiufDiamondCondition N σ) :
    ComplexBalancedGACAt N k x₀ := by
  classical
  obtain ⟨c, _, hc⟩ := hcb
  obtain ⟨x, hx, hp, hbox⟩ := positive_forward_solution N hk hc hx₀
  obtain ⟨z, hz, hstat, hlim⟩ := converges_to_stationary N hk hwr hc hx₀
    (fun σ hσ => (hfaces σ hσ).1) hx hp isCompact_Icc hbox
  have hclosed := WiufFrozenBalance.closedClass_of_mem_closure hz
  have hzp : IsPos z := by
    by_contra hnot
    have hn : (zeroSet z).Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact ⟨i, mem_zeroSet.mpr (le_antisymm (le_of_not_gt hi) (hclosed.1 i))⟩
    let σ := zeroSet z
    have hσ := realisable_zeroSet N hk hx₀ hz hstat hn
    have hzσ (i : S) : z i = 0 ↔ i ∈ σ := mem_zeroSet.symm
    let b (i : {i : S // i ∉ σ}) := z i.val
    have hb : IsPos b := fun i =>
      lt_of_le_of_ne (hclosed.1 i.val) (fun e => i.property ((hzσ _).mp e.symm))
    have hsurvive : Tendsto (fun t (i : {i : S // i ∉ σ}) => x t i.val) atTop (𝓝 b) := by
      exact tendsto_pi_nhds.mpr fun i => (continuous_apply i.val).continuousAt.tendsto.comp hlim
    obtain ⟨ε, hε, T, _, hsep⟩ := WiufExclusion.wiuf_2026_local_boundary_exclusion
      N k σ x₀ x b hk hwr hn hσ.2.2.1 hx hp hb hsurvive
      (WiufFrozenBalance.exists_frozen_balance N hk hwr hc hclosed.1 hzσ hstat (hfaces σ hσ).1)
      (hfaces σ hσ).2
    have hzero : Tendsto (fun t (i : σ) => x t i.val) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      change Tendsto (fun t => x t i.val) atTop (𝓝 0)
      rw [← (hzσ _).2 i.property]
      exact (continuous_apply i.val).continuousAt.tendsto.comp hlim
    have hnorm : Tendsto (fun t => ‖(fun i : σ => x t i.val)‖) atTop (𝓝 0) := by
      simpa using hzero.norm
    exact hε.not_ge (ge_of_tendsto hnorm ((eventually_ge_atTop T).mono hsep))
  have hzbal := (Core.balanced_iff_stationary N hk hc hzp).2 hstat
  have hzclass : N.PosCompatClass x₀ z := ⟨hzp, hclosed.2⟩
  refine ⟨z, ⟨hzclass, hzbal⟩, fun y hy => Core.unique_in_class N hk hy.2 hzbal hy.1 hzclass,
    ⟨x, hx⟩, ?_, fun _ _ => forward_unique N k⟩
  intro y hy
  have heq := forward_unique N k hx hy
  exact ⟨fun t ht => heq ht ▸ hp t ht, hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono heq)⟩

end
end Papers.ComplexBalancedGAC.WiufMainTheorem
