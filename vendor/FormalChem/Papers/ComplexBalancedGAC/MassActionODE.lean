import Mathlib
import Papers.ComplexBalancedGAC.Defs

namespace Papers.ComplexBalancedGAC.MassActionODE

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open Set Filter Metric
open scoped BigOperators Topology NNReal

noncomputable section

section

variable {S : Type*} [Fintype S]

private theorem monomial_pos {x : S → ℝ} (hx : IsPos x) (y : S → ℕ) :
    0 < monomial y x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

private theorem log_monomial_ratio {x c : S → ℝ} (hx : IsPos x) (hc : IsPos c)
    (y : S → ℕ) :
    Real.log (monomial y x / monomial y c) =
      ∑ i, (y i : ℝ) * Real.log (x i / c i) := by
  rw [Real.log_div (monomial_pos hx y).ne' (monomial_pos hc y).ne']
  unfold monomial
  rw [Real.log_prod (fun i _ => (pow_pos (hx i) _).ne'),
    Real.log_prod (fun i _ => (pow_pos (hc i) _).ne'), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.log_pow, Real.log_pow, Real.log_div (hx i).ne' (hc i).ne', mul_sub]

end

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

private theorem balance_sum (N : ReactionNetwork S C R) {k : Rates R} {c : S → ℝ}
    (hcb : N.IsComplexBalanced k c) (q : C → ℝ) :
    ∑ r, k r * monomial (N.complexVec (N.source r)) c *
      (q (N.target r) - q (N.source r)) = 0 := by
  let w : R → ℝ := fun r => k r * monomial (N.complexVec (N.source r)) c
  have hbal : N.incidenceMap w = 0 := hcb.2
  calc
    _ = ∑ r, w r * (∑ a, N.incidenceColumn r a * q a) := by
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      simp [ReactionNetwork.incidenceColumn, Pi.single_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul]
    _ = ∑ a, (N.incidenceMap w) a * q a := by
      simp only [ReactionNetwork.incidenceMap, ReactionNetwork.columnMap,
        LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hbal]

private theorem energy_production_nonpos (N : ReactionNetwork S C R) {k : Rates R}
    (hk : PosRates k) {c x : S → ℝ} (hcb : N.IsComplexBalanced k c) (hx : IsPos x) :
    ∑ i, N.massActionVF k x i * Real.log (x i / c i) ≤ 0 := by
  let q : C → ℝ := fun a => monomial (N.complexVec a) x / monomial (N.complexVec a) c
  let w : R → ℝ := fun r => k r * monomial (N.complexVec (N.source r)) c
  have hq (a : C) : 0 < q a :=
    div_pos (monomial_pos hx _) (monomial_pos hcb.1 _)
  have hw (r : R) : 0 ≤ w r := (mul_pos (hk r) (monomial_pos hcb.1 _)).le
  have hflux (r : R) :
      k r * monomial (N.complexVec (N.source r)) x = w r * q (N.source r) := by
    dsimp [w, q]
    field_simp [(monomial_pos hcb.1 (N.complexVec (N.source r))).ne']
  calc
    _ = ∑ r, (w r * q (N.source r)) *
          (Real.log (q (N.target r)) - Real.log (q (N.source r))) := by
      simp_rw [ReactionNetwork.massActionVF_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = (k r * monomial (N.complexVec (N.source r)) x) *
            (∑ i, N.rxnVec r i * Real.log (x i / c i)) := by
          simp only [Finset.mul_sum, mul_assoc]
        _ = _ := by
          rw [hflux]
          simp only [q, log_monomial_ratio hx hcb.1, ReactionNetwork.rxnVec, sub_mul,
            Finset.sum_sub_distrib]
    _ ≤ ∑ r, w r * (q (N.target r) - q (N.source r)) := by
      apply Finset.sum_le_sum
      intro r _
      have h := Real.log_le_sub_one_of_pos (div_pos (hq (N.target r)) (hq (N.source r)))
      rw [Real.log_div (hq (N.target r)).ne' (hq (N.source r)).ne'] at h
      have he : q (N.source r) * (q (N.target r) / q (N.source r) - 1) =
          q (N.target r) - q (N.source r) := by field_simp [(hq (N.source r)).ne']
      calc
        _ ≤ (w r * q (N.source r)) * (q (N.target r) / q (N.source r) - 1) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (hw r) (hq _).le)
        _ = _ := by rw [mul_assoc, he]
    _ = 0 := balance_sum N hcb q

omit [DecidableEq S] in
private theorem energy_hasDerivWithinAt {c : S → ℝ} (hc : IsPos c)
    {x : ℝ → S → ℝ} {v : S → ℝ} {I : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt x v I t) (hx : IsPos (x t)) :
    HasDerivWithinAt (fun u => hornJacksonEnergy c (x u))
      (∑ i, v i * Real.log (x t i / c i)) I t := by
  unfold hornJacksonEnergy
  apply HasDerivWithinAt.fun_sum
  intro i _
  have hi := hasDerivWithinAt_pi.mp hd i
  have hratio : HasDerivWithinAt (fun u => x u i / c i) (v i / c i) I t :=
    hi.div_const _
  have hlog := (Real.hasDerivAt_log (div_pos (hx i) (hc i)).ne').comp_hasDerivWithinAt t hratio
  have h := (hi.mul (hlog.sub_const 1)).add_const (c i)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp [(hc i).ne', (hx i).ne']
    ring

private theorem energy_antitone {N : ReactionNetwork S C R} {k : Rates R}
    (hk : PosRates k) {c : S → ℝ} (hcb : N.IsComplexBalanced k c)
    {α : (S → ℝ) → ℝ} (hα : ∀ p, 0 ≤ α p) {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (sol : IsGlobalForwardSolution (fun p => α p • N.massActionVF k p) x₀ x)
    (hpos : ∀ t ≥ 0, IsPos (x t)) :
    AntitoneOn (fun t => hornJacksonEnergy c (x t)) (Ici 0) := by
  have hd (t : ℝ) (ht : t ∈ Ici 0) := energy_hasDerivWithinAt hcb.1 (sol.1.2 t ht) (hpos t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
  · intro t ht
    exact (hd t (interior_subset ht)).mono interior_subset
  · intro t ht
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (hα _) (energy_production_nonpos N hk hcb
      (hpos t (interior_subset ht)))

omit [DecidableEq S] in
private theorem energy_sublevel_bounded {c x₀ : S → ℝ} (hc : IsPos c) (hx₀ : IsPos x₀) :
    ∃ M > 0, ∀ x : S → ℝ, IsPos x → hornJacksonEnergy c x ≤ hornJacksonEnergy c x₀ →
      ∀ i, x i ≤ M := by
  let M := 1 + hornJacksonEnergy c x₀ + Real.exp 2 * ∑ j, c j
  have hE := hornJacksonEnergy_nonneg hc fun i => (hx₀ i).le
  have hsum : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => (hc j).le
  have hM : 0 < M := by
    dsimp [M]
    linarith [mul_nonneg (Real.exp_pos 2).le hsum]
  refine ⟨M, hM, fun x hx hlevel i => ?_⟩
  by_cases hi : Real.exp 2 * c i ≤ x i
  · have hlog : 2 ≤ Real.log (x i / c i) :=
      (Real.le_log_iff_exp_le (div_pos (hx i) (hc i))).2 ((le_div_iff₀ (hc i)).2 hi)
    have hcoord : x i ≤ x i * (Real.log (x i / c i) - 1) + c i := by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log (x i / c i) - 1 by linarith) (hx i).le
      linarith [hc i]
    have hscalar (j : S) : 0 ≤ x j * (Real.log (x j / c j) - 1) + c j := by
      simpa [hornJacksonEnergy] using
        (hornJacksonEnergy_nonneg (ι := Unit) (xStar := fun _ => c j) (x := fun _ => x j)
          (fun _ => hc j) (fun _ => (hx j).le))
    have hs : x i * (Real.log (x i / c i) - 1) + c i ≤ hornJacksonEnergy c x :=
      Finset.single_le_sum (fun j _ => hscalar j) (Finset.mem_univ i)
    exact hcoord.trans (hs.trans (hlevel.trans (by
      dsimp [M]
      linarith [mul_nonneg (Real.exp_pos 2).le hsum])))
  · have hs : c i ≤ ∑ j, c j :=
      Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    exact (lt_of_not_ge hi).le.trans ((mul_le_mul_of_nonneg_left hs (Real.exp_pos 2).le).trans
      (by dsimp [M]; linarith))

private theorem contDiff_massActionVF (N : ReactionNetwork S C R) (k : Rates R) :
    ContDiff ℝ 1 (N.massActionVF k) := by
  change ContDiff ℝ 1 (fun x => N.massActionVF k x)
  simp_rw [ReactionNetwork.massActionVF_eq_sum]
  unfold monomial
  fun_prop

omit [DecidableEq S] in
private theorem segment_agree {W : (S → ℝ) → (S → ℝ)} (hW : LocallyLipschitz W)
    {z : S → ℝ} {a b : ℝ} {f g : ℝ → S → ℝ}
    (hf : IsForwardSolutionSegment W z f a) (hg : IsForwardSolutionSegment W z g b) :
    EqOn f g (Icc 0 (min a b)) := by
  let I := Icc (0 : ℝ) (min a b)
  have sa : I ⊆ Icc 0 a := Icc_subset_Icc_right (min_le_left ..)
  have sb : I ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_right ..)
  have cf : ContinuousOn f I := fun t ht => (hf.2 t (sa ht)).continuousWithinAt.mono sa
  have cg : ContinuousOn g I := fun t ht => (hg.2 t (sb ht)).continuousWithinAt.mono sb
  let B := f '' I ∪ g '' I
  have hc : IsCompact B := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K, hK⟩ := hW.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have nb {t u : ℝ} (ht : 0 ≤ t) (hu : t < u) : Icc 0 u ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE hu) (Icc_subset_Icc_left ht)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => B)
    (fun _ _ => hK) cf _ _ cg _ _ (hf.1.trans hg.1.symm)
  · intro t ht
    exact (hf.2 t (sa ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
      (nb ht.1 (ht.2.trans_le (min_le_left ..)))
  · exact fun t ht => Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · intro t ht
    exact (hg.2 t (sb ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
      (nb ht.1 (ht.2.trans_le (min_le_right ..)))
  · exact fun t ht => Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

omit [DecidableEq S] in
private theorem bounded_global {W : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hK : LipschitzWith K W) (hbound : ∃ L : ℝ, ∀ x, ‖W x‖ ≤ L) (z : S → ℝ) :
    ∃ x, IsGlobalForwardSolution W z x := by
  obtain ⟨L, hL⟩ := hbound
  let l : ℝ≥0 := ⟨L, (norm_nonneg (W z)).trans (hL z)⟩
  let H (t : ℝ) := |t| + 1
  have hH (t : ℝ) : 0 < H t := by dsimp [H]; positivity
  have htH (t : ℝ) : t < H t := by dsimp [H]; linarith [le_abs_self t]
  have seg (t : ℝ) : ∃ x, IsForwardSolutionSegment W z x (H t) := by
    let a : ℝ≥0 := l * ⟨H t, (hH t).le⟩
    let t₀ : Icc (0 : ℝ) (H t) := ⟨0, le_rfl, (hH t).le⟩
    have hpic : IsPicardLindelof (fun _ => W) t₀ z a 0 l K :=
      IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith
        (by simp [t₀, a, (hH t).le]; exact le_rfl)
    exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose X hs using seg
  let g := fun t => X t t
  refine ⟨g, (isGlobalForwardSolution_iff_ici W z g).2 ⟨(hs 0).1, ?_⟩⟩
  intro t ht
  have hn : Icc 0 (H t) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (htH t))]
      with u hu hu'
    exact ⟨hu, hu'.le⟩
  have he : g =ᶠ[𝓝[Ici 0] t] X t := by
    filter_upwards [hn] with u hu
    exact segment_agree hK.locallyLipschitz (hs u) (hs t) ⟨hu.1, le_min (htH u).le hu.2⟩
  exact ((hs t).2 t ⟨ht, (htH t).le⟩).mono_of_mem_nhdsWithin hn
    |>.congr_of_eventuallyEq_of_mem he ht

omit [DecidableEq S] in
private theorem global_segment {W : (S → ℝ) → (S → ℝ)} {z : S → ℝ} {x : ℝ → S → ℝ}
    (h : IsGlobalForwardSolution W z x) (T : ℝ) : IsForwardSolutionSegment W z x T :=
  ⟨h.1.1, fun t ht => (h.1.2 t ht.1).mono (fun _ hu => hu.1)⟩

/-- Forward mass-action trajectories with the same initial state agree at nonnegative times. -/
theorem eqOn_of_global_forward_solution
    (N : ReactionNetwork S C R) (k : Rates R) (x₀ : S → ℝ) {x y : ℝ → S → ℝ}
    (hx : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hy : IsGlobalForwardSolution (N.massActionVF k) x₀ y) :
    Set.EqOn x y (Set.Ici 0) := by
  intro t ht
  exact segment_agree (contDiff_massActionVF N k).locallyLipschitz
    (global_segment hx t) (global_segment hy t) ⟨ht, le_min le_rfl le_rfl⟩

private def reducedExponent (y : S → ℕ) (i j : S) : ℕ :=
  if j = i then y j - 1 else y j

private theorem monomial_factor (y : S → ℕ) (x : S → ℝ) (i : S) (hi : 0 < y i) :
    monomial y x = x i * monomial (reducedExponent y i) x := by
  have hpow : x i ^ y i = x i * x i ^ (y i - 1) := by
    conv_lhs => rw [show y i = y i - 1 + 1 by omega, pow_succ']
  have hprod :
      (∏ j ∈ Finset.univ.erase i, x j ^ y j) =
        ∏ j ∈ Finset.univ.erase i, x j ^ reducedExponent y i j :=
    Finset.prod_congr rfl fun j hj => by simp [reducedExponent, Finset.ne_of_mem_erase hj]
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hpow, mul_assoc, hprod]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [reducedExponent]

private theorem exists_loss_bound (N : ReactionNetwork S C R) {k : Rates R}
    (hk : PosRates k) (M : ℝ) (i : S) :
    ∃ K ≥ 0, ∀ x : S → ℝ, IsPos x → (∀ j, x j ≤ M) →
      -K * x i ≤ N.massActionVF k x i := by
  let b : S → ℝ := fun _ => max M 1
  have hb : IsPos b := fun _ => zero_lt_one.trans_le (le_max_right M 1)
  let A (r : R) := k r * |N.rxnVec r i| *
    monomial (reducedExponent (N.complexVec (N.source r)) i) b
  have hA (r : R) : 0 ≤ A r :=
    mul_nonneg (mul_nonneg (hk r).le (abs_nonneg _)) (monomial_pos hb _).le
  refine ⟨∑ r, A r, Finset.sum_nonneg fun r _ => hA r, ?_⟩
  intro x hx hM
  rw [ReactionNetwork.massActionVF_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : 0 ≤ N.rxnVec r i
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hA r)) (hx i).le).trans
      (mul_nonneg (mul_nonneg (hk r).le (monomial_pos hx _).le) hr)
  · have hneg := lt_of_not_ge hr
    have hi : 0 < N.complexVec (N.source r) i := by
      by_contra! h
      rw [ReactionNetwork.rxnVec, Nat.eq_zero_of_le_zero h, Nat.cast_zero, sub_zero] at hneg
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hneg
    let y := reducedExponent (N.complexVec (N.source r)) i
    have hmono : monomial y x ≤ monomial y b := by
      apply Finset.prod_le_prod₀
      · exact fun j _ => pow_nonneg (hx j).le _
      · exact fun j _ => pow_le_pow_left₀ (hx j).le ((hM j).trans (le_max_left M 1)) _
    rw [monomial_factor _ _ _ hi]
    change -(k r * |N.rxnVec r i| * monomial y b) * x i ≤
      k r * (x i * monomial y x) * N.rxnVec r i
    rw [abs_of_neg hneg]
    have h := mul_le_mul_of_nonpos_right hmono
      (show k r * x i * N.rxnVec r i ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk r).le (hx i).le) hneg.le)
    convert h using 1 <;> ring

/-- A scalar cutoff taking values in `[0, 1]` preserves finite-time positivity. -/
private theorem positive_of_scaled_solution (N : ReactionNetwork S C R) {k : Rates R}
    (hk : PosRates k) {α : (S → ℝ) → ℝ} (hα₀ : ∀ p, 0 ≤ α p) (hα₁ : ∀ p, α p ≤ 1)
    {x₀ : S → ℝ} (hx₀ : IsPos x₀) {x : ℝ → S → ℝ}
    (sol : IsGlobalForwardSolution (fun p => α p • N.massActionVF k p) x₀ x) :
    ∀ T ≥ 0, IsPos (x T) := by
  intro T hT
  by_contra hbad
  let I := Icc (0 : ℝ) T
  let positive : Set (S → ℝ) := {p | IsPos p}
  have hopen : IsOpen positive := by
    change IsOpen {p : S → ℝ | ∀ i, 0 < p i}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hcont : ContinuousOn x I := fun t ht => ((global_segment sol T).2 t ht).continuousWithinAt
  -- A first exit from the positive orthant exists if positivity fails by time T.
  let failed := I ∩ x ⁻¹' positiveᶜ
  have hcompact : IsCompact failed := by
    apply isCompact_Icc.of_isClosed_subset
    · exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
    · exact inter_subset_left
  obtain ⟨τ, hτ⟩ := hcompact.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, hbad⟩
  have hτmem : τ ∈ I := hτ.1.1
  have hbefore (t : ℝ) (ht₀ : 0 ≤ t) (htτ : t < τ) : IsPos (x t) := by
    by_contra ht
    exact (not_le_of_gt htτ) (hτ.2 ⟨⟨ht₀, htτ.le.trans hτmem.2⟩, ht⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hτ.1.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨K, hK, hLoss⟩ := exists_loss_bound N hk M i
  let f (t : ℝ) := x t i * Real.exp (K * t)
  let D (t : ℝ) := ((α (x t) • N.massActionVF k (x t)) i + K * x t i) * Real.exp (K * t)
  have hsub : Icc 0 τ ⊆ I := Icc_subset_Icc_right hτmem.2
  have hf : ContinuousOn f (Icc 0 τ) := by
    exact ((continuous_apply i).comp_continuousOn (hcont.mono hsub)).mul
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (K * t))).continuousOn
  have hder (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) :
      HasDerivWithinAt f (D t) (interior (Icc 0 τ)) t := by
    rw [interior_Icc] at ht
    have hxi := hasDerivAt_pi.mp (sol.2 t ht.1) i
    have hlin : HasDerivAt (fun u : ℝ => K * u) K t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul K
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (K * u)) (Real.exp (K * t) * K) t :=
      (Real.hasDerivAt_exp (K * t)).comp t hlin
    apply HasDerivAt.hasDerivWithinAt
    convert hxi.mul hexp using 1
    dsimp [D]
    ring
  have hD (t : ℝ) (ht : t ∈ interior (Icc 0 τ)) : 0 ≤ D t := by
    rw [interior_Icc] at ht
    have hp := hbefore t ht.1.le ht.2
    have hcoord (j : S) : x t j ≤ M :=
      (le_abs_self _).trans ((norm_le_pi_norm (x t) j).trans (hM t (hsub ⟨ht.1.le, ht.2.le⟩)))
    have h₁ := mul_le_mul_of_nonneg_left (hLoss (x t) hp hcoord) (hα₀ (x t))
    have h₂ := mul_le_mul_of_nonpos_right (hα₁ (x t))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (hp i).le)
    dsimp [D]
    exact mul_nonneg (by linarith only [h₁, h₂]) (Real.exp_pos _).le
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hf hder hD
  have hCompare := hmono ⟨le_rfl, hτmem.1⟩ ⟨hτmem.1, le_rfl⟩ hτmem.1
  have hinit : 0 < f 0 := by
    dsimp [f]
    rw [sol.1.1]
    exact mul_pos (hx₀ i) (Real.exp_pos _)
  exact hi (pos_of_mul_pos_left (hinit.trans_le hCompare) (Real.exp_pos _).le)

/-- Positive mass-action solutions at complex balance stay in a common bounded box. -/
theorem exists_upper_bound_of_global_pos_solution_of_complexBalanced
    (N : ReactionNetwork S C R) (k : Rates R) (x₀ : S → ℝ) (hk : PosRates k)
    (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀)
    {x : ℝ → S → ℝ} (sol : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hpos : ∀ t ≥ 0, IsPos (x t)) :
    ∃ M > 0, ∀ t ≥ 0, ∀ i, x t i ≤ M := by
  obtain ⟨c, hc, hcb⟩ := hcb
  obtain ⟨M, hM, hlevel⟩ := energy_sublevel_bounded hc hx₀
  have hscaled : IsGlobalForwardSolution
      (fun p => (1 : ℝ) • N.massActionVF k p) x₀ x := by simpa using sol
  have hE := energy_antitone hk hcb (α := fun _ => 1) (fun _ => zero_le_one) hscaled hpos
  refine ⟨M, hM, fun t ht => hlevel (x t) (hpos t ht) ?_⟩
  simpa only [sol.1.1] using hE (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht ht

/-- At complex balance, every positive initial state has a global positive forward trajectory. -/
theorem exists_global_pos_solution_of_complexBalanced
    (N : ReactionNetwork S C R) (k : Rates R) (x₀ : S → ℝ)
    (hk : PosRates k) (hcb : ∃ c, IsPos c ∧ N.IsComplexBalanced k c) (hx₀ : IsPos x₀) :
    ∃ x : ℝ → S → ℝ, IsGlobalForwardSolution (N.massActionVF k) x₀ x ∧
      ∀ t ≥ 0, IsPos (x t) := by
  obtain ⟨c, hc, hcb⟩ := hcb
  obtain ⟨M, hM, hlevel⟩ := energy_sublevel_bounded hc hx₀
  -- Solve a compactly supported vector field and use entropy to keep its cutoff equal to one.
  let bump : ContDiffBump (0 : S → ℝ) := ⟨M, M + 1, hM, lt_add_one M⟩
  let W (p : S → ℝ) := bump p • N.massActionVF k p
  have hsmooth : ContDiff ℝ 1 W := bump.contDiff.smul (contDiff_massActionVF N k)
  have hcompact : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hsmooth.lipschitzWith_of_hasCompactSupport hcompact (by norm_num)
  obtain ⟨x, sol⟩ := bounded_global hK (hcompact.exists_bound_of_continuous hsmooth.continuous) x₀
  have hpos := positive_of_scaled_solution N hk (α := bump) bump.nonneg'
    (fun _ => bump.le_one) hx₀ sol
  have hE := energy_antitone hk hcb (α := bump) bump.nonneg' sol hpos
  have hone (t : ℝ) (ht : 0 ≤ t) : bump (x t) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hM.le).2
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (hpos t ht i)]
    apply hlevel (x t) (hpos t ht) _ i
    simpa only [sol.1.1] using hE (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht ht
  refine ⟨x, (isGlobalForwardSolution_iff_ici ..).2 ⟨sol.1.1, fun t ht => ?_⟩, hpos⟩
  simpa only [W, hone t ht, one_smul] using sol.1.2 t ht

end
end Papers.ComplexBalancedGAC.MassActionODE
