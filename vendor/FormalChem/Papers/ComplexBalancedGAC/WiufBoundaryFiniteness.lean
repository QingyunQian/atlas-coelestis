import Papers.ComplexBalancedGAC.WiufFrozenBalance

namespace Papers.ComplexBalancedGAC.WiufBoundaryFiniteness

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics Set Filter
open scoped BigOperators Topology NNReal
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
variable (N : ReactionNetwork S C R)

def zeroSet (z : S → ℝ) : Finset S :=
  open Classical in Finset.univ.filter (fun i => z i = 0)

omit [DecidableEq S] in
@[simp] theorem mem_zeroSet {z : S → ℝ} {i : S} : i ∈ zeroSet z ↔ z i = 0 := by
  simp [zeroSet]

theorem realisable_zeroSet {k : Rates R} {x₀ z : S → ℝ}
    (hk : PosRates k) (hx₀ : IsPos x₀) (hz : z ∈ closure {w | N.PosCompatClass x₀ w})
    (he : N.massActionVF k z = 0) (hn : (zeroSet z).Nonempty) :
    N.RealisableSiphon x₀ (zeroSet z) :=
  ⟨hx₀, hn, WiufFrozenBalance.siphon_of_stationary N hk
    (WiufFrozenBalance.closedClass_of_mem_closure hz).1 (fun _ => mem_zeroSet.symm) he,
    z, hz, fun _ => mem_zeroSet.symm⟩

/-- Each stationary point is determined by its zero set in the closed class. -/
theorem finite_stationary {k : Rates R} {c x₀ : S → ℝ}
    (hk : PosRates k) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c) (hx₀ : IsPos x₀)
    (hfaces : ∀ σ : Finset S, N.RealisableSiphon x₀ σ →
      N.S0Subspace σ = N.SblindSubspace σ) :
    {z | z ∈ closure {w | N.PosCompatClass x₀ w} ∧ N.massActionVF k z = 0}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := zeroSet) (t := univ) (mapsTo_univ _ _) ?_ finite_univ
  intro y hy z hz heq
  have hyc := WiufFrozenBalance.closedClass_of_mem_closure hy.1
  have hzc := WiufFrozenBalance.closedClass_of_mem_closure hz.1
  by_cases hn : (zeroSet z).Nonempty
  · exact WiufFrozenBalance.stationary_eq_of_same_face N hk hw hc hyc hzc
      (fun i => by rw [← heq, mem_zeroSet]) (fun _ => mem_zeroSet.symm) hy.2 hz.2
      (hfaces _ (realisable_zeroSet N hk hx₀ hz.1 hz.2 hn))
  · have hpos (w : S → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hwz : zeroSet w = zeroSet z) : IsPos w := by
      intro i
      exact lt_of_le_of_ne (hw₀ i) (fun h => hn ⟨i, hwz ▸ mem_zeroSet.mpr h.symm⟩)
    have hyp := hpos y hyc.1 heq
    have hzp := hpos z hzc.1 rfl
    exact Core.unique_in_class N hk ((Core.balanced_iff_stationary N hk hc hyp).2 hy.2)
      ((Core.balanced_iff_stationary N hk hc hzp).2 hz.2) ⟨hyp, hyc.2⟩ ⟨hzp, hzc.2⟩

theorem smooth_vf (k : Rates R) : ContDiff ℝ 1 (N.massActionVF k) := by
  have he : N.massActionVF k = fun x i =>
      ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i :=
    funext fun x => funext fun i => N.massActionVF_apply k x i
  rw [he]
  unfold monomial
  fun_prop

omit [DecidableEq S] in
private theorem continuous_energy {c : S → ℝ} (hc : IsPos c) : Continuous (hornJacksonEnergy c) := by
  have hcell (i : S) : Continuous (fun x : S → ℝ =>
      x i * Real.log (x i) - x i * (Real.log (c i) + 1) + c i) :=
    ((Real.continuous_mul_log.comp (continuous_apply i)).sub
      ((continuous_apply i).mul continuous_const)).add continuous_const
  apply (continuous_finsetSum Finset.univ (fun i _ => hcell i)).congr
  intro x
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · rw [Real.log_div hi (hc i).ne']
    ring

omit [DecidableEq S] in
theorem energy_derivative {c v : S → ℝ} {x : ℝ → S → ℝ} {t : ℝ} {D : Set ℝ}
    (hc : IsPos c) (hx : IsPos (x t)) (hd : HasDerivWithinAt x v D t) :
    HasDerivWithinAt (fun u => hornJacksonEnergy c (x u))
      (∑ i, Real.log (x t i / c i) * v i) D t := by
  apply HasDerivWithinAt.fun_sum
  intro i _
  have h := hasDerivWithinAt_pi.mp hd i
  have hlog := ((h.div_const (c i)).log (div_pos (hx i) (hc i)).ne').sub_const 1
  convert (h.mul hlog).add_const (c i) using 1
  field_simp [(hx i).ne', (hc i).ne']
  ring

def energyBox (c x₀ : S → ℝ) (i : S) : ℝ :=
  max (hornJacksonEnergy c x₀) (c i * Real.exp 2)

omit [DecidableEq S] in
theorem mem_energyBox {c x₀ z : S → ℝ} (hc : IsPos c) (hz : IsPos z)
    (hE : hornJacksonEnergy c z ≤ hornJacksonEnergy c x₀) : z ∈ Icc 0 (energyBox c x₀) := by
  refine ⟨fun i => (hz i).le, fun i => ?_⟩
  by_cases hi : z i ≤ c i * Real.exp 2
  · exact hi.trans (le_max_right _ _)
  have hlog : 2 ≤ Real.log (z i / c i) := by
    apply (Real.le_log_iff_exp_le (div_pos (hz i) (hc i))).mpr
    apply (le_div_iff₀ (hc i)).mpr
    simpa only [mul_comm] using le_of_not_ge hi
  have hcell (j : S) : 0 ≤ z j * (Real.log (z j / c j) - 1) + c j := by
    have h := Core.phi_nonneg (hz j) (hc j)
    rw [Real.log_div (hz j).ne' (hc j).ne']
    unfold Core.phi at h
    linarith only [h]
  have hterm := Finset.single_le_sum (fun j _ => hcell j) (Finset.mem_univ i)
  change z i * (Real.log (z i / c i) - 1) + c i ≤ hornJacksonEnergy c z at hterm
  have hxi : z i ≤ hornJacksonEnergy c z := by
    nlinarith [mul_nonneg (hz i).le (sub_nonneg.mpr hlog), (hc i).le]
  exact (hxi.trans hE).trans (le_max_left _ _)

private def rootDissipation (k : Rates R) (c z : S → ℝ) : ℝ :=
  ∑ r, Core.flux N k c r *
    (Real.sqrt (Core.activity N c z (N.source r)) -
      Real.sqrt (Core.activity N c z (N.target r))) ^ 2

private theorem rootDissipation_nonneg {k : Rates R} {c : S → ℝ}
    (hk : PosRates k) (hc : IsPos c) (z : S → ℝ) : 0 ≤ rootDissipation N k c z :=
  Finset.sum_nonneg fun r _ => mul_nonneg (Core.flux_pos N hk hc r).le (sq_nonneg _)

private theorem rootDissipation_le {k : Rates R} {c z : S → ℝ}
    (hk : PosRates k) (hc : IsPos c) (hz : IsPos z) :
    rootDissipation N k c z ≤ Core.dissipation N k c z := by
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (Core.flux_pos N hk hc r).le
  have hu := Core.activity_pos N hc hz (N.source r)
  have hv := Core.activity_pos N hc hz (N.target r)
  simpa only [WiufChetaevInequalities.phi, Core.phi, Real.log_div hu.ne' hv.ne'] using
    WiufChetaevInequalities.sqrt_sub_sq_le_phi hu hv

private theorem continuous_rootDissipation (k : Rates R) (c : S → ℝ) :
    Continuous (rootDissipation N k c) := by
  unfold rootDissipation Core.activity monomial
  fun_prop

/-- Comparison with the mean entropy loss on a short interval shows that the
continuous square-root dissipation tends to zero along the trajectory. -/
private theorem rootDissipation_tendsto_zero {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x) (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) :
    Tendsto (rootDissipation N k c ∘ x) atTop (𝓝 0) := by
  let E := hornJacksonEnergy c ∘ x
  let D := rootDissipation N k c ∘ x
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (-Core.dissipation N k c (x t)) (Ici 0) t :=
    Core.energy_hasDerivWithinAt N hc hs.1 ht (hp t ht)
  have hcx : ContinuousOn x (Ici 0) := fun t ht => (hs.1.2 t ht).continuousWithinAt
  have hE : ContinuousOn E (Ici 0) := (continuous_energy hc.1).comp_continuousOn hcx
  have hanti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hE
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => neg_nonpos.mpr (Core.dissipation_nonneg N hk hc.1 (hp t (interior_subset ht))))
  let F (t : ℝ) := E (max t 0)
  have hF : Antitone F := fun t u htu =>
    hanti (le_max_right t 0) (le_max_right u 0) (max_le_max_right 0 htu)
  have hB : BddBelow (range F) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ hornJacksonEnergy_nonneg hc.1 (fun i => (hp _ (le_max_right _ _) i).le)⟩
  have hlim : Tendsto E atTop (𝓝 (⨅ t, F t)) :=
    (tendsto_atTop_ciInf hF hB).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [F, max_eq_left ht])
  obtain ⟨B, hB⟩ := hK.bddAbove_image (smooth_vf N k).continuous.norm.continuousOn
  have hspeed : LipschitzOnWith ⟨max B 0, le_max_right _ _⟩ x (Ici 0) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hs.1.2
    intro t ht
    change ‖N.massActionVF k (x t)‖ ≤ max B 0
    exact (hB (mem_image_of_mem _ (hin t ht))).trans (le_max_left _ _)
  have huc : UniformContinuousOn D (Ici 0) :=
    (hK.uniformContinuousOn_of_continuous (continuous_rootDissipation N k c).continuousOn).comp
      hspeed.uniformContinuousOn hin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  have hslope : Tendsto (fun t => (E (t + a) - E t) / a) atTop (𝓝 0) := by
    simpa using ((hlim.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).sub hlim).div_const a
  filter_upwards [eventually_ge_atTop (0 : ℝ), Metric.tendsto_nhds.mp hslope (ε / 2) (half_pos hε)]
    with t ht hsmall
  obtain ⟨u, huI, heq⟩ := exists_hasDerivAt_eq_slope E (fun v => -Core.dissipation N k c (x v))
    (lt_add_of_pos_right t ha) (hE.mono (fun v hv => ht.trans hv.1))
    (fun v hv => (hd v (ht.trans hv.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hv.1)))
  rw [add_sub_cancel_left] at heq
  have htu : dist t u < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huI.1)]
    dsimp [a] at huI
    linarith [huI.2]
  have hnear := hu t ht u (ht.trans huI.1.le) htu
  have hphi : Core.dissipation N k c (x u) < ε / 2 := by
    rw [← heq, Real.dist_eq, sub_zero, abs_neg,
      abs_of_nonneg (Core.dissipation_nonneg N hk hc.1 (hp u (ht.trans huI.1.le)))] at hsmall
    exact hsmall
  have hsmallD : dist (D u) 0 < ε / 2 := by
    change dist (rootDissipation N k c (x u)) 0 < ε / 2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rootDissipation_nonneg N hk hc.1 _)]
    exact (rootDissipation_le N hk hc.1 (hp u (ht.trans huI.1.le))).trans_lt hphi
  change dist (D t) 0 < ε
  linarith [dist_triangle (D t) (D u) 0]

private theorem stationary_of_rootDissipation_zero {k : Rates R} {c z : S → ℝ}
    (hk : PosRates k) (hc : N.IsComplexBalanced k c) (hz : ∀ i, 0 ≤ z i)
    (hd : rootDissipation N k c z = 0) : N.massActionVF k z = 0 := by
  have hn (j : C) : 0 ≤ Core.activity N c z j :=
    div_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _) (Core.monomial_pos _ hc.1).le
  have hedges (r : R) : Core.activity N c z (N.source r) = Core.activity N c z (N.target r) := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => mul_nonneg (Core.flux_pos N hk hc.1 r).le (sq_nonneg _))).mp hd r (Finset.mem_univ r)
    have hs := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (Core.flux_pos N hk hc.1 r).ne'))
    exact (Real.sq_sqrt (hn (N.source r))).symm.trans
      ((congrArg (fun u : ℝ => u ^ 2) hs).trans (Real.sq_sqrt (hn (N.target r))))
  funext i
  rw [N.massActionVF_apply, Pi.zero_apply]
  let a (j : C) := Core.activity N c z j * (N.complexVec j i : ℝ)
  have hbal := Core.BalancedFlux.weighted N.source N.target (Core.flux N k c) a
  simp only [Core.balance_div N hc, mul_zero, Finset.sum_const_zero] at hbal
  rw [hbal]
  apply Finset.sum_congr rfl
  intro r _
  change Core.flux N k z r * N.rxnVec r i = _
  rw [Core.flux_scale N k hc.1 z r]
  dsimp [a, ReactionNetwork.rxnVec]
  rw [← hedges r]
  ring

omit [DecidableEq S] in
private theorem omega_preconnected {x : ℝ → S → ℝ} {K : Set (S → ℝ)}
    (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) (hx : ContinuousOn x (Ici 0)) :
    IsPreconnected (omegaLimit atTop (fun t (_ : Unit) => x t) {()}) := by
  let Ω := omegaLimit atTop (fun t (_ : Unit) => x t) {()}
  change IsPreconnected Ω
  have hΩ : IsCompact Ω := hK.of_isClosed_subset (isClosed_omegaLimit _ _ _) fun z hz =>
    hK.isClosed.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ () z).mp hz)
      ((eventually_ge_atTop (0 : ℝ)).mono hin)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hΩ.isClosed]
  intro u v hu hv huv huvDisj
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := normal_separation hu hv huvDisj
  have he : ∀ᶠ t in atTop, MapsTo (fun _ : Unit => x t) {()} K :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht _ _ => hin t ht
  have htail := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop (fun t (_ : Unit) => x t) {()} hK he (hU.union hV)
    (huv.trans (union_subset_union huU hvV))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htail.and (eventually_ge_atTop (0 : ℝ)))
  let A := x '' Ici T
  have hA : IsPreconnected A :=
    isPreconnected_Ici.image x (hx.mono (Ici_subset_Ici.mpr (hT T le_rfl).2))
  have hsub : A ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hT t ht).1 (mem_singleton ())
  have hωA : Ω ⊆ closure A := by
    intro z hz
    exact mapClusterPt_atTop_iff_forall_mem_closure.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ () z).mp hz) T
  rcases IsPreconnected.subset_or_subset hU hV hUV hsub hA with hleft | hright
  · left
    intro z hz
    have hn : z ∉ V := closure_minimal (hleft.trans hUV.subset_compl_right)
      hV.isClosed_compl (hωA hz)
    exact (huv hz).resolve_right (fun hzv => hn (hvV hzv))
  · right
    intro z hz
    have hn : z ∉ U := closure_minimal (hright.trans hUV.subset_compl_left)
      hU.isClosed_compl (hωA hz)
    exact (huv hz).resolve_left (fun hzu => hn (huU hzu))

/-- A bounded positive trajectory tends to a stationary point in the closure
of its compatibility class. -/
theorem converges_to_stationary {k : Rates R} {c x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : PosRates k) (hw : N.IsWeaklyReversible) (hc : N.IsComplexBalanced k c) (hx₀ : IsPos x₀)
    (hfaces : ∀ σ : Finset S, N.RealisableSiphon x₀ σ → N.S0Subspace σ = N.SblindSubspace σ)
    (hs : IsGlobalForwardSolution (N.massActionVF k) x₀ x) (hp : ∀ t ≥ 0, IsPos (x t))
    {K : Set (S → ℝ)} (hK : IsCompact K) (hin : ∀ t ≥ 0, x t ∈ K) :
    ∃ z ∈ closure {w | N.PosCompatClass x₀ w}, N.massActionVF k z = 0 ∧
      Tendsto x atTop (𝓝 z) := by
  let Ω := omegaLimit atTop (fun t (_ : Unit) => x t) {()}
  have hcluster (z : S → ℝ) : z ∈ Ω ↔ MapClusterPt z atTop x :=
    mem_omegaLimit_singleton_iff_mapClusterPt _ _ () z
  have hconf : ∀ᶠ t in atTop, x t ∈ K := (eventually_ge_atTop (0 : ℝ)).mono hin
  have hclass : ∀ᶠ t in atTop, x t ∈ closure {w | N.PosCompatClass x₀ w} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact subset_closure ⟨hp t ht, Core.trajectory_mem N hs.1 ht⟩
  have hd := rootDissipation_tendsto_zero N hk hc hs hp hK hin
  have hstat : Ω ⊆ {z | z ∈ closure {w | N.PosCompatClass x₀ w} ∧ N.massActionVF k z = 0} := by
    intro z hz
    have hcl := (hcluster z).mp hz
    have hzclass := isClosed_closure.mem_of_mapClusterPt hcl hclass
    have hroot := MapClusterPt.continuousAt_comp (continuous_rootDissipation N k c).continuousAt hcl
    have hzero : rootDissipation N k c z = 0 := by
      obtain ⟨ns, hzlim, hns⟩ := hroot.exists_seq_tendsto
      exact tendsto_nhds_unique hzlim (hd.comp hns)
    exact ⟨hzclass, stationary_of_rootDissipation_zero N hk hc
      (WiufFrozenBalance.closedClass_of_mem_closure hzclass).1 hzero⟩
  have hfinite := (finite_stationary N hk hw hc hx₀ hfaces).subset hstat
  have hpre := omega_preconnected hK hin (fun t ht => (hs.1.2 t ht).continuousWithinAt)
  have hsub := hpre.isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
  obtain ⟨z, hz⟩ := nonempty_omegaLimit_of_isCompact_absorbing
    atTop (fun t (_ : Unit) => x t) {()} hK
    ⟨Ici 0, eventually_ge_atTop _, closure_minimal
      (image2_subset_iff.2 fun t ht _ _ => hin t ht) hK.isClosed⟩ (singleton_nonempty ())
  exact ⟨z, (hstat hz).1, (hstat hz).2,
    hK.tendsto_nhds_of_unique_mapClusterPt hconf (fun w _ hw => hsub ((hcluster w).2 hw) hz)⟩

end
end Papers.ComplexBalancedGAC.WiufBoundaryFiniteness
