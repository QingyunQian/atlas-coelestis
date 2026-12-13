import Papers.DeficiencyTheory.DZTNoPosEq
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Papers.DeficiencyTheory.DZTStability

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics DZTNoPosEq
open Set Filter Metric
open scoped BigOperators Topology
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R) (k : Rates R)

private def potential (p : S → ℝ) := ReactionNetwork.columnMap p

omit [DecidableEq S] in
private lemma potential_apply (p v : S → ℝ) :
    potential p v = ∑ i, v i * p i := rfl

private lemma log_monomial {x : S → ℝ} (hx : IsPos x) (c : C) :
    Real.log (monomial (N.complexVec c) x) =
      ∑ i, (N.complexVec c i : ℝ) * Real.log (x i) := by
  rw [monomial, Real.log_prod (fun i _ => (pow_pos (hx i) _).ne')]
  simp only [Real.log_pow]

private lemma log_difference {x : S → ℝ} (hx : IsPos x) (r : R) :
    potential (fun i => Real.log (x i)) (N.rxnVec r) =
      Real.log (monomial (N.complexVec (N.target r)) x) -
      Real.log (monomial (N.complexVec (N.source r)) x) := by
  simp [potential_apply, ReactionNetwork.rxnVec, sub_mul, Finset.sum_sub_distrib, log_monomial N hx]

/-- Deficiency zero extends vertex potential differences to a linear species potential. -/
private lemma lift_potential (hδ : N.deficiency = 0) (p : C → ℝ) :
    ∃ q : S → ℝ, ∀ r, potential q (N.rxnVec r) = p (N.target r) - p (N.source r) := by
  let I := LinearMap.range N.incidenceMap
  let A := N.complexMap.comp I.subtype
  have hA : LinearMap.ker A = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact Subtype.ext (eq_zero_of_deficiency_zero N hδ v.property hv)
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective hA
  let L := ((potential p).comp I.subtype).comp B
  refine ⟨fun i => L (Pi.single i 1), fun r => ?_⟩
  have rep (v : S → ℝ) : potential (fun i => L (Pi.single i 1)) v = L v := by
    have hv : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_rhs => rw [← hv, map_sum]
    simp [potential_apply]
  rw [rep, ← N.complexMap_incidenceColumn]
  let u : I := ⟨N.incidenceColumn r, ⟨_, N.incidenceMap_single r⟩⟩
  change potential p ((B (A u)).val) = _
  rw [show B (A u) = u from LinearMap.congr_fun hB u]
  change potential p (N.incidenceColumn r) = _
  simp [potential, ReactionNetwork.incidenceColumn]

private def entropy (q x : S → ℝ) : ℝ :=
  ∑ i, x i * (Real.log (x i) - 1 - q i)

private def slope (q x : S → ℝ) : ℝ :=
  potential (fun i => Real.log (x i) - q i) (N.massActionVF k x)

omit [DecidableEq S] in
private lemma entropy_deriv {q : S → ℝ} {x : ℝ → S → ℝ} {t : ℝ} {J : Set ℝ}
    {v : S → ℝ} (h : HasDerivWithinAt x v J t) (hp : IsPos (x t)) :
    HasDerivWithinAt (fun u => entropy q (x u))
      (potential (fun i => Real.log (x t i) - q i) v) J t := by
  apply HasDerivWithinAt.fun_sum
  intro i _
  have hd := (hasDerivWithinAt_pi.mp h) i
  have hi := hd.mul (((hd.log (hp i).ne').sub_const 1).sub_const (q i))
  convert hi using 1
  field_simp [(hp i).ne']
  ring

private def ratio (b : C → ℝ) (x : S → ℝ) (c : C) :=
  monomial (N.complexVec c) x / b c

private lemma slope_sum {q : S → ℝ} {b : C → ℝ} (hb : IsPos b)
    (hq : ∀ r, potential q (N.rxnVec r) = Real.log (b (N.target r)) - Real.log (b (N.source r)))
    {x : S → ℝ} (hx : IsPos x) :
    slope N k q x = ∑ r, (k r * b (N.source r)) *
      (ratio N b x (N.source r) * (Real.log (ratio N b x (N.target r)) -
        Real.log (ratio N b x (N.source r)))) := by
  unfold slope
  rw [N.massActionVF_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hd : potential (fun i => Real.log (x i) - q i) (N.rxnVec r) =
      potential (fun i => Real.log (x i)) (N.rxnVec r) - potential q (N.rxnVec r) := by
    simp [potential_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [map_smul, smul_eq_mul, hd, log_difference N hx r, hq, ratio,
    Real.log_div (monomial_pos hx _).ne' (hb _).ne']
  field_simp [(hb _).ne']
  ring

private lemma tangent_bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s * (Real.log t - Real.log s) ≤ t - s ∧
      (s ≠ t → s * (Real.log t - Real.log s) < t - s) := by
  rw [← Real.log_div ht.ne' hs.ne']
  have he : s * (t / s - 1) = t - s := by field_simp
  constructor
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hs)) hs.le).trans he.le
  · intro hn
    have hne : t / s ≠ 1 := fun h => hn ((div_eq_one_iff_eq hs.ne').mp h).symm
    exact (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos ht hs) hne) hs).trans_le he.le

private lemma entropy_descent {q : S → ℝ} {b : C → ℝ} (hb : IsPos b) (hk : PosRates k)
    (hbal : N.laplacian k b = 0)
    (hq : ∀ r, potential q (N.rxnVec r) = Real.log (b (N.target r)) - Real.log (b (N.source r)))
    {x : S → ℝ} (hx : IsPos x) :
    slope N k q x ≤ 0 ∧ (slope N k q x = 0 →
      ∀ r, ratio N b x (N.source r) = ratio N b x (N.target r)) := by
  let w (r : R) := k r * b (N.source r)
  let v := ratio N b x
  let f (r : R) := w r * (v (N.source r) * (Real.log (v (N.target r)) - Real.log (v (N.source r))))
  let g (r : R) := w r * (v (N.target r) - v (N.source r))
  have hw (r : R) : 0 < w r := mul_pos (hk _) (hb _)
  have hv (c : C) : 0 < v c := div_pos (monomial_pos hx _) (hb _)
  have hle (r : R) : f r ≤ g r := mul_le_mul_of_nonneg_left (tangent_bound (hv _) (hv _)).1 (hw r).le
  have hg : ∑ r, g r = 0 := circulation_sum N (w := w) hbal v
  have hf : slope N k q x = ∑ r, f r := slope_sum N k hb hq hx
  refine ⟨hf.trans_le ((Finset.sum_le_sum fun r _ => hle r).trans hg.le), ?_⟩
  intro hz r
  by_contra hn
  have hlt : f r < g r := mul_lt_mul_of_pos_left ((tangent_bound (hv _) (hv _)).2 hn) (hw r)
  have := Finset.sum_lt_sum (fun e _ => hle e) ⟨r, Finset.mem_univ _, hlt⟩
  linarith

private lemma vf_zero_of_ratios {b : C → ℝ} (hb : IsPos b) (hbal : N.laplacian k b = 0)
    {x : S → ℝ} (he : ∀ r, ratio N b x (N.source r) = ratio N b x (N.target r)) :
    N.massActionVF k x = 0 := by
  let w (r : R) := k r * b (N.source r)
  let v := ratio N b x
  have hv (r : R) : w r * v (N.source r) = k r * monomial (N.complexVec (N.source r)) x := by
    dsimp [w, v, ratio]
    field_simp [(hb _).ne']
  ext i
  rw [N.massActionVF_apply]
  change _ = 0
  rw [← circulation_sum N (w := w) hbal (fun c => v c * (N.complexVec c i : ℝ))]
  apply Finset.sum_congr rfl
  intro r _
  rw [← hv, ← show v (N.source r) = v (N.target r) from he r]
  unfold ReactionNetwork.rxnVec
  ring

private theorem entropy_antitone {D : Set ℝ} (hD : Convex ℝ D) {E d : ℝ → ℝ}
    (hd : ∀ t ∈ D, HasDerivWithinAt E (d t) D t) (hs : ∀ t ∈ D, d t ≤ 0) :
    AntitoneOn E D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht => hs t (interior_subset ht))

private lemma const_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ t ∈ D, HasDerivWithinAt x 0 D t) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    x a = x b := by
  have := hD.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (by simp) hb ha
  simpa [sub_eq_zero] using this

theorem dzt_weaklyReversible_no_nonconstant_posPeriodic
    (_hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (_hN : N.IsWeaklyReversible) : ¬ HasNonconstantPositivePeriodicSolution N k := by
  rintro ⟨x, hx, a, b, ha, hb, hne⟩
  obtain ⟨m, hm, hbal⟩ := periodic_kernel N k hδ hx
  obtain ⟨q, hq⟩ := lift_potential N hδ (fun c => Real.log (m c))
  obtain ⟨hs, hp, T, hT, hper⟩ := hx
  let E (t : ℝ) := entropy q (x t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (slope N k q (x t)) (Ici 0) t :=
    entropy_deriv (hs.1.2 t ht) (hp t ht)
  have hm' := entropy_antitone (convex_Ici (0 : ℝ)) hd
    (fun t ht => (entropy_descent N k hm hk hbal hq (hp t ht)).1)
  apply hne
  apply const_of_zero (convex_Ici (0 : ℝ)) _ ha hb
  intro t ht
  have hseg : Icc t (t + T) ⊆ Ici 0 := fun s hs => ht.trans hs.1
  have heq : EqOn E (fun _ => E t) (Icc t (t + T)) := by
    intro s hs'
    have h1 := hm' ht (hseg hs') hs'.1
    have h2 := hm' (hseg hs') (ht.trans (le_add_of_nonneg_right hT.le)) hs'.2
    change entropy q (x (t + T)) ≤ E s at h2
    rw [hper t ht] at h2
    exact le_antisymm h1 h2
  have hi : t ∈ Icc t (t + T) := ⟨le_rfl, le_add_of_nonneg_right hT.le⟩
  have hz := (hasDerivWithinAt_const t (Icc t (t + T)) (E t)).congr heq (heq hi)
  have hu := uniqueDiffOn_Icc (lt_add_of_pos_right t hT) t hi
  have he := (((hd t ht).mono hseg).derivWithin hu).symm.trans (hz.derivWithin hu)
  rw [← vf_zero_of_ratios N k hm hbal ((entropy_descent N k hm hk hbal hq (hp t ht)).2 he)]
  exact hs.1.2 t ht

private lemma vf_smooth : ContDiff ℝ 1 (N.massActionVF k) := by
  simp_rw [funext (N.massActionVF_eq_sum k)]
  unfold monomial
  fun_prop

private lemma segment_class {a z : S → ℝ} {T : ℝ} {x : ℝ → S → ℝ}
    (hz : z - a ∈ N.stoichSubspace) (hs : IsForwardSolutionSegment (N.massActionVF k) z x T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t - a ∈ N.stoichSubspace := by
  let _ : IsClosed (N.stoichSubspace : Set (S → ℝ)) := N.stoichSubspace.isClosed_of_finiteDimensional
  let Q : (S → ℝ) →L[ℝ] ((S → ℝ) ⧸ N.stoichSubspace) := N.stoichSubspace.mkQL
  have hv (y : S → ℝ) : Q (N.massActionVF k y) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [N.massActionVF_eq_sum]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hd (s : ℝ) (hs' : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => Q (x u)) 0 (Icc 0 T) s := by
    simpa only [Function.comp_def, hv] using (Q.hasFDerivAt (x := x s)).comp_hasDerivWithinAt s (hs.2 s hs')
  have he := const_of_zero (convex_Icc (0 : ℝ) T) hd ht ⟨le_rfl, ht.1.trans ht.2⟩
  have hmem : x t - z ∈ N.stoichSubspace := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change Q (x t - z) = 0
    rwa [map_sub, sub_eq_zero, ← hs.1]
  simpa using N.stoichSubspace.add_mem hmem hz

omit [DecidableEq S] in
private lemma entropy_min {a y : S → ℝ} (ha : IsPos a) (hy : IsPos y) (hne : y ≠ a) :
    entropy (fun i => Real.log (a i)) a < entropy (fun i => Real.log (a i)) y := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  apply Finset.sum_lt_sum
  · intro i _
    have := (tangent_bound (hy i) (ha i)).1
    linarith only [this]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have := (tangent_bound (hy j) (ha j)).2 hj
    linarith only [this]

private lemma slope_strict {a y : S → ℝ} (ha : N.IsComplexBalanced k a) (hk : PosRates k)
    (hy : N.PosCompatClass a y) (hne : y ≠ a) :
    slope N k (fun i => Real.log (a i)) y < 0 := by
  let b (c : C) := monomial (N.complexVec c) a
  let q (i : S) := Real.log (y i) - Real.log (a i)
  have hb (c : C) : 0 < b c := monomial_pos ha.1 _
  have hdes := entropy_descent N k hb hk ha.2 (log_difference N ha.1) hy.1
  apply lt_of_le_of_ne hdes.1
  intro he
  have hz := hdes.2 he
  have hker : N.stoichSubspace ≤ LinearMap.ker (potential q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    have h := congrArg Real.log (hz r)
    simp only [ratio, Real.log_div (monomial_pos hy.1 _).ne' (hb _).ne'] at h
    change potential q (N.rxnVec r) = 0
    have hq : potential q (N.rxnVec r) =
        potential (fun i => Real.log (y i)) (N.rxnVec r) -
        potential (fun i => Real.log (a i)) (N.rxnVec r) := by
      simp [potential_apply, q, mul_sub, Finset.sum_sub_distrib]
    rw [hq, log_difference N hy.1, log_difference N ha.1]
    dsimp [b] at h
    linarith
  have hzero : potential q (y - a) = 0 := hker hy.2
  have hnn (i : S) : 0 ≤ (y i - a i) * q i := by
    rcases lt_trichotomy (a i) (y i) with hi | hi | hi
    · exact mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr (Real.log_lt_log (ha.1 i) hi).le)
    · simp [q, hi]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi.le)
        (sub_nonpos.mpr (Real.log_lt_log (hy.1 i) hi).le)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hpos : 0 < (y j - a j) * q j := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log (hy.1 j) h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log (ha.1 j) h))
  exact (Finset.sum_pos' (fun i _ => hnn i) ⟨j, Finset.mem_univ _, hpos⟩).ne' hzero

omit [DecidableEq S] in
private lemma open_positive : IsOpen {y : S → ℝ | IsPos y} := by
  change IsOpen {y : S → ℝ | ∀ i, 0 < y i}
  simpa only [ofPred_forall] using isOpen_iInter_of_finite (fun i : S =>
    (isOpen_lt continuous_const (continuous_apply i) : IsOpen {y : S → ℝ | 0 < y i}))

omit [DecidableEq S] in
private lemma entropy_cont {q : S → ℝ} {D : Set (S → ℝ)} (hD : ∀ y ∈ D, IsPos y) :
    ContinuousOn (entropy q) D := by
  apply continuousOn_finsetSum
  intro i _
  have hi := (continuous_apply (A := fun _ : S => ℝ) i).continuousOn (s := D)
  exact hi.mul (((hi.log fun y hy => (hD y hy i).ne').sub continuousOn_const).sub continuousOn_const)

private lemma slope_cont {q : S → ℝ} {D : Set (S → ℝ)} (hD : ∀ y ∈ D, IsPos y) :
    ContinuousOn (slope N k q) D := by
  change ContinuousOn (fun y => ∑ i, N.massActionVF k y i * (Real.log (y i) - q i)) D
  apply continuousOn_finsetSum
  intro i _
  have hi := (continuous_apply (A := fun _ : S => ℝ) i).continuousOn (s := D)
  exact ((continuous_apply i).comp (vf_smooth N k).continuous).continuousOn.mul
    ((hi.log fun y hy => (hD y hy i).ne').sub continuousOn_const)

/-- Continuous induction keeps a path inside a closed region when each initial
segment in the region ends in a fixed subset of its interior. -/
private lemma trap_initial_segments {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {T : ℝ} {B K : Set E} (hc : IsClosed B) (hi : K ⊆ interior B)
    (hx : ContinuousOn x (Icc 0 T)) (h0 : x 0 ∈ B)
    (hstep : ∀ t ∈ Icc 0 T, MapsTo x (Icc 0 t) B → x t ∈ K) : MapsTo x (Icc 0 T) K := by
  have hclosed := hx.preimage_isClosed_of_isClosed isClosed_Icc hc
  rw [inter_comm] at hclosed
  have hB := hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0 (by
    intro t ht hprev
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hright : Icc 0 T ∈ 𝓝[>] t :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2) (fun u hu => ⟨ht.1.trans hu.1.le, hu.2.le⟩)
    exact (hx t htT).mono_of_mem_nhdsWithin hright
      (mem_of_superset (isOpen_interior.mem_nhds (hi (hstep t htT hprev))) interior_subset))
  exact fun _ ht => hstep _ ht (fun _ hu => hB ⟨hu.1, hu.2.trans ht.2⟩)

/-- A small compact entropy sublevel traps every finite trajectory starting in it. -/
private lemma compact_trap {a : S → ℝ} (ha : N.IsComplexBalanced k a) (hk : PosRates k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set (S → ℝ)) (δ : ℝ), IsCompact K ∧ 0 < δ ∧ ball a δ ⊆ K ∧
      K ⊆ ball a ε ∧ (∀ y ∈ K, IsPos y) ∧
      ∀ z ∈ K, ∀ T ≥ 0, ∀ x, IsForwardSolutionSegment (N.massActionVF k) z x T →
        MapsTo x (Icc 0 T) K := by
  let q (i : S) := Real.log (a i)
  let V := entropy q
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (open_positive.mem_nhds (show a ∈ {y | IsPos y} from ha.1))
  let ρ := min r ε / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hε)
  have hrρ : ρ < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
  have hερ : ρ < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)
  let B := closedBall a ρ
  have hB : IsCompact B := isCompact_closedBall _ _
  have hp : ∀ y ∈ B, IsPos y := fun y hy => hball (lt_of_le_of_lt (mem_closedBall.mp hy) hrρ)
  have hc : ContinuousOn V B := entropy_cont hp
  obtain ⟨m, hm, hmin⟩ := (hB.diff isOpen_ball).exists_forall_le' (f := V)
    (hc.mono sdiff_subset) (a := V a) (fun y hy =>
      entropy_min ha.1 (hp y hy.1) (fun e => hy.2 (by simpa only [e] using (mem_ball_self (x := a) hρ))))
  let l := (V a + m) / 2
  have hl : V a < l := by dsimp [l]; linarith
  have hlm : l < m := by dsimp [l]; linarith
  let K := B ∩ V ⁻¹' Iic l
  have hK : IsCompact K := hB.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic) inter_subset_left
  have hKi : K ⊆ interior B := by
    intro y hy
    apply ball_subset_interior_closedBall
    by_contra h
    exact (not_le_of_gt hlm) ((hmin y ⟨hy.1, h⟩).trans hy.2)
  have han : B ∈ 𝓝 a := closedBall_mem_nhds _ hρ
  have hc' : ContinuousAt V a := (hc a (mem_closedBall_self hρ.le)).continuousAt han
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (inter_mem han (hc'.tendsto (Iic_mem_nhds hl)))
  refine ⟨K, δ, hK, hδ, hδK, fun y hy => lt_of_le_of_lt (mem_closedBall.mp hy.1) hερ,
    fun y hy => hp y hy.1, ?_⟩
  intro z hz T hT x hs
  apply trap_initial_segments hB.isClosed hKi
    (fun t ht => (hs.2 t ht).continuousWithinAt) (hs.1 ▸ hz.1)
  intro t ht hxt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd (s : ℝ) (hs' : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun u => V (x u)) (slope N k q (x s)) (Icc 0 t) s :=
    entropy_deriv ((hs.2 s (hsub hs')).mono hsub) (hp _ (hxt hs'))
  have hanti := entropy_antitone (convex_Icc 0 t) hd (fun s hs' =>
    (entropy_descent N k (fun c => monomial_pos ha.1 (N.complexVec c)) hk ha.2
      (log_difference N ha.1) (hp _ (hxt hs'))).1)
  have he : V (x t) ≤ V (x 0) := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  exact ⟨hxt ⟨ht.1, le_rfl⟩, (hs.1 ▸ he).trans hz.2⟩

private lemma global_segment {z : S → ℝ} {x : ℝ → S → ℝ}
    (hs : IsGlobalForwardSolution (N.massActionVF k) z x) (T : ℝ) :
    IsForwardSolutionSegment (N.massActionVF k) z x T :=
  ⟨hs.1.1, fun t ht => (hs.1.2 t ht.1).mono (fun _ h => h.1)⟩

/-- In a compact positive compatibility class region, strict entropy descent away from
the equilibrium forces every trapped solution to approach it. -/
private lemma converge_in_trap {a z : S → ℝ} {K : Set (S → ℝ)}
    (ha : N.IsComplexBalanced k a) (hk : PosRates k) (hz : N.PosCompatClass a z)
    (hK : IsCompact K) (hpos : ∀ y ∈ K, IsPos y)
    {x : ℝ → S → ℝ} (hs : IsGlobalForwardSolution (N.massActionVF k) z x)
    (hstay : ∀ t ≥ 0, x t ∈ K) : Tendsto x atTop (𝓝 a) := by
  let q (i : S) := Real.log (a i)
  let V := entropy q
  let D := K ∩ {y | y - a ∈ N.stoichSubspace}
  have hD : IsCompact D := hK.inter_right
    (N.stoichSubspace.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
  have hp (y : S → ℝ) (hy : y ∈ D) := hpos y hy.1
  have hc : ContinuousOn V D := entropy_cont hp
  have hx (t : ℝ) (ht : 0 ≤ t) : x t ∈ D :=
    ⟨hstay t ht, segment_class N k hz.2 (global_segment N k hs t) ⟨ht, le_rfl⟩⟩
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => V (x s)) (slope N k q (x t)) (Ici 0) t :=
    entropy_deriv (hs.1.2 t ht) (hp _ (hx t ht))
  have hm := entropy_antitone (convex_Ici (0 : ℝ)) hd (fun t ht =>
    (entropy_descent N k (fun c => monomial_pos ha.1 (N.complexVec c)) hk ha.2
      (log_difference N ha.1) (hp _ (hx t ht))).1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨c, hac, hcε⟩ := (hD.diff (isOpen_ball (x := a) (ε := ε))).exists_forall_le'
    (f := V) (hc.mono sdiff_subset) (a := V a) (fun y hy =>
      entropy_min ha.1 (hp y hy.1) (fun e => hy.2 (by simpa [e] using (mem_ball_self (x := a) hε))))
  suffices hex : ∃ t ≥ 0, V (x t) < c by
    obtain ⟨t, ht, he⟩ := hex
    refine ⟨t, fun s hs' => ?_⟩
    by_contra hn
    exact (not_le_of_gt ((hm ht (ht.trans hs') hs').trans_lt he)) (hcε _ ⟨hx s (ht.trans hs'), hn⟩)
  by_contra! hnever
  let H := D ∩ V ⁻¹' Ici c
  have hH : IsCompact H := hD.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hD.isClosed isClosed_Ici) inter_subset_left
  have hslope : ContinuousOn (fun y => -slope N k q y) H :=
    (slope_cont N k (q := q) (fun y (hy : y ∈ H) => hp y hy.1)).neg
  obtain ⟨η, hη, hηmin⟩ := hH.exists_forall_le' hslope (a := 0) (fun y hy =>
    neg_pos.mpr (slope_strict N k ha hk ⟨hp y hy.1, hy.1.2⟩
      (fun e => (not_le_of_gt hac) (e ▸ hy.2))))
  have hlin := entropy_antitone (E := fun t => V (x t) + t * η) (convex_Ici (0 : ℝ))
    (d := fun t => slope N k q (x t) + η)
    (fun t ht => by
      simpa only [Pi.add_def, id_eq, one_mul] using
        (hd t ht).add ((hasDerivWithinAt_id t (Ici 0)).mul_const η))
    (fun t ht => by have := hηmin (x t) ⟨hx t ht, hnever t ht⟩; linarith)
  let t := (V (x 0) - c + 1) / η
  have ht : 0 ≤ t := div_nonneg (by linarith [hnever 0 le_rfl]) hη.le
  have hbound := hlin (a := 0) (b := t) (show (0 : ℝ) ≤ 0 from le_rfl) ht ht
  change V (x t) + t * η ≤ V (x 0) + 0 * η at hbound
  dsimp only [t] at hbound
  rw [div_mul_cancel₀ _ hη.ne'] at hbound
  linarith [hnever t ht]

section Continuation

open scoped NNReal

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ι → ℝ} {z : ι → ℝ}

/-- Solutions of a globally Lipschitz field agree on any common initial interval. -/
private lemma agree_on_segment {L : ℝ≥0} (hL : LipschitzWith L F) {T : ℝ}
    {x y : ℝ → ι → ℝ} (hx : IsForwardSolutionSegment F z x T)
    (hy : IsForwardSolutionSegment F z y T) : EqOn x y (Icc 0 T) := by
  have right {g : ℝ → ι → ℝ} (hg : IsForwardSolutionSegment F z g T)
      (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt g (F (g t)) (Ici t) t :=
    (hg.2 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique (v := fun _ => F) (fun _ => hL)
    (fun t ht => (hx.2 t ht).continuousWithinAt) (right hx)
    (fun t ht => (hy.2 t ht).continuousWithinAt) (right hy) (hx.1.trans hy.1.symm)

private lemma restrict_segment {T U : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsForwardSolutionSegment F z x T) (h : U ≤ T) : IsForwardSolutionSegment F z x U :=
  ⟨hx.1, fun t ht => (hx.2 t (Icc_subset_Icc_right h ht)).mono (Icc_subset_Icc_right h)⟩

/-- For a bounded Lipschitz field, Picard–Lindelöf gives a segment of any
prescribed length. Uniqueness identifies these segments on their overlaps. -/
private lemma global_of_bounded_lipschitz {L : ℝ≥0} (hL : LipschitzWith L F)
    {M : ℝ} (hM : ∀ y, ‖F y‖ ≤ M) (z : ι → ℝ) : ∃ x, IsGlobalForwardSolution F z x := by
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

/-- A smooth cutoff on a ball containing the trap gives a bounded Lipschitz
field. Both the constructed solution and every original segment stay where
the two fields agree. -/
private lemma continuation_in_trap (hF : ContDiff ℝ 1 F) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hz : z ∈ K)
    (htrap : ∀ T ≥ 0, ∀ x, IsForwardSolutionSegment F z x T → MapsTo x (Icc 0 T) K) :
    HasForwardContinuation F z := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : ι → ℝ)
  let bump : ContDiffBump (0 : ι → ℝ) := ⟨r, r + 1, hr, lt_add_one _⟩
  let W (y : ι → ℝ) := bump y • F y
  have hW : ContDiff ℝ 1 W := bump.contDiff.smul hF
  have hc : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := hW.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hW.continuous
  obtain ⟨g, hg⟩ := global_of_bounded_lipschitz hL hM z
  have he : EqOn W F (closedBall 0 r) := fun y hy => by
    change bump y • F y = F y
    rw [bump.one_of_mem_closedBall hy, one_smul]
  have hgK (t : ℝ) (ht : 0 ≤ t) : g t ∈ K := by
    apply trap_initial_segments isClosed_closedBall (hKr.trans ball_subset_interior_closedBall)
      (fun s hs => (hg.1.2 s hs.1).continuousWithinAt.mono (fun _ hu => hu.1))
      (hg.1.1 ▸ ball_subset_closedBall (hKr hz)) (T := t) _ ⟨ht, le_rfl⟩
    intro u hu hB
    apply htrap u hu.1 g ⟨hg.1.1, ?_⟩ ⟨hu.1, le_rfl⟩
    intro s hs
    rw [← he (hB hs)]
    exact (hg.1.2 s hs.1).mono (fun _ h => h.1)
  have htrue : IsGlobalForwardSolution F z g := by
    apply (isGlobalForwardSolution_iff_ici ..).2
    refine ⟨hg.1.1, fun t ht => ?_⟩
    rw [← he (ball_subset_closedBall (hKr (hgK t ht)))]
    exact hg.1.2 t ht
  refine ⟨⟨g, htrue⟩, fun T hT x hx => ⟨g, htrue, ?_⟩⟩
  apply agree_on_segment hL (z := z)
  · exact ⟨hg.1.1, fun t ht => (hg.1.2 t ht.1).mono (fun _ hu => hu.1)⟩
  · refine ⟨hx.1, fun t ht => ?_⟩
    rw [he (ball_subset_closedBall (hKr (htrap T hT.le x hx ht)))]
    exact hx.2 t ht

end Continuation

theorem dzt_weaklyReversible_locallyAsymptoticallyStable
    (_hC : N.HasDistinctComplexes) (hδ : N.deficiency = 0) (hk : PosRates k)
    (_hN : N.IsWeaklyReversible) (a : S → ℝ) (ha : N.IsPosEquilibrium k a) :
    LocallyAsymptoticallyStableWithin (Set.ofPred (N.PosCompatClass a)) (N.massActionVF k) a := by
  have hb := dzt_posEquilibrium_isComplexBalanced N k hδ ha
  refine ⟨⟨ha.1, by simp⟩, ha.2, ?_, ?_⟩
  · intro ε hε
    obtain ⟨K, δ, _, hδ, hnear, hsmall, hp, htrap⟩ := compact_trap N k hb hk hε
    refine ⟨δ, hδ, ?_⟩
    intro z hz hzδ T hT x hs t ht
    have hxt := htrap z (hnear hzδ) T hT.le x hs ht
    exact ⟨⟨hp _ hxt, segment_class N k hz.2 hs ht⟩, hsmall hxt⟩
  · obtain ⟨K, δ, hK, hδ, hnear, _, hp, htrap⟩ := compact_trap N k hb hk (ε := 1) zero_lt_one
    refine ⟨δ, hδ, ?_⟩
    intro z hz hzδ
    refine ⟨continuation_in_trap (vf_smooth N k) hK (hnear hzδ) (htrap z (hnear hzδ)), ?_⟩
    intro x hs
    exact converge_in_trap N k hb hk hz hK hp hs
        (fun t ht => htrap z (hnear hzδ) t ht x (global_segment N k hs t) ⟨ht, le_rfl⟩)

end
end Papers.DeficiencyTheory.DZTStability
