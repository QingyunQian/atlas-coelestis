import Papers.ComplexBalancedGAC.WiufClassCoercivity

namespace Papers.ComplexBalancedGAC.WiufExclusion

open ChemPaperLib.Kinetics ChemPaperLib.Dynamics
open Papers.ComplexBalancedGAC.WiufChetaevInequalities
open Papers.ComplexBalancedGAC.WiufClassCoercivity
open Set Filter
open scoped BigOperators Topology
noncomputable section

/-- The last-entry argument in Section 5, separated from the chemical estimates. -/
theorem energy_lower_bound_after_last_entry {f g f' : ℝ → ℝ} {T rho nu m : ℝ}
    (hf : ContinuousOn f (Ici T)) (hg : ContinuousOn g (Ici T))
    (hderiv : ∀ s > T, g s < rho → HasDerivAt f (f' s) s)
    (hnonneg : ∀ s > T, g s < rho → 0 ≤ f' s)
    (hsphere : ∀ s ≥ T, g s = rho → nu ≤ f s)
    (hm : m ≤ nu) (hinit : g T < rho → m ≤ f T)
    {t : ℝ} (ht : T ≤ t) (hgt : g t < rho) : m ≤ f t := by
  have hcontg : ContinuousOn g (Icc T t) := hg.mono (fun _ h => h.1)
  have hmono {a : ℝ} (ha : T ≤ a) (hat : a ≤ t)
      (hinside : ∀ s ∈ Ioo a t, g s < rho) : f a ≤ f t := by
    have hc : ContinuousOn f (Icc a t) := hf.mono (fun s hs => ha.trans hs.1)
    have hd : ∀ s ∈ interior (Icc a t), HasDerivWithinAt f (f' s) (interior (Icc a t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s (ha.trans_lt hs.1) (hinside s hs)).hasDerivWithinAt
    have hn : ∀ s ∈ interior (Icc a t), 0 ≤ f' s := by
      intro s hs
      rw [interior_Icc] at hs
      exact hnonneg s (ha.trans_lt hs.1) (hinside s hs)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hc hd hn
      (left_mem_Icc.2 hat) (right_mem_Icc.2 hat) hat
  have hcross {s : ℝ} (hs : s ∈ Icc T t) (hgs : rho ≤ g s) :
      ∃ u ∈ Icc s t, g u = rho :=
    intermediate_value_Icc' hs.2 (hcontg.mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hgt.le, hgs⟩
  by_cases hex : ∃ s ∈ Icc T t, g s = rho
  · let K : Set ℝ := {s | s ∈ Icc T t ∧ g s = rho}
    have hclosed : IsClosed K := by
      exact hcontg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨a, ha, hmax⟩ := hcompact.exists_isGreatest hex
    have hain : a ∈ Icc T t := ha.1
    have hinside : ∀ s ∈ Ioo a t, g s < rho := by
      intro s hs
      by_contra h
      obtain ⟨u, hu, hueq⟩ := hcross ⟨hain.1.trans hs.1.le, hs.2.le⟩ (le_of_not_gt h)
      have hua := hmax ⟨⟨hain.1.trans (hs.1.le.trans hu.1), hu.2⟩, hueq⟩
      exact (not_lt_of_ge (hu.1.trans hua)) hs.1
    exact hm.trans ((hsphere a hain.1 ha.2).trans (hmono hain.1 hain.2 hinside))
  · have hinside : ∀ s ∈ Icc T t, g s < rho := by
      intro s hs
      by_contra h
      obtain ⟨u, hu, hueq⟩ := hcross hs (le_of_not_gt h)
      exact hex ⟨u, ⟨hs.1.trans hu.1, hu.2⟩, hueq⟩
    exact (hinit (hinside T (left_mem_Icc.2 ht))).trans
      (hmono le_rfl ht (fun s hs => hinside s ⟨hs.1.le, hs.2.le⟩))

/-- Continuity at zero turns the energy barrier into a positive lower norm bound. -/
theorem eventual_norm_lower_bound_of_energy_barrier
    {E : Type*} [NormedAddCommGroup E] {U : E → ℝ} {z : ℝ → E} {T rho m : ℝ}
    (hU : ContinuousAt U 0) (hU0 : U 0 = 0) (hrho : 0 < rho) (hm : 0 < m)
    (hbarrier : ∀ t ≥ T, ‖z t‖ < rho → m ≤ U (z t)) :
    ∃ epsilon > (0 : ℝ), ∀ t ≥ T, epsilon ≤ ‖z t‖ := by
  obtain ⟨delta, hdelta, hd⟩ := Metric.continuousAt_iff.1 hU m hm
  refine ⟨min delta rho, lt_min hdelta hrho, fun t ht => ?_⟩
  by_contra hn
  have hz : ‖z t‖ < min delta rho := lt_of_not_ge hn
  have he := hd (show dist (z t) 0 < delta by simpa using hz.trans_le (min_le_left _ _))
  rw [hU0, dist_zero_right, Real.norm_eq_abs] at he
  have hb := hbarrier t ht (hz.trans_le (min_le_right _ _))
  exact (not_lt_of_ge hb) ((le_abs_self _).trans_lt he)

/-- The analytic exclusion argument requires only nonnegative derivative near the face. -/
theorem local_exclusion_of_chetaev_derivative
    {S : Type*} [Fintype S] [Nonempty S]
    {c : S → ℝ} {z : ℝ → S → ℝ} {d : ℝ → ℝ} {T rho : ℝ}
    (hc : IsPos c) (hT : 0 ≤ T) (hrho : 0 < rho) (hrhoc : ∀ i, rho ≤ c i)
    (hz : ∀ t ≥ T, IsPos (z t)) (hcont : ContinuousOn z (Ici T))
    (hderiv : ∀ t > T, ‖z t‖ < rho → HasDerivAt (fun s => chetaev c (z s)) (d t) t)
    (hd : ∀ t > T, ‖z t‖ < rho → 0 ≤ d t) :
    ∃ epsilon > (0 : ℝ), ∃ T' ≥ (0 : ℝ), ∀ t ≥ T', epsilon ≤ ‖z t‖ := by
  have hzc {t : ℝ} (ht : T ≤ t) (hn : ‖z t‖ ≤ rho) (i : S) : z t i ≤ c i := by
    exact (le_abs_self _).trans ((norm_le_pi_norm (z t) i).trans (hn.trans (hrhoc i)))
  let m := if ‖z T‖ < rho then min rho (chetaev c (z T)) else rho
  have hm : 0 < m := by
    dsimp [m]
    split_ifs with h
    · exact lt_min hrho (chetaev_pos hc (hz T le_rfl) (hzc le_rfl h.le))
    · exact hrho
  have hbarrier : ∀ t ≥ T, ‖z t‖ < rho → m ≤ chetaev c (z t) := by
    intro t ht hn
    apply energy_lower_bound_after_last_entry (f' := d)
      ((continuous_chetaev c).comp_continuousOn hcont) hcont.norm hderiv hd
      (nu := rho) (t := t) ?_ ?_ ?_ ht hn
    · intro s hs heq
      rw [← heq]
      exact chetaev_ge_norm hc (fun i => (hz s hs i).le) (hzc hs heq.le)
    · dsimp [m]; split_ifs <;> simp
    · intro h
      simp only [m, ite_eq_left h]
      exact min_le_right _ _
  obtain ⟨epsilon, hepsilon, hbound⟩ := eventual_norm_lower_bound_of_energy_barrier
    (continuous_chetaev c).continuousAt (chetaev_zero c) hrho hm hbarrier
  exact ⟨epsilon, hepsilon, T, hT, hbound⟩

section Network
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

theorem wiuf_2026_local_boundary_exclusion (N : ReactionNetwork S C R)
    (k : Rates R) (sigma : Finset S) (x₀ : S → ℝ) (x : ℝ → S → ℝ)
    (b : {i : S // i ∉ sigma} → ℝ)
    (hk : PosRates k) (hwr : N.IsWeaklyReversible)
    (hne : sigma.Nonempty) (hsiphon : N.IsSiphon sigma)
    (hsol : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (hpos : ∀ t ≥ 0, IsPos (x t)) (hb : IsPos b)
    (hsurvive : Filter.Tendsto (fun t i => x t i.val) Filter.atTop (𝓝 b))
    (hfrozen : ∃ c : sigma → ℝ, IsPos c ∧
      (N.embeddedNetwork sigma).IsComplexBalanced (N.embeddedRates sigma k b) c)
    (hdiamond : WiufDiamondCondition N sigma) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ t ≥ T, epsilon ≤ ‖(fun i : sigma => x t i.val)‖ := by
  classical
  let : Nonempty sigma := hne.to_subtype
  obtain ⟨c, hc, hcb⟩ := hfrozen
  let M := N.embeddedNetwork sigma
  let kap := N.embeddedRates sigma k b
  let z (t : ℝ) (i : sigma) := x t i.val
  let factor (s : {i : S // i ∉ sigma} → ℝ) (r : R) :=
    ∏ i, s i ^ N.complexVec (N.source r) i.val
  have hfactor (r : R) : 0 < factor b r := Finset.prod_pos (fun i _ => pow_pos (hb i) _)
  have hkap (r : R) : 0 < kap r := mul_pos (hk r) (hfactor r)
  let q := equilibriumFlux M kap c
  have hq (r : R) : 0 < q r := mul_pos (hkap r) (monomial_pos _ hc)
  obtain ⟨radius, hradius, K, hK, hcontrol⟩ :=
    local_perturbation_control N sigma q hq hc hdiamond hsiphon hwr
  obtain ⟨cmin, hcmin, hcm⟩ := finite_positive_lower_bound c hc
  let rad := min radius cmin
  have hrad : 0 < rad := lt_min hradius hcmin
  have hradc (i : sigma) : rad ≤ c i := (min_le_right _ _).trans (hcm i)
  let eta := (1 + K)⁻¹
  have h1K : 0 < 1 + K := by linarith
  have heta : 0 < eta := inv_pos.2 h1K
  let rho (t : ℝ) (r : R) := factor (fun i => x t i.val) r / factor b r
  have hrholim (r : R) : Tendsto (fun t => rho t r) atTop (𝓝 1) := by
    have hcf : Continuous (fun s : {i : S // i ∉ sigma} → ℝ => factor s r) := by
      dsimp [factor]
      fun_prop
    have h := (hcf.tendsto b |>.comp hsurvive).div_const (factor b r)
    convert! h using 1
    rw [div_self (hfactor r).ne']
  have hevent : ∀ᶠ t in atTop, ∀ r, |rho t r - 1| ≤ eta := by
    rw [eventually_all]
    intro r
    have hh : Tendsto (fun t => |rho t r - 1|) atTop (𝓝 0) := by
      convert! ((hrholim r).sub_const 1).abs using 1
      simp
    exact (hh.eventually (gt_mem_nhds heta)).mono (fun _ h => h.le)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hevent
  let T := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  have hbound (t : ℝ) (ht : T ≤ t) (r : R) : |rho t r - 1| ≤ eta :=
    hT0 t ((le_max_left _ _).trans ht) r
  let D (t : ℝ) := dissipation M.source M.target q (activity M c (z t))
  let E (t : ℝ) := perturbation M.source M.target q (activity M c (z t)) (rho t)
  have hz (t : ℝ) (ht : T ≤ t) : IsPos (z t) := fun i => hpos t (hT.trans ht) i.val
  have hcontx : ContinuousOn x (Ici 0) := fun t ht => (hsol.1.2 t ht).continuousWithinAt
  have hcontz : ContinuousOn z (Ici T) := by
    apply continuousOn_pi.2
    intro i
    exact ((continuous_apply i.val).comp_continuousOn hcontx).mono (fun t ht => hT.trans ht)
  apply local_exclusion_of_chetaev_derivative hc hT hrad hradc hz hcontz
    (d := fun t => D t + E t)
  · intro t ht hn
    have ht0 : 0 < t := hT.trans_lt ht
    have hrate : (fun r => kap r * rho t r) = N.embeddedRates sigma k (fun i => x t i.val) := by
      funext r
      dsimp [kap, rho, ReactionNetwork.embeddedRates]
      change k r * factor b r * (factor (fun i => x t i.val) r / factor b r) =
        k r * factor (fun i => x t i.val) r
      field_simp [(hfactor r).ne']
    have hdz : HasDerivAt z (M.massActionVF (fun r => kap r * rho t r) (z t)) t := by
      rw [hrate]
      apply hasDerivAt_pi.2
      intro i
      convert (hasDerivAt_pi.1 (hsol.2 t ht0)) i.val using 1
      exact (massAction_project N sigma k (x t) i).symm
    exact chetaev_derivative_perturbed M kap (rho t) hcb (hz t ht.le) hdz
  · intro t ht hn
    have hzc (i : sigma) : z t i ≤ c i :=
      (le_abs_self _).trans ((norm_le_pi_norm (z t) i).trans (hn.le.trans (hradc i)))
    have he := hcontrol (z t) (hz t ht.le) hzc (hn.trans_le (min_le_left _ _))
      (rho t) eta heta.le (hbound t ht.le)
    have hcancel : eta * (1 + K) = 1 := inv_mul_cancel₀ h1K.ne'
    change |E t| ≤ eta * (1 + K) * D t at he
    rw [hcancel, one_mul] at he
    have hE := neg_abs_le (E t)
    linarith
end Network

end
end Papers.ComplexBalancedGAC.WiufExclusion
