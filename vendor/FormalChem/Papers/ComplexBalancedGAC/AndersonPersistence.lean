import Papers.ComplexBalancedGAC.TopTier

open Filter Set MeasureTheory
open scoped BigOperators Topology Interval NNReal

noncomputable section

namespace Papers.ComplexBalancedGAC.Anderson

variable {C J E : Type*} [Fintype C] [Nonempty C] [Fintype J] [Fintype E]

def Cluster (x : ℝ → J → ℝ) (b : J → ℝ) : Prop :=
  ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
    (∀ n, 0 ≤ τ n) ∧ Tendsto (x ∘ τ) atTop (𝓝 b)

def velocity (Y : C → J → ℕ) (s t : E → C)
    (k : E → ℝ) (u : J → ℝ) (i : J) : ℝ :=
  ∑ e, k e * mon Y u (s e) * delta Y s t e i

def cell (a y : ℝ) : ℝ := y * Real.log y - y - y * a

def entropy (a u : J → ℝ) : ℝ := ∑ i, cell (a i) (u i)

theorem continuous_entropy (a : J → ℝ) : Continuous (entropy a) := by
  unfold entropy
  apply continuous_finsetSum
  intro i _
  exact (((Real.continuous_mul_log.comp (continuous_apply i)).sub
    (continuous_apply i)).sub ((continuous_apply i).mul continuous_const))

def shift (Y : C → J → ℕ) (s t : E → C) (a : J → ℝ) (e : E) : ℝ :=
  -(∑ i, delta Y s t e i * a i)

def rateOfEntropy (Y : C → J → ℕ) (s t : E → C)
    (k : E → ℝ) (a u : J → ℝ) : ℝ :=
  ∑ i, velocity Y s t k u i * (Real.log (u i) - a i)

theorem rate_eq (Y : C → J → ℕ) (s t : E → C)
    (k : E → ℝ) (a u : J → ℝ) (hu : ∀ i, 0 < u i) :
    rateOfEntropy Y s t k a u =
      (∑ c, mon Y u c) *
        normalizedSlope s t k (shift Y s t a) (share (mon Y u)) := by
  let m := mon Y u
  have hm : ∀ c, 0 < m c := mon_pos Y hu
  calc
    _ = ∑ e, k e * m (s e) *
        (∑ i, delta Y s t e i * (Real.log (u i) - a i)) := by
      simp only [rateOfEntropy, velocity, m, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold normalizedSlope
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [share_ratio hm, log_edge Y s t hu]
      simp only [shift]
      unfold share
      dsimp only [m]
      simp only [mul_sub, Finset.sum_sub_distrib]
      field_simp [(total_pos (mon_pos Y hu)).ne']
      ring

omit [Fintype C] [Nonempty C] in
theorem entropy_deriv (Y : C → J → ℕ) (s t : E → C)
    (k : ℝ → E → ℝ) (x : ℝ → J → ℝ) (a : J → ℝ) (r : ℝ)
    (hp : ∀ i, 0 < x r i)
    (hd : ∀ i, HasDerivAt (fun v => x v i) (velocity Y s t (k r) (x r) i) r) :
    HasDerivAt (fun v => entropy a (x v)) (rateOfEntropy Y s t (k r) a (x r)) r := by
  apply HasDerivAt.fun_sum
  intro i _
  have hi := hd i
  have hlog := (Real.hasDerivAt_log (hp i).ne').comp r hi
  apply (((hi.mul hlog).sub hi).sub (hi.mul_const (a i))).congr_deriv
  dsimp only [Function.comp_def]
  field_simp [(hp i).ne']
  ring

-- Integrated mass balance, with the sign convention x(0) - x(T).
omit [Fintype C] [Nonempty C] in
theorem affine_at_time (Y : C → J → ℕ) (s t : E → C)
    (k : ℝ → E → ℝ) (x : ℝ → J → ℝ)
    (kc : ∀ e, ContinuousOn (fun r => k r e) (Ici 0))
    (ode : ∀ r, 0 ≤ r → ∀ i,
      HasDerivAt (fun v => x v i) (velocity Y s t (k r) (x r) i) r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ a : E → ℝ, ∀ i, (∑ e, a e * delta Y s t e i) = x 0 i - x T i := by
  classical
  let F (e : E) (r : ℝ) := k r e * mon Y (x r) (s e)
  have xc (i : J) : ContinuousOn (fun r => x r i) (Ici 0) :=
    fun r hr => (ode r hr i).continuousAt.continuousWithinAt
  have fc (e : E) : ContinuousOn (F e) (Ici 0) := by
    apply (kc e).mul
    exact continuousOn_finsetProd Finset.univ
      (fun i _ => (xc i).pow (Y (s e) i))
  have sub : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ h => h.1
  refine ⟨fun e => -(∫ r in 0..T, F e r), ?_⟩
  intro i
  have intg (e : E) : IntervalIntegrable
      (fun r => F e r * delta Y s t e i) volume 0 T :=
    (((fc e).mul continuousOn_const).mono sub).intervalIntegrable_of_Icc hT
  have vc : ContinuousOn (fun r => velocity Y s t (k r) (x r) i) (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ
      (fun e _ => ((fc e).mul continuousOn_const).mono sub)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    ((xc i).mono sub) (fun r hr => ode r hr.1.le i) (vc.intervalIntegrable_of_Icc hT)
  change (∫ r in 0..T, ∑ e, F e r * delta Y s t e i) = _ at H
  rw [intervalIntegral.integral_finsetSum (fun e _ => intg e)] at H
  simp only [intervalIntegral.integral_mul_const] at H
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

private theorem cell_support {b y : ℝ} (hb : 0 < b) (hy : 0 < y) (a : ℝ) :
    cell a y - cell a b ≤ (y - b) * (Real.log y - a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hb)
  rw [Real.log_div hy.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hb.le
  have hid := div_mul_cancel₀ y hb.ne'
  unfold cell
  nlinarith

private def centre (b : J → ℝ) (side : J → Bool) (i : J) : ℝ :=
  if side i then Real.log (b i + 1) else Real.log (b i / 2)

private theorem entropy_gap {b u : J → ℝ} (bn : ∀ i, 0 ≤ b i)
    (hu : ∀ i, 0 < u i) (hz : ∃ j, b j = 0)
    (near : ∀ i, u i < b i + 1 ∧ (0 < b i → b i / 2 < u i)) :
    ∃ side : J → Bool, entropy (centre b side) u < entropy (centre b side) b := by
  classical
  let f (i : J) := decide (b i ≤ u i)
  let a := centre b f
  have atZero (i : J) (hi : b i = 0) : cell (a i) (u i) < cell (a i) (b i) := by
    have ha : a i = 0 := by simp [a, centre, f, hi, (hu i).le]
    have h1 : u i < 1 := by simpa [hi] using (near i).1
    simpa [cell, hi, ha] using
      (show u i * Real.log (u i) - u i < 0 by
        linarith [Real.mul_log_neg (hu i) h1, hu i])
  have each (i : J) : cell (a i) (u i) ≤ cell (a i) (b i) := by
    by_cases hi : b i = 0
    · exact (atZero i hi).le
    have bp := lt_of_le_of_ne (bn i) (Ne.symm hi)
    have h := cell_support bp (hu i) (a i)
    by_cases hside : b i ≤ u i
    · have ha : a i = Real.log (b i + 1) := by simp [a, centre, f, hside]
      rw [ha] at h ⊢
      have hl := Real.log_le_log (hu i) (near i).1.le
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hside) (sub_nonpos.2 hl)]
    · have ha : a i = Real.log (b i / 2) := by simp [a, centre, f, hside]
      rw [ha] at h ⊢
      have hl := Real.log_le_log (half_pos bp) ((near i).2 bp).le
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_not_ge hside))
        (sub_nonneg.2 hl)]
  obtain ⟨j, hj⟩ := hz
  exact ⟨f, Finset.sum_lt_sum (fun i _ => each i)
    ⟨j, Finset.mem_univ j, atZero j hj⟩⟩

theorem not_all_clusters_boundary
    (Y : C → J → ℕ) (s t : E → C) (hexit : HasExit s t)
    (k : ℝ → E → ℝ) (x : ℝ → J → ℝ)
    {K : Set (J → ℝ)} (hK : IsCompact K) (xin : ∀ r, 0 ≤ r → x r ∈ K)
    (xp : ∀ r, 0 ≤ r → ∀ i, 0 < x r i)
    (kc : ∀ e, ContinuousOn (fun r => k r e) (Ici 0))
    {l B : ℝ} (hl : 0 < l) (kb : ∀ r, 0 ≤ r → ∀ e, l ≤ k r e ∧ k r e ≤ B)
    (ode : ∀ r, 0 ≤ r → ∀ i,
      HasDerivAt (fun v => x v i) (velocity Y s t (k r) (x r) i) r) :
    ∃ b, Cluster x b ∧ ∀ i, 0 < b i := by
  classical
  by_contra none
  have boundary {b : J → ℝ} (hb : Cluster x b) : ∃ i, b i = 0 := by
    obtain ⟨τ, _, hτ, hlim⟩ := hb
    have hnp : ¬ ∀ i, 0 < b i :=
      fun h => none ⟨b, ⟨τ, ‹Tendsto τ atTop atTop›, hτ, hlim⟩, h⟩
    push Not at hnp
    obtain ⟨i, hi⟩ := hnp
    exact ⟨i, le_antisymm hi (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pi_nhds.mp hlim i)
      (Eventually.of_forall fun n => (xp _ (hτ n) i).le))⟩

  have neg (a : J → ℝ) :
      ∀ᶠ r in atTop, rateOfEntropy Y s t (k r) a (x r) < 0 := by
    by_contra bad
    have freq : ∃ᶠ r in atTop, ¬ rateOfEntropy Y s t (k r) a (x r) < 0 := by
      exact Filter.not_eventually.mp bad
    obtain ⟨τ, hτ, fail⟩ := Filter.frequently_iff_seq_forall.mp
      (freq.and_eventually (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨b, _, φ, hφ, hc⟩ := hK.tendsto_subseq (fun n => xin _ (fail n).2)
    let θ := τ ∘ φ
    have θlim : Tendsto θ atTop atTop := hτ.comp hφ.tendsto_atTop
    have θpos (n : ℕ) : 0 ≤ θ n := (fail (φ n)).2
    have hb : Tendsto (x ∘ θ) atTop (𝓝 b) := hc
    have bz := boundary (show Cluster x b from ⟨θ, θlim, θpos, hb⟩)
    have small : ∀ᶠ n in atTop, ∀ i, b i = 0 → x (θ n) i < x 0 i := by
      apply Filter.eventually_all.2
      intro i
      by_cases hi : b i = 0
      · have hh : b i < x 0 i := hi ▸ xp 0 le_rfl i
        exact ((tendsto_pi_nhds.mp hb i).eventually
          (eventually_lt_nhds hh)).mono (fun _ hn _ => hn)
      · exact Eventually.of_forall fun _ hz => (hi hz).elim
    obtain ⟨N, hN⟩ := small.exists
    obtain ⟨w, hw⟩ := affine_at_time Y s t k x kc ode (θpos N)
    have dir (i : J) (hi : b i = 0) : 0 < ∑ e, w e * delta Y s t e i := by
      rw [hw]
      exact sub_pos.2 (hN i hi)
    let m (n : ℕ) := mon Y (x (θ n))
    obtain ⟨σ, hσ, ⟨P⟩⟩ := extract (m := m)
      (fun n => mon_pos Y (xp _ (θpos n)))
    let u (n : ℕ) := x (θ (σ n))
    have up (n : ℕ) := xp _ (θpos (σ n))
    have proper := top_ne_univ_of_affine_boundary Y s t
      (x := u) up (hb.comp hσ.tendsto_atTop) bz w dir P
    have hdec := normalizedSlope_eventually_neg s t hexit
      (fun n => mon_pos Y (up n)) P proper (fun n => k (θ (σ n)))
      (shift Y s t a) hl (fun n => kb _ (θpos (σ n)))
    obtain ⟨n, hn⟩ := hdec.exists
    apply (fail (φ (σ n))).1
    change rateOfEntropy Y s t (k (θ (σ n))) a (x (θ (σ n))) < 0
    rw [rate_eq Y s t _ a _ (up n)]
    exact mul_neg_of_pos_of_neg (total_pos (mon_pos Y (up n))) hn

  obtain ⟨b, _, φ, hφ, hb⟩ := hK.tendsto_subseq
    (x := fun n : ℕ => x (n : ℝ)) (fun n => xin _ (Nat.cast_nonneg n))
  let τ (n : ℕ) : ℝ := φ n
  have ht : Tendsto τ atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hp (n : ℕ) : 0 ≤ τ n := Nat.cast_nonneg _
  have lim : Tendsto (x ∘ τ) atTop (𝓝 b) := hb
  have bz := boundary (show Cluster x b from ⟨τ, ht, hp, lim⟩)
  have bn (i : J) : 0 ≤ b i := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pi_nhds.mp lim i) (Eventually.of_forall fun n => (xp _ (hp n) i).le)

  have bound (a : J → ℝ) :
      ∀ᶠ n in atTop, entropy a b ≤ entropy a (x (τ n)) := by
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((neg a).and (eventually_ge_atTop (0 : ℝ)))
    have hd (r : ℝ) (hr : T ≤ r) :=
      entropy_deriv Y s t k x a r (xp _ (hT r hr).2) (ode _ (hT r hr).2)
    have anti : StrictAntiOn (fun r => entropy a (x r)) (Ici T) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici T)
      · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
      · intro r hr
        have hr' : T ≤ r := interior_subset hr
        rw [(hd r hr').deriv]
        exact (hT r hr').1
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
    apply le_of_tendsto ((continuous_entropy a).continuousAt.tendsto.comp lim)
    filter_upwards [ht.eventually (eventually_ge_atTop (τ n))] with j hj
    exact anti.antitoneOn hn (hn.trans hj) hj

  have near : ∀ᶠ n in atTop, ∀ i,
      x (τ n) i < b i + 1 ∧ (0 < b i → b i / 2 < x (τ n) i) := by
    apply Filter.eventually_all.2
    intro i
    have hi := tendsto_pi_nhds.mp lim i
    apply (hi.eventually (eventually_lt_nhds (lt_add_one (b i)))).and
    by_cases hz : 0 < b i
    · exact (hi.eventually (eventually_gt_nhds (half_lt_self hz))).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hz h).elim
  have every : ∀ᶠ n in atTop, ∀ f : J → Bool,
      entropy (centre b f) b ≤ entropy (centre b f) (x (τ n)) :=
    Filter.eventually_all.2 (fun f => bound (centre b f))
  obtain ⟨n, hn, hf⟩ := (near.and every).exists
  obtain ⟨f, hgap⟩ := entropy_gap bn (xp _ (hp n)) bz hn
  exact (not_lt_of_ge (hf f)) hgap

/-- Local bounded-speed descent suffices at an interior cluster point; the
entropy dissipation need not extend continuously to the boundary. -/
theorem dissipation_zero_at_cluster
    {x : ℝ → J → ℝ} {b : J → ℝ} {energy dissipation : (J → ℝ) → ℝ}
    (hb : Cluster x b) (he : ContinuousAt energy b)
    (hd : ContinuousAt dissipation b) (hn : 0 ≤ dissipation b)
    (hanti : AntitoneOn (energy ∘ x) (Ici 0))
    (hder : ∀ t > 0, HasDerivAt (energy ∘ x) (-dissipation (x t)) t)
    {v : ℝ≥0} (hspeed : LipschitzOnWith v x (Ici 0)) :
    dissipation b = 0 := by
  by_contra hne
  have hdb : 0 < dissipation b := lt_of_le_of_ne hn (Ne.symm hne)
  obtain ⟨τ, hτ, hτpos, hlim⟩ := hb
  have helim : Tendsto (fun n => energy (x (τ n))) atTop (𝓝 (energy b)) :=
    he.tendsto.comp hlim
  have lower (t : ℝ) (ht : 0 ≤ t) : energy b ≤ energy (x t) := by
    apply le_of_tendsto helim
    filter_upwards [hτ.eventually (eventually_ge_atTop t)] with n hn
    exact hanti ht (hτpos n) hn
  obtain ⟨ε, hε, hεd⟩ := Metric.eventually_nhds_iff.mp
    (hd.tendsto.eventually (eventually_gt_nhds (half_lt_self hdb)))
  let δ : ℝ := ε / (2 * ((v : ℝ) + 1))
  have hden : 0 < 2 * ((v : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hmul : δ * (2 * ((v : ℝ) + 1)) = ε := div_mul_cancel₀ ε hden.ne'
  have hvδ : (v : ℝ) * δ < ε / 2 := by nlinarith
  have hclose : ∀ᶠ n in atTop, dist (x (τ n)) b < ε / 2 :=
    hlim.eventually (Metric.ball_mem_nhds b (half_pos hε))
  have heclose : ∀ᶠ n in atTop,
      energy (x (τ n)) < energy b + (dissipation b / 2) * δ :=
    helim.eventually (eventually_lt_nhds (by nlinarith :
      energy b < energy b + (dissipation b / 2) * δ))
  obtain ⟨n, hnpos, hnclose, hneclose⟩ :=
    ((hτ.eventually (eventually_gt_atTop (0 : ℝ))).and (hclose.and heclose)).exists
  have hlocal (t : ℝ) (ht : t ∈ Icc (τ n) (τ n + δ)) :
      dissipation b / 2 < dissipation (x t) := by
    apply hεd
    have htpos : 0 ≤ t := hnpos.le.trans ht.1
    have hdist := hspeed.dist_le_mul t htpos (τ n) (hτpos n)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
    have htime : t - τ n ≤ δ := by linarith [ht.2]
    have hstep : dist (x t) (x (τ n)) ≤ (v : ℝ) * δ :=
      hdist.trans (mul_le_mul_of_nonneg_left htime v.coe_nonneg)
    exact (dist_triangle (x t) (x (τ n)) b).trans_lt (by linarith)
  have hcont : ContinuousOn (energy ∘ x) (Icc (τ n) (τ n + δ)) := by
    intro t ht
    exact (hder t (hnpos.trans_le ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (energy ∘ x) (interior (Icc (τ n) (τ n + δ))) := by
    intro t ht
    exact (hder t (hnpos.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
  have hbound (t : ℝ) (ht : t ∈ interior (Icc (τ n) (τ n + δ))) :
      deriv (energy ∘ x) t ≤ -(dissipation b / 2) := by
    rw [(hder t (hnpos.trans_le (interior_subset ht).1)).deriv]
    exact (neg_lt_neg (hlocal t (interior_subset ht))).le
  have hdrop := (convex_Icc (τ n) (τ n + δ)).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hbound (τ n) ⟨le_rfl, by linarith⟩
    (τ n + δ) ⟨by linarith, le_rfl⟩ (by linarith)
  have hend := lower (τ n + δ) (by linarith)
  dsimp only [Function.comp_def] at hdrop
  nlinarith

end Papers.ComplexBalancedGAC.Anderson
