import Mathlib

open Filter Set
open scoped BigOperators Topology ENNReal

noncomputable section

namespace Papers.ComplexBalancedGAC.Anderson

variable {C J E : Type*}

def mon [Fintype J] (Y : C → J → ℕ) (x : J → ℝ) (c : C) : ℝ :=
  ∏ i, x i ^ Y c i

theorem mon_pos [Fintype J] (Y : C → J → ℕ) {x : J → ℝ}
    (hx : ∀ i, 0 < x i) (c : C) : 0 < mon Y x c :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

def delta (Y : C → J → ℕ) (s t : E → C) (e : E) (i : J) : ℝ :=
  (Y (t e) i : ℝ) - (Y (s e) i : ℝ)

def HasExit (s t : E → C) : Prop :=
  ∀ U : Set C, U.Nonempty → U ≠ Set.univ →
    ∃ e, s e ∈ U ∧ t e ∉ U

def share [Fintype C] (m : C → ℝ) (c : C) : ℝ :=
  m c / ∑ v, m v

section Shares

variable [Fintype C] [Nonempty C]

theorem total_pos {m : C → ℝ} (hm : ∀ c, 0 < m c) :
    0 < ∑ c, m c :=
  Finset.sum_pos (fun c _ => hm c) Finset.univ_nonempty

theorem share_pos {m : C → ℝ} (hm : ∀ c, 0 < m c) (c : C) :
    0 < share m c :=
  div_pos (hm c) (total_pos hm)

theorem share_le_one {m : C → ℝ} (hm : ∀ c, 0 < m c) (c : C) :
    share m c ≤ 1 := by
  apply (div_le_one (total_pos hm)).2
  exact Finset.single_le_sum (fun v _ => (hm v).le) (Finset.mem_univ c)

theorem sum_share {m : C → ℝ} (hm : ∀ c, 0 < m c) :
    ∑ c, share m c = 1 := by
  simp only [share, ← Finset.sum_div, div_self (total_pos hm).ne']

theorem share_ratio {m : C → ℝ} (hm : ∀ c, 0 < m c) (u v : C) :
    share m u / share m v = m u / m v := by
  unfold share
  field_simp [(total_pos hm).ne', (hm v).ne']

structure Profile (m : ℕ → C → ℝ) where
  p : C → ℝ
  nonneg : ∀ c, 0 ≤ p c
  total : ∑ c, p c = 1
  limit : ∀ c, Tendsto (fun n => share (m n) c) atTop (𝓝 (p c))
  ratio : C × C → ℝ≥0∞
  ratioLimit : ∀ u v, Tendsto
    (fun n => ENNReal.ofReal (m n u / m n v)) atTop (𝓝 (ratio (u,v)))

theorem extract {m : ℕ → C → ℝ} (hm : ∀ n c, 0 < m n c) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (Profile (m ∘ σ)) := by
  classical
  let f (n : ℕ) :
      (C → Set.Icc (0 : ℝ) 1) × ((C × C) → ℝ≥0∞) :=
    (fun c => ⟨share (m n) c, (share_pos (hm n) c).le,
          share_le_one (hm n) c⟩,
     fun uv => ENNReal.ofReal (m n uv.1 / m n uv.2))
  obtain ⟨a, σ, hσ, h⟩ := CompactSpace.tendsto_subseq f
  have hp (c : C) :
      Tendsto (fun n => share (m (σ n)) c) atTop (𝓝 (a.1 c : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h.fst_nhds c)
  refine ⟨σ, hσ, ⟨{
    p := fun c => a.1 c
    nonneg := fun c => (a.1 c).property.1
    total := ?_
    limit := hp
    ratio := a.2
    ratioLimit := fun u v => tendsto_pi_nhds.mp h.snd_nhds (u,v)
  }⟩⟩
  have hs := tendsto_finsetSum Finset.univ (fun c _ => hp c)
  have hc : Tendsto (fun n => ∑ c, share (m (σ n)) c) atTop (𝓝 1) := by
    simpa only [sum_share (hm _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  exact tendsto_nhds_unique hs hc

def TopTier {m : ℕ → C → ℝ} (P : Profile m) : Set C :=
  {c | 0 < P.p c}

omit [Nonempty C] in
theorem top_nonempty {m : ℕ → C → ℝ} (P : Profile m) :
    (TopTier P).Nonempty := by
  by_contra h
  have hz (c : C) : P.p c = 0 := by
    apply le_antisymm _ (P.nonneg c)
    exact le_of_not_gt (fun hc => h ⟨c, hc⟩)
  have h1 := P.total
  simp [hz] at h1

theorem mem_top_iff {m : ℕ → C → ℝ} (P : Profile m)
    (hm : ∀ n c, 0 < m n c) (u : C) :
    u ∈ TopTier P ↔
      ∀ v, ∃ B : ℝ, ∀ᶠ n in atTop, m n v / m n u ≤ B := by
  constructor
  · intro hu v
    change 0 < P.p u at hu
    refine ⟨1 / (P.p u / 2), ?_⟩
    filter_upwards [(P.limit u).eventually
      (eventually_gt_nhds (show P.p u / 2 < P.p u by linarith))] with n hn
    rw [← share_ratio (hm n)]
    apply (div_le_div_iff₀ (share_pos (hm n) u) (by linarith : 0 < P.p u / 2)).2
    nlinarith [mul_le_mul_of_nonneg_right (share_le_one (hm n) v)
      (show 0 ≤ P.p u / 2 by linarith)]
  · intro h
    by_contra hu
    have hz : P.p u = 0 :=
      le_antisymm (le_of_not_gt hu) (P.nonneg u)
    obtain ⟨v, hv⟩ := top_nonempty P
    obtain ⟨B, hB⟩ := h v
    have he : ∀ᶠ n in atTop, share (m n) v ≤ B * share (m n) u := by
      filter_upwards [hB] with n hn
      rw [← share_ratio (hm n)] at hn
      exact (div_le_iff₀ (share_pos (hm n) u)).1 hn
    have hh := le_of_tendsto_of_tendsto (P.limit v)
      (tendsto_const_nhds.mul (P.limit u)) he
    change 0 < P.p v at hv
    rw [hz, mul_zero] at hh
    exact (not_le_of_gt hv) hh

end Shares

theorem log_mon [Fintype J] (Y : C → J → ℕ) {x : J → ℝ}
    (hx : ∀ i, 0 < x i) (c : C) :
    Real.log (mon Y x c) = ∑ i, (Y c i : ℝ) * Real.log (x i) := by
  unfold mon
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hx i).ne')]
  simp only [Real.log_pow]

theorem log_edge [Fintype J] (Y : C → J → ℕ) (s t : E → C)
    {x : J → ℝ} (hx : ∀ i, 0 < x i) (e : E) :
    Real.log (mon Y x (t e) / mon Y x (s e)) =
      ∑ i, delta Y s t e i * Real.log (x i) := by
  rw [Real.log_div (mon_pos Y hx _).ne' (mon_pos Y hx _).ne',
      log_mon Y hx, log_mon Y hx]
  simp [delta, sub_mul, Finset.sum_sub_distrib]

-- A single summand goes to -∞; every other summand has a finite upper bound.
theorem sum_atBot_of_one {I : Type*} [Fintype I] (f : I → ℕ → ℝ)
    (hub : ∀ i, ∃ B : ℝ, ∀ᶠ n in atTop, f i n ≤ B)
    {d : I} (hd : Tendsto (f d) atTop atBot) :
    Tendsto (fun n => ∑ i, f i n) atTop atBot := by
  classical
  choose B hB using hub
  let S := Finset.univ.erase d
  apply tendsto_atBot.2
  intro M
  filter_upwards [Filter.eventually_all.2 hB,
    tendsto_atBot.1 hd (M - ∑ i ∈ S, B i)] with n hn hdn
  rw [← Finset.sum_erase_add Finset.univ (fun i => f i n) (Finset.mem_univ d)]
  have hh := Finset.sum_le_sum (s := S) (fun i _ => hn i)
  change (∑ i ∈ S, f i n) + f d n ≤ M
  linarith

theorem log_zero {y : ℕ → ℝ} (hy : ∀ n, 0 < y n)
    (h : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (y n)) atTop atBot :=
  Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hy⟩)

section Boundary

variable [Fintype C] [Nonempty C] [Fintype J] [Fintype E]

-- The direction ∑ e, a e • Δ e must be positive on the zero coordinates.
-- It may have either sign on the remaining coordinates.
theorem top_ne_univ_of_affine_boundary
    (Y : C → J → ℕ) (s t : E → C)
    {x : ℕ → J → ℝ} {b : J → ℝ}
    (hx : ∀ n i, 0 < x n i) (hb : Tendsto x atTop (𝓝 b))
    (hzero : ∃ i, b i = 0) (a : E → ℝ)
    (ha : ∀ i, b i = 0 → 0 < ∑ e, a e * delta Y s t e i)
    (P : Profile (fun n => mon Y (x n))) :
    TopTier P ≠ Set.univ := by
  classical
  intro hall
  let w (i : J) := ∑ e, a e * delta Y s t e i
  let g (i : J) (n : ℕ) := w i * Real.log (x n i)
  have hc := tendsto_pi_nhds.mp hb
  have bn (i : J) : 0 ≤ b i :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hc i)
      (Eventually.of_forall fun n => (hx n i).le)
  have gz (i : J) (hi : b i = 0) : Tendsto (g i) atTop atBot := by
    apply (tendsto_const_mul_atBot_of_pos (ha i hi)).2
    exact log_zero (fun n => hx n i) (hi ▸ hc i)
  have ub (i : J) : ∃ B : ℝ, ∀ᶠ n in atTop, g i n ≤ B := by
    by_cases hi : b i = 0
    · exact ⟨0, tendsto_atBot.1 (gz i hi) 0⟩
    · have hh : Tendsto (g i) atTop (𝓝 (w i * Real.log (b i))) :=
        tendsto_const_nhds.mul ((Real.continuousAt_log hi).tendsto.comp (hc i))
      exact ⟨_, (hh.eventually
        (eventually_lt_nhds (lt_add_one (w i * Real.log (b i))))).mono
          fun _ h => h.le⟩
  obtain ⟨j, hj⟩ := hzero
  have neg := sum_atBot_of_one g ub (gz j hj)
  have pos (c : C) : 0 < P.p c := by
    change c ∈ TopTier P
    simp [hall]
  let m (n : ℕ) := mon Y (x n)
  have lim (e : E) : Tendsto
      (fun n => a e * Real.log (share (m n) (t e) / share (m n) (s e)))
      atTop (𝓝 (a e * Real.log (P.p (t e) / P.p (s e)))) :=
    tendsto_const_nhds.mul
      ((Real.continuousAt_log (div_pos (pos _) (pos _)).ne').tendsto.comp
        ((P.limit _).div (P.limit _) (pos _).ne'))
  have eqn (n : ℕ) :
      (∑ e, a e * Real.log (share (m n) (t e) / share (m n) (s e))) =
        ∑ i, g i n := by
    simp only [m, share_ratio (mon_pos Y (hx n)), log_edge Y s t (hx n),
      g, w, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have finiteLimit := tendsto_finsetSum Finset.univ (fun e _ => lim e)
  simp only [eqn] at finiteLimit
  exact (not_tendsto_atBot_of_tendsto_nhds finiteLimit) neg

def normalizedSlope (s t : E → C) (k shift : E → ℝ) (q : C → ℝ) : ℝ :=
  ∑ e, k e * q (s e) * (Real.log (q (t e) / q (s e)) + shift e)

theorem normalizedSlope_eventually_neg
    (s t : E → C) (hexit : HasExit s t)
    {m : ℕ → C → ℝ} (hm : ∀ n c, 0 < m n c)
    (P : Profile m) (hproper : TopTier P ≠ Set.univ)
    (k : ℕ → E → ℝ) (shift : E → ℝ) {l B : ℝ}
    (hl : 0 < l) (hk : ∀ n e, l ≤ k n e ∧ k n e ≤ B) :
    ∀ᶠ n in atTop, normalizedSlope s t (k n) shift (share (m n)) < 0 := by
  obtain ⟨d, hs, ht⟩ := hexit _ (top_nonempty P) hproper
  change 0 < P.p (s d) at hs
  have hz : P.p (t d) = 0 := le_antisymm (le_of_not_gt ht) (P.nonneg _)
  let q (n : ℕ) := share (m n)
  let f (e : E) (n : ℕ) :=
    k n e * q n (s e) * (Real.log (q n (t e) / q n (s e)) + shift e)
  have qp (n : ℕ) (c : C) : 0 < q n c := share_pos (hm n) c
  have qu (n : ℕ) (c : C) : q n c ≤ 1 := share_le_one (hm n) c
  have ub (e : E) : ∃ M : ℝ, ∀ᶠ n in atTop, f e n ≤ M := by
    refine ⟨B * (1 + |shift e|), Eventually.of_forall fun n => ?_⟩
    let u := q n (s e)
    let v := q n (t e)
    have hu : 0 < u := qp _ _
    have hv : 0 < v := qp _ _
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
    have hmul := mul_le_mul_of_nonneg_right hlog hu.le
    have hid : v / u * u = v := div_mul_cancel₀ v hu.ne'
    have hshift : u * shift e ≤ |shift e| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hu.le).trans
        (by simpa using mul_le_mul_of_nonneg_right (qu n (s e)) (abs_nonneg (shift e)))
    have hv1 : v ≤ 1 := qu _ _
    have H : u * (Real.log (v/u) + shift e) ≤ 1 + |shift e| := by
      nlinarith
    change k n e * u * _ ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left H (hl.le.trans (hk n e).1)).trans
      (mul_le_mul_of_nonneg_right (hk n e).2 (by positivity))
  have hr : Tendsto (fun n => q n (t d) / q n (s d)) atTop (𝓝 0) := by
    have h := (P.limit (t d)).div (P.limit (s d)) hs.ne'
    rw [hz, zero_div] at h
    exact h
  have hlog := log_zero (fun n => div_pos (qp n (t d)) (qp n (s d))) hr
  let D := l * (P.p (s d) / 2)
  have hD : 0 < D := mul_pos hl (half_pos hs)
  have hd : Tendsto (f d) atTop atBot := by
    apply tendsto_atBot.2
    intro M
    filter_upwards [(P.limit (s d)).eventually (eventually_gt_nhds (half_lt_self hs)),
      tendsto_atBot.1 hlog (min 0 (M / D) - shift d)] with n hn hm'
    let L := Real.log (q n (t d) / q n (s d)) + shift d
    have hL : L ≤ min 0 (M / D) := by dsimp [L]; linarith
    have hD' : D ≤ k n d * q n (s d) :=
      mul_le_mul (hk n d).1 hn.le (half_pos hs).le (hl.le.trans (hk n d).1)
    exact (mul_le_mul_of_nonpos_right hD' (hL.trans (min_le_left _ _))).trans
      (by
        have hh := (le_div_iff₀ hD).1 (hL.trans (min_le_right _ _))
        simpa [mul_comm, L, f] using hh)
  exact (sum_atBot_of_one f ub hd).eventually (eventually_lt_atBot 0)

end Boundary
end Papers.ComplexBalancedGAC.Anderson
