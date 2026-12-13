import Papers.DeficiencyTheory.D1TSignCompatibility

open Finset Set Filter
open scoped BigOperators Topology

noncomputable section

namespace Papers.DeficiencyTheory.D1T

variable {V : Type*} [Fintype V]

structure Pencil (V : Type*) [Fintype V] where
  w : V → V → ℝ
  weights : ∀ i j, 0 ≤ w i j
  connected : CutConnected w
  k : Vec V
  h : Vec V
  k_nonneg : ∀ i, 0 ≤ k i
  sum_k : ∑ i, k i = 1
  sum_h : ∑ i, h i = 0
  Ak : lap w k = 0
  kernelLine : ∀ z, lap w z = 0 → ∃ c : ℝ, z = c • k
  mixed : (∃ i, h i < 0) ∧ (∃ i, 0 < h i)

namespace Pencil

variable (P : Pencil V)

def g : Vec V := lap P.w P.h

def point (t : ℝ) : Vec V := P.k + t • P.h

def domain : Set ℝ := {t | ∀ i, 0 < P.point t i}

def score (t : ℝ) : ℝ :=
  pair (fun i => Real.log (P.point t i)) P.g

/-- One representative per positive ray, with unit coordinate sum. -/
def Realizable (x : Vec V) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i = 1) ∧
  (∃ t : ℝ, lap P.w x = t • P.g) ∧
  pair (fun i => Real.log (x i)) P.g = 0

@[simp] theorem point_apply (t : ℝ) (i : V) :
    P.point t i = P.k i + t * P.h i := rfl

theorem point_lap (t : ℝ) : lap P.w (P.point t) = t • P.g := by
  simp [point, g, P.Ak]

theorem point_sum (t : ℝ) : ∑ i, P.point t i = 1 := by
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_k, P.sum_h]

theorem log_scale (x : Vec V) (hx : ∀ i, 0 < x i)
    (c : ℝ) (hc : 0 < c) :
    pair (fun i => Real.log (c * x i)) P.g =
    pair (fun i => Real.log (x i)) P.g := by
  simp only [pair, Real.log_mul hc.ne' (hx _).ne', add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, g, sum_lap, mul_zero, zero_add]

theorem point_of_unit (x : Vec V) (t : ℝ)
    (mass : ∑ i, x i = 1) (Ax : lap P.w x = t • P.g) :
    x = P.point t := by
  have hz : lap P.w (x - t • P.h) = 0 := by
    rw [map_sub, map_smul, Ax]
    exact sub_self _
  obtain ⟨c, hc⟩ := P.kernelLine _ hz
  have H := congrArg (fun z : Vec V => ∑ i, z i) hc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mass, P.sum_k, P.sum_h,
    mul_zero, sub_zero, mul_one] at H
  have hc1 : c = 1 := H.symm
  subst c
  funext i
  have hi := congrFun hc i
  change x i - t * P.h i = (1 : ℝ) * P.k i at hi
  simpa only [one_mul, sub_eq_iff_eq_add, point_apply] using hi


theorem point_of_root {t : ℝ} (ht : t ∈ P.domain) (hz : P.score t = 0) :
    P.Realizable (P.point t) :=
  ⟨ht, P.point_sum t, ⟨t, P.point_lap t⟩, hz⟩

theorem domain_between {a b x : ℝ} (ha : a ∈ P.domain)
    (hb : b ∈ P.domain) (hx : x ∈ Icc a b) : x ∈ P.domain := by
  intro i
  rcases le_total 0 (P.h i) with h | h
  · have H := mul_le_mul_of_nonneg_right hx.1 h
    have H' := ha i
    simp only [point_apply] at H' ⊢
    linarith
  · have H := mul_le_mul_of_nonpos_right hx.2 h
    have H' := hb i
    simp only [point_apply] at H' ⊢
    linarith

theorem score_deriv {t : ℝ} (ht : t ∈ P.domain) :
    HasDerivAt P.score
      (pair (fun i => P.h i / P.point t i) P.g) t := by
  unfold score pair
  apply HasDerivAt.fun_sum
  intro i _
  have d : HasDerivAt (fun x : ℝ => P.point x i) (P.h i) t := by
    simpa [point_apply] using
      (((hasDerivAt_id t).mul_const (P.h i)).const_add (P.k i))
  exact (d.log (ht i).ne').mul_const (P.g i)

variable [Nonempty V]

theorem slope_neg {t : ℝ} (ht : t ∈ P.domain) :
    deriv P.score t < 0 := by
  rw [(P.score_deriv ht).deriv]
  obtain ⟨i, hi⟩ := P.mixed.1
  obtain ⟨j, hj⟩ := P.mixed.2
  apply balanced_pairing_strictAnti P.w P.weights P.connected
    (P.point t) P.h t ht
  · intro v
    simpa [point_apply] using P.k_nonneg v
  · exact P.point_lap t
  · exact ⟨i, j, (div_neg_of_neg_of_pos hi (ht i)).trans
        (div_pos hj (ht j))⟩

theorem score_strictAnti : StrictAntiOn P.score P.domain := by
  intro a ha b hb hab
  have inc : Icc a b ⊆ P.domain := fun _ hx => P.domain_between ha hb hx
  have cont : ContinuousOn P.score (Icc a b) :=
    fun x hx => (P.score_deriv (inc hx)).continuousAt.continuousWithinAt
  have H := strictAntiOn_of_deriv_neg (convex_Icc a b) cont
    (fun x hx => P.slope_neg (inc (interior_subset hx)))
  exact H (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem atMostOne_realizable_ray {x y : Vec V}
    (hx : P.Realizable x) (hy : P.Realizable y) : x = y := by
  obtain ⟨xp, xm, ⟨s, xs⟩, xz⟩ := hx
  obtain ⟨yp, ym, ⟨t, yt⟩, yz⟩ := hy
  obtain rfl := P.point_of_unit x s xm xs
  obtain rfl := P.point_of_unit y t ym yt
  have hst := P.score_strictAnti.injOn
    (show s ∈ P.domain from xp) (show t ∈ P.domain from yp)
    (show P.score s = P.score t from xz.trans yz.symm)
  rw [hst]

/-- Approaching the left endpoint through t = -(1-e)/R, e ↓ 0. -/
theorem left_endpoint (hk : ∀ i, 0 < P.k i) :
    ∃ R : ℝ, 0 < R ∧
      (∀ e ∈ Ioo (0 : ℝ) 1, -(1-e)/R ∈ P.domain) ∧
      Tendsto (fun e : ℝ => P.score (-(1-e)/R)) (𝓝[>] 0) atTop := by
  classical
  let r : Vec V := fun i => P.h i / P.k i
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  let R := r j
  have bound (i : V) : r i ≤ R := hj i (mem_univ _)
  obtain ⟨v, hv⟩ := P.mixed.2
  have hR : 0 < R := (div_pos hv (hk v)).trans_le (bound v)
  obtain ⟨v₀, hv₀⟩ := P.mixed.1
  let S := upper r R
  let C := pair (flag S) P.g
  have hC : C < 0 := by
    apply upper_slope P.w P.weights P.connected P.k P.h P.g 0 hk
    · intro i
      simpa using (hk i).le
    · rfl
    · simpa using P.Ak
    · exact ⟨v₀, (div_neg_of_neg_of_pos hv₀ (hk v₀)).trans hR⟩
    · exact ⟨j, le_rfl⟩
  let B : Vec V := fun i => P.k i - P.h i / R
  have hB (i : V) : 0 ≤ B i := by
    have h := (div_le_iff₀ (hk i)).mp (bound i)
    dsimp [B]
    have h' : P.h i / R ≤ P.k i :=
      (div_le_iff₀ hR).mpr (by linarith [mul_comm R (P.k i)])
    linarith
  have hzero (i : V) (hi : i ∈ S) : B i = 0 := by
    have eqr : r i = R := le_antisymm (bound i) hi
    have he := (div_eq_iff (hk i).ne').mp eqr
    dsimp [B]
    rw [he]
    field_simp [hR.ne']
    ring
  have hpos (i : V) (hi : i ∉ S) : 0 < B i := by
    have hr : r i < R := lt_of_not_ge hi
    have h := (div_lt_iff₀ (hk i)).mp hr
    dsimp [B]
    apply sub_pos.mpr
    exact (div_lt_iff₀ hR).mpr (by linarith [mul_comm R (P.k i)])
  let q (e : ℝ) (i : V) := (1-e) * B i + e * P.k i
  have eqp (e : ℝ) (i : V) :
      P.point (-(1-e)/R) i = q e i := by
    dsimp [q, B, point]
    ring
  have inside (e : ℝ) (he : e ∈ Ioo (0 : ℝ) 1) :
      -(1-e)/R ∈ P.domain := by
    intro i
    rw [eqp]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr he.2.le) (hB i))
      (mul_pos he.1 (hk i))
  let rest (e : ℝ) := ∑ i,
    (if i ∈ S then Real.log (P.k i) else Real.log (q e i)) * P.g i
  have continuous_rest : ContinuousAt rest 0 := by
    unfold rest
    apply tendsto_finsetSum
    intro i _
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact continuousAt_const
    · simp only [ite_eq_right hi]
      have hq : ContinuousAt (fun e : ℝ => q e i) 0 := by
        dsimp [q]
        fun_prop
      exact (hq.log (by simpa [q] using (hpos i hi).ne')).mul
        continuousAt_const
  have split (e : ℝ) (he : 0 < e) :
      P.score (-(1-e)/R) = C * Real.log e + rest e := by
    unfold score pair
    dsimp only [C, rest, pair]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eqp]
    by_cases hi : i ∈ S
    · simp [flag, hi, q, hzero i hi, Real.log_mul he.ne' (hk i).ne']
      ring
    · simp [flag, hi]
  refine ⟨R, hR, inside, ?_⟩
  have lead := Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg hC
  have lim := lead.atTop_add
    (continuous_rest.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (split e he).symm

private def reverse (P : Pencil V) : Pencil V :=
  { P with
    h := -P.h
    sum_h := by simp [Finset.sum_neg_distrib, P.sum_h]
    mixed := by
      constructor
      · obtain ⟨i, hi⟩ := P.mixed.2
        exact ⟨i, by simpa using hi⟩
      · obtain ⟨i, hi⟩ := P.mixed.1
        exact ⟨i, by simpa using hi⟩ }

omit [Nonempty V] in
private theorem reverse_point (t : ℝ) :
    P.reverse.point t = P.point (-t) := by
  ext i
  simp [point, reverse]

omit [Nonempty V] in
private theorem reverse_score (t : ℝ) :
    P.reverse.score t = -P.score (-t) := by
  simp [score, g, reverse, pair, Finset.sum_neg_distrib]

private theorem left_sample (hk : ∀ i, 0 < P.k i) :
    ∃ a : ℝ, a < 0 ∧ a ∈ P.domain ∧ 0 < P.score a := by
  obtain ⟨R, hR, inside, lim⟩ := P.left_endpoint hk
  have small : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have good := (lim.eventually (eventually_gt_atTop (0 : ℝ))).and small
  obtain ⟨e, hscore, he⟩ := good.exists
  exact ⟨_, div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr he.2)) hR,
    inside e he, hscore⟩

theorem existsUnique_realizable_ray_of_stronglyConnected
    (hk : ∀ i, 0 < P.k i) : ∃! x : Vec V, P.Realizable x := by
  obtain ⟨a, ha, haD, haF⟩ := P.left_sample hk
  obtain ⟨c, hc, hcD, hcF⟩ := P.reverse.left_sample hk
  have hbD : -c ∈ P.domain := by
    intro i
    have H := hcD i
    rwa [P.reverse_point] at H
  have hbF : P.score (-c) < 0 := by
    rw [P.reverse_score] at hcF
    linarith
  have hab : a ≤ -c := by linarith
  have inc : Icc a (-c) ⊆ P.domain := fun _ hx => P.domain_between haD hbD hx
  have cont : ContinuousOn P.score (Icc a (-c)) :=
    fun x hx => (P.score_deriv (inc hx)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo' hab cont
    (show (0 : ℝ) ∈ Ioo (P.score (-c)) (P.score a) from ⟨hbF, haF⟩)
  have sol := P.point_of_root (inc ⟨ht.1.le, ht.2.le⟩) hz
  exact ⟨P.point t, sol, fun _ hy => P.atMostOne_realizable_ray hy sol⟩

end Pencil

/-- The δ = 0 case, with ∑ xᵢ = 1 fixing the ray representative. -/
theorem deficiencyZero_unit_eq (w : V → V → ℝ) (k x : Vec V)
    (kerA : ∀ z, lap w z = 0 → ∃ c : ℝ, z = c • k)
    (hk : ∑ i, k i = 1) (hx : ∑ i, x i = 1)
    (Ax : lap w x = 0) : x = k := by
  obtain ⟨c, rfl⟩ := kerA x Ax
  have H : c = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hk] using hx
  simp [H]

/-- Algebraic data from a single terminal linkage class. The defect space is
supplied in complex coordinates; its dimension bound includes both zero and one. -/
structure RayProblem (V : Type*) [Fintype V] where
  w : V → V → ℝ
  weights : ∀ i j, 0 ≤ w i j
  connected : CutConnected w
  k : Vec V
  k_nonneg : ∀ i, 0 ≤ k i
  sum_k : ∑ i, k i = 1
  Ak : lap w k = 0
  kernelLine : ∀ z, lap w z = 0 → ∃ c : ℝ, z = c • k
  defect : Submodule ℝ (Vec V)
  defect_le_range : defect ≤ LinearMap.range (lap w)
  deficiency_le_one : Module.finrank ℝ defect ≤ 1

namespace RayProblem

variable (Q : RayProblem V)

/-- Normalized positive steady-state vectors whose logarithms annihilate the defect.
When defect = ker Y ∩ im I and im I is the zero-sum space, this is exactly
realizability modulo a positive scalar by the complex monomial map. -/
def Realizable (x : Vec V) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i = 1) ∧ lap Q.w x ∈ Q.defect ∧
    ∀ g ∈ Q.defect, pair (fun i => Real.log (x i)) g = 0

private theorem mixed_of_sum_zero (h : Vec V) (hm : ∑ i, h i = 0) (hn : h ≠ 0) :
    (∃ i, h i < 0) ∧ (∃ i, 0 < h i) := by
  constructor
  · by_contra H
    push Not at H
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => H i)).mp hm
    exact hn (funext fun i => hz i (Finset.mem_univ _))
  · by_contra H
    push Not at H
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => H i)).mp hm
    exact hn (funext fun i => hz i (Finset.mem_univ _))

/-- Reduction to the zero-defect case or to an explicit nonconstant pencil.
The mixed signs and normalized lift are derived here, rather than assumed. -/
theorem zero_or_pencil : Q.defect = ⊥ ∨
    ∃ P : Pencil V, P.k = Q.k ∧ ∀ x, Q.Realizable x ↔ P.Realizable x := by
  classical
  obtain ⟨g, hg⟩ := (finrank_le_one_iff).mp Q.deficiency_le_one
  by_cases hg0 : g = 0
  · left
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨a, ha⟩ := hg ⟨z, hz⟩
    rw [hg0, smul_zero] at ha
    exact (congrArg Subtype.val ha).symm
  · right
    obtain ⟨h₀, hh₀⟩ := Q.defect_le_range g.property
    let h : Vec V := h₀ - (∑ i, h₀ i) • Q.k
    have hsum : ∑ i, h i = 0 := by
      simp [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_k]
    have hA : lap Q.w h = g := by
      simp [h, hh₀, Q.Ak]
    have hn : h ≠ 0 := by
      intro hz
      have hgz : (g : Vec V) = 0 := by simpa [hz] using hA.symm
      exact hg0 (Subtype.ext hgz)
    let P : Pencil V :=
      { w := Q.w, weights := Q.weights, connected := Q.connected,
        k := Q.k, h := h, k_nonneg := Q.k_nonneg, sum_k := Q.sum_k,
        sum_h := hsum, Ak := Q.Ak, kernelLine := Q.kernelLine,
        mixed := mixed_of_sum_zero h hsum hn }
    have hPg : P.g = (g : Vec V) := hA
    refine ⟨P, rfl, fun x => ?_⟩
    constructor
    · rintro ⟨hx, hm, hd, hl⟩
      obtain ⟨a, ha⟩ := hg ⟨lap Q.w x, hd⟩
      refine ⟨hx, hm, ⟨a, ?_⟩, ?_⟩
      · change lap Q.w x = a • P.g
        rw [hPg]
        exact (congrArg Subtype.val ha).symm
      · rw [hPg]
        exact hl _ g.property
    · rintro ⟨hx, hm, ⟨a, ha⟩, hl⟩
      have ha' : lap Q.w x = a • (g : Vec V) := by simpa only [hPg] using ha
      refine ⟨hx, hm, ha' ▸ Q.defect.smul_mem a g.property, ?_⟩
      intro v hv
      obtain ⟨b, hb⟩ := hg ⟨v, hv⟩
      have hb' : v = b • (g : Vec V) := (congrArg Subtype.val hb).symm
      rw [hb']
      rw [hPg] at hl
      calc
        _ = b * pair (fun i => Real.log (x i)) (g : Vec V) := by
          simp [pair, Finset.mul_sum, mul_left_comm]
        _ = 0 := by rw [hl, mul_zero]

variable [Nonempty V]

/-- At most one normalized realizable steady-state ray, for deficiency at most one. -/
theorem atMostOne_realizable_ray {x y : Vec V}
    (hx : Q.Realizable x) (hy : Q.Realizable y) : x = y := by
  rcases Q.zero_or_pencil with hzero | ⟨P, _, heq⟩
  · have hAx : lap Q.w x = 0 := by simpa [hzero] using hx.2.2.1
    have hAy : lap Q.w y = 0 := by simpa [hzero] using hy.2.2.1
    exact (deficiencyZero_unit_eq Q.w Q.k x Q.kernelLine Q.sum_k hx.2.1 hAx).trans
      (deficiencyZero_unit_eq Q.w Q.k y Q.kernelLine Q.sum_k hy.2.1 hAy).symm
  · exact P.atMostOne_realizable_ray ((heq x).mp hx) ((heq y).mp hy)

/-- Strictly positive kernel generator gives existence as well as uniqueness.
In a strongly connected network that positivity is supplied by the kernel theorem. -/
theorem existsUnique_realizable_ray_of_stronglyConnected
    (hk : ∀ i, 0 < Q.k i) : ∃! x : Vec V, Q.Realizable x := by
  rcases Q.zero_or_pencil with hzero | ⟨P, hPk, heq⟩
  · have hsol : Q.Realizable Q.k := by
      refine ⟨hk, Q.sum_k, ?_, ?_⟩
      · rw [Q.Ak]
        exact Q.defect.zero_mem
      · intro g hg
        have hg0 : g = 0 := by simpa [hzero] using hg
        simp [hg0, pair]
    exact ⟨Q.k, hsol, fun _ hx => Q.atMostOne_realizable_ray hx hsol⟩
  · obtain ⟨x, hx, hu⟩ := P.existsUnique_realizable_ray_of_stronglyConnected (hPk ▸ hk)
    exact ⟨x, (heq x).mpr hx, fun y hy => hu y ((heq y).mp hy)⟩

end RayProblem

end Papers.DeficiencyTheory.D1T
