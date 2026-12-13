import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Langmuir adsorption at isothermal equilibrium

A balance of adsorption and desorption rates on homogeneous sites determines the coverage when
each site holds at most one molecule. The model gives a strictly increasing, strictly concave
isotherm and identifies the monolayer capacity from the reciprocal amount. The conserved quantity
here is the number of surface sites. The steady-state enzyme model conserves total enzyme.
Lateral interactions, multilayer adsorption and surface restructuring are outside the model.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm

noncomputable section
open Filter Topology

structure ModelAssumptions where
  ka : ℝ
  ka_pos : 0 < ka
  kd : ℝ
  kd_pos : 0 < kd
  nMax : ℝ
  nMax_pos : 0 < nMax
  p : ℝ
  p_pos : 0 < p

noncomputable def langmuirK (ka kd : ℝ) : ℝ := ka / kd

noncomputable def coverage (K p : ℝ) : ℝ := K * p / (1 + K * p)

noncomputable def adsorbedAmount (nMax K p : ℝ) : ℝ := nMax * coverage K p

noncomputable def competitiveCoverage {n : ℕ} (K p : Fin n → ℝ) (i : Fin n) : ℝ :=
  K i * p i / (1 + ∑ j, K j * p j)

theorem coverage_eq_of_site_balance {ka kd theta thetaV p : ℝ} (hkd : kd ≠ 0)
    (hsite : theta + thetaV = 1) (hbal : ka * p * thetaV = kd * theta) :
    theta = coverage (langmuirK ka kd) p := by
  have hr : (ka / kd * p) * thetaV = theta := by
    field_simp
    linear_combination hbal
  have hv : (1 + ka / kd * p) * thetaV = 1 := by
    rw [add_mul, one_mul, hr, add_comm, hsite]
  unfold coverage langmuirK
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hv)).2
  rw [← hr]
  linear_combination (ka / kd * p) * hv

theorem coverage_pos {K p : ℝ} (hK : 0 < K) (hp : 0 < p) : 0 < coverage K p := by
  unfold coverage
  positivity

theorem coverage_lt_one {K p : ℝ} (hK : 0 < K) (hp : 0 < p) : coverage K p < 1 := by
  unfold coverage
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem coverage_half_saturation_unique {K p : ℝ} (hK : 0 < K) :
    coverage K p = 1 / 2 ↔ p = 1 / K := by
  unfold coverage
  constructor
  · intro h
    by_cases hd : 1 + K * p = 0
    · simp [hd] at h
    · apply (eq_div_iff hK.ne').2
      linarith [((div_eq_div_iff hd (by norm_num)).1 h)]
  · rintro rfl
    simp [div_eq_mul_inv, hK.ne', one_add_one_eq_two]

theorem coverage_strictMonoOn {K : ℝ} (hK : 0 < K) : StrictMonoOn (coverage K) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  unfold coverage
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_lt_mul_of_pos_left hxy hK]

theorem coverage_tendsto_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (coverage K) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlin : Tendsto (fun p : ℝ => K * p) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
  · filter_upwards [self_mem_nhdsWithin] with p hp using (coverage_pos hK hp).le
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    exact div_le_self (mul_nonneg hK.le hp.le) (by nlinarith [mul_pos hK hp])

theorem coverage_tendsto_one {K : ℝ} (hK : 0 < K) : Tendsto (coverage K) atTop (nhds 1) := by
  have hd : Tendsto (fun p : ℝ => 1 + K * p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_pos hK).2 tendsto_id)
  have h := (tendsto_inv_atTop_zero.comp hd).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  change 1 - (1 + K * p)⁻¹ = K * p / (1 + K * p)
  field_simp [show 1 + K * p ≠ 0 by positivity]
  ring

theorem coverage_strictConcaveOn {K : ℝ} (hK : 0 < K) :
    StrictConcaveOn ℝ (Set.Ioi 0) (coverage K) := by
  have slope {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      (coverage K b - coverage K a) / (b - a) = K / ((1 + K * b) * (1 + K * a)) := by
    have hb := ha.trans hab
    unfold coverage
    field_simp [show 1 + K * a ≠ 0 by positivity, show 1 + K * b ≠ 0 by positivity,
      (sub_pos.mpr hab).ne']
    ring
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ioi 0)
  intro x y z (hx : 0 < x) _ hxy hyz
  have hy := hx.trans hxy
  rw [slope hy hyz, slope hx hxy, mul_comm (1 + K * z)]
  apply div_lt_div_of_pos_left hK (by positivity)
  exact mul_lt_mul_of_pos_left (by nlinarith [mul_lt_mul_of_pos_left (hxy.trans hyz) hK])
    (by positivity)

theorem inv_coverage_eq {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    1 / coverage K p = 1 + 1 / (K * p) := by
  unfold coverage
  field_simp
  ring

theorem coverage_over_vacancy {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    coverage K p / (1 - coverage K p) = K * p := by
  apply (div_eq_iff (sub_pos.mpr (coverage_lt_one hK hp)).ne').2
  unfold coverage
  field_simp
  ring

theorem adsorbedAmount_lineweaverBurk {nMax K p : ℝ} (hn : 0 < nMax) (hK : 0 < K) (hp : 0 < p) :
    1 / adsorbedAmount nMax K p = 1 / nMax + (1 / (nMax * K)) * (1 / p) := by
  unfold adsorbedAmount coverage
  field_simp
  ring

theorem lineweaverBurk_identifies_capacity {nMax₁ K₁ nMax₂ K₂ : ℝ} (h₁ : 0 < nMax₁) (hK₁ : 0 < K₁)
    (h₂ : 0 < nMax₂) (hK₂ : 0 < K₂)
    (h : ∀ p : ℝ, 0 < p → adsorbedAmount nMax₁ K₁ p = adsorbedAmount nMax₂ K₂ p) :
    nMax₁ = nMax₂ := by
  have affine (p : ℝ) (hp : 0 < p) :
      1 / nMax₁ + (1 / (nMax₁ * K₁)) * (1 / p) =
      1 / nMax₂ + (1 / (nMax₂ * K₂)) * (1 / p) := by
    rw [← adsorbedAmount_lineweaverBurk h₁ hK₁ hp, h p hp, adsorbedAmount_lineweaverBurk h₂ hK₂ hp]
  have intercept : 1 / nMax₁ = 1 / nMax₂ := by
    linarith [affine 1 (by norm_num), affine 2 (by norm_num)]
  simpa using intercept

theorem competitive_coverage_eq_of_site_balance {n : ℕ} (ka kd p : Fin n → ℝ) (theta : Fin n → ℝ)
    (thetaV : ℝ) (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + thetaV = 1)
    (hbal : ∀ i, ka i * p i * thetaV = kd i * theta i) :
    ∀ i, theta i = competitiveCoverage (fun i => ka i / kd i) p i := by
  have hr (i : Fin n) : ka i / kd i * p i * thetaV = theta i := by
    field_simp [hkd i]
    linear_combination hbal i
  have hv : (1 + ∑ i, ka i / kd i * p i) * thetaV = 1 := by
    rw [add_mul, one_mul, Finset.sum_mul]
    simpa only [hr, add_comm thetaV] using hsite
  intro i
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hv)).2
  rw [← hr i]
  linear_combination (ka i / kd i * p i) * hv

theorem competitiveCoverage_sum_lt_one {n : ℕ} {K p : Fin n → ℝ} (hK : ∀ i, 0 < K i)
    (hp : ∀ i, 0 < p i) : ∑ i, competitiveCoverage K p i < 1 := by
  unfold competitiveCoverage
  rw [← Finset.sum_div]
  have hs : 0 ≤ ∑ i, K i * p i := Finset.sum_nonneg fun i _ => (mul_pos (hK i) (hp i)).le
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem tendsto_inv_adsorbedAmount_eq_intercept {nMax K : ℝ} (hn : 0 < nMax) (hK : 0 < K) :
    Tendsto (fun p : ℝ => 1 / adsorbedAmount nMax K p) atTop (nhds (1 / nMax)) := by
  have hq : Tendsto (adsorbedAmount nMax K) atTop (𝓝 nMax) := by
    change Tendsto (fun p => nMax * coverage K p) atTop (𝓝 nMax)
    simpa only [mul_one] using (coverage_tendsto_one hK).const_mul nMax
  exact tendsto_const_nhds.div hq hn.ne'

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < coverage (langmuirK M.ka M.kd) M.p ∧
      coverage (langmuirK M.ka M.kd) M.p < 1 ∧
      1 / adsorbedAmount M.nMax (langmuirK M.ka M.kd) M.p =
        1 / M.nMax + (1 / (M.nMax * langmuirK M.ka M.kd)) * (1 / M.p) := by
  have hK : 0 < langmuirK M.ka M.kd := div_pos M.ka_pos M.kd_pos
  exact ⟨coverage_pos hK M.p_pos, coverage_lt_one hK M.p_pos,
    adsorbedAmount_lineweaverBurk M.nMax_pos hK M.p_pos⟩

end
end ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
