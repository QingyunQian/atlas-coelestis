import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel

open Filter Set Foundations ChemPaperLib.SurfaceAndCatalysis
open scoped Topology NNReal

noncomputable section

structure FrumkinParams where
  K0 : ℝ
  g : ℝ
  γ : ℝ
  f : ℝ
  K0_pos : 0 < K0
  g_gt : -4 < g
  γ_mem : 0 ≤ γ ∧ γ ≤ 1
  f_pos : 0 < f

def frumkinPhi (g θ : ℝ) : ℝ := Real.log (θ / (1 - θ)) + g * θ

/-- Quasi-equilibrium adsorption at the specified activity and potential. -/
def FrumkinQEA (p : FrumkinParams) (c η θ : ℝ) : Prop :=
  θ ∈ Ioo 0 1 ∧ frumkinPhi p.g θ = Real.log (c * p.K0) + p.f * η

/-- BEP lateral modulation of a single adsorbate's rate factor. -/
def BEPLateralModulation (p : FrumkinParams) (factor : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, factor θ = Real.exp (p.γ * p.g * θ)

variable {g θ x y : ℝ}

theorem hasDerivAt_frumkinPhi (g : ℝ) (hθ : θ ∈ Ioo 0 1) :
    HasDerivAt (frumkinPhi g) (1 / (θ * (1 - θ)) + g) θ := by
  have hv := sub_pos.mpr hθ.2
  have ht := hθ.1
  have hi := hasDerivAt_id' θ
  apply (((hi.fun_div (hi.const_sub 1) hv.ne').log (div_pos ht hv).ne').add
    (hasDerivAt_const_mul (x := θ) g)).congr_deriv
  field_simp [ht.ne', hv.ne']
  ring

theorem frumkinPhi_deriv_eq (g : ℝ) (hθ : θ ∈ Ioo 0 1) :
    1 / (θ * (1 - θ)) + g = (1 + g * θ * (1 - θ)) / (θ * (1 - θ)) := by
  field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']

theorem frumkinPhi_deriv_ge (g : ℝ) (hθ : θ ∈ Ioo 0 1) :
    4 + g ≤ 1 / (θ * (1 - θ)) + g := by
  gcongr
  apply (le_div_iff₀ (mul_pos hθ.1 (sub_pos.mpr hθ.2))).2
  nlinarith [sq_nonneg (2 * θ - 1)]

private theorem phi_cont (g : ℝ) : ContinuousOn (frumkinPhi g) (Ioo 0 1) :=
  fun _ h => (hasDerivAt_frumkinPhi g h).continuousAt.continuousWithinAt

theorem frumkinPhi_lower_lipschitz (g : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (4 + g) * (y - x) ≤ frumkinPhi g y - frumkinPhi g x := by
  apply (convex_Ioo (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (phi_cont g) _ _
    x ⟨hx, hxy.trans_lt hy⟩ y ⟨hx.trans_le hxy, hy⟩ hxy
  · intro z hz
    exact (hasDerivAt_frumkinPhi g (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hasDerivAt_frumkinPhi g (interior_subset hz)).deriv]
    exact frumkinPhi_deriv_ge g (interior_subset hz)

theorem frumkinPhi_strictMonoOn (hg : -4 < g) : StrictMonoOn (frumkinPhi g) (Ioo 0 1) := by
  intro a ha b hb hab
  have h := frumkinPhi_lower_lipschitz g ha.1 hab.le hb.2
  linarith [mul_pos (show 0 < 4 + g by linarith) (sub_pos.mpr hab)]

theorem frumkinPhi_tendsto_atBot_zero (g : ℝ) : Tendsto (frumkinPhi g) (𝓝[>] 0) atBot := by
  have hi : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun z : ℝ => z / (1 - z)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [Pi.div_def] using hi.div (hi.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    · filter_upwards [self_mem_nhdsWithin, hi.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
        with z hz hz' using div_pos hz (sub_pos.mpr hz')
  exact (Real.tendsto_log_nhdsGT_zero.comp hr).atBot_add (hi.const_mul g)

theorem frumkinPhi_tendsto_atTop_one (g : ℝ) : Tendsto (frumkinPhi g) (𝓝[<] 1) atTop := by
  have hi : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hv : Tendsto (fun z : ℝ => 1 - z) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_sub 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < 1) using sub_pos.mpr hz
  have hr := hi.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) (tendsto_inv_nhdsGT_zero.comp hv)
  change Tendsto (fun z : ℝ => Real.log (z / (1 - z)) + g * z) _ _
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (Real.tendsto_log_atTop.comp hr).atTop_add (hi.const_mul g)

theorem frumkinPhi_existsUnique (hg : -4 < g) (y : ℝ) :
    ∃! θ, θ ∈ Ioo 0 1 ∧ frumkinPhi g θ = y := by
  have h0 := (frumkinPhi_tendsto_atBot_zero g).eventually_lt_atBot y
  have h1 := (frumkinPhi_tendsto_atTop_one g).eventually_gt_atTop y
  have hi : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨a, ha, hay, ha1⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
    (h0.and (hi.eventually_lt_const (by norm_num : (0 : ℝ) < 1)))).exists
  have hi' : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  obtain ⟨b, hb, hyb, hab⟩ := ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from self_mem_nhdsWithin).and
    (h1.and (hi'.eventually_const_lt ha1))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hab.le
    ((phi_cont g).mono (show Icc a b ⊆ Ioo 0 1 from
      fun _ hz => ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩)) ⟨hay, hyb⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha ht.1, lt_trans ht.2 hb⟩
  exact ⟨t, ⟨ht', he⟩, fun z hz => (frumkinPhi_strictMonoOn hg).injOn hz.1 ht' (hz.2.trans he.symm)⟩

def frumkinPhiInv (g y : ℝ) : ℝ :=
  if hg : -4 < g then (frumkinPhi_existsUnique hg y).choose else 0

theorem frumkinPhiInv_spec (hg : -4 < g) (y : ℝ) :
    frumkinPhiInv g y ∈ Ioo 0 1 ∧ frumkinPhi g (frumkinPhiInv g y) = y := by
  simpa [frumkinPhiInv, hg] using (frumkinPhi_existsUnique hg y).choose_spec.1

theorem frumkinPhiInv_lipschitz (hg : -4 < g) (y₁ y₂ : ℝ) :
    |frumkinPhiInv g y₂ - frumkinPhiInv g y₁| ≤ (4 + g)⁻¹ * |y₂ - y₁| := by
  have ordered (a b : ℝ) (hab : frumkinPhiInv g a ≤ frumkinPhiInv g b) :
      |frumkinPhiInv g b - frumkinPhiInv g a| ≤ (4 + g)⁻¹ * |b - a| := by
    obtain ⟨ha, hpa⟩ := frumkinPhiInv_spec hg a
    obtain ⟨hb, hpb⟩ := frumkinPhiInv_spec hg b
    have h := frumkinPhi_lower_lipschitz g ha.1 hab hb.2
    rw [hpa, hpb] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hab), inv_mul_eq_div]
    apply (le_div_iff₀ (by linarith : 0 < 4 + g)).2
    linarith only [h, le_abs_self (b - a)]
  rcases le_total (frumkinPhiInv g y₁) (frumkinPhiInv g y₂) with h | h
  · exact ordered _ _ h
  · simpa only [abs_sub_comm (frumkinPhiInv g y₁), abs_sub_comm y₁] using ordered _ _ h

theorem continuous_frumkinPhiInv (hg : -4 < g) : Continuous (frumkinPhiInv g) := by
  let C : ℝ≥0 := ⟨(4 + g)⁻¹, by apply inv_nonneg.mpr; linarith⟩
  apply LipschitzWith.continuous (K := C)
  exact LipschitzWith.of_dist_le_mul fun a b => by
    simp only [Real.dist_eq]
    exact frumkinPhiInv_lipschitz hg b a

private theorem denom_pos (hg : -4 < g) (ht : θ ∈ Ioo 0 1) : 0 < 1 + g * θ * (1 - θ) := by
  have hd := lt_of_lt_of_le (show 0 < 4 + g by linarith) (frumkinPhi_deriv_ge g ht)
  rw [frumkinPhi_deriv_eq g ht] at hd
  exact (div_pos_iff_of_pos_right (mul_pos ht.1 (sub_pos.mpr ht.2))).mp hd

theorem hasDerivAt_frumkinPhiInv (hg : -4 < g) (y : ℝ) :
    let t := frumkinPhiInv g y
    HasDerivAt (frumkinPhiInv g) (t * (1 - t) / (1 + g * t * (1 - t))) y := by
  let t := frumkinPhiInv g y
  have ht : t ∈ Ioo 0 1 := (frumkinPhiInv_spec hg y).1
  have hp := lt_of_lt_of_le (show 0 < 4 + g by linarith) (frumkinPhi_deriv_ge g ht)
  have h := HasDerivAt.of_local_left_inverse (continuous_frumkinPhiInv hg).continuousAt
    (hasDerivAt_frumkinPhi g ht) hp.ne' (Eventually.of_forall fun z => (frumkinPhiInv_spec hg z).2)
  rw [frumkinPhi_deriv_eq g ht, inv_div] at h
  exact h

def frumkinTheta (p : FrumkinParams) (c η : ℝ) : ℝ :=
  frumkinPhiInv p.g (Real.log (c * p.K0) + p.f * η)

variable (p : FrumkinParams) (c η : ℝ)

theorem frumkinTheta_spec : FrumkinQEA p c η (frumkinTheta p c η) :=
  frumkinPhiInv_spec p.g_gt _

theorem frumkinTheta_existsUnique : ∃! t, FrumkinQEA p c η t :=
  frumkinPhi_existsUnique p.g_gt _

theorem frumkinTheta_lipschitz_eta (η₁ η₂ : ℝ) :
    |frumkinTheta p c η₂ - frumkinTheta p c η₁| ≤ p.f / (4 + p.g) * |η₂ - η₁| := by
  apply (frumkinPhiInv_lipschitz p.g_gt _ _).trans_eq
  rw [show Real.log (c * p.K0) + p.f * η₂ - (Real.log (c * p.K0) + p.f * η₁) =
    p.f * (η₂ - η₁) by ring, abs_mul, abs_of_pos p.f_pos]
  ring

theorem continuous_frumkinTheta_eta : Continuous (frumkinTheta p c) :=
  (continuous_frumkinPhiInv p.g_gt).comp (continuous_const.add (continuous_const.mul continuous_id))

theorem continuousOn_frumkinTheta_c : ContinuousOn (fun z => frumkinTheta p z η) (Ioi 0) := by
  intro z hz
  have h : ContinuousAt (fun z => Real.log (z * p.K0) + p.f * η) z :=
    ((continuousAt_id.mul continuousAt_const).log (mul_pos hz p.K0_pos).ne').add continuousAt_const
  exact ((continuous_frumkinPhiInv p.g_gt).continuousAt.comp h).continuousWithinAt

theorem hasDerivAt_frumkinTheta_eta :
    let t := frumkinTheta p c η
    HasDerivAt (frumkinTheta p c) (p.f * t * (1 - t) / (1 + p.g * t * (1 - t))) η := by
  have h := (hasDerivAt_frumkinPhiInv p.g_gt _).comp η
    ((hasDerivAt_const_mul (x := η) p.f).const_add (Real.log (c * p.K0)))
  apply h.congr_deriv
  dsimp [frumkinTheta]
  ring

theorem hasDerivAt_frumkinTheta_c (hc : 0 < c) :
    let t := frumkinTheta p c η
    HasDerivAt (fun z => frumkinTheta p z η) ((1 / c) * t * (1 - t) / (1 + p.g * t * (1 - t))) c := by
  have hl : HasDerivAt (fun z => Real.log (z * p.K0) + p.f * η) (1 / c) c := by
    apply ((((hasDerivAt_id' c).mul_const p.K0).log (mul_pos hc p.K0_pos).ne').add_const _).congr_deriv
    field_simp [p.K0_pos.ne', hc.ne']
  apply ((hasDerivAt_frumkinPhiInv p.g_gt _).comp c hl).congr_deriv
  dsimp [frumkinTheta]
  ring

theorem frumkinTheta_tendsto_one_atTop : Tendsto (frumkinTheta p c) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1) ha)
    have hdrive := tendsto_atTop_add_const_left atTop (Real.log (c * p.K0))
      ((tendsto_const_mul_atTop_of_pos p.f_pos).2 tendsto_id)
    filter_upwards [hdrive.eventually_gt_atTop (frumkinPhi p.g b)] with z hz
    have ht := frumkinTheta_spec p c z
    exact (le_max_right 0 a).trans_lt (hab.trans ((frumkinPhi_strictMonoOn p.g_gt).lt_iff_lt
      ⟨(le_max_left _ _).trans_lt hab, hb⟩ ht.1 |>.mp (ht.2.symm ▸ hz)))
  · intro a ha
    exact Eventually.of_forall fun z => (frumkinTheta_spec p c z).1.2.trans ha

theorem frumkinTheta_eq_half_iff :
    frumkinTheta p c η = 1 / 2 ↔ η = (p.g / 2 - Real.log (c * p.K0)) / p.f := by
  have ht := (frumkinTheta_spec p c η).2
  have hhalf : frumkinPhi p.g (1 / 2) = p.g / 2 := by norm_num [frumkinPhi]; ring
  constructor
  · intro h
    rw [h, hhalf] at ht
    exact (eq_div_iff p.f_pos.ne').2 (by linarith)
  · intro h
    apply (frumkinPhi_strictMonoOn p.g_gt).injOn (frumkinTheta_spec p c η).1 (by constructor <;> norm_num)
    rw [ht, hhalf]
    linarith [(eq_div_iff p.f_pos.ne').mp h]

theorem frumkinTheta_eq_half_at :
    frumkinTheta p c ((p.g / 2 - Real.log (c * p.K0)) / p.f) = 1 / 2 :=
  (frumkinTheta_eq_half_iff p c _).2 rfl

theorem frumkinTheta_eq_langmuir_of_g_zero (hc : 0 < c) (hg : p.g = 0) :
    frumkinTheta p c η = LangmuirIsotherm.coverage (p.K0 * Real.exp (p.f * η)) c := by
  have hK := mul_pos p.K0_pos (Real.exp_pos (p.f * η))
  apply (frumkinPhi_strictMonoOn p.g_gt).injOn (frumkinTheta_spec p c η).1
    ⟨LangmuirIsotherm.coverage_pos hK hc, LangmuirIsotherm.coverage_lt_one hK hc⟩
  rw [(frumkinTheta_spec p c η).2, frumkinPhi, LangmuirIsotherm.coverage_over_vacancy hK hc, hg,
    zero_mul, add_zero, show p.K0 * Real.exp (p.f * η) * c = c * p.K0 * Real.exp (p.f * η) by ring,
    Real.log_mul (mul_pos hc p.K0_pos).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem frumkin_equilibrium_deriv_peak :
    (1 / p.f) * deriv (frumkinTheta p c) η ≤ 1 / (4 + p.g) ∧
    ((1 / p.f) * deriv (frumkinTheta p c) η = 1 / (4 + p.g) ↔ frumkinTheta p c η = 1 / 2) := by
  let t := frumkinTheta p c η
  have hd := denom_pos p.g_gt (frumkinTheta_spec p c η).1
  have hg : 0 < 4 + p.g := by linarith [p.g_gt]
  rw [(hasDerivAt_frumkinTheta_eta p c η).deriv]
  change 1 / p.f * (p.f * t * (1 - t) / _) ≤ _ ∧ (1 / p.f * (p.f * t * (1 - t) / _) = _ ↔ _)
  change 0 < 1 + p.g * t * (1 - t) at hd
  rw [show 1 / p.f * (p.f * t * (1 - t) / (1 + p.g * t * (1 - t))) =
    t * (1 - t) / (1 + p.g * t * (1 - t)) by field_simp [p.f_pos.ne']]
  rw [div_le_div_iff₀ hd hg, div_eq_div_iff hd.ne' hg.ne']
  change _ ∧ (_ ↔ t = 1 / 2)
  constructor
  · nlinarith [sq_nonneg (2 * t - 1)]
  · constructor
    · intro h
      have hz : (2 * t - 1) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by decide) |>.mp hz
      linarith
    · intro h
      rw [h]
      ring

theorem frumkin_equilibrium_deriv_peak_eq_iff_eta :
    (1 / p.f) * deriv (frumkinTheta p c) η = 1 / (4 + p.g) ↔
      η = (p.g / 2 - Real.log (c * p.K0)) / p.f :=
  (frumkin_equilibrium_deriv_peak p c η).2.trans (frumkinTheta_eq_half_iff p c η)

def frumkinActivity (p : FrumkinParams) (c η : ℝ) : ℝ :=
  let t := frumkinTheta p c η
  t * Real.exp (p.γ * p.g * t)

theorem frumkinActivity_eq_of_assumptions {t : ℝ} {factor : ℝ → ℝ}
    (hqe : FrumkinQEA p c η t) (hbep : BEPLateralModulation p factor) :
    t * factor t = frumkinActivity p c η := by
  have ht := (frumkinTheta_existsUnique p c η).unique hqe (frumkinTheta_spec p c η)
  rw [hbep t hqe.1, ht]
  rfl

/-- Coverage-dependent logarithmic response of a single modulated adsorbate. -/
def frumkinResponse (p : FrumkinParams) (t : ℝ) : ℝ :=
  ((1 - t) + p.γ * p.g * t * (1 - t)) / (1 + p.g * t * (1 - t))

def frumkinECCurrent (p : FrumkinParams) (kc c η : ℝ) : ℝ :=
  kc * frumkinActivity p c η

def frumkinVTCurrent (p : FrumkinParams) (kT c η : ℝ) : ℝ :=
  2 * kT * frumkinActivity p c η ^ 2

theorem frumkinVTCurrent_eq (kT : ℝ) :
    let t := frumkinTheta p c η
    frumkinVTCurrent p kT c η = 2 * kT * t ^ 2 * Real.exp (2 * p.γ * p.g * t) := by
  dsimp [frumkinVTCurrent, frumkinActivity]
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

def frumkinVHCurrent (p : FrumkinParams) (k2p0 β2 c η : ℝ) : ℝ :=
  (2 * c * bvForward k2p0 β2 p.f η) * frumkinActivity p c η

private theorem activity_pos : 0 < frumkinActivity p c η :=
  mul_pos (frumkinTheta_spec p c η).1.1 (Real.exp_pos _)

private theorem activity_deriv {t : ℝ → ℝ} {z u : ℝ}
    (h : HasDerivAt t (u * t z * (1 - t z) / (1 + p.g * t z * (1 - t z))) z) :
    HasDerivAt (fun x => t x * Real.exp (p.γ * p.g * t x))
      (u * (t z * Real.exp (p.γ * p.g * t z)) * frumkinResponse p (t z)) z := by
  apply (h.mul (h.const_mul (p.γ * p.g)).exp).congr_deriv
  unfold frumkinResponse
  ring

private theorem activity_eta : HasDerivAt (frumkinActivity p c)
    (p.f * frumkinActivity p c η * frumkinResponse p (frumkinTheta p c η)) η :=
  activity_deriv p (hasDerivAt_frumkinTheta_eta p c η)

private theorem activity_c (hc : 0 < c) : HasDerivAt (fun x => frumkinActivity p x η)
    ((1 / c) * frumkinActivity p c η * frumkinResponse p (frumkinTheta p c η)) c :=
  activity_deriv p (t := fun x => frumkinTheta p x η) (hasDerivAt_frumkinTheta_c p c η hc)

private theorem alpha_activity :
    apparentAlpha p.f (frumkinActivity p c) η = frumkinResponse p (frumkinTheta p c η) := by
  rw [apparentAlpha_eq_of_hasDerivAt (activity_eta p c η)]
  field_simp [p.f_pos.ne', (activity_pos p c η).ne']

private theorem order_activity (hc : 0 < c) :
    reactionOrder (frumkinActivity p) c η = frumkinResponse p (frumkinTheta p c η) := by
  rw [reactionOrder_eq_of_hasDerivAt (activity_c p c η hc)]
  field_simp [hc.ne', (activity_pos p c η).ne']

theorem apparentAlpha_frumkinECCurrent {kc : ℝ} (hk : 0 < kc) :
    apparentAlpha p.f (frumkinECCurrent p kc c) η = frumkinResponse p (frumkinTheta p c η) := by
  exact (apparentAlpha_const_mul (activity_eta p c η) hk (activity_pos p c η)).trans (alpha_activity p c η)

theorem reactionOrder_frumkinECCurrent {kc : ℝ} (hk : 0 < kc) (hc : 0 < c) :
    reactionOrder (frumkinECCurrent p kc) c η = frumkinResponse p (frumkinTheta p c η) := by
  exact (reactionOrder_const_mul (u := frumkinActivity p) (activity_c p c η hc) hk (activity_pos p c η)).trans
    (order_activity p c η hc)

theorem apparentAlpha_frumkinVTCurrent {kT : ℝ} (hk : 0 < kT) :
    let t := frumkinTheta p c η
    apparentAlpha p.f (frumkinVTCurrent p kT c) η =
      (2 * (1 - t) + 2 * p.γ * p.g * t * (1 - t)) / (1 + p.g * t * (1 - t)) := by
  dsimp only
  unfold frumkinVTCurrent
  rw [apparentAlpha_const_mul (j := fun z => frumkinActivity p c z ^ 2) ((activity_eta p c η).pow 2) (by positivity) (pow_pos (activity_pos p c η) 2),
    apparentAlpha_pow (activity_eta p c η) (activity_pos p c η), alpha_activity]
  unfold frumkinResponse
  push_cast
  ring

theorem reactionOrder_frumkinVTCurrent {kT : ℝ} (hk : 0 < kT) (hc : 0 < c) :
    let t := frumkinTheta p c η
    reactionOrder (frumkinVTCurrent p kT) c η =
      (2 * (1 - t) + 2 * p.γ * p.g * t * (1 - t)) / (1 + p.g * t * (1 - t)) := by
  dsimp only
  unfold frumkinVTCurrent
  rw [reactionOrder_const_mul (u := fun x y => frumkinActivity p x y ^ 2)
    ((activity_c p c η hc).pow 2) (by positivity) (pow_pos (activity_pos p c η) 2),
    reactionOrder_pow (u := frumkinActivity p) (activity_c p c η hc) (activity_pos p c η), order_activity p c η hc]
  unfold frumkinResponse
  push_cast
  ring

theorem apparentAlpha_frumkinVHCurrent {k2p0 : ℝ} (β2 : ℝ) (hk : 0 < k2p0) (hc : 0 < c) :
    apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c) η = β2 + frumkinResponse p (frumkinTheta p c η) := by
  have hb : HasDerivAt (bvForward k2p0 β2 p.f) _ η :=
    (hasDerivAt_const_mul (x := η) (β2 * p.f)).exp.const_mul k2p0
  unfold frumkinVHCurrent
  rw [apparentAlpha_mul (hb.const_mul (2 * c)) (activity_eta p c η)
    (mul_pos (by positivity) (bvForward_pos hk _ _ _)) (activity_pos p c η),
    apparentAlpha_const_mul hb (by positivity) (bvForward_pos hk _ _ _),
    apparentAlpha_bvForward hk p.f_pos, alpha_activity]

theorem reactionOrder_frumkinVHCurrent {k2p0 : ℝ} (β2 : ℝ) (hk : 0 < k2p0) (hc : 0 < c) :
    reactionOrder (frumkinVHCurrent p k2p0 β2) c η = 1 + frumkinResponse p (frumkinTheta p c η) := by
  have hb := (hasDerivAt_const_mul (x := c) (2 : ℝ)).mul_const (bvForward k2p0 β2 p.f η)
  have hp := bvForward_pos hk β2 p.f η
  unfold frumkinVHCurrent
  rw [reactionOrder_mul (u := fun x y => 2 * x * bvForward k2p0 β2 p.f y) (v := frumkinActivity p)
    hb (activity_c p c η hc) (by positivity) (activity_pos p c η), order_activity p c η hc,
    reactionOrder_eq_of_hasDerivAt (u := fun x y => 2 * x * bvForward k2p0 β2 p.f y) hb]
  field_simp [hp.ne', hc.ne']

private theorem vt_alpha_response {kT : ℝ} (hk : 0 < kT) :
    apparentAlpha p.f (frumkinVTCurrent p kT c) η = 2 * frumkinResponse p (frumkinTheta p c η) := by
  rw [apparentAlpha_frumkinVTCurrent p c η hk]
  unfold frumkinResponse
  ring

theorem frumkin_alpha_half_coverage {kc kT k2p0 : ℝ} (β2 : ℝ)
    (hkc : 0 < kc) (hkT : 0 < kT) (hk2 : 0 < k2p0) (hc : 0 < c) (ht : frumkinTheta p c η = 1 / 2) :
    apparentAlpha p.f (frumkinECCurrent p kc c) η = (2 + p.γ * p.g) / (4 + p.g) ∧
    apparentAlpha p.f (frumkinVTCurrent p kT c) η = (4 + 2 * p.γ * p.g) / (4 + p.g) ∧
    apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c) η = β2 + (2 + p.γ * p.g) / (4 + p.g) := by
  have hg : 0 < 4 + p.g := by linarith [p.g_gt]
  have hh : frumkinResponse p (1 / 2) = (2 + p.γ * p.g) / (4 + p.g) := by
    unfold frumkinResponse
    apply (div_eq_div_iff (by linarith : 1 + p.g * (1 / 2) * (1 - 1 / 2) ≠ 0) hg.ne').2
    ring
  rw [apparentAlpha_frumkinECCurrent p c η hkc, vt_alpha_response p c η hkT,
    apparentAlpha_frumkinVHCurrent p c η β2 hk2 hc, ht, hh]
  exact ⟨rfl, by ring, rfl⟩

theorem frumkin_alpha_half_coverage_symmetric {kc kT k2p0 : ℝ} (β2 : ℝ)
    (hkc : 0 < kc) (hkT : 0 < kT) (hk2 : 0 < k2p0) (hc : 0 < c)
    (ht : frumkinTheta p c η = 1 / 2) (hγ : p.γ = 1 / 2) :
    apparentAlpha p.f (frumkinECCurrent p kc c) η = 1 / 2 ∧
    apparentAlpha p.f (frumkinVTCurrent p kT c) η = 1 ∧
    apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c) η = β2 + 1 / 2 := by
  obtain ⟨he, ht', hv⟩ := frumkin_alpha_half_coverage p c η β2 hkc hkT hk2 hc ht
  have hg : 4 + p.g ≠ 0 := by linarith [p.g_gt]
  rw [he, ht', hv, hγ]
  constructor
  · field_simp [hg]
    norm_num
  constructor
  · field_simp [hg]
  · congr 1
    field_simp [hg]
    norm_num

theorem frumkin_matched_coverage_anchor {γ g t : ℝ} (hd : 1 + g * t * (1 - t) ≠ 0) :
    ((1 - t) + γ * g * t * (1 - t)) / (1 + g * t * (1 - t)) - (1 - t) =
    g * t * (1 - t) * (γ - (1 - t)) / (1 + g * t * (1 - t)) := by
  rw [div_sub' hd]
  congr 1
  ring

theorem frumkin_temkin_window {kc kT k2p0 δ : ℝ} (β2 : ℝ)
    (hkc : 0 < kc) (hkT : 0 < kT) (hk2 : 0 < k2p0) (hc : 0 < c) (hg : 0 < p.g)
    (hδ : 0 < δ) (hl : δ ≤ frumkinTheta p c η) (hu : frumkinTheta p c η ≤ 1 - δ) :
    |apparentAlpha p.f (frumkinECCurrent p kc c) η - p.γ| ≤ 1 / (1 + p.g * δ * (1 - δ)) ∧
    |apparentAlpha p.f (frumkinVTCurrent p kT c) η - 2 * p.γ| ≤ 2 / (1 + p.g * δ * (1 - δ)) ∧
    |apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c) η - (β2 + p.γ)| ≤ 1 / (1 + p.g * δ * (1 - δ)) := by
  let t := frumkinTheta p c η
  change δ ≤ t at hl
  change t ≤ 1 - δ at hu
  have ht : t ∈ Ioo 0 1 := (frumkinTheta_spec p c η).1
  have hd := denom_pos p.g_gt ht
  have hd' : 0 < 1 + p.g * δ * (1 - δ) := by
    have : 0 < 1 - δ := lt_of_lt_of_le ht.1 hu
    positivity
  have hmono : 1 + p.g * δ * (1 - δ) ≤ 1 + p.g * t * (1 - t) := by
    have h : δ * (1 - δ) ≤ t * (1 - t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    linarith [mul_le_mul_of_nonneg_left h hg.le]
  have hbound : |frumkinResponse p t - p.γ| ≤ 1 / (1 + p.g * δ * (1 - δ)) := by
    rw [show frumkinResponse p t - p.γ = (1 - t - p.γ) / (1 + p.g * t * (1 - t)) by
      unfold frumkinResponse
      rw [div_sub' hd.ne']
      congr 1
      ring, abs_div, abs_of_pos hd]
    apply (div_le_div_of_nonneg_right _ hd.le).trans (one_div_le_one_div_of_le hd' hmono)
    exact abs_le.mpr ⟨by linarith [ht.2, p.γ_mem.2], by linarith [ht.1, p.γ_mem.1]⟩
  rw [apparentAlpha_frumkinECCurrent p c η hkc, vt_alpha_response p c η hkT,
    apparentAlpha_frumkinVHCurrent p c η β2 hk2 hc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact ⟨hbound, by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one_div] using
    mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2), hbound⟩

private theorem activity_limit : Tendsto (frumkinActivity p c) atTop (𝓝 (Real.exp (p.γ * p.g))) := by
  have ht := frumkinTheta_tendsto_one_atTop p c
  change Tendsto (fun z => frumkinTheta p c z * Real.exp (p.γ * p.g * frumkinTheta p c z)) _ _
  simpa only [mul_one, one_mul] using ht.mul ((ht.const_mul (p.γ * p.g)).rexp)

private theorem response_limit :
    Tendsto (fun η => frumkinResponse p (frumkinTheta p c η)) atTop (𝓝 0) := by
  have hh : ContinuousAt (frumkinResponse p) 1 := by
    unfold frumkinResponse
    fun_prop (disch := norm_num)
  simpa [frumkinResponse, Function.comp_def] using hh.tendsto.comp (frumkinTheta_tendsto_one_atTop p c)

theorem frumkinECCurrent_tendsto_plateau (kc : ℝ) :
    Tendsto (frumkinECCurrent p kc c) atTop (𝓝 (kc * Real.exp (p.γ * p.g))) :=
  (activity_limit p c).const_mul kc

theorem frumkinVTCurrent_tendsto_plateau (kT : ℝ) :
    Tendsto (frumkinVTCurrent p kT c) atTop (𝓝 (2 * kT * Real.exp (2 * p.γ * p.g))) := by
  have h := ((activity_limit p c).pow 2).const_mul (2 * kT)
  rw [← Real.exp_nat_mul] at h
  change Tendsto (fun z => 2 * kT * frumkinActivity p c z ^ 2) _ _
  simpa only [Nat.cast_ofNat, mul_assoc] using h

theorem frumkinVHCurrent_tendsto_atTop {k2p0 β2 : ℝ} (hk : 0 < k2p0) (hβ : 0 < β2) (hc : 0 < c) :
    Tendsto (frumkinVHCurrent p k2p0 β2 c) atTop atTop := by
  have he := Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (mul_pos hβ p.f_pos)).2 tendsto_id)
  have hb : Tendsto (bvForward k2p0 β2 p.f) atTop atTop := (tendsto_const_mul_atTop_of_pos hk).2 he
  exact ((tendsto_const_mul_atTop_of_pos (r := 2 * c) (by positivity)).2 hb).atTop_mul_pos
    (Real.exp_pos _) (activity_limit p c)

theorem apparentAlpha_frumkinECCurrent_tendsto_zero {kc : ℝ} (hk : 0 < kc) :
    Tendsto (apparentAlpha p.f (frumkinECCurrent p kc c)) atTop (𝓝 0) := by
  exact (response_limit p c).congr (fun η => (apparentAlpha_frumkinECCurrent p c η hk).symm)

theorem apparentAlpha_frumkinVTCurrent_tendsto_zero {kT : ℝ} (hk : 0 < kT) :
    Tendsto (apparentAlpha p.f (frumkinVTCurrent p kT c)) atTop (𝓝 0) := by
  exact (mul_zero (2 : ℝ) ▸ (response_limit p c).const_mul 2).congr
    fun η => (vt_alpha_response p c η hk).symm

theorem apparentAlpha_frumkinVHCurrent_tendsto_beta {k2p0 : ℝ} (β2 : ℝ) (hk : 0 < k2p0) (hc : 0 < c) :
    Tendsto (apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c)) atTop (𝓝 β2) := by
  exact (add_zero β2 ▸ (response_limit p c).const_add β2).congr
    fun η => (apparentAlpha_frumkinVHCurrent p c η β2 hk hc).symm

section Coupled

/-- Activity required to sustain coverage `t` with lateral coefficient `a`. -/
def adsorptionTerm (a t : ℝ) : ℝ := t / (1 - t) * Real.exp (a * t)

def frumkinCoupledECLhs (g γ γ₁ k1m kc t : ℝ) : ℝ :=
  adsorptionTerm g t + (kc / k1m) * adsorptionTerm ((1 + γ - γ₁) * g) t

private theorem term_eq_exp {a t : ℝ} (ht : t ∈ Ioo 0 1) :
    adsorptionTerm a t = Real.exp (frumkinPhi a t) := by
  rw [frumkinPhi, Real.exp_add, Real.exp_log (div_pos ht.1 (sub_pos.mpr ht.2))]
  rfl

private theorem term_mono {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn (adsorptionTerm a) (Ioo 0 1) := by
  intro u hu v hv huv
  rw [term_eq_exp hu, term_eq_exp hv, Real.exp_lt_exp]
  exact frumkinPhi_strictMonoOn (by linarith) hu hv huv

variable {γ γ₁ k1m kc c K1 : ℝ}

private theorem coupled_mono (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hγ₁ : γ₁ ≤ 1)
    (hm : 0 < k1m) (hk : 0 < kc) :
    StrictMonoOn (frumkinCoupledECLhs g γ γ₁ k1m kc) (Ioo 0 1) := by
  intro a ha b hb hab
  exact add_lt_add (term_mono hg ha hb hab)
    (mul_lt_mul_of_pos_left (term_mono (mul_nonneg (by linarith : 0 ≤ 1 + γ - γ₁) hg) ha hb hab)
      (div_pos hk hm))

theorem frumkin_coupled_ec_existsUnique (hg : 0 ≤ g) (hγ : γ ∈ Icc 0 1) (hγ₁ : γ₁ ∈ Icc 0 1)
    (hm : 0 < k1m) (hk : 0 < kc) (hc : 0 < c) (hK : 0 < K1) :
    ∃! t, t ∈ Ioo 0 1 ∧ frumkinCoupledECLhs g γ γ₁ k1m kc t = c * K1 := by
  let a := (1 + γ - γ₁) * g
  let F := fun t : ℝ => t * Real.exp (g * t) + (kc / k1m) * t * Real.exp (a * t) - c * K1 * (1 - t)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < 0 := by simpa [F] using mul_pos hc hK
  have h1 : 0 < F 1 := by
    simp only [F, mul_one, one_mul, sub_self, mul_zero, sub_zero]
    positivity
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hF.continuousOn ⟨h0, h1⟩
  have hv := (sub_pos.mpr ht.2).ne'
  have hbal : frumkinCoupledECLhs g γ γ₁ k1m kc t = c * K1 := by
    change t / (1 - t) * Real.exp (g * t) + (kc / k1m) * (t / (1 - t) * Real.exp (a * t)) = _
    change t * Real.exp (g * t) + (kc / k1m) * t * Real.exp (a * t) - c * K1 * (1 - t) = 0 at he
    rw [show t / (1 - t) * Real.exp (g * t) + (kc / k1m) * (t / (1 - t) * Real.exp (a * t)) =
      (t * Real.exp (g * t) + (kc / k1m) * t * Real.exp (a * t)) / (1 - t) by ring]
    exact (div_eq_iff hv).2 (sub_eq_zero.mp he)
  exact ⟨t, ⟨ht, hbal⟩, fun z hz => (coupled_mono hg hγ.1 hγ₁.2 hm hk).injOn hz.1 ht (hz.2.trans hbal.symm)⟩

open Classical in
def frumkinCoupledECTheta (g γ γ₁ k1m c K1 kc : ℝ) : ℝ :=
  if h : ∃! t, t ∈ Ioo 0 1 ∧ frumkinCoupledECLhs g γ γ₁ k1m kc t = c * K1 then h.choose else 0

theorem frumkinCoupledECTheta_spec (hg : 0 ≤ g) (hγ : γ ∈ Icc 0 1) (hγ₁ : γ₁ ∈ Icc 0 1)
    (hm : 0 < k1m) (hk : 0 < kc) (hc : 0 < c) (hK : 0 < K1) :
    let t := frumkinCoupledECTheta g γ γ₁ k1m c K1 kc
    t ∈ Ioo 0 1 ∧ frumkinCoupledECLhs g γ γ₁ k1m kc t = c * K1 := by
  have h := frumkin_coupled_ec_existsUnique hg hγ hγ₁ hm hk hc hK
  simpa only [frumkinCoupledECTheta, dite_eq_left h] using h.choose_spec.1

/-- At fixed potential, reducing the chemical turnover to zero recovers
the quasi-equilibrium root for the activity `c * K1`. -/
theorem frumkin_coupled_ec_tendsto_qe (hg : 0 ≤ g) (hγ : γ ∈ Icc 0 1) (hγ₁ : γ₁ ∈ Icc 0 1)
    (hm : 0 < k1m) (hc : 0 < c) (hK : 0 < K1) :
    Tendsto (frumkinCoupledECTheta g γ γ₁ k1m c K1) (𝓝[>] 0) (𝓝 (frumkinPhiInv g (Real.log (c * K1)))) := by
  let q := frumkinPhiInv g (Real.log (c * K1))
  have hq : q ∈ Ioo 0 1 ∧ frumkinPhi g q = Real.log (c * K1) := frumkinPhiInv_spec (by linarith) _
  have hbase : adsorptionTerm g q = c * K1 := by
    rw [term_eq_exp hq.1, hq.2, Real.exp_log (mul_pos hc hK)]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hpos : 0 < b
    · have hb' : b ∈ Ioo 0 1 := ⟨hpos, hb.trans hq.1.2⟩
      have hdrive : adsorptionTerm g b < c * K1 := (term_mono hg hb' hq.1 hb).trans_eq hbase
      have hi : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hl : Tendsto (fun k => frumkinCoupledECLhs g γ γ₁ k1m k b) (𝓝[>] 0) (𝓝 (adsorptionTerm g b)) := by
        simpa only [frumkinCoupledECLhs, zero_div, zero_mul, add_zero] using
          (((hi.div_const k1m).mul_const (adsorptionTerm ((1 + γ - γ₁) * g) b)).const_add (adsorptionTerm g b))
      filter_upwards [self_mem_nhdsWithin, hl.eventually_lt_const hdrive] with k (hk : 0 < k) hlt
      obtain ⟨ht, he⟩ := frumkinCoupledECTheta_spec hg hγ hγ₁ hm hk hc hK
      exact ((coupled_mono hg hγ.1 hγ₁.2 hm hk).lt_iff_lt hb' ht).mp (hlt.trans_eq he.symm)
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact (le_of_not_gt hpos).trans_lt (frumkinCoupledECTheta_spec hg hγ hγ₁ hm hk hc hK).1.1
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    obtain ⟨ht, he⟩ := frumkinCoupledECTheta_spec hg hγ hγ₁ hm hk hc hK
    have hlt : adsorptionTerm g (frumkinCoupledECTheta g γ γ₁ k1m c K1 k) < c * K1 := by
      rw [← he, frumkinCoupledECLhs, lt_add_iff_pos_right, term_eq_exp ht]
      exact mul_pos (div_pos hk hm) (Real.exp_pos _)
    exact (((term_mono hg).lt_iff_lt ht hq.1).mp (hlt.trans_eq hbase.symm)).trans hb

end Coupled

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel
