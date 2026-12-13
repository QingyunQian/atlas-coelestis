import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel

open ChemPaperLib.SurfaceAndCatalysis Foundations Filter
open scoped Topology

noncomputable section

structure VHParams where
  k1p0 : ℝ
  k1m0 : ℝ
  k2p0 : ℝ
  k2m0 : ℝ
  β1 : ℝ
  β2 : ℝ
  f : ℝ
  k1p0_pos : 0 < k1p0
  k1m0_pos : 0 < k1m0
  k2p0_pos : 0 < k2p0
  k2m0_pos : 0 < k2m0
  β1_pos : 0 < β1
  β1_lt_one : β1 < 1
  β2_pos : 0 < β2
  β2_lt_one : β2 < 1
  f_pos : 0 < f

variable (p : VHParams)

def vhK1p := bvForward p.k1p0 p.β1 p.f

def vhK1m := bvReverse p.k1m0 p.β1 p.f

def vhK2p := bvForward p.k2p0 p.β2 p.f

def vhK2m := bvReverse p.k2m0 p.β2 p.f

theorem vhK1p_pos (η : ℝ) : 0 < vhK1p p η := bvForward_pos p.k1p0_pos _ _ _
theorem vhK1m_pos (η : ℝ) : 0 < vhK1m p η := bvReverse_pos p.k1m0_pos _ _ _
theorem vhK2p_pos (η : ℝ) : 0 < vhK2p p η := bvForward_pos p.k2p0_pos _ _ _
theorem vhK2m_pos (η : ℝ) : 0 < vhK2m p η := bvReverse_pos p.k2m0_pos _ _ _

private theorem rate_deriv (k a η : ℝ) :
    HasDerivAt (fun x => k * Real.exp (a * x)) (a * (k * Real.exp (a * η))) η := by
  apply ((hasDerivAt_const_mul (x := η) a).exp.const_mul k).congr_deriv
  ring

theorem hasDerivAt_vhK1p (η : ℝ) :
    HasDerivAt (vhK1p p) (p.β1 * p.f * vhK1p p η) η := rate_deriv _ _ _
theorem hasDerivAt_vhK1m (η : ℝ) :
    HasDerivAt (vhK1m p) (-(1 - p.β1) * p.f * vhK1m p η) η := rate_deriv _ _ _
theorem hasDerivAt_vhK2p (η : ℝ) :
    HasDerivAt (vhK2p p) (p.β2 * p.f * vhK2p p η) η := rate_deriv _ _ _
theorem hasDerivAt_vhK2m (η : ℝ) :
    HasDerivAt (vhK2m p) (-(1 - p.β2) * p.f * vhK2m p η) η := rate_deriv _ _ _

def vhRate1 (c η θ : ℝ) := c * vhK1p p η * (1 - θ) - vhK1m p η * θ

def vhRate2 (c η θ : ℝ) := c * vhK2p p η * θ - vhK2m p η * (1 - θ)

local notation "Dirr" => fun (p : VHParams) (c η : ℝ) =>
  c * vhK1p p η + vhK1m p η + c * vhK2p p η
local notation "Drev" => fun (p : VHParams) (c η : ℝ) => Dirr p c η + vhK2m p η

private theorem dirr_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < Dirr p c η :=
  add_pos (add_pos (mul_pos hc (vhK1p_pos p η)) (vhK1m_pos p η)) (mul_pos hc (vhK2p_pos p η))

private theorem drev_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < Drev p c η :=
  add_pos (dirr_pos p hc η) (vhK2m_pos p η)

private theorem forward_numerator_pos {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < 2 * c ^ 2 * vhK1p p η * vhK2p p η :=
  mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc)) (vhK1p_pos p η)) (vhK2p_pos p η)

def vhSteadyTheta (c η : ℝ) := (c * vhK1p p η + vhK2m p η) / Drev p c η

theorem vhSteadyTheta_mem_Ioo {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have hD := drev_pos p hc η
  refine ⟨div_pos (add_pos (mul_pos hc (vhK1p_pos p η)) (vhK2m_pos p η)) hD,
    (div_lt_one hD).2 ?_⟩
  dsimp
  linarith only [vhK1m_pos p η, mul_pos hc (vhK2p_pos p η)]

theorem vhSteadyTheta_openSimplex {c : ℝ} (hc : 0 < c) (η : ℝ) :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => vhSteadyTheta p c η)) := by
  obtain ⟨hl, hu⟩ := vhSteadyTheta_mem_Ioo p hc η
  exact (withVacancy_open_iff _).2 ⟨fun _ => hl, by simpa [vacancy] using sub_pos.mpr hu⟩

private theorem balance_iff (c η θ : ℝ) :
    vhRate1 p c η θ = vhRate2 p c η θ ↔ θ * Drev p c η = c * vhK1p p η + vhK2m p η := by
  unfold vhRate1 vhRate2
  constructor <;> intro h <;> linarith only [h]

theorem vhSteadyTheta_rate_balance {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhRate1 p c η (vhSteadyTheta p c η) = vhRate2 p c η (vhSteadyTheta p c η) :=
  (balance_iff p ..).2 ((eq_div_iff (drev_pos p hc η).ne').1 rfl)

theorem vhSteadyTheta_unique {c : ℝ} (hc : 0 < c) (η θ : ℝ)
    (h : vhRate1 p c η θ = vhRate2 p c η θ) : θ = vhSteadyTheta p c η :=
  (eq_div_iff (drev_pos p hc η).ne').2 ((balance_iff p ..).1 h)

def vhSteadyCurrent (c η : ℝ) := 2 * vhRate1 p c η (vhSteadyTheta p c η)

theorem vhSteadyCurrent_eq_closed_form {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhSteadyCurrent p c η =
      2 * (c ^ 2 * vhK1p p η * vhK2p p η - vhK1m p η * vhK2m p η) / Drev p c η := by
  unfold vhSteadyCurrent vhRate1 vhSteadyTheta
  field_simp [(drev_pos p hc η).ne']
  ring

def VHParams.ThermodynamicallyConsistent (p : VHParams) (cEq : ℝ) : Prop :=
  0 < cEq ∧ cEq ^ 2 * p.k1p0 * p.k2p0 = p.k1m0 * p.k2m0

theorem vhSteadyCurrent_factor_backReaction {cEq : ℝ} (h : p.ThermodynamicallyConsistent cEq)
    (η : ℝ) :
    vhSteadyCurrent p cEq η =
      (2 * cEq ^ 2 * vhK1p p η * vhK2p p η / Drev p cEq η) *
        (1 - Real.exp (-2 * p.f * η)) := by
  have hprod : vhK1m p η * vhK2m p η =
      cEq ^ 2 * vhK1p p η * vhK2p p η * Real.exp (-2 * p.f * η) := by
    have hr₁ := bv_ratio p.k1p0 p.k1m0 p.β1 p.f η
    have hr₂ := bv_ratio p.k2p0 p.k2m0 p.β2 p.f η
    change vhK1p p η / vhK1m p η = _ at hr₁
    change vhK2p p η / vhK2m p η = _ at hr₂
    have hr := congrArg₂ (· * ·) hr₁ hr₂
    have he : Real.exp (-2 * p.f * η) =
        (Real.exp (p.f * η) * Real.exp (p.f * η))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    rw [he]
    field_simp [(vhK1m_pos p η).ne', (vhK2m_pos p η).ne', p.k1m0_pos.ne', p.k2m0_pos.ne'] at hr
    field_simp
    apply mul_right_cancel₀ (mul_pos p.k1m0_pos p.k2m0_pos).ne'
    linear_combination -(cEq ^ 2) * hr -
      (vhK1m p η * vhK2m p η * Real.exp (p.f * η) ^ 2) * h.2
  rw [vhSteadyCurrent_eq_closed_form p h.1, hprod]
  ring

theorem vhSteadyCurrent_eq_zero_at_eq {cEq : ℝ} (h : p.ThermodynamicallyConsistent cEq) :
    vhSteadyCurrent p cEq 0 = 0 := by simp [vhSteadyCurrent_factor_backReaction p h]

theorem vhSteadyCurrent_pos_of_eta_pos {cEq η : ℝ} (h : p.ThermodynamicallyConsistent cEq)
    (hη : 0 < η) : 0 < vhSteadyCurrent p cEq η := by
  rw [vhSteadyCurrent_factor_backReaction p h]
  apply mul_pos (div_pos (forward_numerator_pos p h.1 η) (drev_pos p h.1 η))
  rw [sub_pos, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) p.f_pos) hη

def vhIrrev2Current (c η : ℝ) := 2 * c ^ 2 * vhK1p p η * vhK2p p η / Dirr p c η

def vhIrrev2Theta (c η : ℝ) := c * vhK1p p η / Dirr p c η

theorem vhIrrev2Current_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < vhIrrev2Current p c η :=
  div_pos (forward_numerator_pos p hc η) (dirr_pos p hc η)

local notation "Wirr" => fun (p : VHParams) (c η : ℝ) =>
  c * vhK1p p η * p.β2 + vhK1m p η * (1 + p.β2) + c * vhK2p p η * p.β1
local notation "Wrev" => fun (p : VHParams) (c η : ℝ) =>
  Wirr p c η + vhK2m p η * (1 + p.β1)

private theorem numerator_deriv (c η : ℝ) :
    HasDerivAt (fun x => 2 * c ^ 2 * vhK1p p x * vhK2p p x)
      ((2 * c ^ 2 * vhK1p p η * vhK2p p η) * ((p.β1 + p.β2) * p.f)) η := by
  apply (((hasDerivAt_vhK1p p η).const_mul (2 * c ^ 2)).mul (hasDerivAt_vhK2p p η)).congr_deriv
  ring

private theorem dirr_deriv (c η : ℝ) :
    HasDerivAt (Dirr p c)
      (c * (p.β1 * p.f * vhK1p p η) + -(1 - p.β1) * p.f * vhK1m p η +
        c * (p.β2 * p.f * vhK2p p η)) η :=
  (((hasDerivAt_vhK1p p η).const_mul c).add (hasDerivAt_vhK1m p η)).add
    ((hasDerivAt_vhK2p p η).const_mul c)

theorem hasDerivAt_vhIrrev2Current_eta {c : ℝ} (hc : 0 < c) (η : ℝ) :
    HasDerivAt (vhIrrev2Current p c)
      (vhIrrev2Current p c η * p.f * (Wirr p c η / Dirr p c η)) η := by
  apply ((numerator_deriv p c η).fun_div (dirr_deriv p c η) (dirr_pos p hc η).ne').congr_deriv
  unfold vhIrrev2Current
  dsimp
  field_simp [(dirr_pos p hc η).ne']
  ring

theorem hasDerivAt_vhIrrev2Current_c {c : ℝ} (hc : 0 < c) (η : ℝ) :
    HasDerivAt (fun x => vhIrrev2Current p x η)
      (vhIrrev2Current p c η / c * (1 + vhK1m p η / Dirr p c η)) c := by
  have hn := ((((hasDerivAt_pow 2 c).const_mul 2).mul_const (vhK1p p η)).mul_const (vhK2p p η))
  have hd := (((hasDerivAt_id' c).mul_const (vhK1p p η)).add_const (vhK1m p η)).add
    ((hasDerivAt_id' c).mul_const (vhK2p p η))
  apply (hn.fun_div hd (dirr_pos p hc η).ne').congr_deriv
  unfold vhIrrev2Current
  dsimp
  field_simp [(dirr_pos p hc η).ne', hc.ne']
  ring

theorem apparentAlpha_vhIrrev2Current {c : ℝ} (hc : 0 < c) (η : ℝ) :
    apparentAlpha p.f (vhIrrev2Current p c) η = Wirr p c η / Dirr p c η := by
  rw [apparentAlpha_eq_of_hasDerivAt (hasDerivAt_vhIrrev2Current_eta p hc η)]
  field_simp [p.f_pos.ne', (vhIrrev2Current_pos p hc η).ne']

theorem reactionOrder_vhIrrev2Current {c : ℝ} (hc : 0 < c) (η : ℝ) :
    reactionOrder (vhIrrev2Current p) c η = 1 + vhK1m p η / Dirr p c η := by
  rw [reactionOrder_eq_of_hasDerivAt (hasDerivAt_vhIrrev2Current_c p hc η)]
  field_simp [hc.ne', (vhIrrev2Current_pos p hc η).ne']

theorem apparentAlpha_vhSteadyCurrent_of_consistent {cEq η : ℝ}
    (h : p.ThermodynamicallyConsistent cEq) (hη : 0 < η) :
    apparentAlpha p.f (vhSteadyCurrent p cEq) η = Wrev p cEq η / Drev p cEq η +
      2 * Real.exp (-2 * p.f * η) / (1 - Real.exp (-2 * p.f * η)) := by
  have hd := (dirr_deriv p cEq η).add (hasDerivAt_vhK2m p η)
  have hj := (numerator_deriv p cEq η).fun_div hd (drev_pos p h.1 η).ne'
  have hp : 0 < 2 * cEq ^ 2 * vhK1p p η * vhK2p p η / Drev p cEq η :=
    div_pos (forward_numerator_pos p h.1 η) (drev_pos p h.1 η)
  rw [apparentAlpha_reverse_correction (by norm_num : (0 : ℝ) < 2) p.f_pos hη hp hj
    (vhSteadyCurrent_factor_backReaction p h)]
  congr 1
  rw [apparentAlpha_eq_of_hasDerivAt hj]
  dsimp
  field_simp [p.f_pos.ne', h.1.ne', (vhK1p_pos p η).ne', (vhK2p_pos p η).ne',
    (drev_pos p h.1 η).ne']
  ring

-- Normalize all weights by the faster of the two forward exponentials.
private def forwardScale (η : ℝ) := Real.exp (max p.β1 p.β2 * p.f * η)

private theorem scaled_rate_limit (k a b f : ℝ) (hab : a ≤ b) (hf : 0 < f) :
    Tendsto (fun x : ℝ => k * Real.exp (a * f * x) / Real.exp (b * f * x))
      atTop (𝓝 (if a = b then k else 0)) := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  · rw [ite_eq_right hlt.ne]
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hf))
    simpa only [mul_zero] using (he.const_mul k).congr (fun x => by
      dsimp
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring)

private theorem normalized_weight_limits {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun η => (Dirr p c η + s * vhK2m p η) / forwardScale p η) atTop (𝓝 d) ∧
      Tendsto (fun η => (Wirr p c η + s * vhK2m p η * (1 + p.β1)) / forwardScale p η)
        atTop (𝓝 (min p.β1 p.β2 * d)) := by
  let b := max p.β1 p.β2
  let u := if p.β1 = b then p.k1p0 else 0
  let v := if p.β2 = b then p.k2p0 else 0
  have hu : Tendsto (fun η => vhK1p p η / forwardScale p η) atTop (𝓝 u) :=
    scaled_rate_limit _ _ _ _ (le_max_left ..) p.f_pos
  have hv : Tendsto (fun η => vhK2p p η / forwardScale p η) atTop (𝓝 v) :=
    scaled_rate_limit _ _ _ _ (le_max_right ..) p.f_pos
  have hb : 0 < b := lt_of_lt_of_le p.β1_pos (le_max_left ..)
  have ha₁ : -(1 - p.β1) < b := lt_trans (neg_neg_of_pos (sub_pos.mpr p.β1_lt_one)) hb
  have ha₂ : -(1 - p.β2) < b := lt_trans (neg_neg_of_pos (sub_pos.mpr p.β2_lt_one)) hb
  have hm₁ : Tendsto (fun η => vhK1m p η / forwardScale p η) atTop (𝓝 0) := by
    simpa only [ite_eq_right ha₁.ne] using! scaled_rate_limit p.k1m0 _ b _ ha₁.le p.f_pos
  have hm₂ : Tendsto (fun η => vhK2m p η / forwardScale p η) atTop (𝓝 0) := by
    simpa only [ite_eq_right ha₂.ne] using! scaled_rate_limit p.k2m0 _ b _ ha₂.le p.f_pos
  have hcoeff : 0 < c * u + c * v ∧
      c * u * p.β2 + c * v * p.β1 = min p.β1 p.β2 * (c * u + c * v) := by
    rcases lt_trichotomy p.β1 p.β2 with h | h | h
    · simp [u, v, b, max_eq_right h.le, min_eq_left h.le, h.ne, mul_pos hc p.k2p0_pos, mul_comm]
    · simp only [u, v, b, h, max_self, min_self, ite_true]
      exact ⟨add_pos (mul_pos hc p.k1p0_pos) (mul_pos hc p.k2p0_pos), by ring⟩
    · simp [u, v, b, max_eq_left h.le, min_eq_right h.le, h.ne, mul_pos hc p.k1p0_pos, mul_comm]
  refine ⟨_, hcoeff.1, ?_, ?_⟩
  · have hd := (((hu.const_mul c).add hm₁).add (hv.const_mul c)).add (hm₂.const_mul s)
    simpa only [add_zero, mul_zero, add_div, mul_div_assoc] using hd
  · rw [← hcoeff.2]
    have hn := ((((hu.const_mul c).mul_const p.β2).add (hm₁.mul_const (1 + p.β2))).add
      ((hv.const_mul c).mul_const p.β1)).add ((hm₂.const_mul s).mul_const (1 + p.β1))
    simp only [zero_mul, mul_zero, add_zero] at hn
    exact hn.congr fun η => by ring

private theorem weighted_alpha_limit {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun η => (Wirr p c η + s * vhK2m p η * (1 + p.β1)) /
      (Dirr p c η + s * vhK2m p η)) atTop (𝓝 (min p.β1 p.β2)) := by
  obtain ⟨d, hd, hD, hW⟩ := normalized_weight_limits p hc s
  simpa only [mul_div_cancel_right₀ _ hd.ne'] using
    (hW.div hD hd.ne').congr (fun η => div_div_div_cancel_right₀ (Real.exp_ne_zero _) _ _)

theorem apparentAlpha_vhIrrev2Current_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (apparentAlpha p.f (vhIrrev2Current p c)) atTop (𝓝 (min p.β1 p.β2)) := by
  simpa only [zero_mul, add_zero, ← apparentAlpha_vhIrrev2Current p hc] using
    weighted_alpha_limit p hc 0

theorem vhIrrev2Current_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (vhIrrev2Current p c) atTop atTop := by
  obtain ⟨d, hd, hD, _⟩ := normalized_weight_limits p hc 0
  simp only [zero_mul, add_zero] at hD
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (mul_pos (lt_min p.β1_pos p.β2_pos) p.f_pos))
  have hN : Tendsto (fun η => 2 * c ^ 2 * vhK1p p η * vhK2p p η / forwardScale p η)
      atTop atTop := by
    have hconst : 0 < 2 * c ^ 2 * p.k1p0 * p.k2p0 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc)) p.k1p0_pos) p.k2p0_pos
    apply (he.const_mul_atTop hconst).congr
    intro η
    unfold vhK1p vhK2p bvForward forwardScale
    dsimp
    apply (eq_div_iff (Real.exp_ne_zero _)).2
    have hsum : Real.exp (min p.β1 p.β2 * p.f * η) * Real.exp (max p.β1 p.β2 * p.f * η) =
        Real.exp (p.β1 * p.f * η) * Real.exp (p.β2 * p.f * η) := by
      rw [← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul, min_add_max]
      ring_nf
    linear_combination (2 * c ^ 2 * p.k1p0 * p.k2p0) * hsum
  apply (hN.atTop_mul_pos (inv_pos.mpr hd) (hD.inv₀ hd.ne')).congr
  intro η
  exact (div_eq_mul_inv ..).symm.trans (div_div_div_cancel_right₀ (Real.exp_ne_zero _) _ _)

theorem apparentAlpha_vhSteadyCurrent_tendsto_atTop {cEq : ℝ}
    (h : p.ThermodynamicallyConsistent cEq) :
    Tendsto (apparentAlpha p.f (vhSteadyCurrent p cEq)) atTop (𝓝 (min p.β1 p.β2)) := by
  have he : Tendsto (fun η : ℝ => Real.exp (-2 * p.f * η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (by norm_num) p.f_pos))
  have hcorr := (he.const_mul 2).div (tendsto_const_nhds.sub he) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hw := weighted_alpha_limit p h.1 1
  simp only [one_mul] at hw
  apply ((hw.add hcorr).congr' ?_).mono_right (by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  exact (apparentAlpha_vhSteadyCurrent_of_consistent p h hη).symm

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel
