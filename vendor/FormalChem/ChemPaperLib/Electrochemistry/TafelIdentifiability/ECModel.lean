import ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel

open Foundations ChemPaperLib.SurfaceAndCatalysis Filter
open scoped Topology

noncomputable section

structure ECParams where
  k1p0 : ℝ
  k1m0 : ℝ
  kc : ℝ
  kcm : ℝ
  β1 : ℝ
  f : ℝ
  k1p0_pos : 0 < k1p0
  k1m0_pos : 0 < k1m0
  kc_pos : 0 < kc
  kcm_pos : 0 < kcm
  β1_pos : 0 < β1
  β1_lt_one : β1 < 1
  f_pos : 0 < f

variable (p : ECParams)

def ecK1p := bvForward p.k1p0 p.β1 p.f

def ecK1m := bvReverse p.k1m0 p.β1 p.f

theorem ecK1p_pos (η : ℝ) : 0 < ecK1p p η :=
  bvForward_pos p.k1p0_pos _ _ _

theorem ecK1m_pos (η : ℝ) : 0 < ecK1m p η :=
  bvReverse_pos p.k1m0_pos _ _ _

def ecRate1 (c η θ : ℝ) := c * ecK1p p η * (1 - θ) - ecK1m p η * θ

def ecRate2 (θ : ℝ) := p.kc * θ - p.kcm * (1 - θ)

def ecSteadyTheta (c η : ℝ) :=
  (c * ecK1p p η + p.kcm) / (c * ecK1p p η + ecK1m p η + p.kc + p.kcm)

private theorem steadyDen_pos {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < c * ecK1p p η + ecK1m p η + p.kc + p.kcm :=
  add_pos (add_pos (add_pos (mul_pos hc (ecK1p_pos p η)) (ecK1m_pos p η)) p.kc_pos) p.kcm_pos

theorem ecSteadyTheta_mem_Ioo {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have hd := steadyDen_pos p hc η
  exact ⟨div_pos (add_pos (mul_pos hc (ecK1p_pos p η)) p.kcm_pos) hd,
    (div_lt_one hd).2 (by linarith [ecK1m_pos p η, p.kc_pos])⟩

theorem ecSteadyTheta_openSimplex {c : ℝ} (hc : 0 < c) (η : ℝ) :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => ecSteadyTheta p c η)) := by
  obtain ⟨hpos, hlt⟩ := ecSteadyTheta_mem_Ioo p hc η
  apply (withVacancy_open_iff _).2
  exact ⟨fun _ => hpos, by simpa [vacancy] using sub_pos.mpr hlt⟩

theorem ecSteadyTheta_rate_balance {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecRate1 p c η (ecSteadyTheta p c η) = ecRate2 p (ecSteadyTheta p c η) := by
  unfold ecRate1 ecRate2 ecSteadyTheta
  field_simp [(steadyDen_pos p hc η).ne']
  ring

theorem ecSteadyTheta_unique {c η θ : ℝ} (hc : 0 < c)
    (h : ecRate1 p c η θ = ecRate2 p θ) : θ = ecSteadyTheta p c η := by
  apply (eq_div_iff (steadyDen_pos p hc η).ne').2
  unfold ecRate1 ecRate2 at h
  linarith only [h]

def ecSteadyCurrent (c η : ℝ) := ecRate1 p c η (ecSteadyTheta p c η)

theorem ecSteadyCurrent_eq_closed_form {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecSteadyCurrent p c η = (c * ecK1p p η * p.kc - ecK1m p η * p.kcm) /
      (c * ecK1p p η + ecK1m p η + p.kc + p.kcm) := by
  rw [ecSteadyCurrent, ecSteadyTheta_rate_balance p hc]
  unfold ecRate2 ecSteadyTheta
  field_simp [(steadyDen_pos p hc η).ne']
  ring

def ECParams.ThermodynamicallyConsistent (p : ECParams) (cEq : ℝ) : Prop :=
  0 < cEq ∧ cEq * p.k1p0 * p.kc = p.k1m0 * p.kcm

theorem ecSteadyCurrent_eq_zero_at_eq {cEq : ℝ} (h : p.ThermodynamicallyConsistent cEq) :
    ecSteadyCurrent p cEq 0 = 0 := by
  simp [ecSteadyCurrent_eq_closed_form p h.1, ecK1p, ecK1m, bvForward, bvReverse, h.2]

theorem ecSteadyCurrent_factor_backReaction {cEq : ℝ} (h : p.ThermodynamicallyConsistent cEq)
    (η : ℝ) : ecSteadyCurrent p cEq η =
      (cEq * ecK1p p η * p.kc / (cEq * ecK1p p η + ecK1m p η + p.kc + p.kcm)) *
        (1 - Real.exp (-p.f * η)) := by
  have hrev : ecK1m p η * p.kcm = cEq * ecK1p p η * p.kc * Real.exp (-p.f * η) := by
    have hr : ecK1p p η / ecK1m p η = p.k1p0 / p.k1m0 * Real.exp (p.f * η) :=
      bv_ratio _ _ _ _ _
    rw [(div_eq_iff (ecK1m_pos p η).ne').1 hr, neg_mul, Real.exp_neg]
    field_simp [p.k1m0_pos.ne']
    linear_combination -(ecK1m p η) * h.2
  rw [ecSteadyCurrent_eq_closed_form p h.1, hrev]
  ring

theorem ecSteadyCurrent_pos_of_eta_pos {cEq η : ℝ} (h : p.ThermodynamicallyConsistent cEq)
    (hη : 0 < η) : 0 < ecSteadyCurrent p cEq η := by
  rw [ecSteadyCurrent_factor_backReaction p h]
  exact mul_pos (div_pos (mul_pos (mul_pos h.1 (ecK1p_pos p η)) p.kc_pos) (steadyDen_pos p h.1 η))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr p.f_pos) hη)))

def ecIrrev2Theta (c η : ℝ) :=
  c * ecK1p p η / (c * ecK1p p η + ecK1m p η + p.kc)

def ecIrrev2Current (c η : ℝ) :=
  c * ecK1p p η * p.kc / (c * ecK1p p η + ecK1m p η + p.kc)

theorem ecIrrev2Current_eq_kc_mul_theta (c η : ℝ) :
    ecIrrev2Current p c η = p.kc * ecIrrev2Theta p c η := by
  unfold ecIrrev2Current ecIrrev2Theta
  ring

private theorem den_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (η : ℝ) :
    0 < c * ecK1p p η + ecK1m p η + s :=
  add_pos (add_pos (mul_pos hc (ecK1p_pos p η)) (ecK1m_pos p η)) hs

theorem ecIrrev2Current_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < ecIrrev2Current p c η :=
  div_pos (mul_pos (mul_pos hc (ecK1p_pos p η)) p.kc_pos) (den_pos p hc p.kc_pos η)

private theorem forward_deriv (η : ℝ) :
    HasDerivAt (ecK1p p) (ecK1p p η * (p.β1 * p.f)) η := by
  apply (((hasDerivAt_const_mul (x := η) (p.β1 * p.f)).exp).const_mul p.k1p0).congr_deriv
  unfold ecK1p bvForward
  ring

private theorem reverse_deriv (η : ℝ) :
    HasDerivAt (ecK1m p) (ecK1m p η * (-(1 - p.β1) * p.f)) η := by
  apply (((hasDerivAt_const_mul (x := η) (-(1 - p.β1) * p.f)).exp).const_mul p.k1m0).congr_deriv
  unfold ecK1m bvReverse
  ring

/-- Potential derivative of the forward flux, with total chemical exit rate s. -/
private theorem forwardFlux_deriv {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (η : ℝ) :
    HasDerivAt (fun x => c * ecK1p p x * p.kc / (c * ecK1p p x + ecK1m p x + s))
      ((c * ecK1p p η * p.kc / (c * ecK1p p η + ecK1m p η + s)) *
        p.f * ((ecK1m p η + s * p.β1) / (c * ecK1p p η + ecK1m p η + s))) η := by
  have ha := (forward_deriv p η).const_mul c
  have hd := (ha.add (reverse_deriv p η)).add_const s
  apply ((ha.mul_const p.kc).fun_div hd (den_pos p hc hs η).ne').congr_deriv
  simp only [Pi.add_apply]
  field_simp [(den_pos p hc hs η).ne']
  ring

theorem hasDerivAt_ecIrrev2Current_eta {c : ℝ} (hc : 0 < c) (η : ℝ) :
    HasDerivAt (ecIrrev2Current p c) (ecIrrev2Current p c η * p.f *
      ((ecK1m p η + p.kc * p.β1) / (c * ecK1p p η + ecK1m p η + p.kc))) η :=
  forwardFlux_deriv p hc p.kc_pos η

theorem hasDerivAt_ecIrrev2Current_c {c : ℝ} (hc : 0 < c) (η : ℝ) :
    HasDerivAt (fun x => ecIrrev2Current p x η)
      (ecK1p p η * p.kc * (ecK1m p η + p.kc) / (c * ecK1p p η + ecK1m p η + p.kc)^2) c := by
  have ha := (hasDerivAt_id' c).mul_const (ecK1p p η)
  have hd := (ha.add_const (ecK1m p η)).add_const p.kc
  apply ((ha.mul_const p.kc).fun_div hd (den_pos p hc p.kc_pos η).ne').congr_deriv
  ring

theorem apparentAlpha_ecIrrev2Current {c : ℝ} (hc : 0 < c) (η : ℝ) :
    apparentAlpha p.f (ecIrrev2Current p c) η =
      (ecK1m p η + p.kc * p.β1) / (c * ecK1p p η + ecK1m p η + p.kc) := by
  rw [apparentAlpha_eq_of_hasDerivAt (hasDerivAt_ecIrrev2Current_eta p hc η)]
  field_simp [p.f_pos.ne', (ecIrrev2Current_pos p hc η).ne']

theorem reactionOrder_ecIrrev2Current_eq_ratio {c : ℝ} (hc : 0 < c) (η : ℝ) :
    reactionOrder (ecIrrev2Current p) c η =
      (ecK1m p η + p.kc) / (c * ecK1p p η + ecK1m p η + p.kc) := by
  rw [reactionOrder, (hasDerivAt_ecIrrev2Current_c p hc η).deriv, ecIrrev2Current]
  field_simp [hc.ne', (ecK1p_pos p η).ne', p.kc_pos.ne', (den_pos p hc p.kc_pos η).ne']

theorem reactionOrder_ecIrrev2Current {c : ℝ} (hc : 0 < c) (η : ℝ) :
    reactionOrder (ecIrrev2Current p) c η = 1 - ecIrrev2Theta p c η := by
  rw [reactionOrder_ecIrrev2Current_eq_ratio p hc, ecIrrev2Theta]
  field_simp [(den_pos p hc p.kc_pos η).ne']
  ring

theorem apparentAlpha_ecIrrev2Current_strictAnti {c : ℝ} (hc : 0 < c) :
    StrictAnti (apparentAlpha p.f (ecIrrev2Current p c)) := by
  intro x y hxy
  have ha : c * ecK1p p x < c * ecK1p p y :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hxy (mul_pos p.β1_pos p.f_pos))) p.k1p0_pos) hc
  have hb : ecK1m p y < ecK1m p x :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr p.β1_lt_one)) p.f_pos))) p.k1m0_pos
  have hmid := add_pos (add_pos (mul_pos hc (ecK1p_pos p x)) (ecK1m_pos p y)) p.kc_pos
  simp only [apparentAlpha_ecIrrev2Current p hc]
  calc
    _ < (ecK1m p y + p.kc * p.β1) / (c * ecK1p p x + ecK1m p y + p.kc) :=
      div_lt_div_of_pos_left (add_pos (ecK1m_pos p y) (mul_pos p.kc_pos p.β1_pos)) hmid
        (by linarith only [ha])
    _ < _ := by
      apply (div_lt_div_iff₀ hmid (den_pos p hc p.kc_pos x)).2
      have h := mul_pos (sub_pos.mpr hb)
        (add_pos (mul_pos hc (ecK1p_pos p x)) (mul_pos p.kc_pos (sub_pos.mpr p.β1_lt_one)))
      linarith only [h]

private theorem reverse_tendsto_zero : Tendsto (ecK1m p) atTop (𝓝 0) := by
  have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr p.β1_lt_one)) p.f_pos
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  change Tendsto (fun x => p.k1m0 * Real.exp (-(1 - p.β1) * p.f * x)) atTop (𝓝 0)
  simpa only [Function.comp_apply, id_eq, mul_zero] using he.const_mul p.k1m0

private theorem den_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => c * ecK1p p x + ecK1m p x + p.kc) atTop atTop := by
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos p.β1_pos p.f_pos))
  have ha : Tendsto (fun x => c * ecK1p p x) atTop atTop :=
    (he.const_mul_atTop p.k1p0_pos).const_mul_atTop hc
  exact tendsto_atTop_mono (fun x => by linarith [ecK1m_pos p x, p.kc_pos]) ha

theorem ecIrrev2Current_tendsto_plateau {c : ℝ} (hc : 0 < c) :
    Tendsto (ecIrrev2Current p c) atTop (𝓝 p.kc) := by
  have h := ((reverse_tendsto_zero p).add_const p.kc).div_atTop (den_tendsto_atTop p hc)
  have hlim := tendsto_const_nhds (x := p.kc) |>.sub (h.const_mul p.kc)
  apply (show Tendsto _ atTop (𝓝 p.kc) by simpa only [mul_zero, sub_zero] using hlim).congr
  intro x
  unfold ecIrrev2Current
  field_simp [(den_pos p hc p.kc_pos x).ne']
  ring

theorem apparentAlpha_ecIrrev2Current_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (apparentAlpha p.f (ecIrrev2Current p c)) atTop (𝓝 0) := by
  apply (((reverse_tendsto_zero p).add_const (p.kc * p.β1)).div_atTop (den_tendsto_atTop p hc)).congr
  exact fun x => (apparentAlpha_ecIrrev2Current p hc x).symm

theorem apparentAlpha_ecSteadyCurrent_of_consistent {cEq η : ℝ}
    (h : p.ThermodynamicallyConsistent cEq) (hη : 0 < η) :
    apparentAlpha p.f (ecSteadyCurrent p cEq) η =
      (ecK1m p η + (p.kc + p.kcm) * p.β1) / (cEq * ecK1p p η + ecK1m p η + p.kc + p.kcm) +
      Real.exp (-p.f * η) / (1 - Real.exp (-p.f * η)) := by
  let s := p.kc + p.kcm
  let jPlus := fun x => cEq * ecK1p p x * p.kc / (cEq * ecK1p p x + ecK1m p x + s)
  have hs : 0 < s := add_pos p.kc_pos p.kcm_pos
  have hp : 0 < jPlus η :=
    div_pos (mul_pos (mul_pos h.1 (ecK1p_pos p η)) p.kc_pos) (den_pos p h.1 hs η)
  have hd := forwardFlux_deriv p h.1 hs η
  have hfactor (x : ℝ) : ecSteadyCurrent p cEq x = jPlus x * (1 - Real.exp (-1 * p.f * x)) := by
    simpa only [jPlus, s, ← add_assoc, neg_one_mul] using ecSteadyCurrent_factor_backReaction p h x
  have hcorr := apparentAlpha_reverse_correction (by norm_num : (0 : ℝ) < 1) p.f_pos hη hp hd hfactor
  have halpha : apparentAlpha p.f jPlus η = (ecK1m p η + s * p.β1) /
      (cEq * ecK1p p η + ecK1m p η + s) := by
    rw [apparentAlpha_eq_of_hasDerivAt (j := jPlus) hd]
    change 1 / p.f * (jPlus η * p.f * _ / jPlus η) = _
    field_simp [p.f_pos.ne', hp.ne']
  simpa only [halpha, s, ← add_assoc, neg_one_mul, one_mul] using hcorr

theorem hasDerivAt_ecIrrev2Theta {c : ℝ} (hc : 0 < c) (η : ℝ) :
    HasDerivAt (ecIrrev2Theta p c)
      (p.f * ecIrrev2Theta p c η * (1 - ecIrrev2Theta p c η) * (ecK1m p η + p.kc * p.β1) /
        (ecK1m p η + p.kc)) η := by
  have ha := (forward_deriv p η).const_mul c
  have hd := (ha.add (reverse_deriv p η)).add_const p.kc
  apply (ha.fun_div hd (den_pos p hc p.kc_pos η).ne').congr_deriv
  unfold ecIrrev2Theta
  simp only [Pi.add_apply]
  field_simp [(den_pos p hc p.kc_pos η).ne', (add_pos (ecK1m_pos p η) p.kc_pos).ne']
  ring

theorem ecIrrev2Theta_deriv_peak_lt_quarter {c : ℝ} (hc : 0 < c) (η : ℝ) :
    (1 / p.f) * deriv (ecIrrev2Theta p c) η < 1 / 4 := by
  let θ := ecIrrev2Theta p c η
  have hd := den_pos p hc p.kc_pos η
  have ha := mul_pos hc (ecK1p_pos p η)
  have hb := add_pos (ecK1m_pos p η) p.kc_pos
  have hθ : 0 < θ := div_pos ha hd
  have hθ' : θ < 1 := (div_lt_one hd).2 (by linarith only [hb])
  have hratio : (ecK1m p η + p.kc * p.β1) / (ecK1m p η + p.kc) < 1 :=
    (div_lt_one hb).2 (by linarith only [mul_pos p.kc_pos (sub_pos.mpr p.β1_lt_one)])
  rw [(hasDerivAt_ecIrrev2Theta p hc η).deriv]
  calc
    _ = θ * (1 - θ) * ((ecK1m p η + p.kc * p.β1) / (ecK1m p η + p.kc)) := by
      dsimp only [θ]
      field_simp [p.f_pos.ne']
    _ < θ * (1 - θ) := mul_lt_of_lt_one_right (mul_pos hθ (sub_pos.mpr hθ')) hratio
    _ ≤ 1 / 4 := by nlinarith only [sq_nonneg (θ - 1 / 2)]

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel
