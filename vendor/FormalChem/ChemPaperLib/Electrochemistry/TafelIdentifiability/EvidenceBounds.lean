import ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.MultistepModel

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.EvidenceBounds

open Foundations ECModel VHModel VTModel FrumkinModel MultistepModel Filter
open scoped Topology

noncomputable section

/-! ## Forward-branch and irreversible model envelopes -/

theorem singleStepBVForward_alpha_bounds {k0 f β βMin βMax η : ℝ}
    (hk : 0 < k0) (hf : 0 < f) (hl : βMin ≤ β) (hu : β ≤ βMax) (hmax : βMax < 1) :
    βMin ≤ apparentAlpha f (bvForward k0 β f) η ∧
    apparentAlpha f (bvForward k0 β f) η ≤ βMax ∧ apparentAlpha f (bvForward k0 β f) η < 1 := by
  rw [apparentAlpha_bvForward hk hf]
  exact ⟨hl, hu, hu.trans_lt hmax⟩

theorem falsify_singleStepBVForward_of_alpha_ge_one {j : ℝ → ℝ} {f η : ℝ}
    (hf : 0 < f) (h : 1 ≤ apparentAlpha f j η) :
    ∀ k0 β : ℝ, 0 < k0 → 0 < β → β < 1 →
      apparentAlpha f j η ≠ apparentAlpha f (bvForward k0 β f) η := by
  intro k0 β hk _ hβ
  rw [apparentAlpha_bvForward hk hf]
  exact (hβ.trans_le h).ne'

theorem falsify_singleStepBVForward_of_slope_le_decadeVoltage {j : ℝ → ℝ} {f η : ℝ}
    (hf : 0 < f) (ha : 0 < apparentAlpha f j η) (hs : localTafelSlope f j η ≤ decadeVoltage f) :
    ∀ k0 β : ℝ, 0 < k0 → 0 < β → β < 1 →
      apparentAlpha f j η ≠ apparentAlpha f (bvForward k0 β f) η := by
  apply falsify_singleStepBVForward_of_alpha_ge_one hf
  rw [localTafelSlope_eq_decadeVoltage_div_alpha, div_le_iff₀ ha] at hs
  exact le_of_mul_le_mul_left (by simpa using hs : decadeVoltage f * 1 ≤ _) (decadeVoltage_pos hf)

private theorem ec_forward_ratio_lt_one {a b s β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hβ : β < 1) :
    (b + s * β) / (a + b + s) < 1 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_left hβ hs]

theorem ecIrrev2_alpha_strict_bounds (p : ECParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < apparentAlpha p.f (ecIrrev2Current p c) η ∧ apparentAlpha p.f (ecIrrev2Current p c) η < 1 := by
  rw [apparentAlpha_ecIrrev2Current p hc]
  have ha := mul_pos hc (ecK1p_pos p η)
  have hb := ecK1m_pos p η
  exact ⟨div_pos (add_pos hb (mul_pos p.kc_pos p.β1_pos)) (add_pos (add_pos ha hb) p.kc_pos),
    ec_forward_ratio_lt_one ha hb p.kc_pos p.β1_lt_one⟩

theorem falsify_ecIrrev2_of_alpha_ge_one {α : ℝ} (h : 1 ≤ α)
    (p : ECParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    α ≠ apparentAlpha p.f (ecIrrev2Current p c) η :=
  ((ecIrrev2_alpha_strict_bounds p hc η).2.trans_le h).ne'

theorem vhIrrev2_alpha_strict_bounds (p : VHParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    min p.β1 p.β2 < apparentAlpha p.f (vhIrrev2Current p c) η ∧
    apparentAlpha p.f (vhIrrev2Current p c) η < 1 + p.β2 ∧
    apparentAlpha p.f (vhIrrev2Current p c) η < 2 := by
  rw [apparentAlpha_vhIrrev2Current p hc]
  let a := c * vhK1p p η
  let b := vhK1m p η
  let d := c * vhK2p p η
  have ha : 0 < a := mul_pos hc (vhK1p_pos p η)
  have hb : 0 < b := vhK1m_pos p η
  have hd : 0 < d := mul_pos hc (vhK2p_pos p η)
  let m := min p.β1 p.β2
  let u := 1 + p.β2
  let w := (a * p.β2 + b * u + d * p.β1) / (a + b + d)
  change m < w ∧ w < u ∧ w < 2
  have hβ : p.β2 < u := by dsimp [u]; linarith
  have hβ' : p.β1 < u := by dsimp [u]; linarith [p.β1_lt_one, p.β2_pos]
  have hden : 0 < a + b + d := by positivity
  have hup : w < u := by
    apply (div_lt_iff₀ hden).2
    linarith only [mul_lt_mul_of_pos_left hβ ha, mul_lt_mul_of_pos_left hβ' hd]
  refine ⟨(lt_div_iff₀ hden).2 ?_, hup, hup.trans (by dsimp [u]; linarith [p.β2_lt_one])⟩
  have h1 : m ≤ p.β1 := min_le_left _ _
  have h2 : m ≤ p.β2 := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left h2 ha.le, mul_lt_mul_of_pos_left (h2.trans_lt hβ) hb,
    mul_le_mul_of_nonneg_left h1 hd.le]

theorem falsify_vhIrrev2_of_alpha_ge_two {α : ℝ} (h : 2 ≤ α)
    (p : VHParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    α ≠ apparentAlpha p.f (vhIrrev2Current p c) η :=
  ((vhIrrev2_alpha_strict_bounds p hc η).2.2.trans_le h).ne'

theorem falsify_vhIrrev2_of_prior_beta_bound (p : VHParams) {c βMax α : ℝ}
    (hc : 0 < c) (η : ℝ) (hβ : p.β2 ≤ βMax) (h : 1 + βMax ≤ α) :
    α ≠ apparentAlpha p.f (vhIrrev2Current p c) η :=
  ((vhIrrev2_alpha_strict_bounds p hc η).2.1.trans_le ((add_le_add_right hβ 1).trans h)).ne'

theorem vtSteady_alpha_strict_bounds (p : VTParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < apparentAlpha p.f (vtSteadyCurrent p c) η ∧ apparentAlpha p.f (vtSteadyCurrent p c) η < 2 := by
  let t := vtSteadyTheta p c η
  let a := c * vtK1p p η
  let b := vtK1m p η
  obtain ⟨ht, ht'⟩ : 0 < t ∧ t < 1 := vtSteadyTheta_mem_Ioo p hc η
  have ha : 0 < a := mul_pos hc (bvForward_pos p.k1p0_pos _ _ _)
  have hb : 0 < b := bvReverse_pos p.k1m0_pos _ _ _
  have hk := p.kT_pos
  have hβ := p.β1_pos
  have hβ' := sub_pos.mpr p.β1_lt_one
  have bal : a * (1 - t) - b * t - 2 * p.kT * t ^ 2 = 0 := vtSteadyTheta_solves_balance p hc η
  have hden : 0 < t * (4 * p.kT * t + a + b) := by positivity
  rw [apparentAlpha_vtSteadyCurrent p hc η, mul_assoc p.β1 c]
  change 0 < 2 * (p.β1 * a * (1 - t) + (1 - p.β1) * b * t) / _ ∧ _
  refine ⟨div_pos (by have := sub_pos.mpr ht'; positivity) hden, (div_lt_iff₀ hden).2 ?_⟩
  change 2 * (p.β1 * a * (1 - t) + (1 - p.β1) * b * t) < 2 * (t * (4 * p.kT * t + a + b))
  have hnum : p.β1 * a * (1 - t) + (1 - p.β1) * b * t = b * t + 2 * p.β1 * p.kT * t ^ 2 := by
    linear_combination p.β1 * bal
  rw [hnum]
  nlinarith only [mul_pos ha ht, mul_pos (mul_pos (by linarith : 0 < 2 - p.β1) hk) (sq_pos_of_pos ht)]

theorem falsify_vtSteady_of_alpha_ge_two {α : ℝ} (h : 2 ≤ α)
    (p : VTParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    α ≠ apparentAlpha p.f (vtSteadyCurrent p c) η :=
  ((vtSteady_alpha_strict_bounds p hc η).2.trans_le h).ne'

theorem falsify_vtQE_of_alpha_ge_two {α kT K0 c f : ℝ} (h : 2 ≤ α)
    (hk : 0 < kT) (hK : 0 < K0) (hc : 0 < c) (hf : 0 < f) (η : ℝ) :
    α ≠ apparentAlpha f (vtQECurrent kT K0 c f) η := by
  rw [apparentAlpha_vtQECurrent hc η hk hK hf]
  have ht : 0 < vtQETheta K0 c f η :=
    ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos (mul_pos hK (Real.exp_pos _)) hc
  linarith

private theorem mixed_response_bounds {x y w : ℝ} (hx : 0 < x) (hx' : x < 2)
    (hy : 0 ≤ y) (hy' : y ≤ 2) (hw : 0 ≤ w) :
    let z := (x + y * w) / (1 + w)
    0 < z ∧ z < 2 ∧ min x y ≤ z ∧ z ≤ max x y := by
  have hden : 0 < 1 + w := by positivity
  refine ⟨div_pos (add_pos_of_pos_of_nonneg hx (mul_nonneg hy hw)) hden,
    (div_lt_iff₀ hden).2 ?_, (le_div_iff₀ hden).2 ?_, (div_le_iff₀ hden).2 ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hy' hw]
  · linarith only [min_le_left x y, mul_le_mul_of_nonneg_right (min_le_right x y) hw]
  · linarith only [le_max_left x y, mul_le_mul_of_nonneg_right (le_max_right x y) hw]

theorem frumkinVT_nonneg_g_alpha_bounds (p : FrumkinParams) (hg : 0 ≤ p.g)
    {kT c : ℝ} (hk : 0 < kT) (_hc : 0 < c) (η : ℝ) :
    let θ := frumkinTheta p c η
    let α := apparentAlpha p.f (frumkinVTCurrent p kT c) η
    0 < α ∧ α < 2 ∧ min (2 * (1 - θ)) (2 * p.γ) ≤ α ∧ α ≤ max (2 * (1 - θ)) (2 * p.γ) := by
  dsimp only
  rw [apparentAlpha_frumkinVTCurrent p c η hk]
  let t := frumkinTheta p c η
  obtain ⟨hl, hu⟩ : 0 < t ∧ t < 1 := (frumkinTheta_spec p c η).1
  have hw := mul_nonneg (mul_nonneg hg hl.le) (sub_nonneg.mpr hu.le)
  have h := mixed_response_bounds (x := 2 * (1 - t)) (y := 2 * p.γ)
    (by linarith) (by linarith) (by linarith [p.γ_mem.1]) (by linarith [p.γ_mem.2]) hw
  simpa only [mul_assoc, t] using h

theorem twoStateMultistep_stoich_lower_bound (p : TwoStateMultistepQEParams)
    {c : ℝ} (hc : 0 < c) (η : ℝ) :
    apparentAlpha p.f (twoStateMultistepCurrent p c) η < (p.q * p.np + p.nr : ℝ) := by
  rw [apparentAlpha_twoStateMultistep p hc]
  have ht := (twoStatePreTheta_mem_Ioo p (η := η) hc).1
  have hs : 0 < (p.q * p.np + p.nr : ℝ) := by exact_mod_cast p.stoich_pos
  by_cases hr : p.nr = 0
  · simp only [hr, Nat.cast_zero, zero_mul, zero_add, add_zero] at hs ⊢
    linarith only [mul_pos hs ht]
  · have hnr : (0 : ℝ) < p.nr := by exact_mod_cast Nat.pos_of_ne_zero hr
    linarith only [mul_lt_mul_of_pos_left p.β_lt_one hnr,
      mul_nonneg (by positivity : 0 ≤ (p.q * p.np : ℝ)) ht.le]

/-! ## Reversible net currents at positive driving potential -/

private theorem backReaction_le_budget {n r δ : ℝ} (hn : 0 < n) (hr : r ≤ δ) (hδ : δ < 1) :
    n * r / (1 - r) ≤ n * δ / (1 - δ) := by
  apply (div_le_div_iff₀ (sub_pos.mpr (hr.trans_lt hδ)) (sub_pos.mpr hδ)).2
  linarith only [mul_le_mul_of_nonneg_left hr hn.le]

theorem reversible_falsification_with_backReaction_budget
    {j jPlus : ℝ → ℝ} {n f η U δ : ℝ} (hn : 0 < n) (hf : 0 < f) (hη : 0 < η)
    (hp : 0 < jPlus η) (hd : DifferentiableAt ℝ jPlus η)
    (hj : ∀ x, j x = jPlus x * (1 - Real.exp (-n * f * x)))
    (hU : apparentAlpha f jPlus η < U) (hr : Real.exp (-n * f * η) ≤ δ) (hδ : δ < 1) :
    apparentAlpha f j η < U + n * δ / (1 - δ) := by
  rw [apparentAlpha_reverse_correction hn hf hη hp hd.hasDerivAt hj]
  exact add_lt_add_of_lt_of_le hU (backReaction_le_budget hn hr hδ)

theorem falsify_reversible_of_alpha_ge_adjusted_bound
    {j jPlus : ℝ → ℝ} {α n f η U δ : ℝ} (hn : 0 < n) (hf : 0 < f) (hη : 0 < η)
    (hp : 0 < jPlus η) (hd : DifferentiableAt ℝ jPlus η)
    (hj : ∀ x, j x = jPlus x * (1 - Real.exp (-n * f * x)))
    (hU : apparentAlpha f jPlus η < U) (hr : Real.exp (-n * f * η) ≤ δ) (hδ : δ < 1)
    (hα : U + n * δ / (1 - δ) ≤ α) : α ≠ apparentAlpha f j η :=
  ((reversible_falsification_with_backReaction_budget hn hf hη hp hd hj hU hr hδ).trans_le hα).ne'

theorem ecSteady_alpha_lt_backReaction_budget (p : ECParams) {cEq η δ : ℝ}
    (h : p.ThermodynamicallyConsistent cEq) (hη : 0 < η)
    (hr : Real.exp (-p.f * η) ≤ δ) (hδ : δ < 1) :
    apparentAlpha p.f (ecSteadyCurrent p cEq) η < 1 + δ / (1 - δ) := by
  rw [apparentAlpha_ecSteadyCurrent_of_consistent p h hη, add_assoc (cEq * ecK1p p η + ecK1m p η)]
  apply add_lt_add_of_lt_of_le (ec_forward_ratio_lt_one (mul_pos h.1 (ecK1p_pos p η))
    (ecK1m_pos p η) (add_pos p.kc_pos p.kcm_pos) p.β1_lt_one)
  simpa only [one_mul] using backReaction_le_budget (by norm_num : (0 : ℝ) < 1) hr hδ

theorem vhSteady_alpha_lt_backReaction_budget (p : VHParams) {cEq η δ : ℝ}
    (h : p.ThermodynamicallyConsistent cEq) (hη : 0 < η)
    (hr : Real.exp (-2 * p.f * η) ≤ δ) (hδ : δ < 1) :
    apparentAlpha p.f (vhSteadyCurrent p cEq) η < 2 + 2 * δ / (1 - δ) := by
  rw [apparentAlpha_vhSteadyCurrent_of_consistent p h hη]
  apply add_lt_add_of_lt_of_le _ (backReaction_le_budget (by norm_num) hr hδ)
  have ha := mul_pos h.1 (vhK1p_pos p η)
  have hb := vhK1m_pos p η
  have hd := mul_pos h.1 (vhK2p_pos p η)
  have he := vhK2m_pos p η
  apply (div_lt_iff₀ (add_pos (add_pos (add_pos ha hb) hd) he)).2
  linarith only [
    mul_lt_mul_of_pos_left (by linarith [p.β2_lt_one] : p.β2 < 2) ha,
    mul_lt_mul_of_pos_left (by linarith [p.β2_lt_one] : 1 + p.β2 < 2) hb,
    mul_lt_mul_of_pos_left (by linarith [p.β1_lt_one] : p.β1 < 2) hd,
    mul_lt_mul_of_pos_left (by linarith [p.β1_lt_one] : 1 + p.β1 < 2) he]

/-! ## Evidence at fixed potential and positive concentration -/

theorem equal_2d_currents_indistinguishable_by_alpha_and_order {j₁ j₂ : ℝ → ℝ → ℝ}
    (heq : ∀ c > 0, ∀ η, j₁ c η = j₂ c η) (f : ℝ) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    apparentAlpha f (j₁ c) η = apparentAlpha f (j₂ c) η ∧
    reactionOrder j₁ c η = reactionOrder j₂ c η := by
  refine ⟨apparentAlpha_eq_of_eq_fun (heq c hc), ?_⟩
  have hlocal : (fun x => j₁ x η) =ᶠ[𝓝 c] (fun x => j₂ x η) :=
    (lt_mem_nhds hc).mono fun x hx => heq x hx η
  simp only [reactionOrder, hlocal.deriv_eq, heq c hc η]

private theorem symmetric_half_response (p : FrumkinParams) (hγ : p.γ = 1 / 2) :
    frumkinResponse p (1 / 2) = 1 / 2 := by
  unfold frumkinResponse
  rw [hγ]
  apply (div_eq_iff (by linarith [p.g_gt] : 1 + p.g * (1 / 2) * (1 - 1 / 2) ≠ 0)).2
  ring

theorem reactionOrder_separates_temkinVH_from_ec_and_temkinVT (p : FrumkinParams)
    {k2p0 kT c η : ℝ} (hk2 : 0 < k2p0) (hkT : 0 < kT) (hc : 0 < c)
    (ht : frumkinTheta p c η = 1 / 2) (hγ : p.γ = 1 / 2) :
    reactionOrder (frumkinVHCurrent p k2p0 (1 / 2)) c η = 3 / 2 ∧
    reactionOrder (frumkinVTCurrent p kT) c η = 1 ∧
    ∀ (e : ECParams) (c' : ℝ), 0 < c' → ∀ x, reactionOrder (ecIrrev2Current e) c' x < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reactionOrder_frumkinVHCurrent p c η _ hk2 hc, ht, symmetric_half_response p hγ]
    norm_num
  · rw [reactionOrder_frumkinVTCurrent p c η hkT hc, ht, hγ]
    apply (div_eq_iff (by linarith [p.g_gt] : 1 + p.g * (1 / 2) * (1 - 1 / 2) ≠ 0)).2
    ring
  · intro e c' hc' x
    rw [reactionOrder_ecIrrev2Current e hc', ecIrrev2Theta]
    have ha := mul_pos hc' (ecK1p_pos e x)
    have hpos := div_pos ha (add_pos (add_pos ha (ecK1m_pos e x)) e.kc_pos)
    linarith

theorem reactionOrder_separates_temkinEC_from_vh_irrev2 (p : FrumkinParams)
    {kc c η : ℝ} (hk : 0 < kc) (hc : 0 < c)
    (ht : frumkinTheta p c η = 1 / 2) (hγ : p.γ = 1 / 2) :
    reactionOrder (frumkinECCurrent p kc) c η = 1 / 2 ∧
    ∀ (v : VHParams) (c' : ℝ), 0 < c' → ∀ x, 1 < reactionOrder (vhIrrev2Current v) c' x := by
  refine ⟨?_, ?_⟩
  · rw [reactionOrder_frumkinECCurrent p c η hk hc, ht, symmetric_half_response p hγ]
  · intro v c' hc' x
    rw [reactionOrder_vhIrrev2Current v hc']
    exact lt_add_of_pos_right _ (div_pos (vhK1m_pos v x) (add_pos
      (add_pos (mul_pos hc' (vhK1p_pos v x)) (vhK1m_pos v x)) (mul_pos hc' (vhK2p_pos v x))))

/-- High-driving-potential limits of a kinetic current at fixed concentration. -/
def ChemicalPlateau (f : ℝ) (j : ℝ → ℝ) (P : ℝ) : Prop :=
  Tendsto (apparentAlpha f j) atTop (𝓝 0) ∧ Tendsto j atTop (𝓝 P) ∧ 0 < P

def ElectrochemicalGrowth (f : ℝ) (j : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (apparentAlpha f j) atTop (𝓝 L) ∧ Tendsto j atTop atTop ∧ 0 < L

/-- Kinetic currents, before mass-transport distortion, with fixed positive rate constants. -/
theorem highEta_separates_chemical_from_electrochemical_rds
    (e : ECParams) (t : VTParams) (v : VHParams) (p : FrumkinParams)
    {c kc kT k2p0 β2 : ℝ} (hc : 0 < c) (hk : 0 < kc) (hT : 0 < kT)
    (hk2 : 0 < k2p0) (hβ : 0 < β2) :
    ChemicalPlateau e.f (ecIrrev2Current e c) e.kc ∧
    ChemicalPlateau t.f (vtSteadyCurrent t c) (2 * t.kT) ∧
    ChemicalPlateau p.f (frumkinECCurrent p kc c) (kc * Real.exp (p.γ * p.g)) ∧
    ChemicalPlateau p.f (frumkinVTCurrent p kT c) (2 * kT * Real.exp (2 * p.γ * p.g)) ∧
    ElectrochemicalGrowth v.f (vhIrrev2Current v c) (min v.β1 v.β2) ∧
    ElectrochemicalGrowth p.f (frumkinVHCurrent p k2p0 β2 c) β2 := by
  exact ⟨⟨apparentAlpha_ecIrrev2Current_tendsto_zero e hc, ecIrrev2Current_tendsto_plateau e hc, e.kc_pos⟩,
    ⟨apparentAlpha_vtSteadyCurrent_tendsto_zero t hc, vtSteadyCurrent_tendsto_plateau t hc,
      mul_pos (by norm_num) t.kT_pos⟩,
    ⟨apparentAlpha_frumkinECCurrent_tendsto_zero p c hk, frumkinECCurrent_tendsto_plateau p c kc,
      mul_pos hk (Real.exp_pos _)⟩,
    ⟨apparentAlpha_frumkinVTCurrent_tendsto_zero p c hT, frumkinVTCurrent_tendsto_plateau p c kT,
      by positivity⟩,
    ⟨apparentAlpha_vhIrrev2Current_tendsto_atTop v hc, vhIrrev2Current_tendsto_atTop v hc,
      lt_min v.β1_pos v.β2_pos⟩,
    ⟨apparentAlpha_frumkinVHCurrent_tendsto_beta p c β2 hk2 hc,
      frumkinVHCurrent_tendsto_atTop p c hk2 hβ hc, hβ⟩⟩

/-- Both observables are strictly ordered at every sufficiently high potential. -/
theorem highEta_eventually_separates_kinetic_currents {f₁ f₂ P L : ℝ} {j₁ j₂ : ℝ → ℝ}
    (h₁ : ChemicalPlateau f₁ j₁ P) (h₂ : ElectrochemicalGrowth f₂ j₂ L) :
    L ≠ 0 ∧ ∀ᶠ η in atTop, apparentAlpha f₁ j₁ η < apparentAlpha f₂ j₂ η ∧ j₁ η < j₂ η := by
  have hα := h₁.1.eventually_lt h₂.1 h₂.2.2
  have hP := h₁.2.1.eventually_lt_const (show P < P + 1 by linarith)
  have hL := h₂.2.1.eventually_gt_atTop (P + 1)
  exact ⟨h₂.2.2.ne', (hα.and (hP.and hL)).mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩⟩

theorem coverage_separates_complementary_regimes {θ₁ θ₂ : ℝ} (h : θ₁ + θ₂ = 1)
    (hl : θ₁ < 1 / 2) : θ₁ < 1 / 2 ∧ 1 / 2 < θ₂ ∧ θ₁ ≠ θ₂ := by
  have hu : 1 / 2 < θ₂ := by linarith
  exact ⟨hl, hu, (hl.trans hu).ne⟩

/-- The observable is the maximum normalized equilibrium coverage derivative over potential. -/
theorem equilibrium_peak_separates_langmuir_from_repulsive_frumkin
    (ideal repulsive : FrumkinParams) {c : ℝ} (_hc : 0 < c)
    (hi : ideal.g = 0) (hr : 0 < repulsive.g) :
    IsGreatest (Set.range (fun η => (1 / ideal.f) * deriv (frumkinTheta ideal c) η)) (1 / 4) ∧
    IsGreatest (Set.range (fun η => (1 / repulsive.f) * deriv (frumkinTheta repulsive c) η))
      (1 / (4 + repulsive.g)) ∧ 1 / (4 + repulsive.g) < 1 / 4 := by
  have peak (p : FrumkinParams) :
      IsGreatest (Set.range (fun η => (1 / p.f) * deriv (frumkinTheta p c) η)) (1 / (4 + p.g)) := by
    refine ⟨⟨_, (frumkin_equilibrium_deriv_peak p c _).2.mpr (frumkinTheta_eq_half_at p c)⟩, ?_⟩
    rintro _ ⟨η, rfl⟩
    exact (frumkin_equilibrium_deriv_peak p c η).1
  exact ⟨by simpa only [hi, add_zero] using peak ideal, peak repulsive,
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.EvidenceBounds
