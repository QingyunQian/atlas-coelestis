import ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.AssumptionLedger

open Foundations VHModel ECModel VTModel FrumkinModel Filter
open scoped Topology

noncomputable section

def SymmetricBarrier (β : ℝ) : Prop := β = 1 / 2
def IdealLangmuir (g : ℝ) : Prop := g = 0
def LowCoverageBound (θ ε : ℝ) : Prop := θ ≤ ε
def HighCoverageBound (θ ε : ℝ) : Prop := 1 - θ ≤ ε
def TemkinWindow (g θ δ : ℝ) : Prop := 0 < g ∧ 0 < δ ∧ δ ≤ θ ∧ θ ≤ 1 - δ

private abbrev vhDen (p : VHParams) (c η : ℝ) :=
  c * vhK1p p η + vhK1m p η + c * vhK2p p η

def VHLowCoverageWeight (p : VHParams) (c η ε : ℝ) : Prop :=
  c * vhK1p p η / vhDen p c η ≤ ε

def VHFastPreExchangeWeight (p : VHParams) (c η ε : ℝ) : Prop :=
  c * vhK2p p η / vhDen p c η ≤ ε

def VHVolmerDominance (p : VHParams) (c η ε : ℝ) : Prop :=
  (c * vhK1p p η + vhK1m p η) / vhDen p c η ≤ ε

def VHHexSatDominance (p : VHParams) (c η ε : ℝ) : Prop :=
  (vhK1m p η + c * vhK2p p η) / vhDen p c η ≤ ε

def ECQuasiEquilibriumLowCov (p : ECParams) (c η ε : ℝ) : Prop :=
  (c * ecK1p p η + p.kc) / (c * ecK1p p η + ecK1m p η + p.kc) ≤ ε

def NegligibleBackReaction (n f η ε : ℝ) : Prop := Real.exp (-n * f * η) ≤ ε / (n + ε)
def SmallMassTransportFraction (jk jL ε : ℝ) : Prop := jk / (jk + jL) ≤ ε

private theorem vhDen_pos (p : VHParams) {c η : ℝ} (hc : 0 < c) : 0 < vhDen p c η :=
  add_pos (add_pos (mul_pos hc (vhK1p_pos p η)) (vhK1m_pos p η)) (mul_pos hc (vhK2p_pos p η))

/-- The forward rates enter the two dominance bounds with different coefficients. -/
theorem tafel_120_from_volmer_assumptions (p : VHParams) {c η ε : ℝ}
    (hc : 0 < c) (_hε : 0 ≤ ε) (h : VHVolmerDominance p c η ε ∧ SymmetricBarrier p.β1) :
    |apparentAlpha p.f (vhIrrev2Current p c) η - 1 / 2| ≤ (3 / 2) * ε := by
  have hd := vhDen_pos (η := η) p hc
  have hw := (div_le_iff₀ hd).mp h.1
  have ha := mul_pos hc (vhK1p_pos p η)
  have hb := vhK1m_pos p η
  have hlo := mul_nonneg (add_pos ha hb).le p.β2_pos.le
  have hhi := mul_nonneg (add_pos ha hb).le (sub_nonneg.mpr p.β2_lt_one.le)
  rw [apparentAlpha_vhIrrev2Current p hc η]
  dsimp only
  rw [show p.β1 = 1 / 2 from h.2,
    div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  simp only [vhDen] at hw ⊢
  constructor <;> linarith

theorem tafel_120_from_heyrovsky_sat_assumptions (p : VHParams) {c η ε : ℝ}
    (hc : 0 < c) (h : VHHexSatDominance p c η ε ∧ SymmetricBarrier p.β2) :
    |apparentAlpha p.f (vhIrrev2Current p c) η - 1 / 2| ≤ ε := by
  have hd := vhDen_pos (η := η) p hc
  have hw := (div_le_iff₀ hd).mp h.1
  have hb := vhK1m_pos p η
  have hk := mul_pos hc (vhK2p_pos p η)
  have hlo := mul_nonneg hk.le p.β1_pos.le
  have hhi := mul_nonneg hk.le (sub_nonneg.mpr p.β1_lt_one.le)
  rw [apparentAlpha_vhIrrev2Current p hc η]
  dsimp only
  rw [show p.β2 = 1 / 2 from h.2,
    div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  simp only [vhDen] at hw ⊢
  constructor <;> linarith

theorem tafel_120_from_highCoverage_vh (p : VHParams) {c η ε : ℝ} (hc : 0 < c)
    (h : HighCoverageBound (vhIrrev2Theta p c η) ε) (hβ : SymmetricBarrier p.β2) :
    |apparentAlpha p.f (vhIrrev2Current p c) η - 1 / 2| ≤ ε := by
  have hd := vhDen_pos (η := η) p hc
  have he : (vhK1m p η + c * vhK2p p η) / vhDen p c η = 1 - vhIrrev2Theta p c η := by
    change _ = 1 - c * vhK1p p η / vhDen p c η
    rw [sub_div' hd.ne']
    unfold vhDen
    ring
  have hw := he.le.trans h
  exact tafel_120_from_heyrovsky_sat_assumptions p hc ⟨hw, hβ⟩

theorem tafel_60_from_ec_assumptions (p : ECParams) {c η ε : ℝ} (hc : 0 < c)
    (h : ECQuasiEquilibriumLowCov p c η ε) :
    |apparentAlpha p.f (ecIrrev2Current p c) η - 1| ≤ ε := by
  have ha := mul_pos hc (ecK1p_pos p η)
  have hd := add_pos (add_pos ha (ecK1m_pos p η)) p.kc_pos
  have hw := (div_le_iff₀ hd).mp h
  have hlo := mul_pos p.kc_pos p.β1_pos
  have hhi := mul_nonneg p.kc_pos.le (sub_nonneg.mpr p.β1_lt_one.le)
  rw [apparentAlpha_ecIrrev2Current p hc η, div_sub' hd.ne', abs_div, abs_of_pos hd,
    div_le_iff₀ hd, abs_le]
  constructor <;> linarith

theorem tafel_60_from_temkin_vt_assumptions (p : FrumkinParams) {c η δ kT : ℝ}
    (hc : 0 < c) (hk : 0 < kT) (h : TemkinWindow p.g (frumkinTheta p c η) δ ∧ p.γ = 1 / 2) :
    |apparentAlpha p.f (frumkinVTCurrent p kT c) η - 1| ≤ 2 / (1 + p.g * δ * (1 - δ)) := by
  obtain ⟨⟨hg, hδ, hl, hu⟩, hγ⟩ := h
  have hb := (frumkin_temkin_window p c η (1 / 2) zero_lt_one hk zero_lt_one hc hg hδ hl hu).2.1
  norm_num [hγ] at hb
  exact hb

theorem tafel_60_from_temkin_vh_assumptions (p : FrumkinParams) {c η δ k2p0 β2 : ℝ}
    (hc : 0 < c) (hk : 0 < k2p0)
    (h : TemkinWindow p.g (frumkinTheta p c η) δ ∧ SymmetricBarrier β2 ∧ p.γ = 1 / 2) :
    |apparentAlpha p.f (frumkinVHCurrent p k2p0 β2 c) η - 1| ≤ 1 / (1 + p.g * δ * (1 - δ)) := by
  obtain ⟨⟨hg, hδ, hl, hu⟩, hβ, hγ⟩ := h
  obtain rfl : β2 = 1 / 2 := hβ
  have hb := (frumkin_temkin_window p c η (1 / 2) zero_lt_one zero_lt_one hk hc hg hδ hl hu).2.2
  norm_num [hγ] at hb
  simpa only [one_div] using hb

theorem tafel_40_from_vh_assumptions (p : VHParams) {c η ε₁ ε₂ : ℝ} (hc : 0 < c)
    (h : VHLowCoverageWeight p c η ε₁ ∧ VHFastPreExchangeWeight p c η ε₂ ∧ SymmetricBarrier p.β2) :
    |apparentAlpha p.f (vhIrrev2Current p c) η - 3 / 2| ≤ ε₁ + (3 / 2) * ε₂ := by
  have hd := vhDen_pos (η := η) p hc
  have ha := mul_pos hc (vhK1p_pos p η)
  have hk := mul_pos hc (vhK2p_pos p η)
  have hlo := mul_nonneg hk.le p.β1_pos.le
  have hhi := mul_nonneg hk.le (sub_nonneg.mpr p.β1_lt_one.le)
  have hw₁ := (div_le_iff₀ hd).mp h.1
  have hw₂ := (div_le_iff₀ hd).mp h.2.1
  unfold vhDen at hw₁ hw₂
  rw [apparentAlpha_vhIrrev2Current p hc η]
  dsimp only
  rw [show p.β2 = 1 / 2 from h.2.2,
    div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> linarith

private theorem qeTheta_pos {K0 c f η : ℝ} (hK : 0 < K0) (hc : 0 < c) :
    0 < vtQETheta K0 c f η := by
  unfold vtQETheta ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage
  positivity

theorem tafel_30_from_vt_assumptions {kT K0 c f η ε : ℝ} (hk : 0 < kT) (hK : 0 < K0)
    (hc : 0 < c) (hf : 0 < f) (h : LowCoverageBound (vtQETheta K0 c f η) ε) :
    |apparentAlpha f (vtQECurrent kT K0 c f) η - 2| ≤ 2 * ε := by
  rw [apparentAlpha_vtQECurrent hc η hk hK hf, abs_le]
  unfold LowCoverageBound at h
  have := qeTheta_pos (f := f) (η := η) hK hc
  constructor <;> linarith

/-- Finite turnover: the QE coverage and the turnover/exchange ratio have separate budgets. -/
theorem tafel_30_from_vt_coupled_assumptions (p : VTParams) {c η ε τ : ℝ} (hc : 0 < c)
    (hcov : LowCoverageBound (vtQETheta (p.k1p0 / p.k1m0) c p.f η) ε)
    (hslow : 4 * p.kT / (c * vtK1p p η + vtK1m p η) ≤ τ) :
    |apparentAlpha p.f (vtSteadyCurrent p c) η - 2| ≤ 2 * (ε + τ) := by
  let a := c * vtK1p p η
  let b := vtK1m p η
  let θ := vtSteadyTheta p c η
  have ha : 0 < a := mul_pos hc (bvForward_pos p.k1p0_pos _ _ _)
  have hb : 0 < b := bvReverse_pos p.k1m0_pos _ _ _
  have hd := add_pos ha hb
  have ht : θ ∈ Set.Ioo 0 1 := vtSteadyTheta_mem_Ioo p hc η
  have he : a * (1 - θ) - b * θ - 2 * p.kT * θ ^ 2 = 0 := vtSteadyTheta_solves_balance p hc η
  have hq : a / (a + b) = vtQETheta (p.k1p0 / p.k1m0) c p.f η := by
    apply vtQETheta_eq_of_site_balance
    change a * (1 - a / (a + b)) = b * (a / (a + b))
    field_simp
    ring
  have hε := (div_le_iff₀ hd).mp (hq.le.trans hcov)
  have hτ := (div_le_iff₀ hd).mp hslow
  have htotal : 0 ≤ ε + τ :=
    add_nonneg ((div_pos ha hd).le.trans (hq.le.trans hcov))
      ((div_pos (mul_pos (by norm_num) p.kT_pos) hd).le.trans hslow)
  have hkt := mul_pos p.kT_pos ht.1
  have hden : 0 < 4 * p.kT * θ + a + b := by linarith
  have hα : apparentAlpha p.f (vtSteadyCurrent p c) η =
      2 * (b + 2 * p.β1 * p.kT * θ) / (4 * p.kT * θ + a + b) := by
    rw [apparentAlpha_vtSteadyCurrent p hc η]
    change 2 * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * b * θ) /
      (θ * (4 * p.kT * θ + a + b)) = _
    rw [← div_div]
    congr 1
    apply (div_eq_iff ht.1.ne').2
    dsimp only [a] at he
    linear_combination 2 * p.β1 * he
  rw [hα, div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
  have hsmall := mul_nonneg p.kT_pos.le (sub_nonneg.mpr ht.2.le)
  have hlo := mul_nonneg p.β1_pos.le hkt.le
  have hhi := mul_nonneg (sub_nonneg.mpr p.β1_lt_one.le) hkt.le
  have hrest := mul_nonneg htotal hkt.le
  constructor <;> linarith

/-- The reverse correction decreases across a positive-potential interval. -/
private theorem reverse_budget_on_window {n f η₁ η ε : ℝ} (hn : 0 < n) (hf : 0 < f)
    (hη₁ : 0 < η₁) (hl : η₁ ≤ η)
    (hbudget : n * Real.exp (-n * f * η₁) / (1 - Real.exp (-n * f * η₁)) < ε) :
    0 < n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) ∧
      n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) < ε := by
  have hs : -n * f < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hn) hf
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl hs.le)
  have hd := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hs hη₁))
  refine ⟨reverse_correction_pos hn hf (hη₁.trans_le hl), lt_of_le_of_lt ?_ hbudget⟩
  exact div_le_div₀ (mul_pos hn (Real.exp_pos _)).le (mul_le_mul_of_nonneg_left he hn.le)
    hd (sub_le_sub_left he 1)

/-- A single rate scale controls both symmetric-barrier witness families. -/
private theorem exists_window_scale {f η₁ η₂ ε : ℝ} (hf : 0 < f) (hη₁ : 0 < η₁) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ η ∈ Set.Icc η₁ η₂,
      1 ≤ Real.exp (1 / 2 * f * η) ∧ Real.exp (-(1 / 2) * f * η) ≤ 1 ∧
      2 * (t * Real.exp (1 / 2 * f * η)) + t < ε * Real.exp (-(1 / 2) * f * η) := by
  let E := Real.exp (1 / 2 * f * η₂)
  let B := Real.exp (-(1 / 2) * f * η₂)
  have hE : 0 < E := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hd : 0 < 2 * E + 1 := by positivity
  let t := min 1 (ε * B / (2 * (2 * E + 1)))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  refine ⟨t, ht, min_le_left .., fun η hη => ?_⟩
  have hs : 0 < 1 / 2 * f := by positivity
  have hs' : -(1 / 2) * f < 0 := by linarith
  have hηpos := hη₁.trans_le hη.1
  have hu : Real.exp (1 / 2 * f * η) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη.2 hs.le)
  have hl : B ≤ Real.exp (-(1 / 2) * f * η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hη.2 hs'.le)
  refine ⟨Real.one_le_exp_iff.mpr (mul_pos hs hηpos).le,
    Real.exp_le_one_iff.mpr (mul_neg_of_neg_of_pos hs' hηpos).le, ?_⟩
  have ht' := (le_div_iff₀ (show 0 < 2 * (2 * E + 1) by positivity)).mp
    (show t ≤ ε * B / (2 * (2 * E + 1)) from min_le_right ..)
  linarith only [ht', mul_le_mul_of_nonneg_left hu ht.le, mul_le_mul_of_nonneg_left hl hε.le,
    mul_pos hε hB]

private theorem window_error {w d target correction εr εk : ℝ}
    (hd : 0 < d) (hgap : 0 ≤ target * d - w) (hsmall : target * d - w < εk * d)
    (hr : 0 < correction) (hr' : correction < εr) :
    |w / d + correction - target| < εr + εk := by
  have h₁ : w / d ≤ target := (div_le_iff₀ hd).2 (by linarith)
  have h₂ : target - εk < w / d := (lt_div_iff₀ hd).2 (by linarith)
  rw [abs_lt]
  constructor <;> linarith

theorem consistent_window_ec_60 {f cEq η₁ η₂ εr εk : ℝ} (hf : 0 < f) (hc : 0 < cEq)
    (hη₁ : 0 < η₁) (_hη₂ : η₁ < η₂) (_hr : 0 < εr) (hk : 0 < εk)
    (hbudget : Real.exp (-f * η₁) / (1 - Real.exp (-f * η₁)) < εr) :
    ∃ p : ECParams, p.f = f ∧ p.ThermodynamicallyConsistent cEq ∧ ∀ η ∈ Set.Icc η₁ η₂,
      Real.exp (-f * η) / (1 - Real.exp (-f * η)) < εr ∧ ecSteadyTheta p cEq η < εk ∧
      |apparentAlpha f (ecSteadyCurrent p cEq) η - 1| < εr + εk := by
  obtain ⟨t, ht, ht₁, hwindow⟩ := exists_window_scale (η₂ := η₂) hf hη₁ hk
  let p : ECParams := ⟨t / cEq, 1, t, t * t, 1 / 2, f, div_pos ht hc, zero_lt_one, ht,
    mul_pos ht ht, by norm_num, by norm_num, hf⟩
  have hbal : p.ThermodynamicallyConsistent cEq := ⟨hc, by
    change cEq * (t / cEq) * t = 1 * (t * t)
    field_simp⟩
  refine ⟨p, rfl, hbal, fun η hη => ?_⟩
  have hr' := reverse_budget_on_window (n := 1) zero_lt_one hf hη₁ hη.1 (by simpa using hbudget)
  simp only [neg_one_mul, one_mul] at hr'
  obtain ⟨hE, _, hsmall⟩ := hwindow η hη
  let a := t * Real.exp (1 / 2 * f * η)
  let b := Real.exp (-(1 / 2) * f * η)
  have ha : 0 < a := mul_pos ht (Real.exp_pos _)
  have hb : 0 < b := Real.exp_pos _
  have hat : t ≤ a := le_mul_of_one_le_right ht.le hE
  have hatt : t * t ≤ t := mul_le_of_le_one_right ht.le ht₁
  have hA : cEq * ecK1p p η = a := by
    change cEq * (t / cEq * Real.exp (1 / 2 * f * η)) = _
    dsimp only [a]
    field_simp
  have hB : ecK1m p η = b := by
    change 1 * Real.exp (-(1 - 1 / 2) * f * η) = _
    norm_num [b]
  change 2 * a + t < εk * b at hsmall
  have hd : 0 < a + b + t + t * t := by positivity
  have hkin : 2 * a + t < εk * (a + b + t + t * t) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_left (by linarith [mul_pos ht ht]) hk.le)
  refine ⟨hr'.2, ?_, ?_⟩
  · rw [ecSteadyTheta, hA, hB]
    apply (div_lt_iff₀ hd).2
    change a + t * t < _
    linarith
  · change |apparentAlpha p.f _ η - 1| < _
    rw [apparentAlpha_ecSteadyCurrent_of_consistent p hbal (hη₁.trans_le hη.1), hA, hB]
    apply window_error hd _ _ hr'.1 hr'.2
    · change 0 ≤ 1 * (a + b + t + t * t) - (b + (t + t * t) * (1 / 2))
      linarith [mul_pos ht ht]
    · change 1 * (a + b + t + t * t) - (b + (t + t * t) * (1 / 2)) < _
      linarith

theorem consistent_window_vh_40 {f cEq η₁ η₂ εr εk : ℝ} (hf : 0 < f) (hc : 0 < cEq)
    (hη₁ : 0 < η₁) (_hη₂ : η₁ < η₂) (_hr : 0 < εr) (hk : 0 < εk)
    (hbudget : 2 * Real.exp (-2 * f * η₁) / (1 - Real.exp (-2 * f * η₁)) < εr) :
    ∃ p : VHParams, p.f = f ∧ p.β2 = 1 / 2 ∧ p.ThermodynamicallyConsistent cEq ∧
      ∀ η ∈ Set.Icc η₁ η₂,
        2 * Real.exp (-2 * f * η) / (1 - Real.exp (-2 * f * η)) < εr ∧
        vhSteadyTheta p cEq η < εk ∧
        |apparentAlpha f (vhSteadyCurrent p cEq) η - 3 / 2| < εr + εk := by
  obtain ⟨t, ht, ht₁, hwindow⟩ := exists_window_scale (η₂ := η₂) hf hη₁ hk
  let p : VHParams := ⟨t / cEq, 1, t / cEq, t * t, 1 / 2, 1 / 2, f, div_pos ht hc,
    zero_lt_one, div_pos ht hc, mul_pos ht ht, by norm_num, by norm_num, by norm_num, by norm_num, hf⟩
  have hbal : p.ThermodynamicallyConsistent cEq := ⟨hc, by
    change cEq ^ 2 * (t / cEq) * (t / cEq) = 1 * (t * t)
    field_simp⟩
  refine ⟨p, rfl, rfl, hbal, fun η hη => ?_⟩
  have hr' := reverse_budget_on_window (by norm_num : (0 : ℝ) < 2) hf hη₁ hη.1 hbudget
  obtain ⟨_, hB₁, hsmall⟩ := hwindow η hη
  let a := t * Real.exp (1 / 2 * f * η)
  let b := Real.exp (-(1 / 2) * f * η)
  let r := t * t * b
  have ha : 0 < a := mul_pos ht (Real.exp_pos _)
  have hb : 0 < b := Real.exp_pos _
  have hrpos : 0 < r := mul_pos (mul_pos ht ht) hb
  have hrt : r ≤ t := (mul_le_of_le_one_right (mul_pos ht ht).le hB₁).trans
    (mul_le_of_le_one_right ht.le ht₁)
  have hA : cEq * vhK1p p η = a := by
    change cEq * (t / cEq * Real.exp (1 / 2 * f * η)) = _
    dsimp only [a]
    field_simp
  have hC : cEq * vhK2p p η = a := hA
  have hB : vhK1m p η = b := by
    change 1 * Real.exp (-(1 - 1 / 2) * f * η) = _
    norm_num [b]
  have hR : vhK2m p η = r := by
    change t * t * Real.exp (-(1 - 1 / 2) * f * η) = _
    norm_num [r, b]
  change 2 * a + t < εk * b at hsmall
  have hd : 0 < a + b + a + r := by positivity
  have hkin : 2 * a + t < εk * (a + b + a + r) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_left (by linarith) hk.le)
  refine ⟨hr'.2, ?_, ?_⟩
  · simp only [vhSteadyTheta, hA, hB, hC, hR]
    apply (div_lt_iff₀ hd).2
    linarith
  · change |apparentAlpha p.f _ η - 3 / 2| < _
    rw [apparentAlpha_vhSteadyCurrent_of_consistent p hbal (hη₁.trans_le hη.1)]
    simp only [hA, hB, hC, hR]
    apply window_error hd _ _ hr'.1 hr'.2
    · change 0 ≤ 3 / 2 * (a + b + a + r) -
        (a * (1 / 2) + b * (1 + 1 / 2) + a * (1 / 2) + r * (1 + 1 / 2))
      linarith
    · change 3 / 2 * (a + b + a + r) -
        (a * (1 / 2) + b * (1 + 1 / 2) + a * (1 / 2) + r * (1 + 1 / 2)) < _
      linarith

/-- At equal barriers the irreversible model's two forward/reverse rate ratios
vanish as the potential tends to minus infinity. -/
private theorem vh_equal_barriers_low_limit (p : VHParams) {c β : ℝ} (hc : 0 < c)
    (h₁ : p.β1 = β) (h₂ : p.β2 = β) :
    Tendsto (apparentAlpha p.f (vhIrrev2Current p c)) atBot (𝓝 (1 + β)) := by
  have he : Tendsto (fun η : ℝ => Real.exp (p.f * η)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos p.f_pos).mpr tendsto_id)
  let r₁ := fun η => c * ((p.k1p0 / p.k1m0) * Real.exp (p.f * η))
  let r₂ := fun η => c * ((p.k2p0 / p.k1m0) * Real.exp (p.f * η))
  have hr₁ : Tendsto r₁ atBot (𝓝 0) := by
    simpa only [mul_zero] using (he.const_mul (p.k1p0 / p.k1m0)).const_mul c
  have hr₂ : Tendsto r₂ atBot (𝓝 0) := by
    simpa only [mul_zero] using (he.const_mul (p.k2p0 / p.k1m0)).const_mul c
  have hd : Tendsto (fun η => r₁ η + 1 + r₂ η) atBot (𝓝 1) := by
    simpa only [zero_add, add_zero] using (hr₁.add_const 1).add hr₂
  have hlim := (hd.inv₀ one_ne_zero).add_const β
  simp only [inv_one] at hlim
  apply hlim.congr
  intro η
  have hA : r₁ η = c * (vhK1p p η / vhK1m p η) := by
    rw [vhK1p, vhK1m, bv_ratio]
  have hC : r₂ η = c * (vhK2p p η / vhK1m p η) := by
    rw [vhK2p, vhK1m, h₁, h₂, bv_ratio]
  have hb := vhK1m_pos p η
  have hD := vhDen_pos (η := η) p hc
  unfold vhDen at hD
  change (r₁ η + 1 + r₂ η)⁻¹ + β = _
  rw [hA, hC, apparentAlpha_vhIrrev2Current p hc η]
  dsimp only
  rw [h₁, h₂]
  field_simp
  ring

theorem drop_symmetricBarrier_shifts_singleStep_and_vh_limit {k0 f β η : ℝ} (hk : 0 < k0)
    (hf : 0 < f) (hβ : ¬ SymmetricBarrier β) :
    apparentAlpha f (bvForward k0 β f) η ≠ 1 / 2 ∧
      ∀ (p : VHParams) (c : ℝ), 0 < c → p.β1 = β → p.β2 = β →
        Tendsto (apparentAlpha p.f (vhIrrev2Current p c)) atTop (𝓝 β) ∧
        β ≠ 1 / 2 ∧ Tendsto (apparentAlpha p.f (vhIrrev2Current p c)) atBot (𝓝 (1 + β)) ∧
        1 + β ≠ 3 / 2 := by
  refine ⟨by rwa [apparentAlpha_bvForward hk hf β], fun p c hc h₁ h₂ => ?_⟩
  refine ⟨?_, hβ, vh_equal_barriers_low_limit p hc h₁ h₂, fun h => hβ (by
    unfold SymmetricBarrier
    linarith)⟩
  simpa only [h₁, h₂, min_self] using apparentAlpha_vhIrrev2Current_tendsto_atTop p hc

theorem drop_lowCoverage_bends_vt_qe {kT K0 c f η : ℝ} (hk : 0 < kT) (hK : 0 < K0)
    (hc : 0 < c) (hf : 0 < f) :
    apparentAlpha f (vtQECurrent kT K0 c f) η < 2 ∧
      2 - apparentAlpha f (vtQECurrent kT K0 c f) η = 2 * vtQETheta K0 c f η := by
  rw [apparentAlpha_vtQECurrent hc η hk hK hf]
  exact ⟨by linarith [qeTheta_pos (f := f) (η := η) hK hc], by ring⟩

theorem drop_quasiEquilibrium_vh_gap (p : VHParams) {c η : ℝ} (hc : 0 < c) :
    1 + p.β2 - apparentAlpha p.f (vhIrrev2Current p c) η =
      (c * vhK1p p η * 1 + c * vhK2p p η * (1 + p.β2 - p.β1)) /
        (c * vhK1p p η + vhK1m p η + c * vhK2p p η) ∧
    0 < 1 + p.β2 - apparentAlpha p.f (vhIrrev2Current p c) η := by
  have hd := vhDen_pos (η := η) p hc
  have hgap : 0 < 1 + p.β2 - p.β1 := by linarith [p.β1_lt_one, p.β2_pos]
  constructor
  · rw [apparentAlpha_vhIrrev2Current p hc η, sub_div' hd.ne']
    congr 1
    dsimp only [vhDen]
    ring
  · rw [apparentAlpha_vhIrrev2Current p hc η, sub_div' hd.ne']
    apply div_pos _ hd
    dsimp only [vhDen]
    linarith only [mul_pos hc (vhK1p_pos p η), mul_pos (mul_pos hc (vhK2p_pos p η)) hgap]

/-- Compares the VT current at its actual coverage with the ideal VT value at
the very same coverage. Equality occurs exactly at the crossover. -/
theorem drop_idealLangmuir_matched_coverage_vt (p : FrumkinParams) {c η kT : ℝ}
    (hk : 0 < kT) (hg : 0 < p.g) :
    let θ := frumkinTheta p c η
    let α := apparentAlpha p.f (frumkinVTCurrent p kT c) η
    (α < 2 * (1 - θ) ↔ θ < 1 - p.γ) ∧ (α > 2 * (1 - θ) ↔ θ > 1 - p.γ) ∧
      (α = 2 * (1 - θ) ↔ θ = 1 - p.γ) := by
  let θ := frumkinTheta p c η
  have ht := (frumkinTheta_spec p c η).1
  have hm : 0 < p.g * θ * (1 - θ) := mul_pos (mul_pos hg ht.1) (sub_pos.mpr ht.2)
  have hd : 0 < 1 + p.g * θ * (1 - θ) := by linarith
  have hfactor : 0 < 2 * (p.g * θ * (1 - θ)) / (1 + p.g * θ * (1 - θ)) := by positivity
  let α := apparentAlpha p.f (frumkinVTCurrent p kT c) η
  have hdiff : α - 2 * (1 - θ) =
      (2 * (p.g * θ * (1 - θ)) / (1 + p.g * θ * (1 - θ))) * (θ - (1 - p.γ)) := by
    dsimp only [α]
    rw [apparentAlpha_frumkinVTCurrent p c η hk]
    change (2 * (1 - θ) + 2 * p.γ * p.g * θ * (1 - θ)) / (1 + p.g * θ * (1 - θ)) -
      2 * (1 - θ) = _
    rw [div_sub' hd.ne', div_mul_eq_mul_div]
    congr 1
    ring
  refine ⟨sub_neg.symm.trans ?_, sub_pos.symm.trans ?_, sub_eq_zero.symm.trans ?_⟩
  · rw [hdiff]
    simp [mul_neg_iff, hfactor, hfactor.not_gt]
    rfl
  · rw [hdiff, mul_pos_iff_of_pos_left hfactor, sub_pos]
  · rw [hdiff, mul_eq_zero, or_iff_right hfactor.ne', sub_eq_zero]

theorem drop_irreversibleRDS_inflates_alpha {jPlus : ℝ → ℝ} {jp' n f η : ℝ}
    (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) (hp : 0 < jPlus η) (hd : HasDerivAt jPlus jp' η) :
    let j := fun x => jPlus x * (1 - Real.exp (-n * f * x))
    apparentAlpha f j η - apparentAlpha f jPlus η =
      n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) ∧
    apparentAlpha f jPlus η < apparentAlpha f j η := by
  dsimp only
  rw [apparentAlpha_reverse_correction hn hf hη hp hd (fun _ => rfl)]
  exact ⟨by ring, lt_add_of_pos_right _ (reverse_correction_pos hn hf hη)⟩

theorem drop_noMassTransport_deflates_alpha {jk : ℝ → ℝ} {jk' jL f η : ℝ}
    (hd : HasDerivAt jk jk' η) (hk : 0 < jk η) (hL : 0 < jL) (ha : 0 < apparentAlpha f jk η) :
    apparentAlpha f (kouteckyLevichCurrent jk jL) η < apparentAlpha f jk η ∧
    apparentAlpha f (kouteckyLevichCurrent jk jL) η / apparentAlpha f jk η =
      1 - kouteckyLevichCurrent jk jL η / jL := by
  refine ⟨apparentAlpha_kouteckyLevich_lt hd hk hL ha, (div_eq_iff ha.ne').2 ?_⟩
  exact apparentAlpha_kouteckyLevich hd hk hL

theorem idealLangmuir_reduces_frumkin_to_langmuir (p : FrumkinParams) {c : ℝ} (η : ℝ)
    (hc : 0 < c) (h : IdealLangmuir p.g) :
    frumkinTheta p c η = vtQETheta p.K0 c p.f η :=
  frumkinTheta_eq_langmuir_of_g_zero p c η hc h

theorem nonideal_repulsive_vt_matches_ideal_iff (p : FrumkinParams) {c η kT : ℝ}
    (hk : 0 < kT) (hg : 0 ≤ p.g) (h : ¬ IdealLangmuir p.g) :
    apparentAlpha p.f (frumkinVTCurrent p kT c) η = 2 * (1 - frumkinTheta p c η) ↔
      frumkinTheta p c η = 1 - p.γ :=
  (drop_idealLangmuir_matched_coverage_vt p hk (lt_of_le_of_ne hg (Ne.symm h))).2.2

theorem backReaction_error_le_of_negligible {jPlus : ℝ → ℝ} {jp' n f η ε : ℝ}
    (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) (hp : 0 < jPlus η) (hd : HasDerivAt jPlus jp' η)
    (hε : 0 < ε) (h : NegligibleBackReaction n f η ε) :
    apparentAlpha f (fun x => jPlus x * (1 - Real.exp (-n * f * x))) η -
      apparentAlpha f jPlus η ≤ ε := by
  rw [(drop_irreversibleRDS_inflates_alpha hn hf hη hp hd).1]
  exact reverse_correction_le_of_exp_le hn hf hη hε h

theorem kouteckyLevich_relative_drop_of_smallMassTransport {jk : ℝ → ℝ} {jk' jL f η ε : ℝ}
    (hd : HasDerivAt jk jk' η) (hk : 0 < jk η) (hL : 0 < jL) (ha : 0 < apparentAlpha f jk η)
    (h : SmallMassTransportFraction (jk η) jL ε) :
    1 - apparentAlpha f (kouteckyLevichCurrent jk jL) η / apparentAlpha f jk η ≤ ε := by
  rw [apparentAlpha_kouteckyLevich_eq_ratio hd hk hL, mul_div_cancel_right₀ _ ha.ne',
    sub_div' (add_pos hk hL).ne']
  simpa [SmallMassTransportFraction] using h

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.AssumptionLedger
