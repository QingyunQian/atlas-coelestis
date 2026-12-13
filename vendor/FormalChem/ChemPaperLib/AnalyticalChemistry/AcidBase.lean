import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monoprotic acid titration

Concentrations represent activities in an ideal dilute solution on a fixed standard
concentration scale. The analytical acid concentration is held constant as pH varies
(no titrant dilution). The full charge balance includes free hydrogen and hydroxide
ions at positive water ion product. The acid-pair model isolates proton binding by
the acid and its conjugate base, as used when both free-ion concentrations are small
compared with the analytical concentration.
-/

namespace ChemPaperLib.AnalyticalChemistry.AcidBase

noncomputable section

/-- Common parameter domain of the two models. The aqueous model also assumes positive `Kw`. -/
structure ModelAssumptions (Ka Ca : ℝ) : Prop where
  ka_pos : 0 < Ka
  ca_pos : 0 < Ca

def pH (h : ℝ) : ℝ := -Real.logb 10 h
def pKa (Ka : ℝ) : ℝ := -Real.logb 10 Ka
def hOfPH (p : ℝ) : ℝ := (10 : ℝ) ^ (-p)

def alpha1 (Ka h : ℝ) : ℝ := Ka / (h + Ka)
def alpha0 (Ka h : ℝ) : ℝ := h / (h + Ka)

/-- Analytical strong-base concentration determined by aqueous electroneutrality. -/
def cbExactOfH (Ka Kw Ca h : ℝ) : ℝ := Kw / h - h + Ca * alpha1 Ka h

abbrev cbExact := cbExactOfH

def cbExactOfPH (Ka Kw Ca p : ℝ) : ℝ := cbExactOfH Ka Kw Ca (hOfPH p)

def vanSlykeFull (Ka Kw Ca h : ℝ) : ℝ :=
  Real.log 10 * (h + Kw / h + Ca * Ka * h / (h + Ka) ^ 2)

def cbAcidPairOfPH (Ka Ca p : ℝ) : ℝ := Ca * alpha1 Ka (hOfPH p)

def vanSlykeAcidPair (Ka Ca h : ℝ) : ℝ :=
  Real.log 10 * (Ca * Ka * h / (h + Ka) ^ 2)

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

theorem hOfPH_pos (p : ℝ) : 0 < hOfPH p := Real.rpow_pos_of_pos (by norm_num) _

theorem pH_hOfPH (p : ℝ) : pH (hOfPH p) = p := by
  simp [pH, hOfPH, Real.logb_rpow (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1)]

theorem hOfPH_pH {h : ℝ} (hh : 0 < h) : hOfPH (pH h) = h := by
  simpa [hOfPH, pH] using Real.rpow_logb (b := 10) (by norm_num) (by norm_num) hh

theorem hasDerivAt_hOfPH (p : ℝ) : HasDerivAt hOfPH (-Real.log 10 * hOfPH p) p := by
  unfold hOfPH
  simpa using (hasDerivAt_id p).neg.const_rpow (by norm_num : (0 : ℝ) < 10)

theorem cbExactOfH_iff_chargeBalance (Ka Kw Ca h Cb : ℝ) :
    Cb = cbExactOfH Ka Kw Ca h ↔ h + Cb = Kw / h + Ca * alpha1 Ka h := by
  unfold cbExactOfH
  constructor <;> intro heq <;> linarith

theorem henderson_hasselbalch {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka + Real.logb 10 (alpha1 Ka h / (1 - alpha1 Ka h)) := by
  have hsum := (add_pos hh hKa).ne'
  have hfrac : 1 - alpha1 Ka h = h / (h + Ka) := by
    unfold alpha1
    field_simp
    ring
  rw [hfrac, alpha1, div_div_div_cancel_right₀ hsum, Real.logb_div hKa.ne' hh.ne']
  unfold pH pKa
  ring

theorem hendersonHasselbalch {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka + Real.logb 10 (alpha1 Ka h / (1 - alpha1 Ka h)) :=
  henderson_hasselbalch hKa hh

theorem hasDerivAt_cbAcidPairOfPH {Ka : ℝ} (hKa : 0 < Ka) (Ca p : ℝ) :
    HasDerivAt (cbAcidPairOfPH Ka Ca) (vanSlykeAcidPair Ka Ca (hOfPH p)) p := by
  have hsum := (add_pos (hOfPH_pos p) hKa).ne'
  have hd := (hasDerivAt_const p Ka).div ((hasDerivAt_hOfPH p).add_const Ka) hsum
  apply (hd.const_mul Ca).congr_deriv
  unfold vanSlykeAcidPair
  ring

theorem hasDerivAt_cbExactOfPH {Ka : ℝ} (hKa : 0 < Ka) (Kw Ca p : ℝ) :
    HasDerivAt (cbExactOfPH Ka Kw Ca) (vanSlykeFull Ka Kw Ca (hOfPH p)) p := by
  have hd := hasDerivAt_hOfPH p
  have hh := (hOfPH_pos p).ne'
  have hw := (hasDerivAt_const p Kw).div hd hh
  apply ((hw.sub hd).add (hasDerivAt_cbAcidPairOfPH hKa Ca p)).congr_deriv
  unfold vanSlykeFull vanSlykeAcidPair
  field_simp [hh]
  ring

theorem vanSlykeFull_pos {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) (p : ℝ) : 0 < vanSlykeFull Ka Kw Ca (hOfPH p) := by
  have hh := hOfPH_pos p
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  apply mul_pos log_ten_pos
  positivity

theorem strictMono_cbExactOfPH {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : StrictMono (cbExactOfPH Ka Kw Ca) := by
  apply strictMono_of_deriv_pos
  intro p
  rw [(hasDerivAt_cbExactOfPH model.ka_pos Kw Ca p).deriv]
  exact vanSlykeFull_pos model hKw p

/-- At equal acid and conjugate base concentrations, the acid-pair slope vanishes.
The free ions retain the slope shown here, so the full capacity generally has
no stationary point at `h = Ka`. -/
theorem hasDerivAt_vanSlykeFull_at_Ka {Ka : ℝ} (hKa : 0 < Ka) (Kw Ca : ℝ) :
    HasDerivAt (vanSlykeFull Ka Kw Ca) (Real.log 10 * (1 - Kw / Ka ^ 2)) Ka := by
  have hid := hasDerivAt_id Ka
  have hw := (hasDerivAt_const Ka Kw).div hid hKa.ne'
  have hsum := (add_pos hKa hKa).ne'
  have hpair := (hid.const_mul (Ca * Ka)).div ((hid.add_const Ka).pow 2) (pow_ne_zero 2 hsum)
  apply (((hid.add hw).add hpair).const_mul (Real.log 10)).congr_deriv
  dsimp
  field_simp [hKa.ne', hsum]
  ring

/-- Unequal water and squared acid dissociation constants give a nonzero full-capacity slope. -/
theorem deriv_vanSlykeFull_at_Ka_ne_zero {Ka Kw : ℝ} (hKa : 0 < Ka) (Ca : ℝ)
    (hne : Ka ^ 2 ≠ Kw) : deriv (vanSlykeFull Ka Kw Ca) Ka ≠ 0 := by
  rw [(hasDerivAt_vanSlykeFull_at_Ka hKa Kw Ca).deriv]
  apply mul_ne_zero log_ten_pos.ne'
  intro heq
  apply hne
  have hratio := (sub_eq_zero.mp heq).symm
  simpa using ((div_eq_iff (pow_ne_zero 2 hKa.ne')).mp hratio).symm

open Filter
open scoped Topology

/-- Free hydrogen ions make the full capacity unbounded on the concentrated-acid side. -/
theorem tendsto_vanSlykeFull_atTop {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : Tendsto (vanSlykeFull Ka Kw Ca) atTop atTop := by
  apply Tendsto.const_mul_atTop log_ten_pos
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (div_pos hKw hh).le) (by positivity)

/-- Water autoionization makes the full capacity diverge as `h` decreases to zero. -/
theorem tendsto_vanSlykeFull_nhdsGT_zero {Ka Kw Ca : ℝ} (model : ModelAssumptions Ka Ca)
    (hKw : 0 < Kw) : Tendsto (vanSlykeFull Ka Kw Ca) (𝓝[>] 0) atTop := by
  apply Tendsto.const_mul_atTop log_ten_pos
  have hw : Tendsto (fun h : ℝ => Kw / h) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hKw
  refine tendsto_atTop_mono' _ ?_ hw
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hKa := model.ka_pos
  have hCa := model.ca_pos
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hh'.le) (by positivity)

private theorem capacity_gap {Ka Ca h : ℝ} (hsum : h + Ka ≠ 0) :
    (Real.log 10 / 4) * Ca - vanSlykeAcidPair Ka Ca h =
      (Real.log 10 / 4 * Ca) * (h - Ka) ^ 2 / (h + Ka) ^ 2 := by
  unfold vanSlykeAcidPair
  field_simp
  ring

theorem vanSlykeAcidPair_le_max {Ka Ca h : ℝ} (model : ModelAssumptions Ka Ca)
    (hh : 0 < h) : vanSlykeAcidPair Ka Ca h ≤ (Real.log 10 / 4) * Ca := by
  apply sub_nonneg.mp
  rw [capacity_gap (add_pos hh model.ka_pos).ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity [log_ten_pos]) model.ca_pos.le)
    (sq_nonneg _)) (sq_nonneg _)

theorem vanSlykeAcidPair_eq_max_iff {Ka Ca h : ℝ} (model : ModelAssumptions Ka Ca)
    (hh : 0 < h) : vanSlykeAcidPair Ka Ca h = (Real.log 10 / 4) * Ca ↔ h = Ka := by
  have hsum := (add_pos hh model.ka_pos).ne'
  have hscale : 0 < Real.log 10 / 4 * Ca := mul_pos (by positivity [log_ten_pos]) model.ca_pos
  rw [eq_comm, ← sub_eq_zero, capacity_gap hsum]
  simp [div_eq_zero_iff, hsum, hscale.ne', sub_eq_zero]

theorem pH_eq_pKa_iff {Ka h : ℝ} (hKa : 0 < Ka) (hh : 0 < h) :
    pH h = pKa Ka ↔ h = Ka := by
  change pH h = pH Ka ↔ _
  constructor
  · intro heq
    simpa only [hOfPH_pH hh, hOfPH_pH hKa] using congrArg hOfPH heq
  · rintro rfl
    rfl

end
end ChemPaperLib.AnalyticalChemistry.AcidBase
