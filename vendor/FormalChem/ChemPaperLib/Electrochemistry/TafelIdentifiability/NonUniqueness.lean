import ChemPaperLib.Electrochemistry.TafelIdentifiability.VHModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.ECModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.VTModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.FrumkinModel
import ChemPaperLib.Electrochemistry.TafelIdentifiability.MultistepModel

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.NonUniqueness

open Foundations VHModel ECModel VTModel FrumkinModel MultistepModel Filter
open ChemPaperLib.SurfaceAndCatalysis
open scoped Topology

noncomputable section

inductive MechanismClass
  | singleStepBVForward
  | volmerRDSLowCoverage
  | heyrovskyRDSHighCoverage
  | volmerHeyrovskyQELow
  | ecChemicalRDSQELow
  | volmerTafelQELow
  | volmerTafelIntermediateCoverage
  | temkinECIntermediate
  | temkinVTIntermediate
  | temkinVHIntermediate
  | twoState2ePreChemicalRDS
  | twoState2ePreElectrochemIntermediate
  | massTransportDistortedEC

/-- Mechanism labels are compared only inside this file, so the decision
procedure is deliberately `local` and never reaches importers. -/
local instance decidableEqMechanismClass : DecidableEq MechanismClass := by
  intro a b
  cases a <;> cases b <;> first
    | exact isTrue rfl
    | exact isFalse (fun h => nomatch h)

section Duality

variable (f M : ℝ) (hf : 0 < f) (hM : 1 < M)

def vhDualityVolmer : VHParams :=
  ⟨1, Real.sqrt M, M, Real.sqrt M, 1/2, 1/2, f, one_pos,
    Real.sqrt_pos.2 (by linarith), by linarith, Real.sqrt_pos.2 (by linarith),
    by norm_num, by norm_num, by norm_num, by norm_num, hf⟩

def vhDualityHeyrovskySat : VHParams :=
  { vhDualityVolmer f M hf hM with
    k1p0 := M, k2p0 := 1, k1p0_pos := by linarith, k2p0_pos := one_pos }

local notation "V" => vhDualityVolmer f M hf hM
local notation "H" => vhDualityHeyrovskySat f M hf hM

def vhDualityPair : VHParams × VHParams := (V, H)

theorem vhDualityVolmer_consistent : VHParams.ThermodynamicallyConsistent V 1 := by
  exact ⟨one_pos, by simp [vhDualityVolmer, Real.mul_self_sqrt (by linarith : 0 ≤ M)]⟩

theorem vhDualityHeyrovskySat_consistent : VHParams.ThermodynamicallyConsistent H 1 := by
  exact ⟨one_pos, by simp [vhDualityHeyrovskySat, vhDualityVolmer,
    Real.mul_self_sqrt (by linarith : 0 ≤ M)]⟩

theorem vhDuality_current_eq (c : ℝ) (hc : 0 < c) (η : ℝ) :
    vhSteadyCurrent V c η = vhSteadyCurrent H c η := by
  rw [vhSteadyCurrent_eq_closed_form V hc, vhSteadyCurrent_eq_closed_form H hc]
  change 2 * (c ^ 2 * vhK1p V η * vhK2p V η - _) / _ =
    2 * (c ^ 2 * vhK2p V η * vhK1p V η - vhK1m V η * vhK2m V η) /
      (c * vhK2p V η + vhK1m V η + c * vhK1p V η + vhK2m V η)
  ring

/-- Equality of the total Lean observable everywhere. Its log-current interpretation
requires positive current. -/
theorem vhDuality_apparentAlpha_eq (c : ℝ) (hc : 0 < c) (η : ℝ) :
    apparentAlpha f (vhSteadyCurrent V c) η = apparentAlpha f (vhSteadyCurrent H c) η :=
  apparentAlpha_eq_of_eq_fun (vhDuality_current_eq f M hf hM c hc)

theorem vhDuality_reactionOrder_eq (c : ℝ) (hc : 0 < c) (η : ℝ) :
    reactionOrder (vhSteadyCurrent V) c η = reactionOrder (vhSteadyCurrent H) c η := by
  have he : (fun x => vhSteadyCurrent V x η) =ᶠ[𝓝 c] (fun x => vhSteadyCurrent H x η) := by
    filter_upwards [lt_mem_nhds hc] with x hx using vhDuality_current_eq f M hf hM x hx η
  unfold reactionOrder
  rw [he.deriv_eq, vhDuality_current_eq f M hf hM c hc η]

-- Divide all four rates by their common forward exponential. The reverse
-- contribution becomes r = √M exp(-fη), identical in the two site balances.
private def reverseWeight (η : ℝ) := Real.sqrt M * Real.exp (-f * η)

private theorem dualCoverage (c : ℝ) (hc : 0 < c) (η : ℝ) :
    let r := reverseWeight f M η
    let d := c * (M + 1) + 2 * r
    vhSteadyTheta V c η = (c + r) / d ∧ vhSteadyTheta H c η = (M * c + r) / d := by
  let e := Real.exp (1 / 2 * f * η)
  let r := reverseWeight f M η
  have hm : 0 < M := by linarith
  have hr : 0 < r := mul_pos (Real.sqrt_pos.2 hm) (Real.exp_pos _)
  have hd : 0 < c * (M + 1) + 2 * r := by positivity
  have he : 0 < e := Real.exp_pos _
  have hrev : vhK1m V η = r * e := by
    dsimp [vhK1m, vhDualityVolmer, bvReverse, r, reverseWeight, e]
    rw [mul_assoc (Real.sqrt M), ← Real.exp_add]
    congr 2
    ring
  have h1 : vhK1p V η = e := one_mul _
  have h2 : vhK2p V η = M * e := rfl
  change (c * vhK1p V η + vhK1m V η) / (c * vhK1p V η + vhK1m V η +
      c * vhK2p V η + vhK1m V η) = (c + r) / _ ∧
    (c * vhK2p V η + vhK1m V η) / (c * vhK2p V η + vhK1m V η +
      c * vhK1p V η + vhK1m V η) = (M * c + r) / _
  rw [hrev, h1, h2]
  change _ = (c + r) / (c * (M + 1) + 2 * r) ∧
    _ = (M * c + r) / (c * (M + 1) + 2 * r)
  constructor <;> apply (div_eq_div_iff (by positivity) hd.ne').2 <;> ring

theorem vhDuality_theta_sum_one (c : ℝ) (hc : 0 < c) (η : ℝ) :
    vhSteadyTheta V c η + vhSteadyTheta H c η = 1 := by
  obtain ⟨hv, hh⟩ := dualCoverage f M hf hM c hc η
  rw [hv, hh, ← add_div]
  have hr : 0 ≤ reverseWeight f M η := by unfold reverseWeight; positivity
  apply (div_eq_iff (by positivity)).2
  ring

theorem vhDuality_theta_strict_separation (c : ℝ) (hc : 0 < c) (η : ℝ) :
    vhSteadyTheta V c η < 1 / 2 ∧ 1 / 2 < vhSteadyTheta H c η := by
  have hsum := vhDuality_theta_sum_one f M hf hM c hc η
  obtain ⟨hv, hh⟩ := dualCoverage f M hf hM c hc η
  have hr : 0 ≤ reverseWeight f M η := by unfold reverseWeight; positivity
  have hlt : vhSteadyTheta V c η < vhSteadyTheta H c η := by
    rw [hv, hh]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith only [mul_lt_mul_of_pos_right hM hc]
  constructor <;> linarith

theorem vhDuality_highEta_limits :
    Tendsto (vhSteadyTheta V 1) atTop (𝓝 (1 / (M + 1))) ∧
    Tendsto (vhSteadyTheta H 1) atTop (𝓝 (M / (M + 1))) ∧
    Tendsto (apparentAlpha f (vhSteadyCurrent V 1)) atTop (𝓝 (1/2)) ∧
    Tendsto (apparentAlpha f (vhSteadyCurrent H 1)) atTop (𝓝 (1/2)) := by
  have hr : Tendsto (reverseWeight f M) atTop (𝓝 0) := by
    have hx : Tendsto (fun η : ℝ => Real.exp (-f * η)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hf))
    change Tendsto (fun η : ℝ => Real.sqrt M * Real.exp (-f * η)) atTop (𝓝 0)
    simpa only [mul_zero] using hx.const_mul (Real.sqrt M)
  have hd := (hr.const_mul 2).const_add (M + 1)
  have hn : M + 1 + 2 * 0 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Tendsto.congr (fun η => ?_) (by simpa using ((hr.const_add 1).div hd hn))
    simpa using (dualCoverage f M hf hM 1 one_pos η).1.symm
  · apply Tendsto.congr (fun η => ?_) (by simpa using ((hr.const_add M).div hd hn))
    simpa using (dualCoverage f M hf hM 1 one_pos η).2.symm
  · simpa [vhDualityVolmer] using
      apparentAlpha_vhSteadyCurrent_tendsto_atTop V (vhDualityVolmer_consistent f M hf hM)
  · simpa [vhDualityHeyrovskySat, vhDualityVolmer] using
      apparentAlpha_vhSteadyCurrent_tendsto_atTop H (vhDualityHeyrovskySat_consistent f M hf hM)

end Duality

/-- A positive current and its exact logarithmic response at a finite point. -/
def AtAlpha (f : ℝ) (j : ℝ → ℝ) (η α : ℝ) : Prop :=
  0 < j η ∧ apparentAlpha f j η = α

section FinitePoints

variable {f : ℝ} (hf : 0 < f)

def temkinParams : FrumkinParams :=
  ⟨1, 10, 1/2, f, one_pos, by norm_num, by constructor <;> norm_num, hf⟩

/-- At unit concentration and zero potential the three denominator weights
are 1, s and 1, respectively. -/
def ecCollisionParams (s : ℝ) (hs : 0 < s) : ECParams :=
  ⟨1, s, 1, 1, 1/2, f, one_pos, hs, one_pos, one_pos, by norm_num, by norm_num, hf⟩

def vhCollisionParams : VHParams :=
  ⟨1, 6, 1, 1, 3/4, 3/4, f, one_pos, by norm_num, one_pos, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, hf⟩

/-- Two pre-equilibrated electrons, one terminal adsorbate, and either
a chemical (nr = 0) or electrochemical (nr = 1) rate-determining step. -/
def twoStateCollisionParams (K : ℝ) (hK : 0 < K) (nr : ℕ) (hn : nr ≤ 1) :
    TwoStateMultistepQEParams :=
  ⟨K, 1, 1/2, f, 2, 1, 0, nr, 1, hK, one_pos, by norm_num, by norm_num, hf, hn,
    by decide, by omega⟩

/-- Set the forward and reverse E-step rates to 1 and 4 at the Temkin
half-coverage potential 5/f. -/
def ecTransportParams : ECParams :=
  { ecCollisionParams hf 4 (by norm_num) with
    k1p0 := Real.exp (-(5/2)), k1m0 := 4 * Real.exp (5/2),
    k1p0_pos := Real.exp_pos _, k1m0_pos := by positivity }

private theorem ecTransportRates :
    ecK1p (ecTransportParams hf) (5/f) = 1 ∧ ecK1m (ecTransportParams hf) (5/f) = 4 := by
  have he : 1/2 * f * (5/f) = 5/2 := by field_simp
  have hr : -(1 - 1/2) * f * (5/f) = -(5/2) := by field_simp; ring
  constructor
  · change Real.exp (-(5/2)) * Real.exp (1/2 * f * (5/f)) = 1
    rw [he, ← Real.exp_add]; norm_num
  · change 4 * Real.exp (5/2) * Real.exp (-(1 - 1/2) * f * (5/f)) = 4
    rw [hr, mul_assoc, ← Real.exp_add]; norm_num

def ecLimitingCurrent : ℝ :=
  let jk := ecIrrev2Current (ecTransportParams hf) 1
  jk (5/f) / (2 * apparentAlpha f jk (5/f) - 1)

private theorem ecAlphaAtZero (s : ℝ) (hs : 0 < s) :
    apparentAlpha f (ecIrrev2Current (ecCollisionParams hf s hs) 1) 0 =
      (s + 1/2) / (1 + s + 1) := by
  simpa [ecK1p, ecK1m, ecCollisionParams, bvForward, bvReverse] using
    apparentAlpha_ecIrrev2Current (ecCollisionParams hf s hs) one_pos 0

include hf in
private theorem vtPoint (K : ℝ) (hK : 0 < K) :
    AtAlpha f (vtQECurrent 1 K 1 f) 0 (2 * (1 - K / (1 + K))) := by
  have ht : vtQETheta K 1 f 0 = K / (1 + K) := by
    simp [vtQETheta, LangmuirIsotherm.coverage]
  constructor
  · dsimp only [vtQECurrent]
    rw [ht]
    positivity
  · rw [apparentAlpha_vtQECurrent one_pos 0 one_pos hK hf, ht]

private theorem twoStatePoint (K : ℝ) (hK : 0 < K) (nr : ℕ) (hn : nr ≤ 1) :
    let p := twoStateCollisionParams hf K hK nr hn
    AtAlpha f (twoStateMultistepCurrent p 1) 0 (nr * (1/2) + 2 * (1 - K / (1 + K))) := by
  let p := twoStateCollisionParams hf K hK nr hn
  refine ⟨twoStateMultistepCurrent_pos p one_pos, ?_⟩
  simpa [p, twoStateCollisionParams, twoStatePreTheta, LangmuirIsotherm.coverage] using
    apparentAlpha_twoStateMultistep p (η := 0) one_pos

private theorem temkinPoints :
    let p := temkinParams hf
    let η := 5 / f
    AtAlpha f (frumkinECCurrent p 1 1) η (1/2) ∧
    AtAlpha f (frumkinVTCurrent p 1 1) η 1 ∧
    AtAlpha f (frumkinVHCurrent p 1 (1/2) 1) η 1 := by
  let p := temkinParams hf
  have ht : frumkinTheta p 1 (5/f) = 1/2 := by
    convert frumkinTheta_eq_half_at p 1 using 2
    norm_num [p, temkinParams]
  have ha : 0 < frumkinActivity p 1 (5/f) := by
    unfold frumkinActivity
    rw [ht]
    positivity
  obtain ⟨he, ht', hv⟩ := frumkin_alpha_half_coverage_symmetric p 1 (5/f) (1/2)
    one_pos one_pos one_pos one_pos ht rfl
  refine ⟨⟨by simpa [frumkinECCurrent] using ha, he⟩, ⟨?_, ht'⟩, ⟨?_, by norm_num at hv; exact hv⟩⟩
  · change 0 < 2 * 1 * frumkinActivity p 1 (5/f) ^ 2
    positivity
  · exact mul_pos (mul_pos (by norm_num) (bvForward_pos one_pos _ _ _)) ha

/-- In this EC example the kinetic response is 3/4 and the limiting current is 1/3. -/
theorem exact_120_three_way_collision :
    let p := temkinParams hf
    let jk := ecIrrev2Current (ecTransportParams hf) 1
    AtAlpha f (bvForward 1 (1/2) f) 0 (1/2) ∧
    AtAlpha f (frumkinECCurrent p 1 1) (5/f) (1/2) ∧
    apparentAlpha f jk (5/f) = 3/4 ∧ 0 < ecLimitingCurrent hf ∧
    AtAlpha f (kouteckyLevichCurrent jk (ecLimitingCurrent hf)) (5/f) (1/2) := by
  let p := ecTransportParams hf
  let jk := ecIrrev2Current p 1
  obtain ⟨ha, hb⟩ := ecTransportRates hf
  have hk : jk (5/f) = 1/6 := by
    change 1 * ecK1p p (5/f) * 1 / (1 * ecK1p p (5/f) + ecK1m p (5/f) + 1) = _
    rw [ha, hb]; norm_num
  have hα : apparentAlpha f jk (5/f) = 3/4 := by
    change apparentAlpha p.f (ecIrrev2Current p 1) (5/f) = _
    rw [apparentAlpha_ecIrrev2Current p one_pos, ha, hb]
    norm_num [p, ecTransportParams, ecCollisionParams]
  have hL : ecLimitingCurrent hf = 1/3 := by
    change jk (5/f) / (2 * apparentAlpha f jk (5/f) - 1) = _
    rw [hk, hα]
    norm_num
  have hj := ecIrrev2Current_pos p one_pos (5/f)
  have hp : 0 < ecLimitingCurrent hf := by rw [hL]; norm_num
  refine ⟨⟨bvForward_pos one_pos _ _ _, apparentAlpha_bvForward one_pos hf _⟩,
    (temkinPoints hf).1, hα, hp, ?_, ?_⟩
  · exact div_pos (mul_pos hj hp) (add_pos hj hp)
  · change apparentAlpha f (kouteckyLevichCurrent jk _) (5/f) = _
    rw [apparentAlpha_kouteckyLevich_eq_ratio (hasDerivAt_ecIrrev2Current_eta p one_pos (5/f)) hj hp,
      hα, show ecIrrev2Current p 1 (5/f) = 1/6 from hk, hL]
    norm_num

theorem exact_60_three_way_collision :
    let p := temkinParams hf
    AtAlpha f (vtQECurrent 1 1 1 f) 0 1 ∧
    AtAlpha f (frumkinVTCurrent p 1 1) (5/f) 1 ∧
    AtAlpha f (frumkinVHCurrent p 1 (1/2) 1) (5/f) 1 := by
  exact ⟨by convert vtPoint hf 1 one_pos using 1; norm_num, (temkinPoints hf).2⟩

theorem exact_40_three_way_collision :
    let p := twoStateCollisionParams hf 1 one_pos 1 (by decide)
    let v := vhCollisionParams hf
    AtAlpha f (vtQECurrent 1 (1/3) 1 f) 0 (3/2) ∧
    AtAlpha f (twoStateMultistepCurrent p 1) 0 (3/2) ∧
    AtAlpha f (vhIrrev2Current v 1) 0 (3/2) ∧
    vhK1m v 0 / (vhK1p v 0 + vhK1m v 0 + vhK2p v 0) = 3/4 := by
  let v := vhCollisionParams hf
  refine ⟨?_, ?_, ⟨vhIrrev2Current_pos v one_pos 0, ?_⟩, ?_⟩
  · convert vtPoint hf (1/3) (by norm_num) using 1; norm_num
  · convert twoStatePoint hf 1 one_pos 1 (by decide) using 1; norm_num
  · convert apparentAlpha_vhIrrev2Current v one_pos 0 using 1 <;>
      norm_num [v, vhCollisionParams, vhK1p, vhK1m, vhK2p, bvForward, bvReverse]
  · norm_num [vhCollisionParams, vhK1p, vhK1m, vhK2p, bvForward, bvReverse]

/-- Coverages at the exact collision points, including the two distinct
intermediate coverages of the ideal VT examples. -/
theorem exact_collision_coverages :
    frumkinTheta (temkinParams hf) 1 (5/f) = 1/2 ∧
    vtQETheta 1 1 f 0 = 1/2 ∧ vtQETheta (1/3) 1 f 0 = 1/4 ∧
    twoStatePreTheta (twoStateCollisionParams hf 1 one_pos 1 (by decide)) 1 0 = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert frumkinTheta_eq_half_at (temkinParams hf) 1 using 2
    norm_num [temkinParams]
  all_goals norm_num [vtQETheta, twoStatePreTheta, twoStateCollisionParams, LangmuirIsotherm.coverage]

end FinitePoints

/-- Admissible benchmark points. The indices tie the mechanism label to the
actual current and operating potential. Each constructor supplies a subfamily
sufficient for the collision results. -/
inductive MechanismRealization (f : ℝ) :
    MechanismClass → (ℝ → ℝ) → ℝ → Prop
  | singleStep : MechanismRealization f .singleStepBVForward (bvForward 1 (1/2) f) 0
  | volmer (hf : 0 < f) (M η : ℝ) (hM : 1 < M) (hη : 0 < η) :
      MechanismRealization f .volmerRDSLowCoverage
        (vhSteadyCurrent (vhDualityVolmer f M hf hM) 1) η
  | heyrovsky (hf : 0 < f) (M η : ℝ) (hM : 1 < M) (hη : 0 < η) :
      MechanismRealization f .heyrovskyRDSHighCoverage
        (vhSteadyCurrent (vhDualityHeyrovskySat f M hf hM) 1) η
  | vhLow (hf : 0 < f) :
      MechanismRealization f .volmerHeyrovskyQELow (vhIrrev2Current (vhCollisionParams hf) 1) 0
  | ecLow (hf : 0 < f) (s : ℝ) (hs : 0 < s) (hdom : 2 < s) :
      MechanismRealization f .ecChemicalRDSQELow (ecIrrev2Current (ecCollisionParams hf s hs) 1) 0
  | vtLow (K : ℝ) (hK : 0 < K) (hl : K ≤ 1/4) :
      MechanismRealization f .volmerTafelQELow (vtQECurrent 1 K 1 f) 0
  | vtIntermediate (K : ℝ) (hK : K = 1 ∨ K = 1/3) :
      MechanismRealization f .volmerTafelIntermediateCoverage (vtQECurrent 1 K 1 f) 0
  | temkinEC (hf : 0 < f) :
      MechanismRealization f .temkinECIntermediate (frumkinECCurrent (temkinParams hf) 1 1) (5/f)
  | temkinVT (hf : 0 < f) :
      MechanismRealization f .temkinVTIntermediate (frumkinVTCurrent (temkinParams hf) 1 1) (5/f)
  | temkinVH (hf : 0 < f) :
      MechanismRealization f .temkinVHIntermediate
        (frumkinVHCurrent (temkinParams hf) 1 (1/2) 1) (5/f)
  | twoStateChemical (hf : 0 < f) (K : ℝ) (hK : 0 < K) (hl : K < 1) :
      MechanismRealization f .twoState2ePreChemicalRDS
        (twoStateMultistepCurrent (twoStateCollisionParams hf K hK 0 (by decide)) 1) 0
  | twoStateElectrochemical (hf : 0 < f) :
      MechanismRealization f .twoState2ePreElectrochemIntermediate
        (twoStateMultistepCurrent (twoStateCollisionParams hf 1 one_pos 1 (by decide)) 1) 0
  | massTransport (hf : 0 < f) :
      MechanismRealization f .massTransportDistortedEC
        (kouteckyLevichCurrent (ecIrrev2Current (ecTransportParams hf) 1)
          (ecLimitingCurrent hf)) (5/f)

structure MechanismWitness (f : ℝ) where
  kind : MechanismClass
  current : ℝ → ℝ
  η : ℝ
  current_pos : 0 < current η
  α : ℝ
  alpha_eq : apparentAlpha f current η = α
  realizes : MechanismRealization f kind current η

private def pointWitness {f η α : ℝ} {j : ℝ → ℝ} {k : MechanismClass}
    (h : MechanismRealization f k j η) (hp : AtAlpha f j η α) : MechanismWitness f :=
  ⟨k, j, η, hp.1, α, hp.2, h⟩

def CollisionWithin (f target ε : ℝ) (k₁ k₂ : MechanismClass) : Prop :=
  ∃ w₁ w₂ : MechanismWitness f, w₁.kind = k₁ ∧ w₂.kind = k₂ ∧
    |apparentAlpha f w₁.current w₁.η - target| < ε ∧
    |apparentAlpha f w₂.current w₂.η - target| < ε

private theorem collision_of_points {f target ε a b η ξ : ℝ} {j k : ℝ → ℝ}
    {k₁ k₂ : MechanismClass}
    (r₁ : MechanismRealization f k₁ j η) (r₂ : MechanismRealization f k₂ k ξ)
    (h₁ : AtAlpha f j η a) (h₂ : AtAlpha f k ξ b)
    (e₁ : |a - target| < ε) (e₂ : |b - target| < ε) : CollisionWithin f target ε k₁ k₂ :=
  ⟨pointWitness r₁ h₁, pointWitness r₂ h₂, rfl, rfl, h₁.2.symm ▸ e₁, h₂.2.symm ▸ e₂⟩

variable {f ε : ℝ} (hf : 0 < f) (hε : 0 < ε)

include hf hε in
theorem approx_30_two_way_collision :
    CollisionWithin f 2 ε .volmerTafelQELow .twoState2ePreChemicalRDS := by
  let K := min (ε / 4) (1/4)
  have hK : 0 < K := lt_min (by positivity) (by norm_num)
  have hl : K ≤ 1/4 := min_le_right _ _
  have hl1 : K < 1 := hl.trans_lt (by norm_num)
  let α := 2 * (1 - K / (1 + K))
  have hθ : 0 < K / (1 + K) := by positivity
  have hb : K / (1 + K) < K := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_pos_of_pos hK]
  have hnear : |α - 2| < ε := by
    dsimp [α]
    rw [abs_of_neg (by linarith only [hθ])]
    linarith only [hb, hε, show K ≤ ε / 4 from min_le_left _ _]
  apply collision_of_points (.vtLow K hK hl) (.twoStateChemical hf K hK hl1)
    (vtPoint hf K hK) _ hnear hnear
  simpa [α] using twoStatePoint hf K hK 0 (by decide)

include hf hε in
theorem approx_60_ec_vs_temkinVT :
    CollisionWithin f 1 ε .ecChemicalRDSQELow .temkinVTIntermediate := by
  let s := 4 + 2/ε
  have hs : 0 < s := by dsimp [s]; positivity
  have hdom : 2 < s := by dsimp [s]; linarith [div_pos (by norm_num : (0:ℝ) < 2) hε]
  have hd : 0 < 1 + s + 1 := by positivity
  apply collision_of_points (.ecLow hf s hs hdom) (.temkinVT hf)
    ⟨ecIrrev2Current_pos _ one_pos 0, ecAlphaAtZero hf s hs⟩
    (exact_60_three_way_collision hf).2.1 _ (by simpa using hε)
  have he : ε * s = 4 * ε + 2 := by dsimp [s]; field_simp
  rw [abs_of_neg (sub_neg.mpr ((div_lt_one hd).2 (by linarith)))]
  have hb : (3/2 : ℝ) / (1 + s + 1) < ε := (div_lt_iff₀ hd).2 (by linarith)
  linarith only [hb, show (s + 1/2)/(1 + s + 1) + (3/2)/(1 + s + 1) = 1 by
    rw [← add_div]; apply (div_eq_iff hd.ne').2; ring]

include hf hε in
theorem approx_40_vh_vs_vt :
    CollisionWithin f (3/2) ε .volmerHeyrovskyQELow .volmerTafelIntermediateCoverage := by
  obtain ⟨hvt, _, hvh, _⟩ := exact_40_three_way_collision hf
  exact collision_of_points (.vhLow hf) (.vtIntermediate _ (Or.inr rfl)) hvh hvt
    (by simpa using hε) (by simpa using hε)

include hf hε in
/-- Both witnesses use the same finite, forward-branch potential. -/
theorem approx_120_vh_duality :
    CollisionWithin f (1/2) ε .volmerRDSLowCoverage .heyrovskyRDSHighCoverage := by
  let M : ℝ := 4
  have hM : 1 < M := by norm_num [M]
  let v := vhDualityVolmer f M hf hM
  let h := vhDualityHeyrovskySat f M hf hM
  obtain ⟨_, _, hv, _⟩ := vhDuality_highEta_limits f M hf hM
  obtain ⟨η, hη, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendsto_nhds.mp hv ε hε)).exists
  have heq := vhDuality_apparentAlpha_eq f M hf hM 1 one_pos η
  have hp := vhSteadyCurrent_pos_of_eta_pos v (vhDualityVolmer_consistent f M hf hM) hη
  have hq := vhSteadyCurrent_pos_of_eta_pos h (vhDualityHeyrovskySat_consistent f M hf hM) hη
  apply collision_of_points (.volmer hf M η hM hη) (.heyrovsky hf M η hM hη)
    ⟨hp, rfl⟩ ⟨hq, heq.symm⟩ <;> exact (Real.dist_eq ..) ▸ he

private theorem distinct_of_collision {target : ℝ} {a b : MechanismClass}
    (hab : a ≠ b) (h : CollisionWithin f target ε a b) :
    ∃ w₁ w₂ : MechanismWitness f, w₁.kind ≠ w₂.kind ∧
      |apparentAlpha f w₁.current w₁.η - target| < ε ∧
      |apparentAlpha f w₂.current w₂.η - target| < ε := by
  obtain ⟨u, v, hu, hv, hnear⟩ := h
  exact ⟨u, v, hu ▸ hv ▸ hab, hnear⟩

include hf hε in
theorem cardinal_tafel_non_identifiable (target : ℝ)
    (ht : target ∈ ({1/2, 1, 3/2, 2} : Finset ℝ)) :
    ∃ w₁ w₂ : MechanismWitness f, w₁.kind ≠ w₂.kind ∧
      |apparentAlpha f w₁.current w₁.η - target| < ε ∧
      |apparentAlpha f w₂.current w₂.η - target| < ε := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact distinct_of_collision (by decide) (approx_120_vh_duality hf hε)
  · exact distinct_of_collision (by decide) (approx_60_ec_vs_temkinVT hf hε)
  · exact distinct_of_collision (by decide) (approx_40_vh_vs_vt hf hε)
  · exact distinct_of_collision (by decide) (approx_30_two_way_collision hf hε)

include hf hε in
theorem localTafelSlope_not_unique_within_eps (target : ℝ)
    (ht : target ∈ ({1/2, 1, 3/2, 2} : Finset ℝ)) :
    ∃ w₁ w₂ : MechanismWitness f, w₁.kind ≠ w₂.kind ∧
      |localTafelSlope f w₁.current w₁.η - decadeVoltage f / target| < ε ∧
      |localTafelSlope f w₂.current w₂.η - decadeVoltage f / target| < ε := by
  have ht0 : target ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  have hc : ContinuousAt (fun a : ℝ => decadeVoltage f / a) target :=
    continuousAt_const.div continuousAt_id ht0
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨u, v, huv, hu, hv⟩ := cardinal_tafel_non_identifiable hf hδ target ht
  simp only [Real.dist_eq] at hd
  refine ⟨u, v, huv, ?_, ?_⟩
  · rw [localTafelSlope_eq_decadeVoltage_div_alpha]
    exact hd hu
  · rw [localTafelSlope_eq_decadeVoltage_div_alpha]
    exact hd hv

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.NonUniqueness
