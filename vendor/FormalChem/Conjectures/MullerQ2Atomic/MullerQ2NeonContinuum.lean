import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-!
# Finite-charge separation for the spin-two neon shell

This module proves the scalar trace and form implications in the 18-step
finite-charge ledger, applies them to variational infima, and checks the
charge and gap by exact arithmetic. Energies in the model interface are in
charge-one coordinates, before multiplication by `Z ^ 2`.

The realization of these form data on the Coulomb continuum is an input.
In particular the interface uses the hydrogenic spectral and kinetic forms,
spin and spherical averaging, translated Hardy bounds, spectral rounding,
and trace identities for positive compressions. The resolvent and
Hylleraas enclosures are the external Sturmian interval certificate
(105 decimal digits for the main evaluation
and increased precision for the high angular moment integrals).
Lean checks the use of the enclosures, including the angular tail, without
replaying radial quadrature or constructing the continuum operators.
-/

namespace MullerQ2NeonContinuum

open Set
open scoped BigOperators

noncomputable def common_Z_squared_coefficient : ℝ := -2
noncomputable def common_Z_coefficient : ℝ := 2455271 / 279936
noncomputable def Muller_Z_independent_offset_lower : ℝ := -158930174164427832766110690767692735475956005423983075203 / 10000000000000000000000000000000000000000000000000000000
noncomputable def exact_Z_independent_offset_upper : ℝ := -159059859242807194556875964707061147412986909069621506891 / 10000000000000000000000000000000000000000000000000000000
noncomputable def coefficient_gap_lower : ℝ := 16210634797420223845659242421051492128862955704803961 / 1250000000000000000000000000000000000000000000000000000
noncomputable def gap_cert : ℝ := 16210634797420223845659242421051492128862955704803961 / 2500000000000000000000000000000000000000000000000000000
noncomputable def exact_trial_norm_squared_upper : ℝ := 7167282649373465402029436650397494550514929080526657969 / 40000000000000000000000000000000000000000000000000000
noncomputable def exact_trial_one_body_cost_upper : ℝ := 159059859242806086007278783924364348031126342609856630699 / 10000000000000000000000000000000000000000000000000000000
noncomputable def exact_trial_interaction_remainder_upper : ℝ := 42689647831158343724252737480240021972048834152732751048479 / 1250000000000000000000000000000000000000000000000000000

def Z_min : ℕ := 1000000
def Z0 : ℕ := 933035176847

noncomputable def linearLoss : ℝ := 1044
noncomputable def quadraticLoss : ℝ := 192
noncomputable def localizationCoeff : ℝ := 1210000
noncomputable def virtualLoss : ℝ := 2266
noncomputable def singlesLoss : ℝ := 2344
noncomputable def totalLossMultiplier : ℝ := 5000
noncomputable def cMuller : ℝ := 6050000000
noncomputable def cExact : ℝ := 37002

noncomputable def scaledCore (t : ℝ) : ℝ :=
  common_Z_squared_coefficient + t * common_Z_coefficient

noncomputable def commonBaseline (Z : ℝ) : ℝ :=
  Z ^ 2 * common_Z_squared_coefficient + Z * common_Z_coefficient

/- The Ne endpoints from the interval receipt, with the endpoint direction
matched to each use below. -/
noncomputable def singlesLower : ℝ := -7740053611490992755302055120306733276803772059777222911 / 500000000000000000000000000000000000000000000000000000
noncomputable def mullerDoublesLower : ℝ := -4129101934607977660069588361558069939880564228438616983 / 10000000000000000000000000000000000000000000000000000000
noncomputable def singlesTrialLower : ℝ := -154794923960300251777626221892937627898636189524688271187 / 10000000000000000000000000000000000000000000000000000000
noncomputable def singlesTrialUpper : ℝ := -77397461980150125888813110946468813949318094762344135593 / 5000000000000000000000000000000000000000000000000000000
noncomputable def doublesTrialLower : ℝ := -2132467641253471389624871407061759757175359772466617853 / 5000000000000000000000000000000000000000000000000000000
noncomputable def doublesTrialUpper : ℝ := -852987056501388555849948562824703902870143908986647141 / 2000000000000000000000000000000000000000000000000000000
noncomputable def singlesNormUpper : ℝ := 444712930582196350373047019796111374131127229368630898267 / 2500000000000000000000000000000000000000000000000000000
noncomputable def doublesNormUpper : ℝ := 6484470007290474507585541707464070552111676328570449591 / 5000000000000000000000000000000000000000000000000000000
noncomputable def singlesCostUpper : ℝ := 9674682747518696736233191960497978204707691280682252069 / 625000000000000000000000000000000000000000000000000000
noncomputable def doublesCostUpper : ℝ := 852987056501387645509542511279339351160656423788119519 / 2000000000000000000000000000000000000000000000000000000
noncomputable def mullerVariationalLower : ℝ := -4093618856950128371322770960285301807026049679846815527 / 10000000000000000000000000000000000000000000000000000000
noncomputable def mullerResidualUpper : ℝ := 2660761159917979652967796896809469854483239141119659 / 2000000000000000000000000000000000000000000000000000000
noncomputable def mullerHighAngularUpper : ℝ := 22179271858259390481978416788720783582098352886203161 / 10000000000000000000000000000000000000000000000000000000
noncomputable def finiteAngularUpper : ℝ := 21724783107980932027979753389299977166415572756998439 / 10000000000000000000000000000000000000000000000000000000
noncomputable def infiniteAngularUpper : ℝ := 10201 / 224450000

theorem loss_constants :
    linearLoss = 4 * 7 * 36 + 2 * 3 * 6 ∧
    quadraticLoss = 2 * 6 * 16 ∧
    localizationCoeff = 1100 ^ 2 ∧
    virtualLoss = 4 * 14 * 15 + 2 * (2 * 19 * 4 + 3 * 43) + 2 * 4 * 8 + 2 * 400 ∧
    singlesLoss = 2 * (2 * 7 + 3) * 2 * 30 + 2 * 8 * 19 ∧
    virtualLoss + singlesLoss ≤ totalLossMultiplier ∧
    cMuller = totalLossMultiplier * localizationCoeff := by
  norm_num [linearLoss, quadraticLoss, localizationCoeff, virtualLoss, singlesLoss,
    totalLossMultiplier, cMuller]

theorem offset_constants :
    singlesLower + mullerDoublesLower = Muller_Z_independent_offset_lower ∧
    singlesTrialUpper + doublesTrialUpper = exact_Z_independent_offset_upper ∧
    Muller_Z_independent_offset_lower - exact_Z_independent_offset_upper =
      coefficient_gap_lower ∧
    gap_cert = coefficient_gap_lower / 2 ∧
    (6484 / 1000000 : ℝ) < gap_cert ∧ (0 : ℝ) < 6484 / 1000000 := by
  norm_num [singlesLower, mullerDoublesLower, singlesTrialUpper, doublesTrialUpper,
    Muller_Z_independent_offset_lower, exact_Z_independent_offset_upper,
    coefficient_gap_lower, gap_cert]

/-- A nonnegative quantity with square bounded by `c² x` is at most
`c sqrt x`. -/
private theorem le_mul_sqrt {a c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : a ^ 2 ≤ c ^ 2 * x) : a ≤ c * Real.sqrt x := by
  have hb : 0 ≤ c * Real.sqrt x := mul_nonneg hc (Real.sqrt_nonneg _)
  apply le_of_not_gt
  intro ha
  have hp := mul_pos (sub_pos.mpr ha) (show 0 < a + c * Real.sqrt x by linarith)
  have he := congrArg (fun v : ℝ => c ^ 2 * v) (Real.sq_sqrt hx)
  nlinarith only [hp, h, he]

private theorem mul_sqrt_mul_sqrt (x : ℝ) (hx : 0 ≤ x) (a b : ℝ) :
    (a * Real.sqrt x) * (b * Real.sqrt x) = (a * b) * x := by
  rw [show (a * Real.sqrt x) * (b * Real.sqrt x) =
    (a * b) * (Real.sqrt x)^2 by ring, Real.sq_sqrt hx]

/-- Step 1. The core hole cost is nonnegative and the virtual block has
hydrogenic gap `-1/18 - (-1/8)`. -/
theorem spectral_gap {δ e virtual core : ℝ} (he : 0 ≤ e) (hc : 0 ≤ core)
    (hGap : (-1/18 - (-1/8) : ℝ) * e ≤ virtual) (hSplit : δ = virtual + core) :
    0 ≤ δ ∧ e ≤ 15 * δ := by
  constructor <;> linarith

theorem shifted_kinetic_form {energy kinetic trace : ℝ}
    (h : kinetic/4 - trace ≤ energy) :
    kinetic/4 - (7/8)*trace ≤ energy - (-1/8)*trace := by linarith

/-- Step 2. `traceDiff` is the trace norm of the density difference.
The virtual gradient estimate is the kinetic form applied to `Q A`;
the occupied estimate uses `Tr(TP) = 2`. -/
theorem localization_norms {δ e traceDiff aHS qGrad pGrad aGrad : ℝ}
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (he₅ : e ≤ 5) (heδ : e ≤ 15 * δ)
    (hTrace : traceDiff ≤ 2*e + 2*Real.sqrt (5*e))
    (hA : aHS^2 ≤ 2*e) (hQ : qGrad^2 ≤ 4*δ + (7/2)*e)
    (hP : pGrad^2 ≤ 2*aHS^2) (hGrad : aGrad ≤ qGrad + pGrad) :
    traceDiff ≤ 4*Real.sqrt (5*e) ∧ 4*Real.sqrt (5*e) ≤ 36*Real.sqrt δ ∧
    aHS ≤ 6*Real.sqrt δ ∧ aGrad ≤ 16*Real.sqrt δ := by
  have he' : e ≤ Real.sqrt (5*e) := by
    simpa using (le_mul_sqrt (a := e) (c := 1) (x := 5*e)
      (by norm_num) (by positivity) (by nlinarith only [mul_nonneg he (sub_nonneg.mpr he₅)]))
  have hTrace' : 4*Real.sqrt (5*e) ≤ 36*Real.sqrt δ :=
    le_mul_sqrt (by norm_num) hδ
      (by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5*e)]; linarith)
  have hAsq : aHS^2 ≤ 30*δ := by linarith
  have hQ' : qGrad ≤ 8*Real.sqrt δ := le_mul_sqrt (by norm_num) hδ (by linarith)
  have hP' : pGrad ≤ 8*Real.sqrt δ := le_mul_sqrt (by norm_num) hδ (by linarith)
  exact ⟨by linarith, hTrace', le_mul_sqrt (by norm_num) hδ (by linarith), by linarith⟩

theorem trace_sqrt_bound {δ e : ℝ} (hδ : 0 ≤ δ) (he : 0 ≤ e) (heδ : e ≤ 15*δ) :
    4*Real.sqrt (5*e) ≤ 36*Real.sqrt δ :=
  le_mul_sqrt (by norm_num) hδ
    (by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5*e)]; linarith)

/-- Step 3. Translated Hardy on the rank-five core with `Tr(TP) = 2`. -/
theorem core_coulomb {potential exchangeOp exchangeHS : ℝ}
    (hV : potential ≤ 2*Real.sqrt (5*2)) (hOp : exchangeOp ≤ exchangeHS)
    (hK : exchangeHS ≤ 2*Real.sqrt 2) :
    potential ≤ 7 ∧ exchangeOp ≤ exchangeHS ∧ exchangeHS ≤ 3 := by
  have hV' : 2*Real.sqrt (5*2) ≤ (7 : ℝ) := by
    have h := Real.sqrt_le_sqrt (by norm_num : (5*2 : ℝ) ≤ (7/2)^2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7/2)] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num)
  have hK' : 2*Real.sqrt 2 ≤ (3 : ℝ) := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3/2)^2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3/2)] at h
    linarith
  exact ⟨hV.trans hV', hOp, hK.trans hK'⟩

/-- Step 4. Expansion at the filled determinant. The factors four and two
come from the spin-two direct and exchange coefficients. -/
theorem prelocalization {t δ traceDiff aHS aGrad jCross jQuad xCross xQuad diff : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hGrad₀ : 0 ≤ aGrad) (hTrace : traceDiff ≤ 36*Real.sqrt δ)
    (hA : aHS ≤ 6*Real.sqrt δ) (hGrad : aGrad ≤ 16*Real.sqrt δ)
    (hJCross : |jCross| ≤ 7*traceDiff) (hJQuad : 0 ≤ jQuad)
    (hXCross : |xCross| ≤ 3*aHS) (hXQuad : xQuad ≤ 2*aHS*aGrad)
    (hDiff : diff = 2*δ + t*(4*jCross+2*jQuad-2*xCross-xQuad)) (hLow : diff ≤ 0) :
    2*δ ≤ t*(linearLoss*Real.sqrt δ + quadraticLoss*δ) := by
  have hj := (neg_le_of_abs_le hJCross)
  have hx := (abs_le.mp hXCross).2
  have hp := mul_le_mul hA hGrad hGrad₀ (by positivity : 0 ≤ 6*Real.sqrt δ)
  rw [mul_sqrt_mul_sqrt δ hδ] at hp
  have hSave : 2*xCross+xQuad-4*jCross-2*jQuad ≤
      linearLoss*Real.sqrt δ + quadraticLoss*δ := by
    unfold linearLoss quadraticLoss
    linarith
  have h := mul_le_mul_of_nonneg_left hSave ht
  nlinarith only [h, hDiff, hLow]

/-- Step 5a. Dividing by `sqrt δ` is needed only when it is positive. -/
theorem prelocalization_quadratic {t δ : ℝ} (ht : 0 < t)
    (htMax : t ≤ 1/1000000) (hδ : 0 ≤ δ)
    (h : 2*δ ≤ t*(linearLoss*Real.sqrt δ + quadraticLoss*δ)) :
    Real.sqrt δ ≤ 1100*t ∧ δ ≤ localizationCoeff*t^2 := by
  have hCoef : t*quadraticLoss ≤ 1 := by unfold quadraticLoss; linarith
  have hδ' := mul_le_mul_of_nonneg_right hCoef hδ
  have hFirst : δ ≤ linearLoss*t*Real.sqrt δ := by nlinarith only [h, hδ']
  have hRoot : Real.sqrt δ ≤ 1100*t := by
    rcases (Real.sqrt_nonneg δ).eq_or_lt with hZero | hPos
    · rw [← hZero]
      positivity
    · have hProduct : Real.sqrt δ * Real.sqrt δ ≤ (linearLoss*t)*Real.sqrt δ := by
        simpa only [Real.mul_self_sqrt hδ] using hFirst
      have hRoot' := (mul_le_mul_iff_left₀ hPos).1 hProduct
      unfold linearLoss at hRoot'
      linarith
  have hPow := pow_le_pow_left₀ (Real.sqrt_nonneg δ) hRoot 2
  rw [Real.sq_sqrt hδ] at hPow
  exact ⟨hRoot, by unfold localizationCoeff; nlinarith only [hPow]⟩

/-- Step 5b. The receipt absorbs the squared loss by
`1100² t ≤ 2` in the finite-charge regime. -/
theorem localized_quadratic_loss {t δ : ℝ} (ht : 0 ≤ t)
    (htMax : t ≤ 1/1000000) (hδ : 0 ≤ δ) (hLoc : δ ≤ localizationCoeff*t^2) :
    δ ≤ 2*t ∧ δ^2 ≤ 2*t*δ := by
  have hCoef : localizationCoeff*t ≤ 2 := by unfold localizationCoeff; linarith
  have h := mul_le_mul_of_nonneg_right hCoef ht
  have hδ' : δ ≤ 2*t := by nlinarith only [hLoc, h]
  exact ⟨hδ', by simpa only [pow_two] using mul_le_mul_of_nonneg_right hδ' hδ⟩

theorem localized_spectral_cut {t δ e op hs : ℝ} (ht : 0 ≤ t)
    (htMax : t ≤ 1/1000000) (hLoc : δ ≤ localizationCoeff*t^2)
    (he : e ≤ 15*δ) (hOp : op ≤ hs) (hHS : hs^2 ≤ 2*e) :
    e < 1/8 ∧ op < 1/2 := by
  have hPow := pow_le_pow_left₀ ht htMax 2
  have hδ : δ ≤ localizationCoeff*(1/1000000)^2 :=
    hLoc.trans (mul_le_mul_of_nonneg_left hPow (by norm_num [localizationCoeff]))
  have he' : e < 1/8 := by unfold localizationCoeff at hδ; linarith
  refine ⟨he', hOp.trans_lt ?_⟩
  by_contra! h
  nlinarith only [he', hHS, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ hs+1/2 by linarith)]

/-- Step 6. Ky Fan bounds the hole trace. The lower occupation bound for
`R` compresses the cost on `Q` by a factor `1 - η`. -/
theorem rounding {δ e η w eR kineticQ : ℝ}
    (hδ : 0 ≤ δ) (he : e ≤ 15*δ) (heCut : e < 1/8)
    (hKyFan : η ≤ e) (hw : 0 ≤ w) (hOcc : (1-η)*w ≤ δ)
    (hGap : (5/72)*eR ≤ w) (hKin : kineticQ/4 - (7/8)*eR ≤ w) :
    η ≤ 15*δ ∧ w ≤ 2*δ ∧ eR ≤ 30*δ ∧ kineticQ ≤ 113*δ := by
  have h := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-η by linarith) hw
  have hw' : w ≤ 2*δ := by linarith
  have heR : eR ≤ 30*δ := by linarith
  exact ⟨hKyFan.trans he, hw', heR, by linarith⟩

noncomputable def coreAngularRank (l : ℕ) : ℕ :=
  if l = 0 then 2 else if l = 1 then 1 else 0

/-- Both sector compressions are injective at the cut. Their rank
inequalities force the multiplicities of `1s, 2s, 2p` to agree. -/
theorem rounding_angular_multiplicities (ranks : ℕ → ℕ) {op : ℝ}
    (hCut : op < 1/2)
    (hForward : op < 1/2 → ∀ l, ranks l ≤ coreAngularRank l)
    (hBackward : op < 1/2 → ∀ l, coreAngularRank l ≤ ranks l) :
    ∀ l, ranks l = coreAngularRank l :=
  fun l => le_antisymm (hForward hCut l) (hBackward hCut l)

/-- Step 7. `qGrad` is the gradient of `Q R`, and `pDiffGrad`
is that of `P(R-P)`. The occupied gradient has the finite core bound. -/
theorem rounding_norms {t δ η eR kineticQ rDiff rGrad rDiffGrad
    qGrad pDiffGrad bHS bGrad kineticB : ℝ}
    (hδ : 0 ≤ δ) (htMax : t ≤ 1/1000000)
    (hRoot : Real.sqrt δ ≤ 1100*t) (hη : η ≤ 15*δ)
    (heR : eR ≤ 30*δ) (hKQ : kineticQ ≤ 113*δ)
    (hDiff : rDiff^2 ≤ 2*eR) (hQ : qGrad^2 ≤ kineticQ)
    (hR : rGrad ≤ Real.sqrt 2+qGrad) (hP : pDiffGrad^2 ≤ 2*eR)
    (hRDiff : rDiffGrad ≤ qGrad+pDiffGrad)
    (hB : bHS^2 ≤ η) (hBGrad : bGrad^2 ≤ kineticB)
    (hKB : kineticB ≤ 4*δ+(7/2)*η) :
    rDiff ≤ 8*Real.sqrt δ ∧ rGrad < 3 ∧ rDiffGrad ≤ 19*Real.sqrt δ ∧
    bHS ≤ 4*Real.sqrt δ ∧ bGrad ≤ 8*Real.sqrt δ := by
  have hQ' : qGrad ≤ 11*Real.sqrt δ := le_mul_sqrt (by norm_num) hδ (by linarith)
  have hP' : pDiffGrad ≤ 8*Real.sqrt δ := le_mul_sqrt (by norm_num) hδ (by linarith)
  have hTwo : Real.sqrt 2 ≤ (3/2 : ℝ) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3/2)] using
      Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3/2)^2)
  exact ⟨le_mul_sqrt (by norm_num) hδ (by linarith), by linarith, by linarith,
    le_mul_sqrt (by norm_num) hδ (by linarith), le_mul_sqrt (by norm_num) hδ (by linarith)⟩

/-- Step 8. Sum natural-orbital pairs with nonnegative Coulomb weights.
Rounding the core amplitudes upward increases the exchange. -/
theorem exchange_monotonicity {ι : Type*} (amplitude rounded : ι → ℝ)
    (pairCoulomb : ι × ι → ℝ)
    (hPair : ∀ i, 0 ≤ pairCoulomb i)
    (hAmp : ∀ i, 0 ≤ amplitude i) (hRound : ∀ i, amplitude i ≤ rounded i)
    (hOriginal : Summable (fun p : ι × ι => pairCoulomb p * (amplitude p.1 * amplitude p.2)))
    (hRounded : Summable (fun p : ι × ι => pairCoulomb p * (rounded p.1 * rounded p.2))) :
    (∑' p : ι × ι, pairCoulomb p * (amplitude p.1 * amplitude p.2)) ≤
    ∑' p : ι × ι, pairCoulomb p * (rounded p.1 * rounded p.2) := by
  exact Summable.tsum_le_tsum
    (fun p => mul_le_mul_of_nonneg_left
      (mul_le_mul (hRound p.1) (hRound p.2) (hAmp p.2) ((hAmp p.1).trans (hRound p.1)))
      (hPair p)) hOriginal hRounded

/-- Step 9. The positive compression excess is a square because
`B = b²` and the middle factors split as `I = P + Q`. -/
theorem virtual_projection_identity {A : Type*} [Ring A] (P Q b : A)
    (h : P + Q = 1) (hQ : Q * Q = Q) (hP : P * P = P) :
    Q * (b*b) * Q - (Q*b*Q)*(Q*b*Q) = (Q*b*P)*(P*b*Q) := by
  calc
    _ = Q*b*1*b*Q - Q*b*(Q*Q)*b*Q := by noncomm_ring
    _ = Q*b*(P+Q)*b*Q - Q*b*Q*b*Q := by rw [h, hQ]
    _ = Q*b*(P*P)*b*Q := by rw [hP]; noncomm_ring
    _ = _ := by noncomm_ring

/-- On the `P` block, `D ≥ -3/8`; its virtual leakage is at most
`eR * η`. The hole cost on the complementary block is at most `w * η`. -/
theorem virtual_projection {δ η w eR trDB trDH trDU2 trQDB trPDB bDiff : ℝ}
    (hδ : 0 ≤ δ) (hη₀ : 0 ≤ η)
    (hη : η ≤ 15*δ) (hw : w ≤ 2*δ) (heR : eR ≤ 30*δ)
    (hCompress : trDU2 ≤ trQDB) (hCore : -(3/8)*eR*η ≤ trPDB)
    (hTrace : trDB = trQDB + trPDB) (hHole : trDH ≤ w*η)
    (hLeak : bDiff ≤ 2*Real.sqrt (eR*η)) :
    2*trDB-2*trDH ≥ 2*trDU2-400*δ^2 ∧ bDiff ≤ 43*δ := by
  have hProduct := mul_le_mul heR hη hη₀ (by positivity : 0 ≤ 30*δ)
  have hProduct' := mul_le_mul hw hη hη₀ (by positivity : 0 ≤ 2*δ)
  have hDiff : 2*Real.sqrt (eR*η) ≤ 43*δ := by
    have h := (Real.sqrt_le_iff).2
      (show 0 ≤ (43/2)*δ ∧ eR*η ≤ ((43/2)*δ)^2 by
        exact ⟨by positivity, by nlinarith only [hProduct, sq_nonneg δ]⟩)
    linarith
  exact ⟨by nlinarith only [hProduct, hProduct', hCompress, hCore, hTrace, hHole,
    sq_nonneg δ], hLeak.trans hDiff⟩

/-- Step 10. Losses are signed, so the positive quadratic Hartree
term only improves the lower estimate. -/
theorem virtual_remainder {t δ η rGrad potentialR rDiffGrad bHS bGrad bDiff
    jCross jQuad crossDifference xB oneBodyLoss : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hη₀ : 0 ≤ η)
    (hbHS₀ : 0 ≤ bHS) (hbGrad₀ : 0 ≤ bGrad)
    (hη : η ≤ 15*δ) (hR : 0 ≤ rGrad ∧ rGrad < 3)
    (hPotential : potentialR ≤ 2*Real.sqrt (5*rGrad^2))
    (hRDiff : rDiffGrad ≤ 19*Real.sqrt δ) (hB : bHS ≤ 4*Real.sqrt δ)
    (hBGrad : bGrad ≤ 8*Real.sqrt δ) (hLeak : bDiff ≤ 43*δ)
    (hJ : |jCross| ≤ potentialR*η) (hJQuad : 0 ≤ jQuad)
    (hCross : |crossDifference| ≤ 2*rDiffGrad*bHS + 3*bDiff)
    (hXB : xB ≤ 2*bHS*bGrad) (hOne : oneBodyLoss ≤ 400*δ^2)
    (hδSq : δ^2 ≤ 2*t*δ) :
    -4*jCross-2*jQuad ≤ 840*δ ∧ |crossDifference| ≤ 281*δ ∧ xB ≤ 64*δ ∧
    oneBodyLoss + t*(-4*jCross-2*jQuad+2*crossDifference+xB) ≤ virtualLoss*t*δ := by
  have hR_sq := pow_le_pow_left₀ hR.1 hR.2.le 2
  have hVRoot : Real.sqrt (5*rGrad^2) ≤ 7 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hV : potentialR ≤ 14 := by linarith
  have hDirect := (neg_le_of_abs_le hJ)
  have hVEta := mul_le_mul hV hη hη₀ (by norm_num : (0 : ℝ) ≤ 14)
  have hDirect' : -4*jCross-2*jQuad ≤ 840*δ := by linarith
  have hCrossProd := mul_le_mul hRDiff hB hbHS₀ (by positivity : 0 ≤ 19*Real.sqrt δ)
  rw [mul_sqrt_mul_sqrt δ hδ] at hCrossProd
  have hCross' : |crossDifference| ≤ 281*δ := by linarith
  have hBProd := mul_le_mul hB hBGrad hbGrad₀ (by positivity : 0 ≤ 4*Real.sqrt δ)
  rw [mul_sqrt_mul_sqrt δ hδ] at hBProd
  have hB' : xB ≤ 64*δ := by linarith
  have hInteraction : -4*jCross-2*jQuad+2*crossDifference+xB ≤ (840+2*281+64)*δ := by
    linarith only [hDirect', le_abs_self crossDifference, hCross', hB']
  refine ⟨hDirect', hCross', hB', ?_⟩
  unfold virtualLoss
  nlinarith only [mul_le_mul_of_nonneg_left hInteraction ht, hOne, hδSq]

/-- A nonnegative symmetric form evaluated on `x - t • y`. -/
private theorem square_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x, 0 ≤ B x x) (x y : V) (t : ℝ) :
    -(t^2 * B y y) ≤ B x x - 2*t*B y x := by
  have h := hPos (x - t • y)
  rw [B.sub_left, B.sub_right, B.sub_right] at h
  simp only [B.smul_left, B.smul_right] at h
  rw [hSym x y] at h
  nlinarith only [h]

/-- Step 11. `B` is the Lyapunov form, `u` the compressed `Q b Q`,
and `r` solves the resolvent equation in form sense. -/
theorem virtual_square_completion {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x, 0 ≤ B x x) (u r : V) (t trDU2 kU m : ℝ)
    (hOne : B u u = 2*trDU2) (hSolve : B r u = kU) (hResponse : B r r = m) :
    -(t^2*m) ≤ 2*trDU2 - 2*t*kU := by
  simpa only [hOne, hSolve, hResponse] using square_form B hSym hPos u r t

/-- Step 12. Both block differences are positive squares. For the
occupied block use the complementary projection `I - R`. -/
theorem singles_projection_identity {A : Type*} [Ring A] (P Q R : A)
    (h : P + Q = 1) (hP : P*P = P) (hQ : Q*Q = Q) (hR : R*R = R) :
    Q*R*Q - (Q*R*P)*(P*R*Q) = (Q*R*Q)*(Q*R*Q) ∧
    P*(1-R)*P - (P*R*Q)*(Q*R*P) = (P*(1-R)*P)*(P*(1-R)*P) := by
  have first (X Y S : A) (hXY : X + Y = 1)
      (hXX : X*X = X) (hYY : Y*Y = Y) (hSS : S*S = S) :
      X*S*X - (X*S*Y)*(Y*S*X) = (X*S*X)*(X*S*X) := by
    have hYX : Y + X = 1 := (add_comm Y X).trans hXY
    have hh := virtual_projection_identity Y X S hYX hXX hYY
    rw [hSS] at hh
    exact (sub_eq_iff_eq_add).2 ((sub_eq_iff_eq_add).1 hh |>.trans (add_comm _ _))
  have hPQ : P*Q = 0 := by
    calc
      P*Q = P*(P+Q)-P*P := by noncomm_ring
      _ = _ := by rw [h, hP]; simp
  have hQP : Q*P = 0 := by
    calc
      Q*P = Q*(P+Q)-Q*Q := by noncomm_ring
      _ = _ := by rw [h, hQ]; simp
  have hComp : (1-R)*(1-R) = 1-R := by
    calc
      _ = 1-R-R+R*R := by noncomm_ring
      _ = _ := by rw [hR]; noncomm_ring
  have hLeft : P*(1-R)*Q = -(P*R*Q) := by
    rw [mul_sub, mul_one, sub_mul, hPQ, zero_sub]
  have hRight : Q*(1-R)*P = -(Q*R*P) := by
    rw [mul_sub, mul_one, sub_mul, hQP, zero_sub]
  refine ⟨first Q P R ((add_comm Q P).trans h) hQ hP hR, ?_⟩
  simpa only [hLeft, hRight, neg_mul_neg] using first P Q (1-R) h hP hQ hComp

/-- Pair the two positive square remainders with the positive forms
`D|Q` and `-D|P`. Their sum bounds the singles excitation cost. -/
theorem singles_projection {rCost yCost qPart pPart yQ yP : ℝ}
    (hQ : yQ ≤ qPart) (hP : yP ≤ pPart)
    (hR : rCost = qPart + pPart) (hY : yCost = yQ + yP) :
    yCost ≤ rCost := by linarith

/-- Step 13. The two diagonal blocks have total trace norm `2*eR`.
The quadratic exchange is controlled by translated Hardy. -/
theorem singles_remainder {t δ eR rDiff rDiffGrad vP kOp fockDiagonal
    xQuad jQuad rCost yCost : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (heR₀ : 0 ≤ eR)
    (hGrad₀ : 0 ≤ rDiffGrad) (heR : eR ≤ 30*δ)
    (hVP : vP ≤ 7) (hKP : kOp ≤ 3)
    (hRDiff : rDiff ≤ 8*Real.sqrt δ) (hRGrad : rDiffGrad ≤ 19*Real.sqrt δ)
    (hFock : |fockDiagonal| ≤ (2*vP+kOp)*(2*eR))
    (hExchange : xQuad ≤ 2*rDiff*rDiffGrad) (hJ : 0 ≤ jQuad) (hProj : yCost ≤ rCost) :
    -2*fockDiagonal ≤ 2040*δ ∧ xQuad ≤ 304*δ ∧
    2*(yCost-rCost) + t*(-2*fockDiagonal+xQuad-2*jQuad) ≤ singlesLoss*t*δ := by
  have hFock' := mul_le_mul
    (show 2*vP+kOp ≤ 17 by linarith) (show 2*eR ≤ 60*δ by linarith)
    (by positivity : 0 ≤ 2*eR) (by norm_num : (0 : ℝ) ≤ 17)
  have hDiag : -2*fockDiagonal ≤ 2040*δ := by linarith [neg_le_of_abs_le hFock]
  have hProd := mul_le_mul hRDiff hRGrad hGrad₀ (by positivity : 0 ≤ 8*Real.sqrt δ)
  rw [mul_sqrt_mul_sqrt δ hδ] at hProd
  have hQuad : xQuad ≤ 304*δ := by linarith
  have hLoss : -2*fockDiagonal+xQuad-2*jQuad ≤ singlesLoss*δ := by
    unfold singlesLoss
    linarith
  exact ⟨hDiag, hQuad, by nlinarith only [mul_le_mul_of_nonneg_left hLoss ht, hProj]⟩

/-- Step 14. The form is the sum of the five shifted Fock response forms.
Here the response equation uses the occupied-to-virtual Fock source. -/
theorem singles_square_completion {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x, 0 ≤ B x x) (y r : V) (t yCost force s : ℝ)
    (hOne : B y y = yCost) (hSolve : B r y = force) (hResponse : -2*B r r = s) :
    t^2*s ≤ 2*yCost + 4*t*force := by
  have h := square_form B hSym hPos y r (-t)
  rw [hOne, hSolve] at h
  have hh := congrArg (fun x : ℝ => t^2*x) hResponse
  nlinarith only [h, hh]

theorem angular_tail_constant :
    infiniteAngularUpper = (8*3*(45/2))/(3*(2-1/101)^2*100^3) := by
  norm_num [infiniteAngularUpper]

private theorem inverse_fourth_step (x : ℝ) (hx : 0 < x) :
    1/(x+1)^4 ≤ 1/(3*x^3)-1/(3*(x+1)^3) := by
  have hx' : 0 < x+1 := by linarith
  apply (mul_le_mul_iff_right₀ (show 0 < 3*x^3*(x+1)^4 by positivity)).1
  calc
    _ = 3*x^3 := by field_simp [hx'.ne']
    _ ≤ (x+1)^4-x^3*(x+1) := by nlinarith only [sq_nonneg x, hx.le]
    _ = _ := by field_simp [hx.ne', hx'.ne']

/-- The integrated Hardy bound in channel `l = j+101` sums to the
rational infinite remainder in the certificate. The telescoping
majorant integrates `x⁻⁴` starting at 100. -/
theorem angular_tail_sum (contribution : ℕ → ℝ)
    (hNonneg : ∀ j, 0 ≤ contribution j)
    (hHardy : ∀ j, contribution j ≤
      (8*3*(45/2))/(((j : ℝ)+101)*((j : ℝ)+102)*(2*((j : ℝ)+101)-1)^2)) :
    (∑' j, contribution j) ≤ infiniteAngularUpper := by
  let a : ℝ := 2-1/101
  let c : ℝ := (8*3*(45/2))/a^2
  let g (j : ℕ) : ℝ := 1/(3*((j : ℝ)+100)^3)
  have ha : 0 < a := by norm_num [a]
  have hc : 0 ≤ c := by positivity
  have hPoint (j : ℕ) : contribution j ≤ c*(g j-g (j+1)) := by
    let l : ℝ := (j : ℝ)+101
    have hl : 101 ≤ l := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hl₀ : 0 < l := by linarith
    have hFactor : a*l ≤ 2*l-1 := by dsimp [a]; linarith
    have hFactorSq := pow_le_pow_left₀ (mul_nonneg ha.le hl₀.le) hFactor 2
    have hlSq : l*l ≤ l*(l+1) :=
      mul_le_mul_of_nonneg_left (by linarith) hl₀.le
    have hDen : a^2*l^4 ≤ l*(l+1)*(2*l-1)^2 := calc
      _ = (l*l)*(a*l)^2 := by ring
      _ ≤ _ := mul_le_mul hlSq hFactorSq (sq_nonneg _) (by positivity)
    have hTel : 1/l^4 ≤ g j-g (j+1) := by
      have hL : l = (j : ℝ)+100+1 := by dsimp [l]; ring
      have hj : ((↑(j+1) : ℝ)+100) = (j : ℝ)+100+1 := by push_cast; ring
      simpa only [g, hL, hj] using inverse_fourth_step ((j : ℝ)+100) (by positivity)
    calc
      contribution j ≤ (8*3*(45/2))/(l*(l+1)*(2*l-1)^2) := by
        simpa only [l, add_assoc, show (101 : ℝ)+1 = 102 by norm_num] using hHardy j
      _ ≤ (8*3*(45/2))/(a^2*l^4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDen
      _ = c*(1/l^4) := by dsimp [c]; rw [div_mul_div_comm, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTel hc
  apply Real.tsum_le_of_sum_range_le hNonneg
  intro N
  calc
    _ ≤ ∑ j ∈ Finset.range N, c*(g j-g (j+1)) := Finset.sum_le_sum fun j _ => hPoint j
    _ = c*(g 0-g N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ c*g 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [g]; positivity)) hc
    _ = _ := by norm_num [c, a, g, infiniteAngularUpper]

/-- Signed second-order data. `lowModes` covers `l ≤ 14`;
`middleMagnitude` covers `15 ≤ l ≤ 100` and `tailMagnitude` covers
`l > 100`. The joint enclosure is rounded after adding the analytic
tail, so its sharper endpoint is taken from the joint receipt. -/
structure MullerSturmianData where
  singles : ℝ
  magnitude : ℝ
  lowModes : ℝ
  finiteTrial : ℝ
  residual : ℝ
  middleMagnitude : ℝ
  tailMagnitude : ℝ
  singles_bound : singlesLower ≤ singles
  finite_trial_bound : mullerVariationalLower ≤ finiteTrial
  residual_bound : residual ≤ mullerResidualUpper
  resolvent_bound : finiteTrial - residual ≤ lowModes
  middle_bound : middleMagnitude ≤ finiteAngularUpper
  tailContribution : ℕ → ℝ
  tail_nonneg : ∀ j, 0 ≤ tailContribution j
  tail_hardy : ∀ j, tailContribution j ≤
    (8*3*(45/2))/(((j : ℝ)+101)*((j : ℝ)+102)*(2*((j : ℝ)+101)-1)^2)
  tail_sum : tailMagnitude = ∑' j, tailContribution j
  high_angular_bound : middleMagnitude + tailMagnitude ≤ mullerHighAngularUpper
  angular_decomposition : -magnitude = lowModes - (middleMagnitude + tailMagnitude)

theorem muller_sturmian_offsets (C : MullerSturmianData) :
    mullerDoublesLower ≤ -C.magnitude ∧
    Muller_Z_independent_offset_lower ≤ C.singles-C.magnitude := by
  have he : mullerDoublesLower =
      mullerVariationalLower-mullerResidualUpper-mullerHighAngularUpper := by
    norm_num [mullerDoublesLower, mullerVariationalLower, mullerResidualUpper,
      mullerHighAngularUpper]
  have h := offset_constants.1
  have hDouble : mullerDoublesLower ≤ -C.magnitude := by
    linarith only [he, C.finite_trial_bound, C.residual_bound, C.resolvent_bound,
      C.high_angular_bound, C.angular_decomposition]
  exact ⟨hDouble, by linarith only [h, hDouble, C.singles_bound]⟩

theorem muller_angular_tail (C : MullerSturmianData) :
    C.tailMagnitude ≤ (8*3*(45/2))/(3*(2-1/101)^2*100^3) ∧
    C.middleMagnitude+C.tailMagnitude ≤ finiteAngularUpper+infiniteAngularUpper :=
  let hTail := C.tail_sum.le.trans (angular_tail_sum C.tailContribution C.tail_nonneg C.tail_hardy)
  ⟨angular_tail_constant ▸ hTail, add_le_add C.middle_bound hTail⟩

/-- Step 15. Combine the signed remainder estimates and absorb the loss
in the scaled energy. The estimates for the two squares have the same
reference determinant and the same `δ`. -/
theorem muller_lower_scaled {t δ energy s m singlesModel virtualModel : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hLoc : δ ≤ localizationCoeff*t^2)
    (hEnergy : scaledCore t + singlesModel + virtualModel -
      (virtualLoss+singlesLoss)*t*δ ≤ energy)
    (hSingles : t^2*s ≤ singlesModel) (hVirtual : -(t^2*m) ≤ virtualModel)
    (hOffsets : Muller_Z_independent_offset_lower ≤ s-m) :
    scaledCore t + t^2*Muller_Z_independent_offset_lower - cMuller*t^3 ≤ energy := by
  have hLoss : (virtualLoss+singlesLoss)*t*δ ≤ cMuller*t^3 := by
    calc
      _ ≤ (totalLossMultiplier*t)*δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right loss_constants.2.2.2.2.2.1 ht) hδ
      _ ≤ (totalLossMultiplier*t)*(localizationCoeff*t^2) :=
        mul_le_mul_of_nonneg_left hLoc (mul_nonneg (by norm_num [totalLossMultiplier]) ht)
      _ = _ := by rw [loss_constants.2.2.2.2.2.2]; ring
  have hoff := mul_le_mul_of_nonneg_left hOffsets (sq_nonneg t)
  linarith only [hEnergy, hSingles, hVirtual, hoff, hLoss]

/-- Step 16a. Summing the ten one-body Hardy form bounds shifts the
constant `-10` to `-8` on subtracting the hydrogenic `-2`. -/
theorem shifted_ten_electron_form {h0 T n : ℝ}
    (h : T/4-10*n ≤ h0) :
    T/4-8*n ≤ h0-common_Z_squared_coefficient*n := by
  unfold common_Z_squared_coefficient
  linarith

theorem exact_trial_interaction_bound {T n d w : ℝ}
    (hKinetic : T/4-8*n ≤ d) (hPairs : w ≤ 45*n+(9/2)*T) :
    (9/2)*T ≤ 18*d+144*n ∧ w ≤ 189*n+18*d := by
  constructor <;> linarith

/-- Step 16b. Use ordered pairs and divide their sum by two. The diagonal
vanishes and each electron has nine distinct partners. -/
theorem ten_electron_pair_bound (kinetic : Fin 10 → ℝ) (pair : Fin 10 → Fin 10 → ℝ)
    (n : ℝ) (hDiag : ∀ i, pair i i = 0)
    (hPair : ∀ i j, i ≠ j → pair i j ≤ n+(kinetic i+kinetic j)/2) :
    (∑ i, ∑ j, pair i j)/2 ≤ 45*n+(9/2)*(∑ i, kinetic i) := by
  have hRow (i : Fin 10) :
      ∑ j, pair i j ≤ 9*n + (9*kinetic i + (∑ j, kinetic j)-kinetic i)/2 := by
    have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 10))) (pair i)
      (Finset.mem_univ i)
    rw [hDiag, add_zero] at hs
    rw [← hs]
    have hCard : ((Finset.univ.erase i).card : ℝ) = 9 := by simp
    have hk := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 10))) kinetic
      (Finset.mem_univ i)
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (n+(kinetic i+kinetic j)/2) :=
        Finset.sum_le_sum fun j hj => hPair i j (Finset.ne_of_mem_erase hj).symm
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
          hCard]
        linarith only [hk]
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hSum
  linarith only [hSum]

/-- Finite Hylleraas trial. `cross` is twice the real Coulomb overlap
with the core. The recorded functional value is `d + cross`. -/
structure ExactSturmianData where
  singlesValue : ℝ
  doublesValue : ℝ
  singlesNorm : ℝ
  doublesNorm : ℝ
  singlesCost : ℝ
  doublesCost : ℝ
  cross : ℝ
  kinetic : Fin 10 → ℝ
  pair : Fin 10 → Fin 10 → ℝ
  norm_pos : 0 < singlesNorm + doublesNorm
  singles_value : singlesTrialLower ≤ singlesValue ∧ singlesValue ≤ singlesTrialUpper
  doubles_value : doublesTrialLower ≤ doublesValue ∧ doublesValue ≤ doublesTrialUpper
  singles_norm : singlesNorm ≤ singlesNormUpper
  doubles_norm : doublesNorm ≤ doublesNormUpper
  singles_cost : singlesCost ≤ singlesCostUpper
  doubles_cost : doublesCost ≤ doublesCostUpper
  hylleraas : singlesValue+doublesValue = singlesCost+doublesCost+cross
  one_body : (∑ i, kinetic i)/4 - 10*(singlesNorm+doublesNorm) ≤
    (singlesCost+doublesCost) + common_Z_squared_coefficient*(singlesNorm+doublesNorm)
  kinetic_nonneg : ∀ i, 0 ≤ kinetic i
  pair_diag : ∀ i, pair i i = 0
  pair_hardy : ∀ i j, i ≠ j →
    pair i j ≤ (singlesNorm+doublesNorm)+(kinetic i+kinetic j)/2

namespace ExactSturmianData

noncomputable def n (C : ExactSturmianData) : ℝ := C.singlesNorm+C.doublesNorm
noncomputable def d (C : ExactSturmianData) : ℝ := C.singlesCost+C.doublesCost
noncomputable def A (C : ExactSturmianData) : ℝ := C.singlesValue+C.doublesValue
noncomputable def W (C : ExactSturmianData) : ℝ := (∑ i, ∑ j, C.pair i j)/2

end ExactSturmianData

theorem trial_receipt_constants :
    singlesNormUpper+doublesNormUpper = exact_trial_norm_squared_upper ∧
    singlesCostUpper+doublesCostUpper = exact_trial_one_body_cost_upper ∧
    189*exact_trial_norm_squared_upper + 18*exact_trial_one_body_cost_upper =
      exact_trial_interaction_remainder_upper ∧
    exact_trial_interaction_remainder_upper +
      (-(singlesTrialLower+doublesTrialLower))*exact_trial_norm_squared_upper ≤ cExact := by
  norm_num [singlesNormUpper, doublesNormUpper, exact_trial_norm_squared_upper,
    singlesCostUpper, doublesCostUpper, exact_trial_one_body_cost_upper,
    exact_trial_interaction_remainder_upper, singlesTrialLower, doublesTrialLower, cExact]

theorem exact_trial_certificate (C : ExactSturmianData) :
    C.A ≤ exact_Z_independent_offset_upper ∧
    C.W ≤ 189*C.n+18*C.d ∧ 189*C.n+18*C.d+|C.A| *C.n ≤ cExact := by
  have hn : C.n ≤ exact_trial_norm_squared_upper := by
    rw [← trial_receipt_constants.1]
    exact add_le_add C.singles_norm C.doubles_norm
  have hd : C.d ≤ exact_trial_one_body_cost_upper := by
    rw [← trial_receipt_constants.2.1]
    exact add_le_add C.singles_cost C.doubles_cost
  have hA : C.A ≤ exact_Z_independent_offset_upper := by
    rw [← offset_constants.2.1]
    exact add_le_add C.singles_value.2 C.doubles_value.2
  have hA₀ : C.A ≤ 0 := hA.trans (by norm_num [exact_Z_independent_offset_upper])
  have habs : |C.A| ≤ -(singlesTrialLower+doublesTrialLower) := by
    rw [abs_of_nonpos hA₀]
    exact neg_le_neg (add_le_add C.singles_value.1 C.doubles_value.1)
  have hKin := shifted_ten_electron_form C.one_body
  have hCost : (∑ i, C.kinetic i)/4-8*C.n ≤ C.d := by
    simpa only [add_sub_cancel_right, ExactSturmianData.n, ExactSturmianData.d] using hKin
  have hPair := ten_electron_pair_bound C.kinetic C.pair C.n C.pair_diag C.pair_hardy
  have hW := (exact_trial_interaction_bound hCost hPair).2
  have hProd := mul_le_mul habs hn C.norm_pos.le
    (by norm_num [singlesTrialLower, doublesTrialLower] :
      0 ≤ -(singlesTrialLower+doublesTrialLower))
  refine ⟨hA, hW, ?_⟩
  linarith only [hProd, hn, hd, trial_receipt_constants.2.2.1,
    trial_receipt_constants.2.2.2]

/-- Step 17a. Expand the trial Rayleigh quotient and subtract the
charge-scaled core energy. The identity is for an orthogonal increment
with squared norm `n`, one-body cost `d`, and Coulomb overlap `cross`. -/
theorem trial_rayleigh_identity {Z : ℝ} (hZ : 0 < Z) (C : ExactSturmianData) :
    Z^2 * ((common_Z_squared_coefficient + (1/Z)^2 *
        (C.d + common_Z_squared_coefficient*C.n) +
        (1/Z)*(common_Z_coefficient+(1/Z)*C.cross+(1/Z)^2*C.W)) /
        (1+(1/Z)^2*C.n)) =
      commonBaseline Z + (C.A+(1/Z)*(C.W-common_Z_coefficient*C.n))/(1+(1/Z)^2*C.n) := by
  have hn : 0 < C.n := C.norm_pos
  have hDen : 0 < 1+(1/Z)^2*C.n := by positivity
  have hA : C.A = C.d+C.cross := C.hylleraas
  rw [hA, commonBaseline]
  apply mul_right_cancel₀ hDen.ne'
  calc
    _ = Z^2 * (common_Z_squared_coefficient + (1/Z)^2 *
        (C.d + common_Z_squared_coefficient*C.n) +
        (1/Z)*(common_Z_coefficient+(1/Z)*C.cross+(1/Z)^2*C.W)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hDen.ne']
    _ = _ := by
      rw [add_mul, div_mul_cancel₀ _ hDen.ne']
      field_simp [hZ.ne']
      ring

theorem normalized_offset_upper {t n A w e1 bound : ℝ}
    (ht : 0 ≤ t) (htOne : t ≤ 1) (hn : 0 ≤ n) (he1 : 0 ≤ e1)
    (hBound : 0 ≤ bound) (hW : w ≤ bound) :
    (A+t*(w-e1*n))/(1+t^2*n) ≤ A+t*(bound+|A| *n) := by
  have htn : 0 ≤ t^2*n := mul_nonneg (sq_nonneg _) hn
  apply (div_le_iff₀ (show 0 < 1+t^2*n by linarith)).2
  have hw' : t*(w-e1*n) ≤ t*bound :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg he1 hn]) ht
  have hSquare : t^2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr htOne)]
  have hCorrection : -(A*(t^2*n)) ≤ t*(|A| *n) := by
    have h := mul_le_mul_of_nonneg_right (neg_le_abs A) htn
    have h' := mul_le_mul_of_nonneg_right hSquare (mul_nonneg (abs_nonneg A) hn)
    nlinarith only [h, h']
  have hr := mul_nonneg
    (mul_nonneg ht (add_nonneg hBound (mul_nonneg (abs_nonneg A) hn))) htn
  nlinarith only [hw', hCorrection, hr]

private theorem inverse_charge {Z : ℝ} (hZ : (Z_min : ℝ) ≤ Z) :
    0 < Z ∧ 0 < 1/Z ∧ 1/Z ≤ 1/1000000 := by
  have h : (1000000 : ℝ) ≤ Z := hZ
  have hp : 0 < Z := by linarith
  exact ⟨hp, one_div_pos.mpr hp, one_div_le_one_div_of_le (by norm_num) h⟩

/-- Step 17b. Apply the interval receipt to the actual normalized
ten-electron trial. -/
theorem exact_trial_rayleigh_upper {Z : ℝ} (hZ : (Z_min : ℝ) ≤ Z) (C : ExactSturmianData) :
    commonBaseline Z + (C.A+(1/Z)*(C.W-common_Z_coefficient*C.n))/(1+(1/Z)^2*C.n) ≤
    commonBaseline Z + exact_Z_independent_offset_upper+cExact/Z := by
  obtain ⟨_, ht, htMax⟩ := inverse_charge hZ
  obtain ⟨hA, hW, hC⟩ := exact_trial_certificate C
  have hOne : 1/Z ≤ 1 := htMax.trans (by norm_num)
  have hE1 : 0 ≤ common_Z_coefficient := by norm_num [common_Z_coefficient]
  have hK : (∑ i, C.kinetic i)/4 - 8*C.n ≤ C.d := by
    simpa only [add_sub_cancel_right, ExactSturmianData.n, ExactSturmianData.d] using
      shifted_ten_electron_form C.one_body
  have hT : 0 ≤ ∑ i, C.kinetic i := Finset.sum_nonneg fun i _ => C.kinetic_nonneg i
  have hn : 0 < C.n := C.norm_pos
  have hW₀ : 0 ≤ 189*C.n+18*C.d := by linarith only [hn, hK, hT]
  have h := normalized_offset_upper (A := C.A) ht.le hOne hn.le hE1 hW₀ hW
  have hc := mul_le_mul_of_nonneg_left hC ht.le
  nlinarith only [h, hc, hA, show (1/Z)*cExact = cExact/Z by ring]

/-- Translated Hardy for the fixed rank-five core. -/
structure CoreCoulombData where
  potential : ℝ
  exchangeOp : ℝ
  exchangeHS : ℝ
  hardy_potential : potential ≤ 2*Real.sqrt (5*2)
  op_le_hs : exchangeOp ≤ exchangeHS
  hardy_exchange : exchangeHS ≤ 2*Real.sqrt 2

/-- Scalar compressions at a spherical spin-reduced admissible density.
The spectral and Hardy fields precede the low-energy estimates. -/
structure LocalizationData (t candidate : ℝ) (P : CoreCoulombData) where
  delta : ℝ
  e : ℝ
  costVirtual : ℝ
  costCoreHoles : ℝ
  gammaTraceNorm : ℝ
  gammaOp : ℝ
  gammaHS : ℝ
  aHS : ℝ
  qGrad : ℝ
  pGrad : ℝ
  aGrad : ℝ
  directCross : ℝ
  directQuad : ℝ
  exchangeCross : ℝ
  exchangeQuad : ℝ
  e_nonneg : 0 ≤ e
  e_le_trace : e ≤ 5
  core_cost : 0 ≤ costCoreHoles
  spectral_cost : (-1/18 - (-1/8) : ℝ)*e ≤ costVirtual
  split_cost : delta = costVirtual+costCoreHoles
  trace_nonneg : 0 ≤ gammaTraceNorm
  trace_norm : gammaTraceNorm ≤ 2*e+2*Real.sqrt (5*e)
  op_norm : gammaOp ≤ gammaHS
  hs_norm : gammaHS^2 ≤ 2*e
  sqrt_hs_nonneg : 0 ≤ aHS
  sqrt_hs : aHS^2 ≤ 2*e
  grad_nonneg : 0 ≤ aGrad
  grad_virtual : qGrad^2/4-(7/8)*e ≤ costVirtual
  grad_core : pGrad^2 ≤ 2*aHS^2
  grad_split : aGrad ≤ qGrad+pGrad
  direct_cross : |directCross| ≤ P.potential*gammaTraceNorm
  direct_positive : 0 ≤ directQuad
  exchange_cross : |exchangeCross| ≤ P.exchangeHS*aHS
  hardy_exchange : exchangeQuad ≤ 2*aHS*aGrad
  expansion : candidate-scaledCore t =
    2*delta+t*(4*directCross+2*directQuad-2*exchangeCross-exchangeQuad)

/-- Trace and norm data of the half-occupation cut. The rank inequalities
are the two injective restrictions of the spectral projections on
each invariant angular sector. -/
structure RoundingData {t candidate : ℝ} {P : CoreCoulombData}
    (D : LocalizationData t candidate P) where
  eta : ℝ
  w : ℝ
  eR : ℝ
  kineticQ : ℝ
  kineticB : ℝ
  costB : ℝ
  rDiffHS : ℝ
  rGrad : ℝ
  rDiffGrad : ℝ
  rQGrad : ℝ
  rPDiffGrad : ℝ
  bHS : ℝ
  bGrad : ℝ
  ranks : ℕ → ℕ
  eta_nonneg : 0 ≤ eta
  ky_fan : eta ≤ D.e
  w_nonneg : 0 ≤ w
  occupied_bound : (1-eta)*w ≤ D.delta
  spectral_bound : (5/72)*eR ≤ w
  kinetic_bound : kineticQ/4-(7/8)*eR ≤ w
  cut_forward : D.gammaOp < 1/2 → ∀ l, ranks l ≤ coreAngularRank l
  cut_backward : D.gammaOp < 1/2 → ∀ l, coreAngularRank l ≤ ranks l
  r_diff_hs : rDiffHS^2 ≤ 2*eR
  r_grad_nonneg : 0 ≤ rGrad
  r_grad_virtual : rQGrad^2 ≤ kineticQ
  r_grad : rGrad ≤ Real.sqrt 2+rQGrad
  r_diff_grad_nonneg : 0 ≤ rDiffGrad
  r_diff_grad_core : rPDiffGrad^2 ≤ 2*eR
  r_diff_grad : rDiffGrad ≤ rQGrad+rPDiffGrad
  eR_nonneg : 0 ≤ eR
  b_hs_nonneg : 0 ≤ bHS
  b_hs : bHS^2 ≤ eta
  b_grad_nonneg : 0 ≤ bGrad
  b_grad : bGrad^2 ≤ kineticB
  tail_cost : costB ≤ D.delta
  kinetic_b : kineticB/4-(7/8)*eta ≤ costB

/-- A form domain with one candidate vector and the resolvent response.
The diagonal and response evaluations link the form to the scalar traces. -/
structure ResolvedForm (quadratic source responseEnergy : ℝ) where
  Domain : Type
  [additive : AddCommGroup Domain]
  [scalar : Module ℝ Domain]
  form : LinearMap.BilinForm ℝ Domain
  point : Domain
  response : Domain
  symmetric : ∀ x y, form x y = form y x
  positive : ∀ x, 0 ≤ form x x
  quadratic_eq : form point point = quadratic
  source_eq : form response point = source
  response_eq : form response response = responseEnergy

/-- Natural-orbital and virtual-compression data with the full and rounded
exchange expressed in the same natural-orbital basis. -/
structure VirtualData {t candidate : ℝ} {P : CoreCoulombData}
    {D : LocalizationData t candidate P} (R : RoundingData D) (rounded magnitude : ℝ) where
  trDH : ℝ
  trDU2 : ℝ
  trQDB : ℝ
  trPDB : ℝ
  bDiff : ℝ
  potentialR : ℝ
  jCross : ℝ
  jQuad : ℝ
  kU : ℝ
  crossDiff : ℝ
  xB : ℝ
  xR : ℝ
  occupationRoot : ℕ → ℝ
  roundedRoot : ℕ → ℝ
  pairCoulomb : ℕ × ℕ → ℝ
  compression : trDU2 ≤ trQDB
  core_leak : -(3/8)*R.eR*R.eta ≤ trPDB
  trace_split : R.costB = trQDB+trPDB
  hole_cost : trDH ≤ R.w*R.eta
  b_diff_nonneg : 0 ≤ bDiff
  b_leak : bDiff ≤ 2*Real.sqrt (R.eR*R.eta)
  hardy_potential : potentialR ≤ 2*Real.sqrt (5*R.rGrad^2)
  direct_cross : |jCross| ≤ potentialR*R.eta
  direct_positive : 0 ≤ jQuad
  hardy_cross : |crossDiff| ≤ 2*R.rDiffGrad*R.bHS+P.exchangeHS*bDiff
  hardy_b : xB ≤ 2*R.bHS*R.bGrad
  pair_positive : ∀ i, 0 ≤ pairCoulomb i
  occupation_nonneg : ∀ i, 0 ≤ occupationRoot i
  occupation_order : ∀ i, occupationRoot i ≤ roundedRoot i
  exchange_summable : Summable (fun p : ℕ × ℕ =>
    pairCoulomb p * (occupationRoot p.1*occupationRoot p.2))
  rounded_summable : Summable (fun p : ℕ × ℕ =>
    pairCoulomb p * (roundedRoot p.1*roundedRoot p.2))
  rounded_exchange : (∑' p : ℕ × ℕ, pairCoulomb p * (roundedRoot p.1*roundedRoot p.2)) =
    xR+2*(kU+crossDiff)+xB
  expansion : candidate-rounded = 2*R.costB-2*trDH+t*(4*jCross+2*jQuad+xR -
    ∑' p : ℕ × ℕ, pairCoulomb p * (occupationRoot p.1*occupationRoot p.2))
  lyapunov : ResolvedForm (2*trDU2) kU magnitude

/-- Singles projection and Fock expansion about the fixed core.
`qPart` and `pPart` use positive complementary weights `D` and `-D`. -/
structure SinglesData {t candidate : ℝ} {P : CoreCoulombData}
    {D : LocalizationData t candidate P} (R : RoundingData D) (rounded singles : ℝ) where
  rCost : ℝ
  yCost : ℝ
  qPart : ℝ
  pPart : ℝ
  yQ : ℝ
  yP : ℝ
  diagonal : ℝ
  force : ℝ
  xQuad : ℝ
  jQuad : ℝ
  projection_q : yQ ≤ qPart
  projection_p : yP ≤ pPart
  rounded_cost : rCost = qPart+pPart
  singles_cost : yCost = yQ+yP
  fock_bound : |diagonal| ≤ (2*P.potential+P.exchangeOp)*(2*R.eR)
  hardy_exchange : xQuad ≤ 2*R.rDiffHS*R.rDiffGrad
  direct_positive : 0 ≤ jQuad
  expansion : rounded-scaledCore t = 2*rCost+t*(2*diagonal+4*force+2*jQuad-xQuad)
  resolvent : ResolvedForm yCost force (-(singles/2))

/-- The form expansions share the same spherical density, rounded
projection and reference energy. -/
structure LowEnergyForms (t candidate : ℝ) (P : CoreCoulombData) (C : MullerSturmianData) where
  rounded : ℝ
  localized : LocalizationData t candidate P
  rounding : RoundingData localized
  virtual : (∀ l, rounding.ranks l = coreAngularRank l) →
    VirtualData rounding rounded C.magnitude
  singles : (∀ l, rounding.ranks l = coreAngularRank l) →
    SinglesData rounding rounded C.singles

private theorem low_energy_candidate {t candidate : ℝ} {P : CoreCoulombData}
    {C : MullerSturmianData}
    (ht : 0 < t) (htMax : t ≤ 1/1000000) (hLow : candidate ≤ scaledCore t)
    (F : LowEnergyForms t candidate P C) :
    scaledCore t+t^2*Muller_Z_independent_offset_lower-cMuller*t^3 ≤ candidate := by
  let D := F.localized
  let R := F.rounding
  obtain ⟨hVP, hKOp, hKHS⟩ := core_coulomb P.hardy_potential P.op_le_hs P.hardy_exchange
  obtain ⟨hδ, he⟩ := spectral_gap D.e_nonneg D.core_cost D.spectral_cost D.split_cost
  have hGradQ : D.qGrad^2 ≤ 4*D.delta+(7/2)*D.e := by
    linarith only [D.grad_virtual, D.split_cost, D.core_cost]
  obtain ⟨hTrace, hTrace', hA, hAGrad⟩ := localization_norms hδ D.e_nonneg D.e_le_trace he
    D.trace_norm D.sqrt_hs hGradQ D.grad_core D.grad_split
  have hJ := D.direct_cross.trans (mul_le_mul_of_nonneg_right hVP D.trace_nonneg)
  have hX := D.exchange_cross.trans (mul_le_mul_of_nonneg_right hKHS D.sqrt_hs_nonneg)
  have hPre := prelocalization ht.le hδ D.grad_nonneg (hTrace.trans hTrace') hA hAGrad hJ
    D.direct_positive hX D.hardy_exchange D.expansion (sub_nonpos.mpr hLow)
  obtain ⟨hRoot, hLoc⟩ := prelocalization_quadratic ht htMax hδ hPre
  have hδSq := (localized_quadratic_loss ht.le htMax hδ hLoc).2
  obtain ⟨heCut, hCut⟩ := localized_spectral_cut ht.le htMax hLoc he D.op_norm D.hs_norm
  have hRanks := rounding_angular_multiplicities R.ranks hCut R.cut_forward R.cut_backward
  let V := F.virtual hRanks
  let S := F.singles hRanks
  obtain ⟨hη, hw, heR, hKQ⟩ := rounding hδ he heCut R.ky_fan R.w_nonneg R.occupied_bound
    R.spectral_bound R.kinetic_bound
  have hKineticB : R.kineticB ≤ 4*D.delta+(7/2)*R.eta := by
    linarith only [R.kinetic_b, R.tail_cost]
  obtain ⟨hRDiff, hRGrad, hRDiffGrad, hB, hBGrad⟩ := rounding_norms hδ htMax hRoot hη
    heR hKQ R.r_diff_hs R.r_grad_virtual R.r_grad R.r_diff_grad_core R.r_diff_grad
    R.b_hs R.b_grad hKineticB
  have hExchange := exchange_monotonicity V.occupationRoot V.roundedRoot V.pairCoulomb
    V.pair_positive V.occupation_nonneg V.occupation_order V.exchange_summable V.rounded_summable
  rw [V.rounded_exchange] at hExchange
  have hProj := virtual_projection hδ R.eta_nonneg hη hw heR V.compression V.core_leak
    V.trace_split V.hole_cost V.b_leak
  have hCross : |V.crossDiff| ≤ 2*R.rDiffGrad*R.bHS+3*V.bDiff := V.hardy_cross.trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hKHS V.b_diff_nonneg))
  have hOne : 2*V.trDU2-2*R.costB+2*V.trDH ≤ 400*D.delta^2 := by
    linarith only [hProj.1]
  have hVR := (virtual_remainder ht.le hδ R.eta_nonneg R.b_hs_nonneg R.b_grad_nonneg hη
    ⟨R.r_grad_nonneg, hRGrad⟩ V.hardy_potential hRDiffGrad hB hBGrad hProj.2
    V.direct_cross V.direct_positive hCross V.hardy_b hOne hδSq).2.2.2
  have hV : 2*V.trDU2-2*t*V.kU-virtualLoss*t*D.delta ≤ candidate-F.rounded := by
    nlinarith only [hVR, V.expansion, mul_le_mul_of_nonneg_left hExchange ht.le]
  have hSCost := singles_projection S.projection_q S.projection_p S.rounded_cost S.singles_cost
  have hSR := (singles_remainder ht.le hδ R.eR_nonneg R.r_diff_grad_nonneg heR hVP
    (hKOp.trans hKHS) hRDiff hRDiffGrad S.fock_bound S.hardy_exchange S.direct_positive
    hSCost).2.2
  have hS : 2*S.yCost+4*t*S.force-singlesLoss*t*D.delta ≤ F.rounded-scaledCore t := by
    nlinarith only [hSR, S.expansion]
  let _ := V.lyapunov.additive
  let _ := V.lyapunov.scalar
  have hVSq := virtual_square_completion V.lyapunov.form V.lyapunov.symmetric V.lyapunov.positive
    V.lyapunov.point V.lyapunov.response t V.trDU2 V.kU C.magnitude V.lyapunov.quadratic_eq
    V.lyapunov.source_eq V.lyapunov.response_eq
  let _ := S.resolvent.additive
  let _ := S.resolvent.scalar
  have hSSq := singles_square_completion S.resolvent.form S.resolvent.symmetric S.resolvent.positive
    S.resolvent.point S.resolvent.response t S.yCost S.force C.singles S.resolvent.quadratic_eq
    S.resolvent.source_eq (by linarith only [S.resolvent.response_eq])
  apply muller_lower_scaled ht.le hδ hLoc _ hSSq hVSq (muller_sturmian_offsets C).2
  linarith only [hV, hS]

/-- The continuum interface at charge `Z`. The averaging input describes
simultaneous spatial rotation and spin averaging of the full density by
convexity. The resulting spherical per-spin density has trace five.
The exact domain contains nonzero antisymmetric ten-electron form vectors.
Their Rayleigh energies use the same hydrogenic core and Coulomb
perturbation as the finite variational trial. -/
structure NeonContinuumModel (Z : ℝ) (Density Spherical Exact : Type*) where
  muller : Density → ℝ
  sphericalEnergy : Spherical → ℝ
  bare : Density
  average : Density → Spherical
  averaging : ∀ γ, sphericalEnergy (average γ) ≤ muller γ
  bare_energy : muller bare = scaledCore (1/Z)
  core : CoreCoulombData
  mullerCertificate : MullerSturmianData
  low_energy : ∀ γ : Spherical, sphericalEnergy γ ≤ scaledCore (1/Z) →
    LowEnergyForms (1/Z) (sphericalEnergy γ) core mullerCertificate
  exactNormSq : Exact → ℝ
  exactOneBody : Exact → ℝ
  exactInteraction : Exact → ℝ
  exact_norm_pos : ∀ ψ, 0 < exactNormSq ψ
  exact_hydrogenic_lower : ∀ ψ, common_Z_squared_coefficient * exactNormSq ψ ≤ exactOneBody ψ
  exact_coulomb_nonneg : ∀ ψ, 0 ≤ exactInteraction ψ
  exactCertificate : ExactSturmianData
  trial : Exact
  trial_norm : exactNormSq trial = 1+(1/Z)^2*exactCertificate.n
  trial_one_body : exactOneBody trial = common_Z_squared_coefficient +
    (1/Z)^2*(exactCertificate.d+common_Z_squared_coefficient*exactCertificate.n)
  trial_coulomb : exactInteraction trial =
    common_Z_coefficient+(1/Z)*exactCertificate.cross+(1/Z)^2*exactCertificate.W

namespace NeonContinuumModel

variable {Z : ℝ} {Density Spherical Exact : Type*} (M : NeonContinuumModel Z Density Spherical Exact)

noncomputable def E_M : ℝ := sInf (range (fun γ => Z^2*M.muller γ))

noncomputable def exactRayleigh (ψ : Exact) : ℝ :=
  (M.exactOneBody ψ+(1/Z)*M.exactInteraction ψ)/M.exactNormSq ψ

noncomputable def E_0 : ℝ := sInf (range (fun ψ => Z^2*M.exactRayleigh ψ))

theorem muller_lower (hZ : (Z_min : ℝ) ≤ Z) :
    commonBaseline Z + Muller_Z_independent_offset_lower - cMuller/Z ≤ M.E_M := by
  obtain ⟨hz, ht, htMax⟩ := inverse_charge hZ
  apply le_csInf ⟨_, mem_range_self M.bare⟩
  rintro _ ⟨γ, rfl⟩
  have hS : scaledCore (1/Z)+(1/Z)^2*Muller_Z_independent_offset_lower-cMuller*(1/Z)^3 ≤
      M.sphericalEnergy (M.average γ) := by
    by_cases h : M.sphericalEnergy (M.average γ) ≤ scaledCore (1/Z)
    · exact low_energy_candidate ht htMax h (M.low_energy _ h)
    · have hOffset := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1/Z))
        (by norm_num [Muller_Z_independent_offset_lower] : Muller_Z_independent_offset_lower ≤ 0)
      have hError := mul_nonneg (by norm_num [cMuller] : 0 ≤ cMuller)
        (pow_nonneg ht.le 3)
      exact (by linarith only [hOffset, hError] : _ ≤ scaledCore (1/Z)).trans
        (le_of_not_ge h)
  have hRaw := mul_le_mul_of_nonneg_left (hS.trans (M.averaging γ)) (sq_nonneg Z)
  convert hRaw using 1
  unfold scaledCore commonBaseline
  field_simp [hz.ne']

theorem exact_upper (hZ : (Z_min : ℝ) ≤ Z) :
    M.E_0 ≤ commonBaseline Z + exact_Z_independent_offset_upper + cExact/Z := by
  obtain ⟨hz, ht, _⟩ := inverse_charge hZ
  have hb : BddBelow (range (fun ψ => Z^2*M.exactRayleigh ψ)) := by
    refine ⟨Z^2*common_Z_squared_coefficient, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    apply (le_div_iff₀ (M.exact_norm_pos ψ)).2
    exact (M.exact_hydrogenic_lower ψ).trans
      (le_add_of_nonneg_right (mul_nonneg ht.le (M.exact_coulomb_nonneg ψ)))
  refine (csInf_le hb (mem_range_self M.trial)).trans ?_
  unfold exactRayleigh
  rw [M.trial_norm, M.trial_one_body, M.trial_coulomb, trial_rayleigh_identity hz]
  exact exact_trial_rayleigh_upper hZ M.exactCertificate

end NeonContinuumModel

/-- Step 18. The integer cutoff is the ceiling of the exact rational
charge required for half the certified coefficient gap. -/
theorem finite_charge_cutoff :
    cMuller+cExact ≤ gap_cert*(Z0 : ℝ) ∧
    gap_cert*((Z0 : ℝ)-1) < cMuller+cExact := by
  norm_num [Z0, cMuller, cExact, gap_cert]

theorem muller_q2_neon_continuum_disproof
    {Z : ℝ} {Density Spherical Exact : Type*} (M : NeonContinuumModel Z Density Spherical Exact)
    (hZ : (Z0 : ℝ) ≤ Z) :
    gap_cert ≤ M.E_M-M.E_0 ∧ (6484/1000000 : ℝ) < M.E_M-M.E_0 ∧ M.E_0 < M.E_M := by
  have hMin : (Z_min : ℝ) ≤ Z := (by norm_num [Z_min, Z0] : (Z_min : ℝ) ≤ (Z0 : ℝ)).trans hZ
  have hz := (inverse_charge hMin).1
  have hg := offset_constants.2.2.2.2
  have hPos : 0 < gap_cert := hg.2.trans hg.1
  have hRem : (cMuller+cExact)/Z ≤ gap_cert := (div_le_iff₀ hz).2 <|
    finite_charge_cutoff.1.trans (mul_le_mul_of_nonneg_left hZ hPos.le)
  have hM := M.muller_lower hMin
  have hE := M.exact_upper hMin
  have hGap := offset_constants.2.2.1
  have hHalf := offset_constants.2.2.2.1
  rw [add_div] at hRem
  have hSep : gap_cert ≤ M.E_M-M.E_0 := by
    linarith only [hRem, hM, hE, hGap, hHalf]
  exact ⟨hSep, hg.1.trans_le hSep, sub_pos.mp (hPos.trans_le hSep)⟩

theorem muller_q2_neon_continuum_disproof_nat {Z : ℕ} {Density Spherical Exact : Type*}
    (M : NeonContinuumModel (Z : ℝ) Density Spherical Exact) (hZ : Z0 ≤ Z) :
    gap_cert ≤ M.E_M-M.E_0 ∧ (6484/1000000 : ℝ) < M.E_M-M.E_0 ∧ M.E_0 < M.E_M :=
  muller_q2_neon_continuum_disproof M (by exact_mod_cast hZ)

theorem muller_q2_neon_continuum_asymptotic {Density Spherical Exact : Type*}
    (M : ∀ Z : ℕ, NeonContinuumModel (Z : ℝ) Density Spherical Exact) :
    ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z → (M Z).E_0 < (M Z).E_M :=
  ⟨Z0, fun Z hZ => (muller_q2_neon_continuum_disproof_nat (M Z) hZ).2.2⟩

private noncomputable def numericCore : CoreCoulombData where
  potential := 0
  exchangeOp := 0
  exchangeHS := 0
  hardy_potential := by positivity
  op_le_hs := le_rfl
  hardy_exchange := by positivity

private noncomputable def numericMuller : MullerSturmianData where
  singles := singlesLower
  magnitude := -(mullerVariationalLower-mullerResidualUpper-finiteAngularUpper)
  lowModes := mullerVariationalLower-mullerResidualUpper
  finiteTrial := mullerVariationalLower
  residual := mullerResidualUpper
  middleMagnitude := finiteAngularUpper
  tailMagnitude := 0
  singles_bound := le_rfl
  finite_trial_bound := le_rfl
  residual_bound := le_rfl
  resolvent_bound := le_rfl
  middle_bound := le_rfl
  tailContribution := 0
  tail_nonneg := fun _ => le_rfl
  tail_hardy := by intro j; change (0 : ℝ) ≤ _; positivity
  tail_sum := by simp
  high_angular_bound := by norm_num [mullerHighAngularUpper, finiteAngularUpper]
  angular_decomposition := by simp

private noncomputable def numericLocalized (t : ℝ) :
    LocalizationData t (scaledCore t) numericCore where
  delta := 0
  e := 0
  costVirtual := 0
  costCoreHoles := 0
  gammaTraceNorm := 0
  gammaOp := 0
  gammaHS := 0
  aHS := 0
  qGrad := 0
  pGrad := 0
  aGrad := 0
  directCross := 0
  directQuad := 0
  exchangeCross := 0
  exchangeQuad := 0
  e_nonneg := le_rfl
  e_le_trace := by norm_num
  core_cost := le_rfl
  spectral_cost := by simp
  split_cost := by simp
  trace_nonneg := le_rfl
  trace_norm := by simp
  op_norm := le_rfl
  hs_norm := by simp
  sqrt_hs_nonneg := le_rfl
  sqrt_hs := by simp
  grad_nonneg := le_rfl
  grad_virtual := by simp
  grad_core := by simp
  grad_split := by simp
  direct_cross := by simp
  direct_positive := le_rfl
  exchange_cross := by simp
  hardy_exchange := by simp
  expansion := by simp

private noncomputable def numericRounding (t : ℝ) : RoundingData (numericLocalized t) where
  eta := 0
  w := 0
  eR := 0
  kineticQ := 0
  kineticB := 0
  costB := 0
  rDiffHS := 0
  rGrad := 0
  rDiffGrad := 0
  rQGrad := 0
  rPDiffGrad := 0
  bHS := 0
  bGrad := 0
  ranks := coreAngularRank
  eta_nonneg := le_rfl
  ky_fan := le_rfl
  w_nonneg := le_rfl
  occupied_bound := by simp [numericLocalized]
  spectral_bound := by simp
  kinetic_bound := by simp
  cut_forward := fun _ _ => le_rfl
  cut_backward := fun _ _ => le_rfl
  r_diff_hs := by simp
  r_grad_nonneg := le_rfl
  r_grad_virtual := by simp
  r_grad := by positivity
  r_diff_grad_nonneg := le_rfl
  r_diff_grad_core := by simp
  r_diff_grad := by simp
  eR_nonneg := le_rfl
  b_hs_nonneg := le_rfl
  b_hs := by simp
  b_grad_nonneg := le_rfl
  b_grad := by simp
  tail_cost := le_rfl
  kinetic_b := by simp

private noncomputable def numericResolved {a : ℝ} (ha : 0 ≤ a) : ResolvedForm 0 0 a where
  Domain := ℝ
  form :=
    { toFun := fun x => x • LinearMap.id
      map_add' := by intro x y; rw [add_smul]
      map_smul' := by intro x y; rw [smul_smul]; rfl }
  point := 0
  response := Real.sqrt a
  symmetric := by intro x y; change x*y = y*x; exact mul_comm x y
  positive := by intro x; change 0 ≤ x*x; exact mul_self_nonneg x
  quadratic_eq := by change (0 : ℝ)*0 = 0; simp
  source_eq := by change Real.sqrt a*0 = 0; simp
  response_eq := by change Real.sqrt a*Real.sqrt a = a; exact Real.mul_self_sqrt ha

private noncomputable def numericVirtual (t : ℝ) :
    VirtualData (numericRounding t) (scaledCore t) numericMuller.magnitude where
  trDH := 0
  trDU2 := 0
  trQDB := 0
  trPDB := 0
  bDiff := 0
  potentialR := 0
  jCross := 0
  jQuad := 0
  kU := 0
  crossDiff := 0
  xB := 0
  xR := 0
  occupationRoot := 0
  roundedRoot := 0
  pairCoulomb := 0
  compression := le_rfl
  core_leak := by simp [numericRounding]
  trace_split := by simp [numericRounding]
  hole_cost := by simp [numericRounding]
  b_diff_nonneg := le_rfl
  b_leak := by simp
  hardy_potential := by positivity
  direct_cross := by simp
  direct_positive := le_rfl
  hardy_cross := by simp [numericRounding]
  hardy_b := by simp [numericRounding]
  pair_positive := fun _ => le_rfl
  occupation_nonneg := fun _ => le_rfl
  occupation_order := fun _ => le_rfl
  exchange_summable := by simp
  rounded_summable := by simp
  rounded_exchange := by simp
  expansion := by simp [numericRounding]
  lyapunov := by
    simpa using numericResolved (a := numericMuller.magnitude)
      (by norm_num [numericMuller, mullerVariationalLower, mullerResidualUpper, finiteAngularUpper])

private noncomputable def numericSingles (t : ℝ) :
    SinglesData (numericRounding t) (scaledCore t) numericMuller.singles where
  rCost := 0
  yCost := 0
  qPart := 0
  pPart := 0
  yQ := 0
  yP := 0
  diagonal := 0
  force := 0
  xQuad := 0
  jQuad := 0
  projection_q := le_rfl
  projection_p := le_rfl
  rounded_cost := by simp
  singles_cost := by simp
  fock_bound := by simp [numericRounding]
  hardy_exchange := by simp [numericRounding]
  direct_positive := le_rfl
  expansion := by simp
  resolvent := numericResolved (by norm_num [numericMuller, singlesLower])

private noncomputable def numericExact : ExactSturmianData where
  singlesValue := singlesTrialUpper
  doublesValue := doublesTrialUpper
  singlesNorm := singlesNormUpper
  doublesNorm := doublesNormUpper
  singlesCost := singlesCostUpper
  doublesCost := doublesCostUpper
  cross := singlesTrialUpper+doublesTrialUpper-(singlesCostUpper+doublesCostUpper)
  kinetic := 0
  pair := fun i j => if i = j then 0 else 1
  norm_pos := by norm_num [singlesNormUpper, doublesNormUpper]
  singles_value := ⟨by norm_num [singlesTrialLower, singlesTrialUpper], le_rfl⟩
  doubles_value := ⟨by norm_num [doublesTrialLower, doublesTrialUpper], le_rfl⟩
  singles_norm := le_rfl
  doubles_norm := le_rfl
  singles_cost := le_rfl
  doubles_cost := le_rfl
  hylleraas := by ring
  one_body := by norm_num [common_Z_squared_coefficient, singlesCostUpper, doublesCostUpper,
    singlesNormUpper, doublesNormUpper]
  kinetic_nonneg := fun _ => le_rfl
  pair_diag := by simp
  pair_hardy := by
    intro i j hij
    simp only [hij, ite_false, Pi.zero_apply, add_zero, zero_div]
    norm_num [singlesNormUpper, doublesNormUpper]

private theorem numericExact_W : numericExact.W = 45 := by
  unfold ExactSturmianData.W
  norm_num [numericExact, Fin.sum_univ_succ]

private theorem numericTrialCoulomb_nonneg {t : ℝ} (ht : 0 ≤ t) (htMax : t ≤ 1/1000000) :
    0 ≤ common_Z_coefficient+t*numericExact.cross+t^2*numericExact.W := by
  have hCross : -32 ≤ numericExact.cross := by
    norm_num [numericExact, singlesTrialUpper, doublesTrialUpper, singlesCostUpper,
      doublesCostUpper]
  have h := mul_le_mul_of_nonneg_left hCross ht
  have hp := mul_nonneg (sq_nonneg t) (show 0 ≤ numericExact.W by rw [numericExact_W]; norm_num)
  norm_num [common_Z_coefficient]
  linarith only [htMax, h, hp]

private noncomputable def numericModel (Z : ℝ) (hZ : (Z_min : ℝ) ≤ Z) :
    NeonContinuumModel Z Unit Unit Bool where
  muller := fun _ => scaledCore (1/Z)
  sphericalEnergy := fun _ => scaledCore (1/Z)
  bare := ()
  average := fun _ => ()
  averaging := fun _ => le_rfl
  bare_energy := rfl
  core := numericCore
  mullerCertificate := numericMuller
  low_energy := fun _ _ => ⟨scaledCore (1/Z), numericLocalized _, numericRounding _,
    (fun _ => numericVirtual _), (fun _ => numericSingles _)⟩
  exactNormSq := fun ψ => if ψ then 1+(1/Z)^2*numericExact.n else 1
  exactOneBody := fun ψ => if ψ then common_Z_squared_coefficient +
    (1/Z)^2*(numericExact.d+common_Z_squared_coefficient*numericExact.n)
    else common_Z_squared_coefficient
  exactInteraction := fun ψ => if ψ then
    common_Z_coefficient+(1/Z)*numericExact.cross+(1/Z)^2*numericExact.W
    else common_Z_coefficient
  exact_norm_pos := by
    intro ψ
    cases ψ
    · simp
    · have hn : 0 < numericExact.n := numericExact.norm_pos
      simpa only [ite_true] using
        (show 0 < 1+(1/Z)^2*numericExact.n by positivity)
  exact_hydrogenic_lower := by
    have hd : 0 ≤ numericExact.d := by
      norm_num [numericExact, ExactSturmianData.d, singlesCostUpper, doublesCostUpper]
    have hp := mul_nonneg (sq_nonneg (1/Z)) hd
    intro ψ
    cases ψ
    · simp
    · simp only [ite_true]
      nlinarith only [hp]
  exact_coulomb_nonneg := by
    intro ψ
    cases ψ
    · norm_num [common_Z_coefficient]
    · exact numericTrialCoulomb_nonneg (inverse_charge hZ).2.1.le (inverse_charge hZ).2.2
  exactCertificate := numericExact
  trial := true
  trial_norm := rfl
  trial_one_body := rfl
  trial_coulomb := rfl

/-- A concrete real-scalar realization of the interface, with the
reference and Hylleraas trial evaluated as two exact-domain points. -/
theorem neon_continuum_model_nonvacuous (Z : ℝ) (hZ : (Z_min : ℝ) ≤ Z) :
    Nonempty (NeonContinuumModel Z Unit Unit Bool) :=
  ⟨numericModel Z hZ⟩

end MullerQ2NeonContinuum
