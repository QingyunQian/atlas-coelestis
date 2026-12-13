import ChemPaperLib.Electrochemistry.ButlerVolmer
import ChemPaperLib.SurfaceAndCatalysis.Simplex
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations

open Filter
open scoped Topology

noncomputable section

def decadeVoltage (f : ℝ) : ℝ := Real.log 10 / f

def apparentAlpha (f : ℝ) (j : ℝ → ℝ) (η : ℝ) : ℝ :=
  (1 / f) * (deriv j η / j η)

def localTafelSlope (f : ℝ) (j : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.log 10 / (f * apparentAlpha f j η)

def reactionOrder (j : ℝ → ℝ → ℝ) (c η : ℝ) : ℝ :=
  c * deriv (fun c' => j c' η) c / j c η

def log10Current (j : ℝ → ℝ) (η : ℝ) : ℝ := Real.log (j η) / Real.log 10

def kouteckyLevichCurrent (jk : ℝ → ℝ) (jL η : ℝ) : ℝ := jk η * jL / (jk η + jL)

variable {f η j' : ℝ} {j : ℝ → ℝ}

theorem decadeVoltage_pos (hf : 0 < f) : 0 < decadeVoltage f :=
  div_pos (Real.log_pos (by norm_num)) hf

theorem apparentAlpha_eq_of_hasDerivAt (hj : HasDerivAt j j' η) :
    apparentAlpha f j η = (1 / f) * (j' / j η) := by
  rw [apparentAlpha, hj.deriv]

theorem hasDerivAt_log_of_hasDerivAt (hj : HasDerivAt j j' η) (hp : 0 < j η) :
    HasDerivAt (fun x => Real.log (j x)) (j' / j η) η :=
  hj.log hp.ne'

theorem hasDerivAt_log10Current_eq_inv_localTafelSlope (hj : HasDerivAt j j' η)
    (hf : 0 < f) (hp : 0 < j η) (hd : 0 < j') :
    HasDerivAt (log10Current j) (localTafelSlope f j η)⁻¹ η := by
  have h := (hasDerivAt_log_of_hasDerivAt hj hp).div_const (Real.log 10)
  have hpos : 0 < localTafelSlope f j η := by
    unfold localTafelSlope
    rw [apparentAlpha_eq_of_hasDerivAt hj]
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  apply h.congr_deriv
  rw [← one_div]
  apply (eq_div_iff hpos.ne').2
  rw [localTafelSlope, apparentAlpha_eq_of_hasDerivAt hj]
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  field_simp

theorem localTafelSlope_eq_decadeVoltage_div_alpha :
    localTafelSlope f j η = decadeVoltage f / apparentAlpha f j η := by
  rw [localTafelSlope, decadeVoltage, div_div]

theorem localTafelSlope_pos (hf : 0 < f) (ha : 0 < apparentAlpha f j η) :
    0 < localTafelSlope f j η :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos hf ha)

private theorem cardinal_iff (hf : 0 < f) (a : ℝ) :
    apparentAlpha f j η = a ↔ localTafelSlope f j η = decadeVoltage f / a := by
  simp [localTafelSlope_eq_decadeVoltage_div_alpha, div_eq_mul_inv, (decadeVoltage_pos hf).ne']

theorem cardinal_tafel_120 (hf : 0 < f) :
    apparentAlpha f j η = 1 / 2 ↔ localTafelSlope f j η = 2 * decadeVoltage f := by
  simpa [div_eq_mul_inv, mul_comm] using (cardinal_iff (j := j) (η := η) hf (1 / 2))

theorem cardinal_tafel_60 (hf : 0 < f) :
    apparentAlpha f j η = 1 ↔ localTafelSlope f j η = decadeVoltage f := by
  simpa using (cardinal_iff (j := j) (η := η) hf 1)

theorem cardinal_tafel_40 (hf : 0 < f) :
    apparentAlpha f j η = 3 / 2 ↔ localTafelSlope f j η = (2 / 3) * decadeVoltage f := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
    (cardinal_iff (j := j) (η := η) hf (3 / 2))

theorem cardinal_tafel_30 (hf : 0 < f) :
    apparentAlpha f j η = 2 ↔ localTafelSlope f j η = (1 / 2) * decadeVoltage f := by
  simpa [div_eq_mul_inv, mul_comm] using (cardinal_iff (j := j) (η := η) hf 2)

theorem log_ten_bounds :
    (23025 / 10000 : ℝ) < Real.log 10 ∧ Real.log 10 < (23026 / 10000 : ℝ) := by
  rw [Real.log_ten_eq]
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

section Calibration

local notation "fRT" => (96485.33212 / (8.314462618 * 298.15) : ℝ)

theorem room_temp_decadeVoltage_bounds :
    591 / 10000 < decadeVoltage fRT ∧ decadeVoltage fRT < 592 / 10000 := by
  obtain ⟨hl, hu⟩ := log_ten_bounds
  norm_num [decadeVoltage]
  constructor <;> linarith

theorem room_temp_tafel_120_bounds :
    0.1182 < 2 * decadeVoltage fRT ∧ 2 * decadeVoltage fRT < 0.1184 := by
  obtain ⟨hl, hu⟩ := room_temp_decadeVoltage_bounds
  constructor <;> linarith

theorem room_temp_tafel_40_bounds :
    0.0394 < (2 / 3) * decadeVoltage fRT ∧ (2 / 3) * decadeVoltage fRT < 0.0395 := by
  obtain ⟨hl, hu⟩ := room_temp_decadeVoltage_bounds
  constructor <;> linarith

theorem room_temp_tafel_30_bounds :
    0.02955 < (1 / 2) * decadeVoltage fRT ∧ (1 / 2) * decadeVoltage fRT < 0.0296 := by
  obtain ⟨hl, hu⟩ := room_temp_decadeVoltage_bounds
  constructor <;> linarith

end Calibration

section AlphaRules

variable {k : ℝ → ℝ} {k' a : ℝ}

theorem apparentAlpha_mul (hj : HasDerivAt j j' η) (hk : HasDerivAt k k' η)
    (hjp : 0 < j η) (hkp : 0 < k η) :
    apparentAlpha f (fun x => j x * k x) η = apparentAlpha f j η + apparentAlpha f k η := by
  rw [apparentAlpha_eq_of_hasDerivAt (j := fun x => j x * k x) (hj.mul hk), apparentAlpha_eq_of_hasDerivAt hj,
    apparentAlpha_eq_of_hasDerivAt hk]
  field_simp

theorem apparentAlpha_const_mul (hj : HasDerivAt j j' η) (ha : 0 < a) (hp : 0 < j η) :
    apparentAlpha f (fun x => a * j x) η = apparentAlpha f j η := by
  rw [apparentAlpha_eq_of_hasDerivAt (hj.const_mul a), apparentAlpha_eq_of_hasDerivAt hj]
  field_simp

theorem apparentAlpha_pow (hj : HasDerivAt j j' η) (hp : 0 < j η) (n : ℕ) :
    apparentAlpha f (fun x => j x ^ n) η = n * apparentAlpha f j η := by
  rw [apparentAlpha_eq_of_hasDerivAt (j := fun x => j x ^ n) (hj.pow n), apparentAlpha_eq_of_hasDerivAt hj]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_one_sub_one, pow_succ]
    field_simp

theorem apparentAlpha_div (hj : HasDerivAt j j' η) (hk : HasDerivAt k k' η)
    (hjp : 0 < j η) (hkp : 0 < k η) :
    apparentAlpha f (fun x => j x / k x) η = apparentAlpha f j η - apparentAlpha f k η := by
  rw [apparentAlpha_eq_of_hasDerivAt (hj.fun_div hk hkp.ne'), apparentAlpha_eq_of_hasDerivAt hj,
    apparentAlpha_eq_of_hasDerivAt hk]
  field_simp

private theorem apparentAlpha_scaled_exp (hf : 0 < f) (ha : 0 < a) (b : ℝ) :
    apparentAlpha f (fun x => a * Real.exp (b * f * x)) η = b := by
  have he := (hasDerivAt_const_mul (x := η) (b * f)).exp
  rw [apparentAlpha_const_mul he ha (Real.exp_pos _), apparentAlpha_eq_of_hasDerivAt he]
  field_simp

theorem apparentAlpha_bvForward {k0 : ℝ} (hk : 0 < k0) (hf : 0 < f) (β : ℝ) :
    apparentAlpha f (bvForward k0 β f) η = β :=
  apparentAlpha_scaled_exp hf hk β

theorem apparentAlpha_bvReverse {k0 : ℝ} (hk : 0 < k0) (hf : 0 < f) (β : ℝ) :
    apparentAlpha f (bvReverse k0 β f) η = -(1 - β) :=
  apparentAlpha_scaled_exp hf hk (-(1 - β))

theorem apparentAlpha_eq_of_eq_fun (h : ∀ x, j x = k x) :
    apparentAlpha f j η = apparentAlpha f k η := by rw [funext h]

end AlphaRules

section OrderRules

variable {u v : ℝ → ℝ → ℝ} {c u' v' a : ℝ}

theorem reactionOrder_eq_of_hasDerivAt (hu : HasDerivAt (fun x => u x η) u' c) :
    reactionOrder u c η = c * u' / u c η := by rw [reactionOrder, hu.deriv]

private theorem reactionOrder_slice (w : ℝ → ℝ → ℝ) :
    reactionOrder w c η = c * apparentAlpha 1 (fun x => w x η) c := by
  simp [reactionOrder, apparentAlpha, mul_div_assoc]

theorem reactionOrder_mul (hu : HasDerivAt (fun x => u x η) u' c)
    (hv : HasDerivAt (fun x => v x η) v' c) (hup : 0 < u c η) (hvp : 0 < v c η) :
    reactionOrder (fun x y => u x y * v x y) c η = reactionOrder u c η + reactionOrder v c η := by
  simp only [reactionOrder_slice, apparentAlpha_mul hu hv hup hvp, mul_add]

theorem reactionOrder_const_mul (hu : HasDerivAt (fun x => u x η) u' c)
    (ha : 0 < a) (hup : 0 < u c η) :
    reactionOrder (fun x y => a * u x y) c η = reactionOrder u c η := by
  simp only [reactionOrder_slice, apparentAlpha_const_mul hu ha hup]

theorem reactionOrder_pow (hu : HasDerivAt (fun x => u x η) u' c) (hup : 0 < u c η) (n : ℕ) :
    reactionOrder (fun x y => u x y ^ n) c η = n * reactionOrder u c η := by
  simp only [reactionOrder_slice, apparentAlpha_pow hu hup n, mul_left_comm]

theorem reactionOrder_div (hu : HasDerivAt (fun x => u x η) u' c)
    (hv : HasDerivAt (fun x => v x η) v' c) (hup : 0 < u c η) (hvp : 0 < v c η) :
    reactionOrder (fun x y => u x y / v x y) c η = reactionOrder u c η - reactionOrder v c η := by
  simp only [reactionOrder_slice, apparentAlpha_div hu hv hup hvp, mul_sub]

theorem reactionOrder_eq_of_eq_fun (h : ∀ x y, u x y = v x y) :
    reactionOrder u c η = reactionOrder v c η := by
  rw [show u = v from funext fun x => funext (h x)]

/-- Orders measured at fixed true overpotential and at fixed electrode potential, respectively. -/
theorem reactionOrder_overpotential_shift {s ηTrue η₀ cEq : ℝ}
    (hc : 0 < c) (hEq : 0 < cEq) (hf : 0 < f)
    (hu : DifferentiableAt ℝ (Function.uncurry u)
      (c, ηTrue + η₀ - (s / f) * Real.log (c / cEq)))
    (hp : 0 < u c (ηTrue + η₀ - (s / f) * Real.log (c / cEq))) :
    reactionOrder (fun x y => u x (y + η₀ - (s / f) * Real.log (x / cEq))) c ηTrue =
      reactionOrder u c (ηTrue + η₀ - (s / f) * Real.log (c / cEq)) -
      s * apparentAlpha f (u c) (ηTrue + η₀ - (s / f) * Real.log (c / cEq)) := by
  let φ := fun x : ℝ => ηTrue + η₀ - (s / f) * Real.log (x / cEq)
  let D := fderiv ℝ (Function.uncurry u) (c, φ c)
  have hD : HasFDerivAt (Function.uncurry u) D (c, φ c) := hu.hasFDerivAt
  have hφ : HasDerivAt φ (-(s / f) / c) c := by
    have hl := ((hasDerivAt_id' c).div_const cEq).log (div_pos hc hEq).ne'
    apply ((hl.const_mul (s / f)).const_sub (ηTrue + η₀)).congr_deriv
    field_simp
  have hpath := hD.comp_hasDerivAt_of_eq c (HasDerivAt.prodMk (hasDerivAt_id' c) hφ) rfl
  have hconc := hD.comp_hasDerivAt_of_eq c
    (HasDerivAt.prodMk (hasDerivAt_id' c) (hasDerivAt_const c (φ c))) rfl
  have hpot := hD.comp_hasDerivAt_of_eq (φ c)
    (HasDerivAt.prodMk (hasDerivAt_const (φ c) c) (hasDerivAt_id' (φ c))) rfl
  have hsplit : ((1, -(s / f) / c) : ℝ × ℝ) =
      (1, 0) + (-(s / f) / c) • (0, 1) := by simp
  change c * deriv (fun x => u x (φ x)) c / u c (φ c) =
    c * deriv (fun x => u x (φ c)) c / u c (φ c) -
    s * ((1 / f) * (deriv (u c) (φ c) / u c (φ c)))
  change 0 < u c (φ c) at hp
  rw [show deriv (fun x => u x (φ x)) c = _ from hpath.deriv,
    show deriv (fun x => u x (φ c)) c = _ from hconc.deriv,
    show deriv (u c) (φ c) = _ from hpot.deriv, hsplit, map_add, map_smul]
  simp only [smul_eq_mul]
  field_simp
  ring

end OrderRules

section ReverseCorrection

variable {n ε : ℝ}

private theorem reverse_fraction_lt_one (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) :
    Real.exp (-n * f * η) < 1 := by
  rw [Real.exp_lt_one_iff, neg_mul, neg_mul, neg_lt_zero]
  exact mul_pos (mul_pos hn hf) hη

theorem apparentAlpha_reverse_correction {jPlus : ℝ → ℝ} {jp' : ℝ}
    (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) (hp : 0 < jPlus η)
    (hd : HasDerivAt jPlus jp' η)
    (hj : ∀ x, j x = jPlus x * (1 - Real.exp (-n * f * x))) :
    apparentAlpha f j η = apparentAlpha f jPlus η +
      n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) := by
  have he := (hasDerivAt_const_mul (x := η) (-n * f)).exp.const_sub 1
  have hpos := sub_pos.mpr (reverse_fraction_lt_one hn hf hη)
  rw [apparentAlpha_eq_of_eq_fun hj, apparentAlpha_mul hd he hp hpos,
    apparentAlpha_eq_of_hasDerivAt he]
  congr 1
  field_simp

theorem reverse_correction_pos (hn : 0 < n) (hf : 0 < f) (hη : 0 < η) :
    0 < n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) :=
  div_pos (mul_pos hn (Real.exp_pos _)) (sub_pos.mpr (reverse_fraction_lt_one hn hf hη))

theorem reverse_correction_le_of_exp_le (hn : 0 < n) (hf : 0 < f) (hη : 0 < η)
    (hε : 0 < ε) (he : Real.exp (-n * f * η) ≤ ε / (n + ε)) :
    n * Real.exp (-n * f * η) / (1 - Real.exp (-n * f * η)) ≤ ε := by
  apply (div_le_iff₀ (sub_pos.mpr (reverse_fraction_lt_one hn hf hη))).2
  linarith only [(le_div_iff₀ (add_pos hn hε)).1 he]

end ReverseCorrection

section MassTransport

variable {jk : ℝ → ℝ} {jL jk' B : ℝ}

theorem apparentAlpha_kouteckyLevich_eq_ratio (hd : HasDerivAt jk jk' η)
    (hk : 0 < jk η) (hL : 0 < jL) :
    apparentAlpha f (kouteckyLevichCurrent jk jL) η =
      jL / (jk η + jL) * apparentAlpha f jk η := by
  have hsum := add_pos hk hL
  have h := (hd.mul_const jL).fun_div (hd.add_const jL) hsum.ne'
  unfold kouteckyLevichCurrent
  rw [apparentAlpha_eq_of_hasDerivAt h, apparentAlpha_eq_of_hasDerivAt hd]
  field_simp
  ring

theorem apparentAlpha_kouteckyLevich (hd : HasDerivAt jk jk' η) (hk : 0 < jk η) (hL : 0 < jL) :
    apparentAlpha f (kouteckyLevichCurrent jk jL) η =
      (1 - kouteckyLevichCurrent jk jL η / jL) * apparentAlpha f jk η := by
  rw [apparentAlpha_kouteckyLevich_eq_ratio hd hk hL, kouteckyLevichCurrent]
  congr 1
  have hsum := add_pos hk hL
  field_simp
  ring

theorem apparentAlpha_kouteckyLevich_lt (hd : HasDerivAt jk jk' η) (hk : 0 < jk η) (hL : 0 < jL)
    (ha : 0 < apparentAlpha f jk η) :
    apparentAlpha f (kouteckyLevichCurrent jk jL) η < apparentAlpha f jk η := by
  rw [apparentAlpha_kouteckyLevich_eq_ratio hd hk hL]
  exact mul_lt_of_lt_one_left ha ((div_lt_one (add_pos hk hL)).2 (by linarith))

theorem apparentAlpha_kouteckyLevich_tendsto_zero (hj : Tendsto jk atTop atTop) (hL : 0 < jL)
    (hd : ∀ᶠ x in atTop, DifferentiableAt ℝ jk x)
    (hb : ∀ᶠ x in atTop, |apparentAlpha f jk x| ≤ B) :
    Tendsto (apparentAlpha f (kouteckyLevichCurrent jk jL)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun x => jL / (jk x + jL)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ jL hj)
  apply (bdd_le_mul_tendsto_zero' B hb hratio).congr'
  filter_upwards [hd, hj.eventually_gt_atTop 0] with x hx hpos
  rw [apparentAlpha_kouteckyLevich_eq_ratio hx.hasDerivAt hpos hL, mul_comm]

end MassTransport

end
end ChemPaperLib.Electrochemistry.TafelIdentifiability.Foundations
