import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distillation, absorption and material efficiency

## ModelAssumptions

* Fenske distillation uses ideal equilibrium stages, constant molar flow, constant relative
  volatility `1 < α`, and total reflux. The light-component mole fractions in the bottoms and
  distillate satisfy `0 < xB < xD < 1`. The real minimum stage count gives the integer
  requirement by rounding up to the next whole stage, with an integral minimum taken exactly.
* Kremser absorption assumes a dilute solute, a linear equilibrium relation `y* = m x`, and a
  constant positive absorption factor `A = L/(m V)` over `N` ideal stages. The entering solvent
  is solute-free, or concentrations are measured relative to equilibrium with the inlet liquid.
  Recovery is the fraction removed on that concentration basis.
* Mass conservation gives `mReact = mProd + mWaste`, with positive theoretical product mass
  and nonnegative stoichiometric waste. At fractional yield `0 < Y ≤ 1`, the product shortfall
  counts toward waste and the recovered product mass is `Y * mProd`.
-/

namespace ChemPaperLib.ChemicalEngineering.Separations

noncomputable section

open Finset Filter Set
open scoped Topology

/-- Minimum number of equilibrium stages at total reflux, before rounding. -/
def fenskeNmin (α xB xD : ℝ) : ℝ :=
  Real.log ((xD / (1 - xD)) / (xB / (1 - xB))) / Real.log α

/-- Least whole number of stages meeting the Fenske requirement. -/
def fenskeStages (α xB xD : ℝ) : ℕ := Nat.ceil (fenskeNmin α xB xD)

private def odds (x : ℝ) : ℝ := x / (1 - x)

private theorem odds_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < odds x :=
  div_pos hx (sub_pos.mpr hx')

private theorem odds_lt {x y : ℝ} (hxy : x < y) (hy : y < 1) : odds x < odds y := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hy)) (sub_pos.mpr hy)).2
  linarith

variable {α xB xD : ℝ}

private theorem separationRatio_gt_one (hB : 0 < xB) (hBD : xB < xD) (hD : xD < 1) :
    1 < odds xD / odds xB :=
  (one_lt_div (odds_pos hB (hBD.trans hD))).2 (odds_lt hBD hD)

theorem fenskeNmin_pos (hα : 1 < α) (hB : 0 < xB) (hBD : xB < xD) (hD : xD < 1) :
    0 < fenskeNmin α xB xD :=
  div_pos (Real.log_pos (separationRatio_gt_one hB hBD hD)) (Real.log_pos hα)

theorem fenskeNmin_spec (hα : 1 < α) (hB : 0 < xB) (hBD : xB < xD) (hD : xD < 1) :
    α ^ fenskeNmin α xB xD = (xD / (1 - xD)) / (xB / (1 - xB)) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hα), fenskeNmin, mul_comm (Real.log α), div_mul_cancel₀ _
    (Real.log_pos hα).ne']
  exact Real.exp_log (zero_lt_one.trans (separationRatio_gt_one hB hBD hD))

theorem fenskeNmin_strictMono_xD (hα : 1 < α) (hB : 0 < xB) :
    StrictMonoOn (fun xD => fenskeNmin α xB xD) (Ioo xB 1) := by
  intro x hx y hy hxy
  have hb := odds_pos hB (hx.1.trans hx.2)
  apply div_lt_div_of_pos_right _ (Real.log_pos hα)
  apply Real.strictMonoOn_log (div_pos (odds_pos (hB.trans hx.1) hx.2) hb)
    (div_pos (odds_pos (hB.trans hy.1) hy.2) hb)
  exact div_lt_div_of_pos_right (odds_lt hxy hy.2) hb

theorem fenskeNmin_strictAnti_xB (hα : 1 < α) (hD : xD ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun xB => fenskeNmin α xB xD) (Ioo 0 xD) := by
  intro x hx y hy hxy
  have hd := odds_pos hD.1 hD.2
  have hx' := odds_pos hx.1 (hx.2.trans hD.2)
  have hy' := odds_pos hy.1 (hy.2.trans hD.2)
  apply div_lt_div_of_pos_right _ (Real.log_pos hα)
  apply Real.strictMonoOn_log (div_pos hd hy') (div_pos hd hx')
  exact div_lt_div_of_pos_left hd hx' (odds_lt hxy (hy.2.trans hD.2))

theorem fenskeNmin_strictAnti_alpha (hB : 0 < xB) (hBD : xB < xD) (hD : xD < 1) :
    StrictAntiOn (fun α => fenskeNmin α xB xD) (Ioi 1) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left (Real.log_pos (separationRatio_gt_one hB hBD hD))
    (Real.log_pos ha) (Real.log_lt_log (zero_lt_one.trans (show 1 < a from ha)) hab)

theorem fenskeStages_spec (α xB xD : ℝ) (n : ℕ) :
    ((n : ℝ) < fenskeNmin α xB xD ↔ n < fenskeStages α xB xD) ∧
      fenskeNmin α xB xD ≤ (fenskeStages α xB xD : ℝ) :=
  ⟨Nat.lt_ceil.symm, Nat.le_ceil _⟩

/-- Fraction of feed solute recovered by an ideal countercurrent absorber. -/
def kremserRecovery (A : ℝ) (N : ℕ) : ℝ :=
  if A = 1 then (N : ℝ) / ((N : ℝ) + 1)
  else (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)

variable {A : ℝ}

theorem kremserRecovery_eq_one_sub_inv_sum (hA : 0 < A) (N : ℕ) :
    kremserRecovery A N = 1 - 1 / (∑ k ∈ range (N + 1), A ^ k) := by
  unfold kremserRecovery
  split_ifs with h
  · subst A
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have hpow : A ^ (N + 1) ≠ 1 := fun he => h ((pow_eq_one_iff_of_nonneg hA.le
        (Nat.succ_ne_zero N)).mp he)
    rw [geom_sum_eq h]
    field_simp [sub_ne_zero.mpr hpow, sub_ne_zero.mpr h]
    ring

theorem kremserRecovery_nonneg (hA : 0 < A) (N : ℕ) : 0 ≤ kremserRecovery A N := by
  have hsum : 1 ≤ ∑ k ∈ range (N + 1), A ^ k := by
    simpa using (single_le_sum (f := fun k => A ^ k) (fun k _ => (pow_pos hA k).le)
      (show 0 ∈ range (N + 1) by simp))
  rw [kremserRecovery_eq_one_sub_inv_sum hA]
  exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hsum)).mpr hsum)

theorem kremserRecovery_lt_one (hA : 0 < A) (N : ℕ) : kremserRecovery A N < 1 := by
  rw [kremserRecovery_eq_one_sub_inv_sum hA]
  exact sub_lt_self _ (one_div_pos.mpr (geom_sum_pos hA.le (Nat.succ_ne_zero N)))

theorem kremserRecovery_zero_stages (hA : 0 < A) : kremserRecovery A 0 = 0 := by
  simp [kremserRecovery_eq_one_sub_inv_sum hA]

theorem kremserRecovery_unit_factor (N : ℕ) : kremserRecovery 1 N = (N : ℝ) / (N + 1) := by
  simp [kremserRecovery]

theorem kremserRecovery_strictMono_nat (hA : 0 < A) : StrictMono (kremserRecovery A) := by
  apply strictMono_nat_of_lt_succ
  intro N
  rw [kremserRecovery_eq_one_sub_inv_sum hA, kremserRecovery_eq_one_sub_inv_sum hA]
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (geom_sum_pos hA.le (Nat.succ_ne_zero N))
  rw [sum_range_succ (n := N + 1)]
  exact lt_add_of_pos_right _ (pow_pos hA _)

theorem kremserRecovery_strictMono_A {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun A => kremserRecovery A N) (Ioi 0) := by
  intro a ha b hb hab
  change kremserRecovery a N < kremserRecovery b N
  rw [kremserRecovery_eq_one_sub_inv_sum ha, kremserRecovery_eq_one_sub_inv_sum hb]
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (geom_sum_pos (le_of_lt ha) (Nat.succ_ne_zero N))
  apply sum_lt_sum (fun k _ => pow_le_pow_left₀ (le_of_lt ha) hab.le k)
  exact ⟨1, mem_range.mpr (Nat.lt_succ_of_le hN), by simpa using hab⟩

theorem tendsto_kremserRecovery_atTop_one (hA : 1 ≤ A) :
    Tendsto (fun N => kremserRecovery A N) atTop (𝓝 1) := by
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), A ^ k) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    intro N
    simpa using (sum_le_sum (s := range (N + 1)) (fun k _ => one_le_pow₀ hA (n := k)))
  simpa [kremserRecovery_eq_one_sub_inv_sum (zero_lt_one.trans_le hA), one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hsum)

theorem tendsto_kremserRecovery_atTop_self (hA : 0 < A) (hA' : A < 1) :
    Tendsto (fun N => kremserRecovery A N) atTop (𝓝 A) := by
  have hsum := (hasSum_geometric_of_lt_one hA.le hA').tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hinv := hsum.inv₀ (inv_ne_zero (sub_pos.mpr hA').ne')
  simpa [Function.comp_def, kremserRecovery_eq_one_sub_inv_sum hA, one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

/-- Mass fraction of reactants incorporated into the theoretical desired product. -/
def atomEconomy (mProd mReact : ℝ) : ℝ := mProd / mReact

/-- Waste mass per unit product mass. -/
def eFactor (mWaste mProd : ℝ) : ℝ := mWaste / mProd

/-- Waste per unit recovered product mass at fractional yield `Y`. -/
def eFactorActual (mProd mWaste Y : ℝ) : ℝ := (mWaste + (1 - Y) * mProd) / (Y * mProd)

variable {mProd mWaste Y : ℝ}

theorem atomEconomy_pos (hp : 0 < mProd) (hw : 0 ≤ mWaste) :
    0 < atomEconomy mProd (mProd + mWaste) :=
  div_pos hp (add_pos_of_pos_of_nonneg hp hw)

theorem atomEconomy_le_one (hp : 0 < mProd) (hw : 0 ≤ mWaste) :
    atomEconomy mProd (mProd + mWaste) ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg hp hw)).2 (le_add_of_nonneg_right hw)

theorem eFactor_eq_atomEconomy_inv_sub_one (hp : 0 < mProd) (mWaste : ℝ) :
    eFactor mWaste mProd = (atomEconomy mProd (mProd + mWaste))⁻¹ - 1 := by
  rw [atomEconomy, inv_div, eFactor]
  field_simp
  ring

theorem eFactorActual_sub_eq (hp : 0 < mProd) (hY : 0 < Y) (mWaste : ℝ) :
    eFactorActual mProd mWaste Y - (atomEconomy mProd (mProd + mWaste))⁻¹ + 1 =
      (1 - Y) * (mProd + mWaste) / (Y * mProd) := by
  rw [atomEconomy, inv_div, eFactorActual]
  field_simp
  ring

theorem eFactorActual_ge (hp : 0 < mProd) (hw : 0 ≤ mWaste) (hY : 0 < Y) (hY' : Y ≤ 1) :
    (atomEconomy mProd (mProd + mWaste))⁻¹ - 1 ≤ eFactorActual mProd mWaste Y := by
  have h := eFactorActual_sub_eq hp hY mWaste
  linarith only [h, div_nonneg (mul_nonneg (sub_nonneg.mpr hY') (add_nonneg hp.le hw))
    (mul_pos hY hp).le]

theorem eFactorActual_eq_iff (hp : 0 < mProd) (hw : 0 ≤ mWaste) (hY : 0 < Y) :
    eFactorActual mProd mWaste Y = (atomEconomy mProd (mProd + mWaste))⁻¹ - 1 ↔ Y = 1 := by
  have gap := eFactorActual_sub_eq hp hY mWaste
  have htotal := add_pos_of_pos_of_nonneg hp hw
  constructor
  · intro he
    have hz : (1 - Y) * (mProd + mWaste) / (Y * mProd) = 0 := by linarith only [he, gap]
    rw [div_eq_zero_iff, mul_eq_zero] at hz
    rcases hz with (h | h) | h
    · exact (sub_eq_zero.mp h).symm
    · exact (htotal.ne' h).elim
    · exact ((mul_pos hY hp).ne' h).elim
  · rintro rfl
    simp only [sub_self, zero_mul, zero_div] at gap
    linarith only [gap]

end

end ChemPaperLib.ChemicalEngineering.Separations
