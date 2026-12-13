import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Solubility products and selective precipitation

In the ideal dilute model, concentrations represent activities and the dissolved ions
form no complexes. At saturation the ion product equals the solubility product.
For two 1:1 salts sharing a precipitant, the separation criterion characterizes the
existence of a precipitant concentration between their respective thresholds.
-/

namespace ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation

noncomputable section
open Filter Topology

structure ModelAssumptions where
  Ksp : ℝ
  Ksp_pos : 0 < Ksp
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_pos : 0 < b

/-- Molar solubility of an `a:b` salt in pure water by the solubility product alone. -/
noncomputable def molarSolubility (Ksp : ℝ) (a b : ℕ) : ℝ :=
  (Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ (1 / ((a : ℝ) + (b : ℝ)))

/-- Molar solubility of a 1:1 salt with added common-ion concentration `c`. -/
noncomputable def solubilityOneOne (Ksp c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4 * Ksp)) / 2

/-- Residual fraction of the limiting ion left in solution at common-ion concentration `c`. -/
noncomputable def residualFraction (Ksp c : ℝ) : ℝ :=
  solubilityOneOne Ksp c / solubilityOneOne Ksp 0

theorem molarSolubility_rpow {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b) :
    molarSolubility Ksp a b ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b) := by
  unfold molarSolubility
  rw [one_div, ← Nat.cast_add]
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem molarSolubility_pos {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b) :
    0 < molarSolubility Ksp a b := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem molarSolubility_unique {Ksp : ℝ} {a b : ℕ} (hK : 0 < Ksp) (ha : 0 < a) (hb : 0 < b)
    {s : ℝ} (hs : 0 < s) (h : s ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) :
    s = molarSolubility Ksp a b :=
  (pow_left_inj₀ hs.le (molarSolubility_pos hK ha hb).le (by omega : a + b ≠ 0)).mp
    (h.trans (molarSolubility_rpow hK ha hb).symm)

theorem ionProduct_eq {Ksp s : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : s ^ (a + b) = Ksp / ((a : ℝ) ^ a * (b : ℝ) ^ b)) :
    ((a : ℝ) * s) ^ a * ((b : ℝ) * s) ^ b = Ksp := by
  have hprod := (eq_div_iff (by positivity)).mp h
  rw [pow_add] at hprod
  simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using hprod

theorem commonIon_strictAnti_general {Ksp c₀₁ c₀₂ s₁ s₂ : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 ≤ c₀₁) (h₁₂ : c₀₁ < c₀₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : ((a : ℝ) * s₁) ^ a * ((b : ℝ) * s₁ + c₀₁) ^ b = Ksp)
    (heq₂ : ((a : ℝ) * s₂) ^ a * ((b : ℝ) * s₂ + c₀₂) ^ b = Ksp) : s₂ < s₁ := by
  by_contra! hle
  have hcat : ((a : ℝ) * s₁) ^ a ≤ ((a : ℝ) * s₂) ^ a := by gcongr
  have han : ((b : ℝ) * s₁ + c₀₁) ^ b < ((b : ℝ) * s₂ + c₀₂) ^ b := by
    apply pow_lt_pow_left₀ _ (by positivity) hb.ne'
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b)) h₁₂
  have hprod := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcat han (by positivity) (by positivity)
  exact (heq₁.trans heq₂.symm).not_lt hprod

private theorem log_ionProduct {x y Ksp : ℝ} {a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ a * y ^ b = Ksp) :
    (a : ℝ) * Real.log x + (b : ℝ) * Real.log y = Real.log Ksp := by
  rw [← h, Real.log_mul (pow_pos hx a).ne' (pow_pos hy b).ne', Real.log_pow, Real.log_pow]

/-- Strict convexity of the general `a:b` solubility curve in the added common-ion
concentration: a saturation state at the interpolated concentration lies strictly below the
chord between two saturation states. -/
theorem commonIon_strictConvex_general {Ksp c₀₁ c₀₂ s₁ s₂ : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 ≤ c₀₁) (h₁₂ : c₀₁ < c₀₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : ((a : ℝ) * s₁) ^ a * ((b : ℝ) * s₁ + c₀₁) ^ b = Ksp)
    (heq₂ : ((a : ℝ) * s₂) ^ a * ((b : ℝ) * s₂ + c₀₂) ^ b = Ksp)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {s : ℝ} (hs : 0 < s)
    (heq : ((a : ℝ) * s) ^ a * ((b : ℝ) * s + ((1 - t) * c₀₁ + t * c₀₂)) ^ b = Ksp) :
    s < (1 - t) * s₁ + t * s₂ := by
  have hu := sub_pos.mpr ht1
  have hw : (1 - t) + t = 1 := sub_add_cancel _ _
  have h₂ := h₁.trans h₁₂.le
  have hcat₁ : 0 < (a : ℝ) * s₁ := by positivity
  have hcat₂ : 0 < (a : ℝ) * s₂ := by positivity
  have han₁ : 0 < (b : ℝ) * s₁ + c₀₁ := by positivity
  have han₂ : 0 < (b : ℝ) * s₂ + c₀₂ := by positivity
  have hlt := commonIon_strictAnti_general ha hb h₁ h₁₂ hs₁ hs₂ heq₁ heq₂
  have hne := (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr ha : (0 : ℝ) < a)).ne'
  have hcat := strictConcaveOn_log_Ioi.2 (x := (a : ℝ) * s₁) (y := (a : ℝ) * s₂)
    hcat₁ hcat₂ hne hu ht hw
  have han := strictConcaveOn_log_Ioi.concaveOn.2
    (x := (b : ℝ) * s₁ + c₀₁) (y := (b : ℝ) * s₂ + c₀₂) han₁ han₂ hu.le ht.le hw
  simp only [smul_eq_mul] at hcat han
  -- Above the chord, both concentrations would dominate their weighted endpoint means.
  by_contra! hle
  have cat_le : (1 - t) * ((a : ℝ) * s₁) + t * (a * s₂) ≤ a * s := by
    convert mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg a) using 1
    ring
  have an_le : (1 - t) * ((b : ℝ) * s₁ + c₀₁) + t * (b * s₂ + c₀₂) ≤
      b * s + ((1 - t) * c₀₁ + t * c₀₂) := by
    convert add_le_add_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b))
      ((1 - t) * c₀₁ + t * c₀₂) using 1 <;> ring
  have strict := mul_lt_mul_of_pos_left
    (hcat.trans_le (Real.log_le_log (by positivity) cat_le)) (Nat.cast_pos.mpr ha)
  have weak := mul_le_mul_of_nonneg_left
    (han.trans (Real.log_le_log (by positivity) an_le)) (Nat.cast_nonneg b)
  have log₁ := log_ionProduct hcat₁ han₁ heq₁
  have log₂ := log_ionProduct hcat₂ han₂ heq₂
  have log_t := log_ionProduct (by positivity) (by positivity) heq
  have hlog := add_lt_add_of_lt_of_le strict weak
  rw [log_t] at hlog
  apply hlog.not_ge
  apply le_of_eq
  linear_combination -(1 - t) * log₁ - t * log₂

theorem solubilityOneOne_pos {Ksp c : ℝ} (hK : 0 < Ksp) (hc : 0 ≤ c) :
    0 < solubilityOneOne Ksp c := by
  have hroot : c < Real.sqrt (c ^ 2 + 4 * Ksp) := by
    rw [Real.lt_sqrt hc]
    linarith
  unfold solubilityOneOne
  linarith

private theorem solubilityOneOne_product {Ksp c : ℝ} (hK : 0 < Ksp) :
    solubilityOneOne Ksp c * (solubilityOneOne Ksp c + c) = Ksp := by
  unfold solubilityOneOne
  nlinarith only [Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * Ksp by positivity)]

theorem solubilityOneOne_eq_iff {Ksp c s : ℝ} (hK : 0 < Ksp) (hc : 0 ≤ c) (hs : 0 < s) :
    solubilityOneOne Ksp c = s ↔ s * (s + c) = Ksp := by
  have hprod := solubilityOneOne_product (c := c) hK
  constructor
  · rintro rfl
    exact hprod
  · intro h
    have hfactor : (solubilityOneOne Ksp c - s) * (solubilityOneOne Ksp c + s + c) = 0 := by
      nlinarith only [hprod, h]
    have hpos := solubilityOneOne_pos hK hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by positivity))

theorem solubilityOneOne_strictAntiOn {Ksp : ℝ} (hK : 0 < Ksp) :
    StrictAntiOn (solubilityOneOne Ksp) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply commonIon_strictAnti_general (a := 1) (b := 1) (Ksp := Ksp) (by decide) (by decide)
    hx hxy (solubilityOneOne_pos hK hx) (solubilityOneOne_pos hK hy) <;>
    simpa using solubilityOneOne_product hK

theorem solubilityOneOne_strictConvexOn {Ksp : ℝ} (hK : 0 < Ksp) :
    StrictConvexOn ℝ (Set.Ici 0) (solubilityOneOne Ksp) := by
  apply LinearOrder.strictConvexOn_of_lt (convex_Ici _)
  intro x hx y hy hxy u t hu ht hw
  obtain rfl : u = 1 - t := by linarith
  have hmid : 0 ≤ (1 - t) * x + t * y :=
    add_nonneg (mul_nonneg hu.le hx) (mul_nonneg ht.le hy)
  apply commonIon_strictConvex_general (a := 1) (b := 1) (Ksp := Ksp) (by decide) (by decide)
    hx hxy (solubilityOneOne_pos hK hx) (solubilityOneOne_pos hK hy) _ _ ht
    (by linarith) (solubilityOneOne_pos hK hmid) <;> simpa using solubilityOneOne_product hK

theorem solubilityOneOne_tendsto_zero {Ksp : ℝ} (hK : 0 < Ksp) :
    Tendsto (solubilityOneOne Ksp) atTop (nhds 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun c : ℝ => Ksp / c) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc using (solubilityOneOne_pos hK hc).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    apply (le_div_iff₀ hc).mpr
    nlinarith only [solubilityOneOne_product (c := c) hK, sq_nonneg (solubilityOneOne Ksp c)]

theorem solubilityOneOne_at_zero {Ksp : ℝ} : solubilityOneOne Ksp 0 = Real.sqrt Ksp := by
  norm_num [solubilityOneOne, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]

theorem residualFraction_lt_one {Ksp c : ℝ} (hK : 0 < Ksp) (hc : 0 < c) :
    residualFraction Ksp c < 1 := by
  apply (div_lt_one (solubilityOneOne_pos hK le_rfl)).mpr
  exact solubilityOneOne_strictAntiOn hK (show (0 : ℝ) ≤ 0 from le_rfl) hc.le hc

private theorem separation_ratio_iff {Ksp₁ Ksp₂ cRes cB : ℝ} (h₁ : 0 < Ksp₁) (h₂ : 0 < Ksp₂)
    (hres : 0 < cRes) (hcB : 0 < cB) :
    Ksp₁ / cRes < Ksp₂ / cB ↔ cB / cRes < Ksp₂ / Ksp₁ := by
  -- Normalize each comparison by its positive upper bound.
  rw [← div_lt_one (div_pos h₂ hcB), ← div_lt_one (div_pos h₂ h₁)]
  field_simp

theorem separationCriterion_necessary {Ksp₁ Ksp₂ cRes cB aX : ℝ} (h₁ : 0 < Ksp₁)
    (h₂ : 0 < Ksp₂) (hres : 0 < cRes) (hcB : 0 < cB)
    (hlow : Ksp₁ / cRes ≤ aX) (hhigh : aX < Ksp₂ / cB) : cB / cRes < Ksp₂ / Ksp₁ :=
  (separation_ratio_iff h₁ h₂ hres hcB).mp (hlow.trans_lt hhigh)

theorem separationCriterion_sufficient {Ksp₁ Ksp₂ cRes cB : ℝ} (h₁ : 0 < Ksp₁) (h₂ : 0 < Ksp₂)
    (hres : 0 < cRes) (hcB : 0 < cB) (h : cB / cRes < Ksp₂ / Ksp₁) :
    ∃ aX : ℝ, Ksp₁ / cRes ≤ aX ∧ aX < Ksp₂ / cB :=
  ⟨Ksp₁ / cRes, le_rfl, (separation_ratio_iff h₁ h₂ hres hcB).mpr h⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < molarSolubility M.Ksp M.a M.b ∧
      molarSolubility M.Ksp M.a M.b ^ (M.a + M.b) =
        M.Ksp / ((M.a : ℝ) ^ M.a * (M.b : ℝ) ^ M.b) :=
  ⟨molarSolubility_pos M.Ksp_pos M.a_pos M.b_pos,
   molarSolubility_rpow M.Ksp_pos M.a_pos M.b_pos⟩

end
end ChemPaperLib.AnalyticalChemistry.SolubilityProductPrecipitation
