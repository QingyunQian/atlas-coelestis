import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atmospheric photostationary states and open box models

## ModelAssumptions

Leighton and Chapman use steady photochemical balances, ideal gases, spatially uniform
temperature and photolysis rates, and negligible transport. In the Leighton balance the
O + NO₂ → NO + O₂ branch is neglected or absorbed into the effective rate coefficient.
In the four-reaction Chapman model the O and O₃ tendencies vanish. Adding their balances
gives [O] = J₂[O₂]/(k₄[O₃]); substitution gives the exact quadratic for positive [O₃].
Dropping its linear term gives the square-root approximation. The predicate
`chapmanNeglect` bounds that term relative to the quadratic term.

The finite boxes are well mixed, with constant nonnegative sources, first-order exchange
and outflow, time-independent coefficients and no chemical conversion. The exchange
rate from j to i is K i j, so conservation means zero column sums. Outflow reachability
yields invertibility and a unique steady state. Reachability from positive sources
gives strict positivity in every box.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels

noncomputable section

def leightonO3 (J k NO2 NO : ℝ) : ℝ := J * NO2 / (k * NO)

theorem leightonO3_pos {J k NO2 NO : ℝ} (hJ : 0 < J) (hk : 0 < k)
    (hNO2 : 0 < NO2) (hNO : 0 < NO) : 0 < leightonO3 J k NO2 NO :=
  div_pos (mul_pos hJ hNO2) (mul_pos hk hNO)

theorem leightonO3_steady {J k NO2 NO : ℝ} (hk : 0 < k) (hNO : 0 < NO) :
    J * NO2 = k * NO * leightonO3 J k NO2 NO := by
  unfold leightonO3
  field_simp

theorem leightonO3_strictMono_J {k NO2 NO : ℝ} (hk : 0 < k) (hNO2 : 0 < NO2)
    (hNO : 0 < NO) : StrictMono (fun J => leightonO3 J k NO2 NO) :=
  fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hNO2) (mul_pos hk hNO)

theorem leightonO3_strictAnti_k {J NO2 NO : ℝ} (hJ : 0 < J) (hNO2 : 0 < NO2)
    (hNO : 0 < NO) : StrictAntiOn (fun k => leightonO3 J k NO2 NO) (Set.Ioi 0) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_left (mul_pos hJ hNO2) (mul_pos ha hNO)
    (mul_lt_mul_of_pos_right hab hNO)

theorem leightonO3_strictAnti_NO {J k NO2 : ℝ} (hJ : 0 < J) (hk : 0 < k)
    (hNO2 : 0 < NO2) : StrictAntiOn (fun NO => leightonO3 J k NO2 NO) (Set.Ioi 0) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_left (mul_pos hJ hNO2) (mul_pos hk ha)
    (mul_lt_mul_of_pos_left hab hk)

def chapmanO3 (O2 J2 k2 M J3 k4 : ℝ) : ℝ :=
  O2 * Real.sqrt (J2 * k2 * M / (J3 * k4))

def chapmanResidual (O2 J2 k2 M J3 k4 z : ℝ) : ℝ :=
  J3 * z ^ 2 + J2 * O2 * z - J2 * k2 * M * O2 ^ 2 / k4

def IsChapmanSteady (O2 J2 k2 M J3 k4 z : ℝ) : Prop :=
  0 < z ∧ chapmanResidual O2 J2 k2 M J3 k4 z = 0

def chapmanPosRoot (O2 J2 k2 M J3 k4 : ℝ) : ℝ :=
  (-(J2 * O2) + Real.sqrt ((J2 * O2) ^ 2 + 4 * J3 * (J2 * k2 * M * O2 ^ 2 / k4))) /
    (2 * J3)

def chapmanNeglect (O2 J2 J3 z δ : ℝ) : Prop := J2 * O2 * z ≤ δ * (J3 * z ^ 2)

private theorem positive_quadratic_root {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    (0 < z ∧ a * z ^ 2 + b * z - c = 0) ↔
      z = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have hD : 0 ≤ b ^ 2 + 4 * a * c := by positivity
  have hden : 0 < 2 * a := by positivity
  rw [eq_div_iff hden.ne']
  constructor
  · rintro ⟨hz, he⟩
    have hs : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * z + b :=
      (Real.sqrt_eq_iff_eq_sq hD (by positivity)).2 (by linear_combination -4 * a * he)
    linarith
  · intro he
    have hlt : b < Real.sqrt (b ^ 2 + 4 * a * c) :=
      (Real.lt_sqrt hb.le).2 (lt_add_of_pos_right _ (by positivity))
    have hs : (2 * a * z + b) ^ 2 = b ^ 2 + 4 * a * c := by
      rw [show 2 * a * z + b = Real.sqrt (b ^ 2 + 4 * a * c) by linarith,
        Real.sq_sqrt hD]
    refine ⟨pos_of_mul_pos_left (by linarith : 0 < z * (2 * a)) hden.le, ?_⟩
    apply (mul_eq_zero.mp (show (4 * a) * (a * z ^ 2 + b * z - c) = 0 by
      linear_combination hs)).resolve_left (by positivity)

section Chapman
variable {O2 J2 k2 M J3 k4 z δ : ℝ} (hO : 0 < O2) (hJ : 0 < J2)
  (hk : 0 < k2) (hM : 0 < M) (hP : 0 < J3) (hL : 0 < k4)

include hO hJ hk hM hP hL

theorem chapmanResidual_unique_pos_root :
    IsChapmanSteady O2 J2 k2 M J3 k4 z ↔ z = chapmanPosRoot O2 J2 k2 M J3 k4 :=
  positive_quadratic_root hP (mul_pos hJ hO) (by positivity)

theorem chapmanPosRoot_pos : 0 < chapmanPosRoot O2 J2 k2 M J3 k4 :=
  ((chapmanResidual_unique_pos_root hO hJ hk hM hP hL).2 rfl).1

theorem chapmanSteady_existsUnique : ∃! z, IsChapmanSteady O2 J2 k2 M J3 k4 z := by
  simp_rw [chapmanResidual_unique_pos_root hO hJ hk hM hP hL]
  exact existsUnique_eq

omit hO in
theorem chapmanO3_sq :
    chapmanO3 O2 J2 k2 M J3 k4 ^ 2 = O2 ^ 2 * (J2 * k2 * M) / (J3 * k4) := by
  unfold chapmanO3
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]

theorem chapmanO3_sq_bracket (hz : IsChapmanSteady O2 J2 k2 M J3 k4 z)
    (hn : chapmanNeglect O2 J2 J3 z δ) (hδ : 0 ≤ δ) :
    chapmanO3 O2 J2 k2 M J3 k4 ^ 2 / (1 + δ) ≤ z ^ 2 ∧
      z ^ 2 ≤ chapmanO3 O2 J2 k2 M J3 k4 ^ 2 := by
  rcases hz with ⟨hz, he⟩
  unfold chapmanNeglect at hn
  unfold chapmanResidual at he
  have hscale : J3 * chapmanO3 O2 J2 k2 M J3 k4 ^ 2 = J3 * z ^ 2 + J2 * O2 * z := by
    rw [chapmanO3_sq hJ hk hM hP hL]
    calc
      _ = J2 * k2 * M * O2 ^ 2 / k4 := by field_simp
      _ = _ := by linarith
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    apply le_of_mul_le_mul_left _ hP
    linarith only [hscale, hn]
  · apply le_of_mul_le_mul_left _ hP
    linarith only [hscale, (mul_pos (mul_pos hJ hO) hz)]

theorem chapmanO3_error (hz : IsChapmanSteady O2 J2 k2 M J3 k4 z)
    (hn : chapmanNeglect O2 J2 J3 z δ) (hδ : 0 ≤ δ) :
    z ≤ chapmanO3 O2 J2 k2 M J3 k4 ∧
      |z ^ 2 - chapmanO3 O2 J2 k2 M J3 k4 ^ 2| ≤ δ * chapmanO3 O2 J2 k2 M J3 k4 ^ 2 := by
  obtain ⟨hl, hu⟩ := chapmanO3_sq_bracket hO hJ hk hM hP hL hz hn hδ
  have hW : 0 ≤ chapmanO3 O2 J2 k2 M J3 k4 := mul_nonneg hO.le (Real.sqrt_nonneg _)
  refine ⟨le_of_sq_le_sq hu hW, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have h := (div_le_iff₀ (by positivity : 0 < 1 + δ)).1 hl
  linarith only [h, mul_le_mul_of_nonneg_left hu hδ]

omit hJ in
theorem chapmanO3_strictMono_J2 :
    StrictMonoOn (fun J => chapmanO3 O2 J k2 M J3 k4) (Set.Ioi 0) := by
  intro a ha b _ hab
  apply mul_lt_mul_of_pos_left _ hO
  apply Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha) hk.le) hM.le)
    (mul_pos hP hL).le)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hab hk) hM) (mul_pos hP hL)

omit hP in
theorem chapmanO3_strictAnti_J3 :
    StrictAntiOn (fun P => chapmanO3 O2 J2 k2 M P k4) (Set.Ioi 0) := by
  intro a ha b hb hab
  apply mul_lt_mul_of_pos_left _ hO
  apply Real.sqrt_lt_sqrt (div_nonneg (mul_pos (mul_pos hJ hk) hM).le (mul_pos hb hL).le)
  exact div_lt_div_of_pos_left (mul_pos (mul_pos hJ hk) hM) (mul_pos ha hL)
    (mul_lt_mul_of_pos_right hab hL)

end Chapman

section Boxes

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure ConservativeExchange (K : Matrix ι ι ℝ) : Prop where
  offdiag_nonneg : ∀ i j, i ≠ j → 0 ≤ K i j
  colsum_zero : ∀ j, ∑ i, K i j = 0

def Reaches (K : Matrix ι ι ℝ) (u v : ι) : Prop :=
  Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < K j i) u v

def OutflowReachable (K : Matrix ι ι ℝ) (d : ι → ℝ) : Prop :=
  ∀ j, ∃ r, Reaches K j r ∧ 0 < d r

def InflowReachable (K : Matrix ι ι ℝ) (b : ι → ℝ) : Prop :=
  ∀ i, ∃ s, 0 < b s ∧ Reaches K s i

def boxA (K : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ := K - diagonal d

def steadyState (K : Matrix ι ι ℝ) (d b : ι → ℝ) : ι → ℝ := (-boxA K d)⁻¹ *ᵥ b

def totalInflow (b : ι → ℝ) : ℝ := ∑ i, b i

def residenceTime (K : Matrix ι ι ℝ) (d b : ι → ℝ) : ℝ :=
  if totalInflow b = 0 then 0 else (∑ i, steadyState K d b i) / totalInflow b

/-- A negative minimum propagates along every negative edge to a row with positive sum. -/
theorem zmatrix_comparison {B : Matrix ι ι ℝ} {d v : ι → ℝ}
    (hrow : ∀ j, ∑ k, B j k = d j) (hd : ∀ j, 0 ≤ d j)
    (hoff : ∀ j k, j ≠ k → B j k ≤ 0)
    (hreach : ∀ j, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ B a b < 0) j r ∧ 0 < d r)
    (hv : ∀ i, 0 ≤ (B *ᵥ v) i) (i : ι) : 0 ≤ v i := by
  by_contra! hneg
  obtain ⟨s, _, hmin⟩ := Finset.univ.exists_min_image v ⟨i, Finset.mem_univ i⟩
  have hm (k : ι) : v s ≤ v k := hmin k (Finset.mem_univ k)
  have hs : v s < 0 := (hm i).trans_lt hneg
  -- At a minimum, each product is bounded above by its constant-vector counterpart.
  have row (j : ι) (hj : v j = v s) :
      d j = 0 ∧ ∀ k, j ≠ k ∧ B j k < 0 → v k = v s := by
    have hterm (k : ι) : B j k * v k ≤ B j k * v s := by
      by_cases he : j = k
      · simp [← he, hj]
      · exact mul_le_mul_of_nonpos_left (hm k) (hoff j k he)
    have hbound : (∑ k, B j k * v s) = d j * v s := by rw [← Finset.sum_mul, hrow]
    have hlo : 0 ≤ ∑ k, B j k * v k := hv j
    have hhi := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
    rw [hbound] at hhi
    have hdj : d j = 0 := ((hd j).eq_of_not_lt fun hp =>
      (not_lt_of_ge (hlo.trans hhi)) (mul_neg_of_pos_of_neg hp hs)).symm
    refine ⟨hdj, fun k h => (hm k).eq_of_not_lt ?_ |>.symm⟩
    intro hlt
    have hstrict := Finset.sum_lt_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_neg_left hlt h.2⟩
    rw [hbound, hdj, zero_mul] at hstrict
    exact (not_lt_of_ge hlo) hstrict
  obtain ⟨r, hpath, hr⟩ := hreach s
  have hval : v r = v s := by
    clear hr
    induction hpath with
    | refl => rfl
    | tail _ hedge ih => exact (row _ ih).2 _ hedge
  exact hr.ne' (row r hval).1

variable {K : Matrix ι ι ℝ} {d b : ι → ℝ}
  (hK : ConservativeExchange K) (hd : ∀ j, 0 ≤ d j) (hout : OutflowReachable K d)

include hK hd hout in
theorem negBoxA_inv_nonneg :
    IsUnit (-boxA K d) ∧ ∀ i j, 0 ≤ (-boxA K d)⁻¹ i j := by
  let C := -boxA K d
  let B := Cᵀ
  have hentry (j k : ι) : B j k = diagonal d k j - K k j := by
    change -(K k j - diagonal d k j) = _
    abel
  have hrow (j : ι) : ∑ k, B j k = d j := by
    simp_rw [hentry]
    simp [Finset.sum_sub_distrib, diagonal_apply, hK.colsum_zero]
  have hoff (j k : ι) (hne : j ≠ k) : B j k = -K k j := by
    simp [hentry, hne.symm]
  have hreach (j : ι) : ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ B a b < 0) j r ∧
      0 < d r := by
    obtain ⟨r, hp, hr⟩ := hout j
    refine ⟨r, Relation.ReflTransGen.mono (r := fun a b => a ≠ b ∧ 0 < K b a) ?_ j r hp, hr⟩
    intro a b hab
    exact ⟨hab.1, by rw [hoff a b hab.1]; exact neg_lt_zero.mpr hab.2⟩
  have compare {v : ι → ℝ} := zmatrix_comparison (v := v) hrow hd
    (fun j k h => by rw [hoff j k h]; exact neg_nonpos.mpr (hK.offdiag_nonneg k j h.symm))
    hreach
  have hB : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y hxy
    have nonnegDiff {u w : ι → ℝ} (h : B *ᵥ u = B *ᵥ w) : ∀ i, 0 ≤ (u - w) i := by
      apply compare
      simp [Matrix.mulVec_sub, h]
    exact funext fun i => le_antisymm (sub_nonneg.mp (nonnegDiff hxy.symm i))
      (sub_nonneg.mp (nonnegDiff hxy i)))
  refine ⟨(Matrix.isUnit_transpose C).mp hB, ?_⟩
  intro i j
  change 0 ≤ C⁻¹ᵀ j i
  rw [Matrix.transpose_nonsing_inv]
  change 0 ≤ B⁻¹.col i j
  rw [← Matrix.mulVec_single_one]
  apply compare
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.one_mulVec]
  intro k
  by_cases he : k = i <;> simp [he]

private theorem steady_equation (hunit : IsUnit (-boxA K d)) :
    (-boxA K d) *ᵥ steadyState K d b = b := by
  rw [steadyState, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

include hK hd hout

theorem steadyState_solves : boxA K d *ᵥ steadyState K d b + b = 0 := by
  have he := steady_equation (b := b) (negBoxA_inv_nonneg hK hd hout).1
  rw [Matrix.neg_mulVec] at he
  exact add_eq_zero_iff_neg_eq.mpr he

theorem steadyState_unique {x : ι → ℝ} (hx : boxA K d *ᵥ x + b = 0) :
    x = steadyState K d b := by
  have hunit := (negBoxA_inv_nonneg hK hd hout).1
  apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
  rw [steady_equation hunit, Matrix.neg_mulVec]
  exact add_eq_zero_iff_neg_eq.mp hx

omit hK hd hout in
theorem steadyState_eq_zero_of_inflow_zero (hb : b = 0) : steadyState K d b = 0 := by
  simp [steadyState, hb]

theorem steadyState_nonneg (hb : ∀ i, 0 ≤ b i) (i : ι) : 0 ≤ steadyState K d b i :=
  Finset.sum_nonneg fun j _ => mul_nonneg ((negBoxA_inv_nonneg hK hd hout).2 i j) (hb j)

/-- On the physical (untransposed) equation, a zero component forces its predecessors
and its local source to vanish. -/
theorem steadyState_pos (hb : ∀ i, 0 ≤ b i) (hin : InflowReachable K b) (i : ι) :
    0 < steadyState K d b i := by
  let x := steadyState K d b
  have hx (j : ι) : 0 ≤ x j := steadyState_nonneg hK hd hout hb j
  have he := steady_equation (b := b) (negBoxA_inv_nonneg hK hd hout).1
  have hC : -boxA K d = diagonal d - K := neg_sub _ _
  rw [hC, Matrix.sub_mulVec] at he
  have zeros (j : ι) (hj : x j = 0) :
      b j = 0 ∧ ∀ k, k ≠ j ∧ 0 < K j k → x k = 0 := by
    have hrow := congrFun he j
    change (diagonal d *ᵥ x) j - (∑ k, K j k * x k) = b j at hrow
    rw [Matrix.mulVec_diagonal, hj, mul_zero, zero_sub] at hrow
    have hterm (k : ι) (_ : k ∈ Finset.univ) : 0 ≤ K j k * x k := by
      by_cases h : j = k
      · simp [← h, hj]
      · exact mul_nonneg (hK.offdiag_nonneg j k h) (hx k)
    have hsum := Finset.sum_nonneg hterm
    have hzero : ∑ k, K j k * x k = 0 := by linarith [hb j]
    refine ⟨by simpa [hzero] using hrow.symm, fun k hk => ?_⟩
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero k
      (Finset.mem_univ k))).resolve_left hk.2.ne'
  apply (hx i).lt_of_ne
  intro hzero
  obtain ⟨s, hs, hpath⟩ := hin i
  have back : x i = 0 → x s = 0 := by
    clear hzero
    induction hpath with
    | refl => exact id
    | tail _ hedge ih => exact fun he => ih ((zeros _ he).2 _ hedge)
  exact hs.ne' (zeros s (back hzero.symm)).1

theorem steadyState_massBalance :
    ∑ j, d j * steadyState K d b j = ∑ i, b i := by
  let x := steadyState K d b
  have he := steady_equation (b := b) (negBoxA_inv_nonneg hK hd hout).1
  rw [show -boxA K d = diagonal d - K from neg_sub _ _, Matrix.sub_mulVec] at he
  have hrow (j : ι) : b j = d j * x j - ∑ k, K j k * x k := by
    rw [← Matrix.mulVec_diagonal]
    exact (congrFun he j).symm
  have exchange : ∑ j, ∑ k, K j k * x k = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hK.colsum_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, exchange, sub_zero]

omit hK hd hout in
theorem littleLaw (hf : 0 < totalInflow b) :
    residenceTime K d b * totalInflow b = ∑ i, steadyState K d b i := by
  simp [residenceTime, hf.ne']

theorem residenceTime_pos (hb : ∀ i, 0 ≤ b i) (hf : 0 < totalInflow b) :
    0 < residenceTime K d b := by
  simp only [residenceTime, hf.ne', ↓reduceIte]
  apply div_pos _ hf
  have hn (i : ι) (_ : i ∈ Finset.univ) := steadyState_nonneg hK hd hout hb i
  apply lt_of_le_of_ne (Finset.sum_nonneg hn)
  intro he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm
  have hbal := steadyState_massBalance (b := b) hK hd hout
  simp [fun i => hz i (Finset.mem_univ i)] at hbal
  exact hf.ne' hbal.symm

end Boxes

end

end ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels
