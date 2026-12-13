import QFT.Wightman.CovariantFields
import Math.Lorentz.Minkowski
import Math.Lorentz.Lightcone
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Within
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import QFT.Wightman.Framework.VladimirovAnalytic

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.SpinorTopology MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cone_multilinear_seminorm_bound {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (lm : ℕ × ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin n × Fin 4),
      (k.factorial : ℝ)⁻¹ *
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ lm)
          (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r))) ≤
        C * M ^ k := by
  rcases lm with ⟨l, m⟩
  obtain ⟨c_z, hc_pos, h_dec⟩ := cone_psi_iteratedFDeriv_exp_decay hn hz
  choose A hA_nn hA using h_dec
  obtain ⟨M_l, hMl_nn, hMl⟩ := poly_mul_neg_exp_bounded l (c_z / 2) (by positivity)
  let B_op : ℝ := 1 + ∑ i : Fin n × Fin 4, ‖vladimirov_phase_CLM n (vladimirov_basis n i)‖
  have hB_nn : 0 ≤ B_op := by positivity
  have hB_op : ∀ i : Fin n × Fin 4, ‖vladimirov_phase_CLM n (vladimirov_basis n i)‖ ≤ B_op := by
    intro i
    have h_in : ‖vladimirov_phase_CLM n (vladimirov_basis n i)‖ ≤
        ∑ idx : Fin n × Fin 4, ‖vladimirov_phase_CLM n (vladimirov_basis n idx)‖ :=
      Finset.single_le_sum (f := fun idx : Fin n × Fin 4 =>
        ‖vladimirov_phase_CLM n (vladimirov_basis n idx)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    linarith
  let A_sum : ℝ := ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * A i
  have hAsum_nn : 0 ≤ A_sum := Finset.sum_nonneg
    (fun i _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hA_nn i))
  let C : ℝ := 2 * (m.factorial : ℝ) * A_sum * M_l
  let M : ℝ := 2 * B_op * (1 + (c_z / 2)⁻¹)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hAsum_nn) hMl_nn
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hB_nn) (by positivity)
  refine ⟨C, M, hC_nn, hM_nn, ?_⟩
  intro k j
  have h_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [inv_mul_le_iff₀ h_fac_pos]
  change (SchwartzMap.seminorm ℝ l m) _ ≤ (k.factorial : ℝ) * (C * M ^ k)
  refine SchwartzMap.seminorm_le_bound ℝ l m _
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC_nn (pow_nonneg hM_nn k))) fun p => ?_
  have h_coe : ⇑(cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r))) =
      cone_multilinear_psi n z k (fun r => vladimirov_basis n (j r)) := by
    ext q
    exact cone_multilinear_psi_schwartz_apply n hn z hz k _ q
  rw [h_coe]
  have h_fderiv := norm_iteratedFDeriv_le_factorial_mul_taylor_norm m
    (cone_multilinear_psi n z k (fun r => vladimirov_basis n (j r))) p
  have h_tnorm := cone_multilinear_psi_taylor_norm_le n z m B_op hB_nn hB_op k j p
  have h_psi_tnorm : vladimirov_taylor_norm m (cone_psi n z) p ≤ A_sum * Real.exp (-c_z * ‖p‖) := by
    dsimp [vladimirov_taylor_norm, A_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA i p) (by positivity)
  have h_pl : ‖p‖ ^ l ≤ (1 + ‖p‖) ^ l := pow_le_pow_left₀ (norm_nonneg p) (by linarith) l
  have h_exp_split : Real.exp (-c_z * ‖p‖) =
      Real.exp (-(c_z / 2) * ‖p‖) * Real.exp (-(c_z / 2) * ‖p‖) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h_k_exp : (1 + ‖p‖) ^ k * Real.exp (-(c_z / 2) * ‖p‖) ≤
      (k.factorial : ℝ) * 2 * (2 * (1 + (c_z / 2)⁻¹)) ^ k := by
    let α := c_z / 2
    have hα : 0 < α := by positivity
    have h1 := pow_one_add_le_two_pow_mul ‖p‖ (norm_nonneg p) k k le_rfl
    have h_rk : ‖p‖ ^ k * Real.exp (-α * ‖p‖) ≤ (k.factorial : ℝ) * (α⁻¹) ^ k := by
      have hαr : 0 ≤ α * ‖p‖ := mul_nonneg hα.le (norm_nonneg p)
      have h_term : (α * ‖p‖) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * ‖p‖) :=
        (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hαr i) (Nat.cast_nonneg _))
          (Finset.self_mem_range_succ k)).trans (Real.sum_le_exp_of_nonneg hαr (k + 1))
      have h_mul := mul_le_mul_of_nonneg_right h_term (Real.exp_pos (-α * ‖p‖)).le
      have h_one : Real.exp (α * ‖p‖) * Real.exp (-α * ‖p‖) = 1 := by
        rw [← Real.exp_add]
        simp
      rw [h_one, mul_pow, div_mul_eq_mul_div, div_le_one h_fac_pos] at h_mul
      have h_ak : 0 < α ^ k := pow_pos hα k
      have h_inv_pow : (α⁻¹) ^ k = (α ^ k)⁻¹ := inv_pow α k
      rw [h_inv_pow, ← div_eq_mul_inv, le_div_iff₀ h_ak]
      linarith
    have hexp_le1 : Real.exp (-α * ‖p‖) ≤ (k.factorial : ℝ) * 1 := by
      have he1 : Real.exp (-α * ‖p‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg p])
      have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      linarith
    have h_sum_pow : 1 + (α⁻¹) ^ k ≤ 2 * (1 + α⁻¹) ^ k := by
      have h_pow_le : (α⁻¹) ^ k ≤ (1 + α⁻¹) ^ k :=
        pow_le_pow_left₀ (inv_nonneg.mpr hα.le) (by linarith) k
      have h_one_le : (1 : ℝ) ≤ (1 + α⁻¹) ^ k :=
        one_le_pow₀ (by linarith [inv_nonneg.mpr hα.le])
      linarith
    calc (1 + ‖p‖) ^ k * Real.exp (-α * ‖p‖)
        ≤ (2 ^ k * (1 + ‖p‖ ^ k)) * Real.exp (-α * ‖p‖) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 ^ k * (Real.exp (-α * ‖p‖) + ‖p‖ ^ k * Real.exp (-α * ‖p‖)) := by ring
      _ ≤ 2 ^ k * ((k.factorial : ℝ) * 1 + (k.factorial : ℝ) * (α⁻¹) ^ k) := by gcongr
      _ = (k.factorial : ℝ) * (2 ^ k * (1 + (α⁻¹) ^ k)) := by ring
      _ ≤ (k.factorial : ℝ) * (2 ^ k * (2 * (1 + α⁻¹) ^ k)) := by gcongr
      _ = (k.factorial : ℝ) * 2 * (2 * (1 + α⁻¹)) ^ k := by
          rw [mul_pow]
          ring
  calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ m
          (cone_multilinear_psi n z k (fun r => vladimirov_basis n (j r))) p‖
      ≤ (1 + ‖p‖) ^ l * ((m.factorial : ℝ) *
          ((B_op * (1 + ‖p‖)) ^ k * (A_sum * Real.exp (-c_z * ‖p‖)))) := by
        refine mul_le_mul h_pl ?_ (norm_nonneg _) (pow_nonneg (by positivity) l)
        exact h_fderiv.trans (mul_le_mul_of_nonneg_left
          (h_tnorm.trans (mul_le_mul_of_nonneg_left h_psi_tnorm
            (pow_nonneg (mul_nonneg hB_nn (by positivity)) k))) (Nat.cast_nonneg _))
    _ = (m.factorial : ℝ) * A_sum * B_op ^ k *
          ((1 + ‖p‖) ^ l * Real.exp (-(c_z / 2) * ‖p‖)) *
          ((1 + ‖p‖) ^ k * Real.exp (-(c_z / 2) * ‖p‖)) := by
        rw [h_exp_split, mul_pow]
        ring
    _ ≤ (m.factorial : ℝ) * A_sum * B_op ^ k * M_l *
          ((k.factorial : ℝ) * 2 * (2 * (1 + (c_z / 2)⁻¹)) ^ k) := by
        refine mul_le_mul ?_ h_k_exp
          (mul_nonneg (pow_nonneg (by positivity) k) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hAsum_nn)
            (pow_nonneg hB_nn k)) hMl_nn)
        exact mul_le_mul_of_nonneg_left (hMl ‖p‖ (norm_nonneg p))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hAsum_nn) (pow_nonneg hB_nn k))
    _ = (k.factorial : ℝ) * (C * M ^ k) := by
        dsimp [C, M]
        rw [mul_pow, mul_pow, mul_pow]
        ring1

lemma cone_multilinear_finset_seminorm_bound {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (s : Finset (ℕ × ℕ)) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin n × Fin 4),
      (k.factorial : ℝ)⁻¹ *
        (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r))) ≤
        C * M ^ k := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, le_rfl, zero_le_one, fun k j => ?_⟩
    simp
  | @insert a s' ha ih =>
    obtain ⟨C1, M1, hC1, hM1, h1⟩ := cone_multilinear_seminorm_bound hn hz a
    obtain ⟨C2, M2, _hC2, hM2, h2⟩ := ih
    refine ⟨max C1 C2, max M1 M2, le_max_of_le_left hC1, le_max_of_le_left hM1, fun k j => ?_⟩
    rw [Finset.sup_insert, Seminorm.sup_apply, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · exact (h1 k j).trans (mul_le_mul (le_max_left C1 C2)
        (pow_le_pow_left₀ hM1 (le_max_left M1 M2) k) (pow_nonneg hM1 k) (le_max_of_le_left hC1))
    · exact (h2 k j).trans (mul_le_mul (le_max_right C1 C2)
        (pow_le_pow_left₀ hM2 (le_max_right M1 M2) k) (pow_nonneg hM2 k) (le_max_of_le_left hC1))

lemma cone_formal_series_radius_pos {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    0 < (cone_formal_series n hn z hz T).radius := by
  obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  obtain ⟨C_s, M_s, hCs_nn, hMs_nn, h_sem⟩ := cone_multilinear_finset_seminorm_bound hn hz s
  let r_val : ℝ := (4 * (n : ℝ) * M_s + 1)⁻¹
  have hr_pos : 0 < r_val := by positivity
  let r_nn : NNReal := ⟨r_val, hr_pos.le⟩
  have hr_enn : (0 : ENNReal) < (r_nn : ENNReal) := ENNReal.coe_pos.mpr hr_pos
  refine lt_of_lt_of_le hr_enn ?_
  apply FormalMultilinearSeries.le_radius_of_bound _ (C_T * C_s)
  intro k
  have h_norm_sum : ‖cone_formal_series n hn z hz T k‖ ≤
      ∑ j : Fin k → Fin n × Fin 4, ‖cone_basis_coeff n hn z hz T k j‖ := by
    dsimp [cone_formal_series]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (vladimirov_monomial_multilinear_norm_le n k j)
  have h_each : ∀ j : Fin k → Fin n × Fin 4,
      ‖cone_basis_coeff n hn z hz T k j‖ ≤ C_T * C_s * M_s ^ k := by
    intro j
    dsimp [cone_basis_coeff]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hT := hT_bound (cone_multilinear_psi_schwartz n hn z hz k
      (fun r => vladimirov_basis n (j r)))
    have h1 := h_sem k j
    calc (k.factorial : ℝ)⁻¹ *
          ‖T (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))‖
        ≤ (k.factorial : ℝ)⁻¹ * (C_T * (s.sup (schwartzSeminormFamily ℝ _ ℂ))
            (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = C_T * ((k.factorial : ℝ)⁻¹ * (s.sup (schwartzSeminormFamily ℝ _ ℂ))
            (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))) := by
          ring
      _ ≤ C_T * (C_s * M_s ^ k) := mul_le_mul_of_nonneg_left h1 hCT_pos.le
      _ = C_T * C_s * M_s ^ k := by ring
  have h_card : (Finset.univ : Finset (Fin k → Fin n × Fin 4)).card = (4 * n) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have h_sum_le : (∑ j : Fin k → Fin n × Fin 4, ‖cone_basis_coeff n hn z hz T k j‖) ≤
      (C_T * C_s) * (4 * (n : ℝ) * M_s) ^ k := by
    refine (Finset.sum_le_sum fun j _ => h_each j).trans ?_
    rw [Finset.sum_const, h_card, nsmul_eq_mul]
    push_cast
    rw [mul_pow, mul_pow]
    exact le_of_eq (by ring)
  have h_r_pow : (4 * (n : ℝ) * M_s) * (r_nn : ℝ) ≤ 1 := by
    change (4 * (n : ℝ) * M_s) * (4 * (n : ℝ) * M_s + 1)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  calc ‖cone_formal_series n hn z hz T k‖ * (r_nn : ℝ) ^ k
      ≤ ((C_T * C_s) * (4 * (n : ℝ) * M_s) ^ k) * (r_nn : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (h_norm_sum.trans h_sum_le) (by positivity)
    _ = (C_T * C_s) * ((4 * (n : ℝ) * M_s) * (r_nn : ℝ)) ^ k := by
        rw [mul_pow]
        ring
    _ ≤ (C_T * C_s) * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by positivity) h_r_pow) (by positivity)
    _ = C_T * C_s := mul_one _

noncomputable def cone_iter_psi_schwartz_total (n : ℕ) (hn : ¬ n ≤ 1)
    (w y : Fin n → Fin 4 → ℂ) (m : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ m)
    (cone_psi_schwartz_total n hn w)

lemma cone_iter_slice_hasDerivAt {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (y : Fin n → Fin 4 → ℂ)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (m : ℕ)
    {t : ℂ} (ht : z + t • y ∈ forward_tube_n n) :
    HasDerivAt (fun s : ℂ => T (cone_iter_psi_schwartz_total n hn (z + s • y) y m))
      (T (cone_iter_psi_schwartz_total n hn (z + t • y) y (m + 1))) t := by
  let Tm : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    T.comp (SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ m))
  have hF := cone_hasFDerivAt_schwartz_family hn ht Tm
  have hL : HasDerivAt (fun s : ℂ => z + s • y) y t := by
    simpa using ((hasDerivAt_id' t).smul_const y).const_add z
  have h_comp := HasFDerivAt.comp_hasDerivAt t hF hL
  have h_val : cone_deriv_T_CLM n hn (z + t • y) ht Tm y =
      T (cone_iter_psi_schwartz_total n hn (z + t • y) y (m + 1)) := by
    rw [cone_deriv_T_CLM_apply]
    dsimp [Tm, cone_iter_psi_schwartz_total]
    rw [cone_psi_schwartz_total_eq hn ht]
    congr 1
    ext p
    have ht1 := vladimirov_phase_clm_pow_temperate n y m
    have ht2 := vladimirov_phase_clm_pow_temperate n y (m + 1)
    rw [SchwartzMap.smulLeftCLM_apply_apply ht1, SchwartzMap.smulLeftCLM_apply_apply ht2,
      cone_iter_psi_schwartz_apply, pow_succ]
    have h_rhs : (cone_psi_schwartz n hn (z + t • y) ht) p = cone_psi n (z + t • y) p := rfl
    rw [h_rhs]
    ring
  rw [h_val] at h_comp
  exact h_comp

lemma cone_iter_slice_iteratedDeriv {n : ℕ} (hn : ¬ n ≤ 1)
    {z y : Fin n → Fin 4 → ℂ}
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    {R : ℝ} (h_ball : ∀ t ∈ Metric.ball (0 : ℂ) R, z + t • y ∈ forward_tube_n n) :
    ∀ (k m : ℕ) {t : ℂ}, t ∈ Metric.ball (0 : ℂ) R →
      iteratedDeriv k (fun s : ℂ => T (cone_iter_psi_schwartz_total n hn (z + s • y) y m)) t =
        T (cone_iter_psi_schwartz_total n hn (z + t • y) y (m + k)) := by
  intro k
  induction k with
  | zero =>
    intro m t _ht
    simp
  | succ k ih =>
    intro m t ht
    rw [iteratedDeriv_succ']
    have h_ev : deriv (fun s : ℂ => T (cone_iter_psi_schwartz_total n hn (z + s • y) y m)) =ᶠ[𝓝 t]
        fun s : ℂ => T (cone_iter_psi_schwartz_total n hn (z + s • y) y (m + 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact (cone_iter_slice_hasDerivAt hn y T m (h_ball s hs)).deriv
    rw [h_ev.iteratedDeriv_eq, ih (m + 1) ht]
    rw [show m + 1 + k = m + (k + 1) by omega]

lemma cone_psi_schwartz_analyticAt {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    AnalyticAt ℂ (fun w => T (cone_psi_schwartz_total n hn w)) z := by
  let P := cone_formal_series n hn z hz T
  have hP_pos : 0 < P.radius := cone_formal_series_radius_pos hn hz T
  obtain ⟨r0, hr0_pos, h_ball0⟩ := Metric.isOpen_iff.mp (forward_tube_n_isOpen n) z hz
  let r_rad : ℝ := if P.radius = ⊤ then 1 else P.radius.toReal
  have hr_rad_pos : 0 < r_rad := by
    dsimp [r_rad]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hP_pos.ne' htop
  let r1 : ℝ := min (r0 / 3) r_rad
  have hr1_pos : 0 < r1 := lt_min (by positivity) hr_rad_pos
  have hr1_le_rad : ENNReal.ofReal r1 ≤ P.radius := by
    have h1 : r1 ≤ r_rad := min_le_right _ _
    dsimp [r_rad] at h1
    split_ifs at h1 with htop
    · rw [htop]
      exact le_top
    · exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal_le)
  refine ⟨P, ENNReal.ofReal r1, hr1_le_rad, ENNReal.ofReal_pos.mpr hr1_pos, ?_⟩
  intro y hy
  have hy_norm : ‖y‖ < r1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr1_pos).mp hy
  have hy_in_rad : y ∈ Metric.eball 0 P.radius := Metric.eball_subset_eball hr1_le_rad hy
  have h_sum := P.hasSum hy_in_rad
  have h_tube3 : ∀ t ∈ Metric.ball (0 : ℂ) 3, z + t • y ∈ forward_tube_n n := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    apply h_ball0
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hr1_r0 : 3 * r1 ≤ r0 := by
      have h1 : r1 ≤ r0 / 3 := min_le_left _ _
      linarith
    nlinarith [norm_nonneg t, norm_nonneg y]
  let g : ℂ → ℂ := fun t => T (cone_psi_schwartz_total n hn (z + t • y))
  have hg_eq0 : g = fun t => T (cone_iter_psi_schwartz_total n hn (z + t • y) y 0) := by
    ext t
    dsimp [g, cone_iter_psi_schwartz_total]
    congr 1
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply (vladimirov_phase_clm_pow_temperate n y 0)]
    simp
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (2 : NNReal)) := by
    intro t ht
    have ht3 : t ∈ Metric.ball (0 : ℂ) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt ht (by norm_num)
    rw [hg_eq0]
    exact (cone_iter_slice_hasDerivAt hn y T 0
      (h_tube3 t ht3)).differentiableAt.differentiableWithinAt
  have hC : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 (2 : NNReal)) 0 (2 : NNReal) :=
    hg_diff.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 2)
  have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) ((2 : NNReal) : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right]
    norm_num
  have hC_sum := hC.sum h1_mem
  rw [zero_add] at hC_sum
  have hg1 : g 1 = T (cone_psi_schwartz_total n hn (z + y)) := by
    dsimp [g]
    rw [one_smul]
  have h_coeff : ∀ k, (cauchyPowerSeries g 0 (2 : NNReal)) k (fun _ => 1) = P k (fun _ => y) := by
    intro k
    have h_fact := hC.factorial_smul (1 : ℂ) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
      ← Nat.cast_smul_eq_nsmul ℂ] at h_fact
    have h_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h_c_eq : (cauchyPowerSeries g 0 (2 : NNReal)) k (fun _ => 1) =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 := by
      apply mul_left_cancel₀ h_ne
      rw [← mul_assoc, mul_inv_cancel₀ h_ne, one_mul, ← smul_eq_mul]
      exact h_fact
    rw [h_c_eq, cone_formal_series_diag]
    congr 1
    rw [hg_eq0]
    have h_id := cone_iter_slice_iteratedDeriv hn T h_tube3 k 0
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 3))
    simp only [zero_smul, add_zero, zero_add] at h_id
    rw [h_id]
    dsimp [cone_iter_psi_schwartz_total, cone_iter_psi_schwartz]
    rw [cone_psi_schwartz_total_eq hn hz]
  have hP_sum_eq : P.sum y = T (cone_psi_schwartz_total n hn (z + y)) := by
    rw [← hg1, hC_sum]
    dsimp [FormalMultilinearSeries.sum]
    exact tsum_congr fun k => (h_coeff k).symm
  rwa [hP_sum_eq] at h_sum

lemma cone_H_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    ∀ n α, AnalyticOn ℂ (cone_H W n α) (forward_tube_n n) := by
  intro n α
  by_cases hn : n ≤ 1
  · have h_eq : cone_H W n α = vladimirov_H W n α := by
      ext z
      exact dite_eq_left hn
    rw [h_eq]
    exact vladimirov_H_analytic R W hspec hP n α
  · have h_eq : cone_H W n α =
        fun z => ((W n α).comp (invMinkowskiFourierCLM n)) (cone_psi_schwartz_total n hn z) := by
      ext z
      exact dite_eq_right hn
    rw [h_eq, (forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd]
    intro z hz
    exact cone_psi_schwartz_analyticAt hn hz ((W n α).comp (invMinkowskiFourierCLM n))

lemma analytic_1d_eq_zero_of_real_eq_zero (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (hr : ∀ r : ℝ, g (r : ℂ) = 0) :
    ∀ z : ℂ, g z = 0 := by
  have h_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((δ / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hr (δ / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [Set.mem_compl_singleton_iff]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : 0 < δ / 2))
  have h_eq := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) h_freq
  exact fun z => h_eq (Set.mem_univ z)

lemma analytic_update_1d (F : (Fin 4 → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F Set.univ)
    (v : Fin 4 → ℂ) (idx : Fin 4) :
    AnalyticOnNhd ℂ (fun z : ℂ => F (Function.update v idx z)) Set.univ := by
  intro z _
  have h_aff : (fun w : ℂ => Function.update v idx w) =
      fun w => Function.update v idx 0 + w • Pi.single idx (1 : ℂ) := by
    ext w μ
    by_cases hμ : μ = idx
    · subst hμ
      simp
    · simp [hμ]
  have h_an_aff : AnalyticAt ℂ (fun w : ℂ => Function.update v idx w) z := by
    rw [h_aff]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (hF _ (Set.mem_univ _)).comp h_an_aff

lemma analytic_fin4_eq_zero_of_real_eq_zero (F : (Fin 4 → ℂ) → ℂ)
    (hF : AnalyticOnNhd ℂ F Set.univ)
    (h_real : ∀ b : Fin 4 → ℝ, F (fun μ => (b μ : ℂ)) = 0) :
    ∀ w : Fin 4 → ℂ, F w = 0 := by
  have h0 : ∀ (z0 : ℂ) (b1 b2 b3 : ℝ), F ![z0, (b1 : ℂ), (b2 : ℂ), (b3 : ℂ)] = 0 := by
    intro z0 b1 b2 b3
    let v : Fin 4 → ℂ := ![0, (b1 : ℂ), (b2 : ℂ), (b3 : ℂ)]
    have hv_eq : ∀ w : ℂ, Function.update v 0 w = ![w, (b1 : ℂ), (b2 : ℂ), (b3 : ℂ)] := by
      intro w; ext μ; fin_cases μ <;> rfl
    have h1d := analytic_1d_eq_zero_of_real_eq_zero (fun w => F (Function.update v 0 w))
      (analytic_update_1d F hF v 0) (fun r => by
        rw [hv_eq]
        have hr_eq : ![(r : ℂ), (b1 : ℂ), (b2 : ℂ), (b3 : ℂ)] =
            fun μ => ((![r, b1, b2, b3] μ : ℝ) : ℂ) := by
          ext μ; fin_cases μ <;> rfl
        rw [hr_eq]
        exact h_real _)
    simpa [hv_eq] using h1d z0
  have h1 : ∀ (z0 z1 : ℂ) (b2 b3 : ℝ), F ![z0, z1, (b2 : ℂ), (b3 : ℂ)] = 0 := by
    intro z0 z1 b2 b3
    let v : Fin 4 → ℂ := ![z0, 0, (b2 : ℂ), (b3 : ℂ)]
    have hv_eq : ∀ w : ℂ, Function.update v 1 w = ![z0, w, (b2 : ℂ), (b3 : ℂ)] := by
      intro w; ext μ; fin_cases μ <;> rfl
    have h1d := analytic_1d_eq_zero_of_real_eq_zero (fun w => F (Function.update v 1 w))
      (analytic_update_1d F hF v 1) (fun r => by rw [hv_eq]; exact h0 z0 r b2 b3)
    simpa [hv_eq] using h1d z1
  have h2 : ∀ (z0 z1 z2 : ℂ) (b3 : ℝ), F ![z0, z1, z2, (b3 : ℂ)] = 0 := by
    intro z0 z1 z2 b3
    let v : Fin 4 → ℂ := ![z0, z1, 0, (b3 : ℂ)]
    have hv_eq : ∀ w : ℂ, Function.update v 2 w = ![z0, z1, w, (b3 : ℂ)] := by
      intro w; ext μ; fin_cases μ <;> rfl
    have h1d := analytic_1d_eq_zero_of_real_eq_zero (fun w => F (Function.update v 2 w))
      (analytic_update_1d F hF v 2) (fun r => by rw [hv_eq]; exact h1 z0 z1 r b3)
    simpa [hv_eq] using h1d z2
  intro w
  let v : Fin 4 → ℂ := ![w 0, w 1, w 2, 0]
  have hv_eq : ∀ u : ℂ, Function.update v 3 u = ![w 0, w 1, w 2, u] := by
    intro u; ext μ; fin_cases μ <;> rfl
  have h1d := analytic_1d_eq_zero_of_real_eq_zero (fun u => F (Function.update v 3 u))
    (analytic_update_1d F hF v 3) (fun r => by rw [hv_eq]; exact h2 (w 0) (w 1) (w 2) r)
  have hw_eq : ![w 0, w 1, w 2, w 3] = w := by ext μ; fin_cases μ <;> rfl
  simpa [hv_eq, hw_eq] using h1d (w 3)

lemma shift_mem_forward_tube_n {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) (a : Fin 4 → ℂ) :
    (fun i μ => z i μ + a μ) ∈ forward_tube_n n := by
  intro i hi
  have h_eq : (fun μ => -(((z i μ + a μ) - (z ⟨i.val + 1, hi⟩ μ + a μ)).im)) =
      fun μ => -((z i μ - z ⟨i.val + 1, hi⟩ μ).im) := by
    ext μ
    congr 2
    ring
  change (fun μ => -(((z i μ + a μ) - (z ⟨i.val + 1, hi⟩ μ + a μ)).im)) ∈ forward_light_cone
  rw [h_eq]
  exact hz i hi

lemma invMinkowskiFourier_cone_psi_shift {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (b : Fin 4 → ℝ) :
    invMinkowskiFourierCLM n
        (cone_psi_schwartz n hn (fun i μ => z i μ + (b μ : ℂ))
          (shift_mem_forward_tube_n hz (fun μ => (b μ : ℂ)))) =
      schwartzTranslateN n (fun _ => b)
        (invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz)) := by
  apply minkowskiFourier_injective
  intro p
  rw [minkowskiFourier_invMinkowskiFourierCLM_all, minkowskiFourier_schwartzTranslateN,
    minkowskiFourier_invMinkowskiFourierCLM_all]
  change cone_psi n (fun i μ => z i μ + (b μ : ℂ)) p =
    Complex.exp (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) b : ℝ) : ℂ))) *
      cone_psi n z p
  dsimp [cone_psi, vladimirov_kernel]
  have h_sum : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => z k μ + (b μ : ℂ))) =
      (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) +
        ((∑ k : Fin n, minkowskiInner (p k) b : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [minkowskiInnerC]
    rw [minkowskiInner_explicit]
    push_cast
    ring
  rw [h_sum]
  have h_exp : -Complex.I * ((∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) +
      ((∑ k : Fin n, minkowskiInner (p k) b : ℝ) : ℂ)) =
      (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) b : ℝ) : ℂ))) +
      (-Complex.I * ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) := by ring
  rw [h_exp, Complex.exp_add]
  ring

lemma cone_H_translation_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n →
      cone_H W n α (fun i μ => z i μ + a μ) = cone_H W n α z := by
  intro n α z a hz
  let shiftCLM : (Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    ContinuousLinearMap.pi fun _i : Fin n => ContinuousLinearMap.id ℂ (Fin 4 → ℂ)
  have h_shift_an : ∀ w : Fin 4 → ℂ, AnalyticAt ℂ (fun u : Fin 4 → ℂ => z + shiftCLM u) w :=
    fun w => analyticAt_const.add (shiftCLM.analyticAt w)
  have h_shift_eq : ∀ u : Fin 4 → ℂ, (z + shiftCLM u) = fun i μ => z i μ + u μ := by
    intro u; ext i μ; rfl
  by_cases hn : n ≤ 1
  · interval_cases n
    · congr 1
      exact Subsingleton.elim _ _
    · have h_f1 : forward_tube_n 1 = Set.univ := by
        ext u
        simp only [Set.mem_univ, iff_true]
        intro i hi
        omega
      have h_an1 : AnalyticOnNhd ℂ (cone_H W 1 α) Set.univ := by
        rw [← (isOpen_univ :
          IsOpen (Set.univ : Set (Fin 1 → Fin 4 → ℂ))).analyticOn_iff_analyticOnNhd,
          ← h_f1]
        exact cone_H_analytic R W hspec hP 1 α
      let F1 : (Fin 4 → ℂ) → ℂ := fun u => cone_H W 1 α (shiftCLM u) - cone_H W 1 α 0
      have hF1_an : AnalyticOnNhd ℂ F1 Set.univ := by
        intro u _
        exact ((h_an1 _ (Set.mem_univ _)).comp (shiftCLM.analyticAt u)).sub analyticAt_const
      have hF1_real : ∀ b : Fin 4 → ℝ, F1 (fun μ => (b μ : ℂ)) = 0 := by
        intro b
        dsimp [F1, cone_H]
        rw [sub_eq_zero]
        exact vladimirov_H_real_eq_const R W hP α (fun _ => b)
      have h_all_const : ∀ u : Fin 1 → Fin 4 → ℂ, cone_H W 1 α u = cone_H W 1 α 0 := by
        intro u
        have h_u0 : u = shiftCLM (u 0) := by ext i μ; fin_cases i; rfl
        rw [h_u0, ← sub_eq_zero]
        exact analytic_fin4_eq_zero_of_real_eq_zero F1 hF1_an hF1_real (u 0)
      rw [h_all_const (fun i μ => z i μ + a μ), h_all_const z]
  · let F : (Fin 4 → ℂ) → ℂ :=
      fun u => cone_H W n α (z + shiftCLM u) - cone_H W n α z
    have h_an_tube : AnalyticOnNhd ℂ (cone_H W n α) (forward_tube_n n) :=
      ((forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd.mp (cone_H_analytic R W hspec hP n α))
    have hF_an : AnalyticOnNhd ℂ F Set.univ := by
      intro u _
      have hu_tube : z + shiftCLM u ∈ forward_tube_n n := by
        rw [h_shift_eq]
        exact shift_mem_forward_tube_n hz u
      exact ((h_an_tube (z + shiftCLM u) hu_tube).comp_of_eq
        (h_shift_an u) rfl).sub analyticAt_const
    have hF_real : ∀ b : Fin 4 → ℝ, F (fun μ => (b μ : ℂ)) = 0 := by
      intro b
      dsimp [F]
      rw [h_shift_eq, sub_eq_zero]
      dsimp [cone_H]
      rw [dite_eq_right hn, dite_eq_right hn,
        cone_psi_schwartz_total_eq hn (shift_mem_forward_tube_n hz (fun μ => (b μ : ℂ))),
        cone_psi_schwartz_total_eq hn hz, invMinkowskiFourier_cone_psi_shift hn hz b]
      let f := invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz)
      exact translationInvariant_of_poincare R W hP n b α f (schwartzTranslateN n (fun _ => b) f)
        (fun x => schwartzTranslateN_shift n b f x)
    have h0 := analytic_fin4_eq_zero_of_real_eq_zero F hF_an hF_real a
    dsimp [F] at h0
    rw [h_shift_eq] at h0
    exact sub_eq_zero.mp h0

noncomputable def tubeApproach (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    Fin n → Fin 4 → ℂ :=
  fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)

lemma tubeApproach_mem_forward_tube_n (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 < t) :
    tubeApproach n x v t ∈ forward_tube_n n :=
  line_mem_forward_tube n x v hv t ht

lemma vladimirov_kernel_tubeApproach_zero (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ)
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (tubeApproach n 0 v t) p =
      Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) := by
  dsimp [vladimirov_kernel]
  congr 1
  have h_sum : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (tubeApproach n 0 v t k)) =
      Complex.I * ((t : ℂ) * ((∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℝ) : ℂ)) := by
    have h_term : ∀ k : Fin n,
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (tubeApproach n 0 v t k) =
          Complex.I * ((t : ℂ) * (((k : ℕ) : ℂ) * (minkowskiInner (p k) v : ℂ))) := by
      intro k
      dsimp [minkowskiInnerC, tubeApproach, Pi.zero_apply]
      rw [minkowskiInner_explicit]
      push_cast
      ring
    simp_rw [h_term, ← Finset.mul_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [h_sum]
  calc -Complex.I * (Complex.I * ((t : ℂ) *
        ((∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℝ) : ℂ)))
      = -(Complex.I ^ 2) * ((t : ℂ) *
        ((∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℝ) : ℂ)) := by ring
    _ = (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) := by
        rw [Complex.I_sq]
        ring

lemma complex_norm_exp_sub_one_le_of_re_le {w : ℂ} {B : ℝ} (hB : 0 ≤ B) (hw : w.re ≤ B) :
    ‖Complex.exp w - 1‖ ≤ 2 * Real.exp B * ‖w‖ := by
  have h1_le : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  by_cases hnorm : ‖w‖ ≤ 1
  · have h_sub := Complex.norm_exp_sub_one_le hnorm
    nlinarith [norm_nonneg w]
  · push Not at hnorm
    have h_tri : ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    have h_exp : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h_exp_le : Real.exp w.re ≤ Real.exp B := Real.exp_le_exp.mpr hw
    have h_one : ‖(1 : ℂ)‖ = 1 := norm_one
    have h2 : ‖Complex.exp w - 1‖ ≤ 2 * Real.exp B := by linarith
    nlinarith [Real.exp_pos B]

noncomputable def conv_schwartz (n : ℕ) (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (t : ℝ) (ht : 0 < t) : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun p => cone_psi_schwartz n hn (tubeApproach n 0 v t)
      (tubeApproach_mem_forward_tube_n n 0 v hv t ht) p)
    (minkowskiFourierCLM n f)

lemma conv_schwartz_apply (n : ℕ) (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (t : ℝ) (ht : 0 < t) (p : Fin n → Fin 4 → ℝ) :
    conv_schwartz n hn f v hv t ht p =
      cone_psi n (tubeApproach n 0 v t) p * minkowskiFourier f p := by
  dsimp [conv_schwartz]
  have htg : Function.HasTemperateGrowth
      (fun p => (cone_psi_schwartz n hn (tubeApproach n 0 v t)
        (tubeApproach_mem_forward_tube_n n 0 v hv t ht) p : ℂ)) :=
    (cone_psi_schwartz n hn (tubeApproach n 0 v t)
      (tubeApproach_mem_forward_tube_n n 0 v hv t ht)).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, minkowskiFourierCLM_apply]
  rfl

lemma conv_schwartz_eq_integral (n : ℕ) (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (t : ℝ) (ht : 0 < t) (p : Fin n → Fin 4 → ℝ) :
    conv_schwartz n hn f v hv t ht p =
      ∫ x : Fin n → Fin 4 → ℝ, f x * cone_psi n (tubeApproach n x v t) p := by
  rw [conv_schwartz_apply]
  have h_con : (fun x : Fin n → Fin 4 → ℝ => f x * cone_psi n (tubeApproach n x v t) p) =
      fun x => (coneSpectralCutoff n p : ℂ) *
        (f x * vladimirov_kernel n (tubeApproach n x v t) p) := by
    ext x
    dsimp [cone_psi]
    ring
  have h_int_eq : (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n (tubeApproach n x v t) p) =
      ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p := rfl
  rw [h_con, integral_const_mul, h_int_eq, integral_f_mul_vladimirov_kernel_line n f p v t,
    ← vladimirov_kernel_tubeApproach_zero n v t p]
  dsimp [cone_psi]
  ring

noncomputable def stdBasisVec (n : ℕ) (idx : Fin n × Fin 4) : Fin n → Fin 4 → ℝ :=
  fun i μ => if (i, μ) = idx then 1 else 0

lemma norm_stdBasisVec_le_one (n : ℕ) (idx : Fin n × Fin 4) :
    ‖stdBasisVec n idx‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun μ => ?_
  dsimp [stdBasisVec]
  split_ifs <;> norm_num

lemma vec_eq_sum_stdBasisVec (n : ℕ) (v : Fin n → Fin 4 → ℝ) :
    v = ∑ idx : Fin n × Fin 4, v idx.1 idx.2 • stdBasisVec n idx := by
  ext i μ
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (i, μ)]
  · simp
  · intro idx _ hne
    exact ite_eq_right (Ne.symm hne)
  · intro hi
    exact absurd (Finset.mem_univ (i, μ)) hi

lemma norm_multilinear_le_stdBasisVec (n m : ℕ)
    (M : (Fin n → Fin 4 → ℝ) [×m]→L[ℝ] ℂ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ α : Fin m → Fin n × Fin 4, ‖M (fun j => stdBasisVec n (α j))‖ ≤ B) :
    ‖M‖ ≤ (Fintype.card (Fin m → Fin n × Fin 4) : ℝ) * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv_sum : v = fun j : Fin m =>
      ∑ idx : Fin n × Fin 4, v j idx.1 idx.2 • stdBasisVec n idx :=
    funext fun j => vec_eq_sum_stdBasisVec n (v j)
  calc ‖M v‖
      = ‖M (fun j => ∑ idx : Fin n × Fin 4, v j idx.1 idx.2 • stdBasisVec n idx)‖ :=
          congr_arg norm (congr_arg M hv_sum)
    _ = ‖∑ α : Fin m → Fin n × Fin 4,
          (∏ j : Fin m, v j (α j).1 (α j).2) • M (fun j => stdBasisVec n (α j))‖ := by
          rw [ContinuousMultilinearMap.map_sum]
          refine congr_arg norm (Finset.sum_congr rfl fun α _ => ?_)
          exact ContinuousMultilinearMap.map_smul_univ M (fun j => v j (α j).1 (α j).2)
            (fun j => stdBasisVec n (α j))
    _ ≤ ∑ α : Fin m → Fin n × Fin 4,
          ‖(∏ j : Fin m, v j (α j).1 (α j).2) • M (fun j => stdBasisVec n (α j))‖ :=
          norm_sum_le _ _
    _ = ∑ α : Fin m → Fin n × Fin 4,
          (∏ j : Fin m, ‖v j (α j).1 (α j).2‖) * ‖M (fun j => stdBasisVec n (α j))‖ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
          simp_rw [← Real.norm_eq_abs]
    _ ≤ ∑ _α : Fin m → Fin n × Fin 4, (∏ j : Fin m, ‖v j‖) * B := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul
            (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
              (norm_le_pi_norm (v j (α j).1) (α j).2).trans (norm_le_pi_norm (v j) (α j).1))
            (hB α) (norm_nonneg _) (Finset.prod_nonneg fun j _ => norm_nonneg _)
    _ = (Fintype.card (Fin m → Fin n × Fin 4) : ℝ) * B * ∏ j : Fin m, ‖v j‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

abbrev JetBCF (n : ℕ) : Type :=
  BoundedContinuousFunction (Fin n → Fin 4 → ℝ) ℂ

abbrev JetIdx (n : ℕ) (s : Finset (ℕ × ℕ)) : Type :=
  Σ km : { km : ℕ × ℕ // km ∈ s }, (Fin km.1.2 → Fin n × Fin 4)

abbrev JetSpace (n : ℕ) (s : Finset (ℕ × ℕ)) : Type :=
  WithLp ⊤ (JetIdx n s → JetBCF n)

lemma jetCoord_norm_le (n : ℕ) (k m : ℕ) (α : Fin m → Fin n × Fin 4)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    ‖((‖p‖ ^ k : ℝ) : ℂ) * iteratedFDeriv ℝ m (⇑g) p (fun j => stdBasisVec n (α j))‖ ≤
      SchwartzMap.seminorm ℝ k m g := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) k)]
  have h_eval : ‖iteratedFDeriv ℝ m (⇑g) p (fun j => stdBasisVec n (α j))‖ ≤
      ‖iteratedFDeriv ℝ m (⇑g) p‖ := by
    calc ‖iteratedFDeriv ℝ m (⇑g) p (fun j => stdBasisVec n (α j))‖
        ≤ ‖iteratedFDeriv ℝ m (⇑g) p‖ * ∏ j : Fin m, ‖stdBasisVec n (α j)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ‖iteratedFDeriv ℝ m (⇑g) p‖ * ∏ _j : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
              (fun j _ => norm_stdBasisVec_le_one n (α j)))
            (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m (⇑g) p‖ := by simp
  exact (mul_le_mul_of_nonneg_left h_eval (pow_nonneg (norm_nonneg p) k)).trans
    (SchwartzMap.le_seminorm ℝ k m g p)

noncomputable def jetCoordBCF (n k m : ℕ) (α : Fin m → Fin n × Fin 4)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : JetBCF n where
  toFun p := ((‖p‖ ^ k : ℝ) : ℂ) * iteratedFDeriv ℝ m (⇑g) p (fun j => stdBasisVec n (α j))
  continuous_toFun := by
    have h1 : Continuous (fun p : Fin n → Fin 4 → ℝ => ((‖p‖ ^ k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_norm).pow k)
    have h2 : Continuous (fun p : Fin n → Fin 4 → ℝ =>
        iteratedFDeriv ℝ m (⇑g) p (fun j => stdBasisVec n (α j))) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → Fin 4 → ℝ) ℂ
        (fun j => stdBasisVec n (α j))).continuous.comp
        (g.smooth'.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    exact h1.mul h2
  map_bounded' := by
    refine ⟨2 * SchwartzMap.seminorm ℝ k m g, fun p q => ?_⟩
    rw [dist_eq_norm]
    have hp := jetCoord_norm_le n k m α g p
    have hq := jetCoord_norm_le n k m α g q
    exact (norm_sub_le _ _).trans (by linarith)

lemma continuous_iteratedFDeriv_schwartz_add {n : ℕ} (m : ℕ)
    (g₁ g₂ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    iteratedFDeriv ℝ m (⇑(g₁ + g₂)) p =
      iteratedFDeriv ℝ m (⇑g₁) p + iteratedFDeriv ℝ m (⇑g₂) p := by
  have h1 : ContDiffAt ℝ m (⇑g₁) p := (g₁.smooth m).contDiffAt
  have h2 : ContDiffAt ℝ m (⇑g₂) p := (g₂.smooth m).contDiffAt
  exact iteratedFDeriv_add_apply h1 h2

lemma continuous_iteratedFDeriv_schwartz_smul {n : ℕ} (m : ℕ) (c : ℂ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    iteratedFDeriv ℝ m (⇑(c • g)) p = c • iteratedFDeriv ℝ m (⇑g) p := by
  have hg : ContDiffAt ℝ m (⇑g) p := (g.smooth m).contDiffAt
  exact iteratedFDeriv_const_smul_apply (a := c) hg

noncomputable def jetCoordLM (n k m : ℕ) (α : Fin m → Fin n × Fin 4) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] JetBCF n where
  toFun := jetCoordBCF n k m α
  map_add' g₁ g₂ := BoundedContinuousFunction.ext fun p => by
    simp only [add_apply, jetCoordBCF,
      BoundedContinuousFunction.coe_mk, continuous_iteratedFDeriv_schwartz_add,
      mul_add]
  map_smul' c g := BoundedContinuousFunction.ext fun p => by
    simp only [RingHom.id_apply, smul_apply, jetCoordBCF,
      BoundedContinuousFunction.coe_mk, continuous_iteratedFDeriv_schwartz_smul,
      smul_eq_mul]
    ring

noncomputable def jetMapRaw (n : ℕ) (s : Finset (ℕ × ℕ)) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] (JetIdx n s → JetBCF n) where
  toFun g j := jetCoordLM n j.1.1.1 j.1.1.2 j.2 g
  map_add' g₁ g₂ := funext fun j => (jetCoordLM n j.1.1.1 j.1.1.2 j.2).map_add g₁ g₂
  map_smul' c g := funext fun j => (jetCoordLM n j.1.1.1 j.1.1.2 j.2).map_smul c g

noncomputable def jetMap (n : ℕ) (s : Finset (ℕ × ℕ)) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] JetSpace n s :=
  (PiLp.continuousLinearEquiv ⊤ ℂ (fun _ : JetIdx n s => JetBCF n)).symm.toLinearMap.comp
    (jetMapRaw n s)

noncomputable def jetConst (n : ℕ) (s : Finset (ℕ × ℕ)) : ℝ :=
  1 + ∑ km ∈ s, (Fintype.card (Fin km.2 → Fin n × Fin 4) : ℝ)

lemma jetConst_pos (n : ℕ) (s : Finset (ℕ × ℕ)) : 0 < jetConst n s := by
  dsimp [jetConst]
  have h_sum : 0 ≤ ∑ km ∈ s, (Fintype.card (Fin km.2 → Fin n × Fin 4) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

lemma jetMap_seminorm_le (n : ℕ) (s : Finset (ℕ × ℕ))
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) g ≤
      jetConst n s * ‖jetMap n s g‖ := by
  have h_each : ∀ km ∈ s, (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km) g ≤
      jetConst n s * ‖jetMap n s g‖ := by
    intro km hkm
    change SchwartzMap.seminorm ℝ km.1 km.2 g ≤ jetConst n s * ‖jetMap n s g‖
    have hC_ge : (Fintype.card (Fin km.2 → Fin n × Fin 4) : ℝ) ≤ jetConst n s := by
      dsimp [jetConst]
      have h1 := Finset.single_le_sum (f := fun j : ℕ × ℕ =>
        (Fintype.card (Fin j.2 → Fin n × Fin 4) : ℝ))
        (fun j _ => Nat.cast_nonneg _) hkm
      linarith
    refine SchwartzMap.seminorm_le_bound ℝ km.1 km.2 g
      (mul_nonneg (jetConst_pos n s).le (norm_nonneg _)) fun p => ?_
    let M : (Fin n → Fin 4 → ℝ) [×km.2]→L[ℝ] ℂ :=
      ((‖p‖ ^ km.1 : ℝ) : ℂ) • iteratedFDeriv ℝ km.2 (⇑g) p
    have hM_norm : ‖M‖ = ‖p‖ ^ km.1 * ‖iteratedFDeriv ℝ km.2 (⇑g) p‖ := by
      dsimp [M]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) km.1)]
    have h_op : ‖M‖ ≤ (Fintype.card (Fin km.2 → Fin n × Fin 4) : ℝ) * ‖jetMap n s g‖ := by
      refine norm_multilinear_le_stdBasisVec n km.2 M (norm_nonneg _) fun α => ?_
      have h_pt : ‖((jetMap n s g).ofLp ⟨⟨km, hkm⟩, α⟩) p‖ ≤
          ‖(jetMap n s g).ofLp ⟨⟨km, hkm⟩, α⟩‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ p
      have h_lp : ‖(jetMap n s g).ofLp ⟨⟨km, hkm⟩, α⟩‖ ≤ ‖jetMap n s g‖ :=
        PiLp.norm_apply_le (jetMap n s g) ⟨⟨km, hkm⟩, α⟩
      have h_val : ((jetMap n s g).ofLp ⟨⟨km, hkm⟩, α⟩) p =
          M (fun j => stdBasisVec n (α j)) := by
        dsimp [M, jetMap, jetMapRaw, jetCoordLM, jetCoordBCF]
        rw [PiLp.continuousLinearEquiv_symm_apply]
        simp [_root_.smul_apply]
      rw [← h_val]
      exact h_pt.trans h_lp
    rw [← hM_norm]
    exact h_op.trans (mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _))
  classical
  have h_sub : ∀ t : Finset (ℕ × ℕ), t ⊆ s →
      (t.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) g ≤
        jetConst n s * ‖jetMap n s g‖ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply]
      exact mul_nonneg (jetConst_pos n s).le (norm_nonneg _)
    | @insert a t ha ih =>
      intro ht
      rw [Finset.sup_insert, Seminorm.sup_apply]
      exact max_le (h_each a (ht (Finset.mem_insert_self a t)))
        (ih fun km hkm => ht (Finset.mem_insert_of_mem hkm))
  exact h_sub s (fun _ h => h)

lemma clm_factors_through_jetSpace (n : ℕ)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    ∃ (s : Finset (ℕ × ℕ)) (T_tilde : JetSpace n s →L[ℂ] ℂ),
      ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, T g = T_tilde (jetMap n s g) := by
  obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  refine ⟨s, ?_⟩
  let V : Submodule ℂ (JetSpace n s) := LinearMap.range (jetMap n s)
  have h_wd : ∀ g₁ g₂ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      jetMap n s g₁ = jetMap n s g₂ → T g₁ = T g₂ := by
    intro g₁ g₂ h_eq
    have h_diff : jetMap n s (g₁ - g₂) = 0 := by rw [map_sub, h_eq, sub_self]
    have h_norm0 : ‖jetMap n s (g₁ - g₂)‖ = 0 := by rw [h_diff, norm_zero]
    have h_semi0 : (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) (g₁ - g₂) ≤ 0 := by
      calc (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) (g₁ - g₂)
          ≤ jetConst n s * ‖jetMap n s (g₁ - g₂)‖ := jetMap_seminorm_le n s (g₁ - g₂)
        _ = 0 := by rw [h_norm0, mul_zero]
    have h_T0 : ‖T (g₁ - g₂)‖ ≤ 0 :=
      (hT_bound (g₁ - g₂)).trans (mul_nonpos_of_nonneg_of_nonpos hCT_pos.le h_semi0)
    have h_eq0 : T (g₁ - g₂) = 0 := norm_le_zero_iff.mp h_T0
    rw [map_sub, sub_eq_zero] at h_eq0
    exact h_eq0
  let f_lin : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => T v.2.choose
      map_add' := fun u v => by
        have h_sum : jetMap n s (u.2.choose + v.2.choose) = jetMap n s (u + v).2.choose := by
          rw [map_add, u.2.choose_spec, v.2.choose_spec, (u + v).2.choose_spec]
          rfl
        rw [← map_add]
        exact (h_wd _ _ h_sum).symm
      map_smul' := fun c u => by
        have h_smul : jetMap n s (c • u.2.choose) = jetMap n s (c • u).2.choose := by
          rw [map_smul, u.2.choose_spec, (c • u).2.choose_spec]
          rfl
        rw [RingHom.id_apply, ← map_smul]
        exact (h_wd _ _ h_smul).symm }
  let f_sub : StrongDual ℂ V :=
    f_lin.mkContinuous (C_T * jetConst n s) fun v => by
      have hv_eq : jetMap n s v.2.choose = (v : JetSpace n s) := v.2.choose_spec
      have h_norm_v : ‖(v : JetSpace n s)‖ = ‖v‖ := rfl
      calc ‖f_lin v‖ = ‖T v.2.choose‖ := rfl
        _ ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) v.2.choose :=
            hT_bound _
        _ ≤ C_T * (jetConst n s * ‖jetMap n s v.2.choose‖) :=
            mul_le_mul_of_nonneg_left (jetMap_seminorm_le n s v.2.choose) hCT_pos.le
        _ = (C_T * jetConst n s) * ‖(v : JetSpace n s)‖ := by
            rw [hv_eq, mul_assoc]
        _ = (C_T * jetConst n s) * ‖v‖ := by
            rw [h_norm_v]
  obtain ⟨T_tilde, h_ext, _⟩ := exists_extension_norm_eq V f_sub
  refine ⟨T_tilde, fun g => ?_⟩
  let vg : V := ⟨jetMap n s g, ⟨g, rfl⟩⟩
  have h1 : T g = f_sub vg := by
    change T g = T vg.2.choose
    exact h_wd g vg.2.choose vg.2.choose_spec.symm
  rw [h1]
  exact (h_ext vg).symm

lemma norm_vladimirov_kernel_real (n : ℕ) (x p : Fin n → Fin 4 → ℝ) :
    ‖vladimirov_kernel n (fun i k => (x i k : ℂ)) p‖ = 1 := by
  dsimp [vladimirov_kernel]
  rw [Complex.norm_exp]
  have h_re : (-Complex.I * ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ))
      (fun μ => (x k μ : ℂ))).re = 0 := by
    have h_sum : ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (x k μ : ℂ)) =
        ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ) := by
      have h_term : ∀ k : Fin n,
          minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (x k μ : ℂ)) =
            (minkowskiInner (p k) (x k) : ℂ) := by
        intro k
        dsimp [minkowskiInnerC]
        rw [minkowskiInner_explicit]
        push_cast
        ring
      simp_rw [h_term]
      push_cast
      rfl
    rw [h_sum]
    simp
  rw [h_re, Real.exp_zero]

lemma norm_iteratedFDeriv_vladimirov_kernel_real (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (j : ℕ) (p : Fin n → Fin 4 → ℝ) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧
      ‖iteratedFDeriv ℝ j (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖ ≤
        (C_L * ‖x‖) ^ j := by
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  refine ⟨C_L, hCL_nn, ?_⟩
  have h_comp : vladimirov_kernel n (fun i k => (x i k : ℂ)) =
      Complex.exp ∘ vladimirov_phase_CLM n (fun i k => (x i k : ℂ)) := rfl
  rw [h_comp]
  have h_le := norm_iteratedFDeriv_comp_clm_le
    (vladimirov_phase_CLM n (fun i k => (x i k : ℂ))) Complex.exp Complex.contDiff_exp p j
  rw [norm_iteratedFDeriv_real_exp] at h_le
  have h_exp_norm : Real.exp (vladimirov_phase_CLM n (fun i k => (x i k : ℂ)) p).re =
      ‖vladimirov_kernel n (fun i k => (x i k : ℂ)) p‖ :=
    (Complex.norm_exp _).symm
  rw [h_exp_norm, norm_vladimirov_kernel_real, one_mul] at h_le
  have h_norm_x : ‖(fun (i : Fin n) (k : Fin 4) => (x i k : ℂ))‖ = ‖x‖ := by
    apply le_antisymm
    · refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun i => ?_
      refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun k => ?_
      simpa using (norm_le_pi_norm (x i) k).trans (norm_le_pi_norm x i)
    · refine pi_norm_le_iff_of_nonneg (norm_nonneg (fun (i : Fin n) (k : Fin 4) => (x i k : ℂ)))
        |>.mpr fun i => ?_
      refine pi_norm_le_iff_of_nonneg (norm_nonneg (fun (i : Fin n) (k : Fin 4) => (x i k : ℂ)))
        |>.mpr fun k => ?_
      have h1 := norm_le_pi_norm (fun k => (x i k : ℂ)) k
      have h2 := norm_le_pi_norm (fun i k => (x i k : ℂ)) i
      simpa using h1.trans h2
  have h_clm : ‖vladimirov_phase_CLM n (fun i k => (x i k : ℂ))‖ ≤ C_L * ‖x‖ := by
    simpa [h_norm_x] using hCL (fun i k => (x i k : ℂ))
  exact h_le.trans (pow_le_pow_left₀ (norm_nonneg _) h_clm j)

lemma cone_psi_tubeApproach_factor (n : ℕ) (hn : ¬ n ≤ 1)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 < t)
    (x p : Fin n → Fin 4 → ℝ) :
    cone_psi_schwartz n hn (tubeApproach n x v t)
        (tubeApproach_mem_forward_tube_n n x v hv t ht) p =
      cone_psi_schwartz n hn (tubeApproach n 0 v t)
        (tubeApproach_mem_forward_tube_n n 0 v hv t ht) p *
        vladimirov_kernel n (fun i k => (x i k : ℂ)) p := by
  change cone_psi n (tubeApproach n x v t) p =
    cone_psi n (tubeApproach n 0 v t) p * vladimirov_kernel n (fun i k => (x i k : ℂ)) p
  dsimp [cone_psi, vladimirov_kernel]
  have h_term : ∀ k : Fin n,
      minkowskiInnerC (fun μ => (p k μ : ℂ)) (tubeApproach n x v t k) =
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (tubeApproach n 0 v t k) +
          minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (x k μ : ℂ)) := by
    intro k
    dsimp [minkowskiInnerC, tubeApproach, Pi.zero_apply]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => h_term k, Finset.sum_add_distrib, mul_add, Complex.exp_add]
  ring

lemma cone_psi_tubeApproach_poly_bound (n : ℕ) (hn : ¬ n ≤ 1)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 < t)
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x p : Fin n → Fin 4 → ℝ),
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ m
        (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
          (tubeApproach_mem_forward_tube_n n x v hv t ht))) p‖ ≤
        C * (1 + ‖x‖ ^ m) := by
  let ψ₀ := cone_psi_schwartz n hn (tubeApproach n 0 v t)
    (tubeApproach_mem_forward_tube_n n 0 v hv t ht)
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  let C : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * C_L ^ (m - i)
  refine ⟨C, Finset.sum_nonneg fun i _ => by positivity, fun x p => ?_⟩
  have h_fn : (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
      (tubeApproach_mem_forward_tube_n n x v hv t ht))) =
      fun q => ψ₀ q * vladimirov_kernel n (fun i k => (x i k : ℂ)) q := by
    ext q
    exact cone_psi_tubeApproach_factor n hn v hv t ht x q
  rw [h_fn]
  have h_ker_cd : ContDiff ℝ (⊤ : ℕ∞) (vladimirov_kernel n (fun i k => (x i k : ℂ))) :=
    Complex.contDiff_exp.comp (vladimirov_phase_CLM n (fun i k => (x i k : ℂ))).contDiff
  have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ⇑ψ₀)
    (g := vladimirov_kernel n (fun i k => (x i k : ℂ))) (n := m) (N := (⊤ : ℕ∞))
    ψ₀.smooth' h_ker_cd p (WithTop.coe_le_coe.mpr le_top)
  have h_step : ∀ i ∈ Finset.range (m + 1),
      ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
        ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖) ≤
      ((m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * C_L ^ (m - i)) * (1 + ‖x‖ ^ m) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨C_L', _, h_ker_j⟩ := norm_iteratedFDeriv_vladimirov_kernel_real n x (m - i) p
    have h_ker_bound :
        ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖ ≤
          (C_L * ‖x‖) ^ (m - i) := by
      have h_comp : vladimirov_kernel n (fun i k => (x i k : ℂ)) =
          Complex.exp ∘ vladimirov_phase_CLM n (fun i k => (x i k : ℂ)) := rfl
      rw [h_comp]
      have h_le := norm_iteratedFDeriv_comp_clm_le
        (vladimirov_phase_CLM n (fun i k => (x i k : ℂ))) Complex.exp Complex.contDiff_exp
        p (m - i)
      rw [norm_iteratedFDeriv_real_exp] at h_le
      have h_exp_norm : Real.exp (vladimirov_phase_CLM n (fun i k => (x i k : ℂ)) p).re =
          ‖vladimirov_kernel n (fun i k => (x i k : ℂ)) p‖ := (Complex.norm_exp _).symm
      rw [h_exp_norm, norm_vladimirov_kernel_real, one_mul] at h_le
      have h_norm_x : ‖(fun (i : Fin n) (k : Fin 4) => (x i k : ℂ))‖ = ‖x‖ := by
        apply le_antisymm
        · refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun r => ?_
          refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun μ => ?_
          simpa using (norm_le_pi_norm (x r) μ).trans (norm_le_pi_norm x r)
        · refine pi_norm_le_iff_of_nonneg
            (norm_nonneg (fun (i : Fin n) (k : Fin 4) => (x i k : ℂ))) |>.mpr fun r => ?_
          refine pi_norm_le_iff_of_nonneg
            (norm_nonneg (fun (i : Fin n) (k : Fin 4) => (x i k : ℂ))) |>.mpr fun μ => ?_
          have h1 := norm_le_pi_norm (fun μ => (x r μ : ℂ)) μ
          have h2 := norm_le_pi_norm (fun i k => (x i k : ℂ)) r
          simpa using h1.trans h2
      have h_clm : ‖vladimirov_phase_CLM n (fun i k => (x i k : ℂ))‖ ≤ C_L * ‖x‖ := by
        simpa [h_norm_x] using hCL (fun i k => (x i k : ℂ))
      exact h_le.trans (pow_le_pow_left₀ (norm_nonneg _) h_clm (m - i))
    have h_semi : ‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ ≤ SchwartzMap.seminorm ℝ k i ψ₀ :=
      SchwartzMap.le_seminorm ℝ k i ψ₀ p
    have h_xpow : ‖x‖ ^ (m - i) ≤ 1 + ‖x‖ ^ m := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have h_le1 : ‖x‖ ^ (m - i) ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
        linarith [pow_nonneg (norm_nonneg x) m]
      · push Not at hx1
        have h_pow : ‖x‖ ^ (m - i) ≤ ‖x‖ ^ m :=
          pow_le_pow_right₀ hx1.le (by omega)
        linarith
    calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖)
        ≤ (m.choose i : ℝ) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖) * (C_L * ‖x‖) ^ (m - i) := by
          have h1 : ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
              ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖) =
              (m.choose i : ℝ) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖) *
              ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖ := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left h_ker_bound (by positivity)
      _ ≤ (m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * (C_L ^ (m - i) * ‖x‖ ^ (m - i)) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_semi (Nat.cast_nonneg _)) (by positivity)
      _ ≤ (m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * (C_L ^ (m - i) * (1 + ‖x‖ ^ m)) := by
          gcongr
      _ = ((m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * C_L ^ (m - i)) * (1 + ‖x‖ ^ m) := by
          ring
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m
        (fun q => ψ₀ q * vladimirov_kernel n (fun i k => (x i k : ℂ)) q) p‖
      ≤ ‖p‖ ^ k * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖ :=
        mul_le_mul_of_nonneg_left h_leib (pow_nonneg (norm_nonneg p) k)
    _ = ∑ i ∈ Finset.range (m + 1),
          ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ₀) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n (fun i k => (x i k : ℂ))) p‖) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * SchwartzMap.seminorm ℝ k i ψ₀ * C_L ^ (m - i)) * (1 + ‖x‖ ^ m) :=
        Finset.sum_le_sum h_step
    _ = C * (1 + ‖x‖ ^ m) := (Finset.sum_mul _ _ _).symm

lemma continuous_jetCoord_tubeApproach (n : ℕ) (hn : ¬ n ≤ 1)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 < t)
    (k m : ℕ) (α : Fin m → Fin n × Fin 4) :
    Continuous (fun x : Fin n → Fin 4 → ℝ =>
      jetCoordLM n k m α (cone_psi_schwartz n hn (tubeApproach n x v t)
        (tubeApproach_mem_forward_tube_n n x v hv t ht))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ψ_x₀ := cone_psi_schwartz n hn (tubeApproach n x₀ v t)
    (tubeApproach_mem_forward_tube_n n x₀ v hv t ht)
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  let A : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) *
      (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
       2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨min 1 (ε / (A + 1)), lt_min one_pos (div_pos hε (by linarith)), fun x hx => ?_⟩
  rw [lt_min_iff] at hx
  have hx1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx.1
  have hxA : ‖x - x₀‖ < ε / (A + 1) := by simpa [dist_eq_norm] using hx.2
  rw [dist_eq_norm, ← map_sub]
  have h_le_A : ‖jetCoordLM n k m α (cone_psi_schwartz n hn (tubeApproach n x v t)
      (tubeApproach_mem_forward_tube_n n x v hv t ht) - ψ_x₀)‖ ≤ A * ‖x - x₀‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hA_nn (norm_nonneg _))).mpr fun p => ?_
    dsimp [jetCoordLM, jetCoordBCF]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) k)]
    have h_op_le : ‖iteratedFDeriv ℝ m
        (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
            (tubeApproach_mem_forward_tube_n n x v hv t ht) - ψ_x₀)) p
        (fun j => stdBasisVec n (α j))‖ ≤
        ‖iteratedFDeriv ℝ m
          (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
              (tubeApproach_mem_forward_tube_n n x v hv t ht) - ψ_x₀)) p‖ := by
      calc _ ≤ _ * ∏ j : Fin m, ‖stdBasisVec n (α j)‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ _ * ∏ _j : Fin m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
                (fun j _ => norm_stdBasisVec_le_one n (α j)))
              (norm_nonneg _)
        _ = _ := by simp
    refine (mul_le_mul_of_nonneg_left h_op_le (pow_nonneg (norm_nonneg p) k)).trans ?_
    let d : Fin n → Fin 4 → ℂ := fun i r => ((x - x₀) i r : ℂ)
    let L := vladimirov_phase_CLM n d
    have hd_norm : ‖d‖ = ‖x - x₀‖ := by
      apply le_antisymm
      · refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun r => ?_
        refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun μ => ?_
        change ‖((x - x₀) r μ : ℂ)‖ ≤ ‖x - x₀‖
        rw [Complex.norm_real]
        exact (norm_le_pi_norm ((x - x₀) r) μ).trans (norm_le_pi_norm (x - x₀) r)
      · refine pi_norm_le_iff_of_nonneg (norm_nonneg d) |>.mpr fun r => ?_
        refine pi_norm_le_iff_of_nonneg (norm_nonneg d) |>.mpr fun μ => ?_
        have h1 := norm_le_pi_norm (d r) μ
        have h2 := norm_le_pi_norm d r
        have h3 : ‖(x - x₀) r μ‖ = ‖d r μ‖ := (Complex.norm_real ((x - x₀) r μ)).symm
        exact h3.trans_le (h1.trans h2)
    have hL_norm : ‖L‖ ≤ C_L * ‖x - x₀‖ := by
      simpa [L, hd_norm] using hCL d
    let δ : (Fin n → Fin 4 → ℝ) → ℂ := fun q => Complex.exp (L q) - 1
    have h_diff_fn : ⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
        (tubeApproach_mem_forward_tube_n n x v hv t ht) - ψ_x₀) =
        fun q => ψ_x₀ q * δ q := by
      ext q
      have hx_eq := cone_psi_tubeApproach_factor n hn v hv t ht x q
      have hx0_eq := cone_psi_tubeApproach_factor n hn v hv t ht x₀ q
      have h_ker_mul : vladimirov_kernel n (fun i r => (x i r : ℂ)) q =
          vladimirov_kernel n (fun i r => (x₀ i r : ℂ)) q * Complex.exp (L q) := by
        dsimp [vladimirov_kernel, L, d]
        rw [← Complex.exp_add]
        congr 1
        have h_add : (∑ r : Fin n, minkowskiInnerC (fun μ => (q r μ : ℂ))
            (fun μ => (x₀ r μ : ℂ))) +
            (∑ r : Fin n, minkowskiInnerC (fun μ => (q r μ : ℂ))
              (fun μ => ((x r μ - x₀ r μ : ℝ) : ℂ))) =
            ∑ r : Fin n, minkowskiInnerC (fun μ => (q r μ : ℂ)) (fun μ => (x r μ : ℂ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [minkowskiInnerC]
          push_cast
          ring
        change -Complex.I * _ = -Complex.I * _ + vladimirov_phase_CLM n d q
        dsimp [vladimirov_phase_CLM, vladimirov_phase_LM, d]
        rw [← mul_add, h_add]
      change cone_psi_schwartz n hn (tubeApproach n x v t) _ q - ψ_x₀ q =
        ψ_x₀ q * (Complex.exp (L q) - 1)
      rw [hx_eq, hx0_eq, h_ker_mul]
      ring
    rw [h_diff_fn]
    have hδ_cd : ContDiff ℝ (⊤ : ℕ∞) δ :=
      (Complex.contDiff_exp.comp L.contDiff).sub contDiff_const
    have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ⇑ψ_x₀) (g := δ)
      (n := m) (N := (⊤ : ℕ∞)) ψ_x₀.smooth' hδ_cd p (WithTop.coe_le_coe.mpr le_top)
    have h_term : ∀ i ∈ Finset.range (m + 1),
        ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ *
          ‖iteratedFDeriv ℝ (m - i) δ p‖) ≤
        (m.choose i : ℝ) *
          (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
           2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀) * ‖x - x₀‖ := by
      intro i hi
      by_cases hmi : m - i = 0
      · rw [hmi, norm_iteratedFDeriv_zero]
        have h_re0 : (L p).re = 0 := by
          have h_sum : ∑ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r) =
              ((∑ r : Fin n, minkowskiInner (p r) ((x - x₀) r) : ℝ) : ℂ) := by
            have h_k : ∀ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r) =
                (minkowskiInner (p r) ((x - x₀) r) : ℂ) := by
              intro r
              rw [minkowskiInner_explicit]
              dsimp [minkowskiInnerC, d]
              push_cast
              ring
            simp_rw [h_k]
            push_cast
            rfl
          change (-Complex.I * ∑ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r)).re = 0
          rw [h_sum]
          simp
        have hδ0 := complex_norm_exp_sub_one_le_of_re_le le_rfl h_re0.le
        rw [Real.exp_zero, mul_one] at hδ0
        have hLp : ‖L p‖ ≤ C_L * ‖x - x₀‖ * ‖p‖ :=
          (L.le_opNorm p).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg p))
        have h_bnd : ‖δ p‖ ≤ 2 * C_L * ‖x - x₀‖ * ‖p‖ := hδ0.trans (by linarith)
        have h_pk1 := SchwartzMap.le_seminorm ℝ (k + 1) i ψ_x₀ p
        have h_ppow : ‖p‖ ^ k * ‖p‖ = ‖p‖ ^ (k + 1) := (pow_succ ‖p‖ k).symm
        calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ * ‖δ p‖)
            ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ *
                (2 * C_L * ‖x - x₀‖ * ‖p‖)) := by gcongr
          _ = (m.choose i : ℝ) *
                (2 * C_L * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖)) * ‖x - x₀‖ := by
              rw [← h_ppow]
              ring
          _ ≤ (m.choose i : ℝ) * (2 * C_L * SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀) * ‖x - x₀‖ := by
              gcongr
          _ ≤ (m.choose i : ℝ) *
                (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
                 2 * (C_L + 1) ^ 0 * SchwartzMap.seminorm ℝ k i ψ_x₀) * ‖x - x₀‖ := by
              have h_s1 := apply_nonneg (SchwartzMap.seminorm ℝ k i) ψ_x₀
              have h_add_le : 2 * C_L * SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ ≤
                  2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
                    2 * (C_L + 1) ^ 0 * SchwartzMap.seminorm ℝ k i ψ_x₀ := by
                nlinarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h_add_le (Nat.cast_nonneg _)) (norm_nonneg _)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hmi
        have h_id : iteratedFDeriv ℝ (m - i) δ p =
            iteratedFDeriv ℝ (m - i) (Complex.exp ∘ L) p := by
          have h_sub_fn : δ = (Complex.exp ∘ L) - fun _ => (1 : ℂ) := rfl
          rw [h_sub_fn]
          have h_cd1 : ContDiffAt ℝ (m - i) (Complex.exp ∘ L) p :=
            (Complex.contDiff_exp.comp L.contDiff).contDiffAt
          have h_cd2 : ContDiffAt ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p :=
            contDiff_const.contDiffAt
          have h_sub := iteratedFDeriv_sub_apply h_cd1 h_cd2
          have h_zero : iteratedFDeriv ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p = 0 := by
            rw [hj, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
            rfl
          rw [h_sub, h_zero, sub_zero]
        have h_le := norm_iteratedFDeriv_comp_clm_le L Complex.exp Complex.contDiff_exp p (m - i)
        rw [norm_iteratedFDeriv_real_exp] at h_le
        have h_re0 : (L p).re = 0 := by
          have h_sum : ∑ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r) =
              ((∑ r : Fin n, minkowskiInner (p r) ((x - x₀) r) : ℝ) : ℂ) := by
            have h_k : ∀ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r) =
                (minkowskiInner (p r) ((x - x₀) r) : ℂ) := by
              intro r
              rw [minkowskiInner_explicit]
              dsimp [minkowskiInnerC, d]
              push_cast
              ring
            simp_rw [h_k]
            push_cast
            rfl
          change (-Complex.I * ∑ r : Fin n, minkowskiInnerC (fun μ => (p r μ : ℂ)) (d r)).re = 0
          rw [h_sum]
          simp
        rw [h_re0, Real.exp_zero, one_mul] at h_le
        have hL_pow : ‖L‖ ^ (m - i) ≤ ‖x - x₀‖ * (C_L + 1) ^ (m - i) := by
          rw [hj, pow_succ, pow_succ]
          have h1 : ‖L‖ ^ j ≤ (C_L + 1) ^ j := by
            have hL1 : ‖L‖ ≤ C_L + 1 := hL_norm.trans (by nlinarith [norm_nonneg (x - x₀), hCL_nn])
            exact pow_le_pow_left₀ (norm_nonneg L) hL1 j
          have h2 : ‖L‖ ≤ ‖x - x₀‖ * (C_L + 1) := by nlinarith [norm_nonneg (x - x₀), hCL_nn]
          calc ‖L‖ ^ j * ‖L‖ ≤ (C_L + 1) ^ j * (‖x - x₀‖ * (C_L + 1)) :=
                mul_le_mul h1 h2 (norm_nonneg L) (by positivity)
            _ = ‖x - x₀‖ * ((C_L + 1) ^ j * (C_L + 1)) := by ring
        have h_bnd : ‖iteratedFDeriv ℝ (m - i) δ p‖ ≤ (C_L + 1) ^ (m - i) * ‖x - x₀‖ := by
          rw [h_id]
          exact (h_le.trans hL_pow).trans (le_of_eq (mul_comm _ _))
        have h_pk := SchwartzMap.le_seminorm ℝ k i ψ_x₀ p
        calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ *
                ‖iteratedFDeriv ℝ (m - i) δ p‖)
            ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ *
                ((C_L + 1) ^ (m - i) * ‖x - x₀‖)) := by gcongr
          _ = (m.choose i : ℝ) * (C_L + 1) ^ (m - i) *
                (‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖) * ‖x - x₀‖ := by ring
          _ ≤ (m.choose i : ℝ) * (C_L + 1) ^ (m - i) *
                SchwartzMap.seminorm ℝ k i ψ_x₀ * ‖x - x₀‖ := by
              gcongr
          _ ≤ (m.choose i : ℝ) *
                (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
                 2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀) * ‖x - x₀‖ := by
              have h_le2 : (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀ ≤
                  2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀ := by
                have := apply_nonneg (SchwartzMap.seminorm ℝ k i) ψ_x₀
                nlinarith [pow_nonneg (by linarith : 0 ≤ C_L + 1) (m - i)]
              have h_nonneg1 : 0 ≤ 2 * C_L *
                  (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ + SchwartzMap.seminorm ℝ k i ψ_x₀) := by
                have := apply_nonneg (SchwartzMap.seminorm ℝ (k + 1) i) ψ_x₀
                have := apply_nonneg (SchwartzMap.seminorm ℝ k i) ψ_x₀
                positivity
              have h_mid :
                  (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀ ≤
                  2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
                    2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀ := by
                linarith
              calc (m.choose i : ℝ) * (C_L + 1) ^ (m - i) *
                    SchwartzMap.seminorm ℝ k i ψ_x₀ * ‖x - x₀‖
                  = (m.choose i : ℝ) * ((C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀) *
                      ‖x - x₀‖ := by ring
                _ ≤ (m.choose i : ℝ) *
                      (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
                        2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀) *
                      ‖x - x₀‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left h_mid (Nat.cast_nonneg _)) (norm_nonneg _)
    calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q => ψ_x₀ q * δ q) p‖
        ≤ ‖p‖ ^ k * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ * ‖iteratedFDeriv ℝ (m - i) δ p‖ :=
          mul_le_mul_of_nonneg_left h_leib (pow_nonneg (norm_nonneg p) k)
      _ = ∑ i ∈ Finset.range (m + 1),
            ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑ψ_x₀) p‖ *
              ‖iteratedFDeriv ℝ (m - i) δ p‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) *
              (2 * C_L * (SchwartzMap.seminorm ℝ (k + 1) i ψ_x₀ +
                      SchwartzMap.seminorm ℝ k i ψ_x₀) +
               2 * (C_L + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i ψ_x₀) * ‖x - x₀‖ :=
          Finset.sum_le_sum h_term
      _ = A * ‖x - x₀‖ := (Finset.sum_mul _ _ _).symm
  calc ‖jetCoordLM n k m α (cone_psi_schwartz n hn (tubeApproach n x v t)
          (tubeApproach_mem_forward_tube_n n x v hv t ht) - ψ_x₀)‖
      ≤ A * ‖x - x₀‖ := h_le_A
    _ ≤ (A + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_left hxA (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma iteratedFDeriv_conv_schwartz_eq_integral (n : ℕ) (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (t : ℝ) (ht : 0 < t) :
    ∀ m : ℕ, ∀ p : Fin n → Fin 4 → ℝ, ∀ w : Fin m → (Fin n → Fin 4 → ℝ),
      Integrable (fun x : Fin n → Fin 4 → ℝ =>
        f x * iteratedFDeriv ℝ m
          (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
            (tubeApproach_mem_forward_tube_n n x v hv t ht))) p w) volume ∧
      iteratedFDeriv ℝ m (⇑(conv_schwartz n hn f v hv t ht)) p w =
        ∫ x : Fin n → Fin 4 → ℝ,
          f x * iteratedFDeriv ℝ m
            (⇑(cone_psi_schwartz n hn (tubeApproach n x v t)
              (tubeApproach_mem_forward_tube_n n x v hv t ht))) p w := by
  intro m
  induction m with
  | zero =>
    intro p w
    let ψ_x := fun x : Fin n → Fin 4 → ℝ =>
      cone_psi_schwartz n hn (tubeApproach n x v t) (tubeApproach_mem_forward_tube_n n x v hv t ht)
    have h_meas : AEStronglyMeasurable (fun x : Fin n → Fin 4 → ℝ =>
        f x * iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w) volume := by
      have h_cont_x : Continuous (fun x =>
          f x * (BoundedContinuousFunction.evalCLM ℂ p) (jetCoordLM n 0 0 Fin.elim0 (ψ_x x))) :=
        f.continuous.mul ((BoundedContinuousFunction.evalCLM ℂ p).continuous.comp
          (continuous_jetCoord_tubeApproach n hn v hv t ht 0 0 Fin.elim0))
      have h_eq : (fun x => f x * iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w) =
          fun x => f x * (BoundedContinuousFunction.evalCLM ℂ p)
            (jetCoordLM n 0 0 Fin.elim0 (ψ_x x)) := by
        ext x
        have h0 : iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w = ψ_x x p := by simp
        have h1 : (BoundedContinuousFunction.evalCLM ℂ p) (jetCoordLM n 0 0 Fin.elim0 (ψ_x x)) =
            ψ_x x p := by
          dsimp [jetCoordLM, jetCoordBCF]
          simp
        rw [h0, h1]
      rw [h_eq]
      exact h_cont_x.aestronglyMeasurable
    obtain ⟨C0, hC0_nn, hC0⟩ := cone_psi_tubeApproach_poly_bound n hn v hv t ht 0 0
    have h_int : Integrable (fun x => f x * iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w) volume := by
      refine (integrable_polynomial_mul_schwartz n f C0 0).mono h_meas (ae_of_all _ fun x => ?_)
      rw [norm_mul]
      have h_bnd := hC0 x p
      rw [pow_zero, one_mul, pow_zero] at h_bnd
      have h0 : iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w = ψ_x x p := by simp
      have h_norm0 : ‖ψ_x x p‖ = ‖iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p‖ := by
        rw [norm_iteratedFDeriv_zero]
      have h_norm_w : ‖iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w‖ = ‖iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p‖ := by
        rw [h0, h_norm0]
      calc ‖f x‖ * ‖iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w‖
          = ‖f x‖ * ‖iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p‖ := by rw [h_norm_w]
        _ ≤ ‖f x‖ * (C0 * (1 + 1)) := mul_le_mul_of_nonneg_left h_bnd (norm_nonneg _)
        _ ≤ ‖C0 * (1 + ‖x‖ ^ 0) * ‖f x‖‖ := by
            rw [Real.norm_of_nonneg (by positivity)]
            simp only [pow_zero]
            linarith [norm_nonneg (f x)]
    refine ⟨h_int, ?_⟩
    rw [iteratedFDeriv_zero_apply]
    have h_eq_rhs : (fun x => f x * iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w) =
        fun x => f x * cone_psi n (tubeApproach n x v t) p := by
      ext x
      have h0 : iteratedFDeriv ℝ 0 (⇑(ψ_x x)) p w = ψ_x x p := by simp
      rw [h0]
      rfl
    rw [h_eq_rhs]
    exact conv_schwartz_eq_integral n hn f v hv t ht p
  | succ m ih =>
    intro p w
    let ψ_x := fun x : Fin n → Fin 4 → ℝ =>
      cone_psi_schwartz n hn (tubeApproach n x v t) (tubeApproach_mem_forward_tube_n n x v hv t ht)
    let F : ℝ → (Fin n → Fin 4 → ℝ) → ℂ := fun s x =>
      f x * iteratedFDeriv ℝ m (⇑(ψ_x x)) (p + s • w 0) (Fin.tail w)
    let F' : ℝ → (Fin n → Fin 4 → ℝ) → ℂ := fun s x =>
      f x * iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) (p + s • w 0) w
    have h_deriv_fun : ∀ (φ : (Fin n → Fin 4 → ℝ) → ℂ) (q : Fin n → Fin 4 → ℝ),
        ContDiffAt ℝ (m + 1) φ q →
        HasFDerivAt (fun y => iteratedFDeriv ℝ m φ y (Fin.tail w))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → Fin 4 → ℝ) ℂ
            (Fin.tail w)).comp (fderiv ℝ (iteratedFDeriv ℝ m φ) q)) q := by
      intro φ q hcd
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) q :=
        hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → Fin 4 → ℝ) ℂ
        (Fin.tail w)).hasFDerivAt.comp q hdiff.hasFDerivAt
    have hs_line : ∀ s : ℝ, HasDerivAt (fun r : ℝ => p + r • w 0) (w 0) s := fun s => by
      simpa using ((hasDerivAt_id s).smul_const (w 0)).const_add p
    have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume := by
      filter_upwards with s
      exact (ih (p + s • w 0) (Fin.tail w)).1.aestronglyMeasurable
    have hF_int_0 : Integrable (F 0) volume := by
      simpa [F] using (ih p (Fin.tail w)).1
    have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
      let c_w : (Fin (m + 1) → Fin n × Fin 4) → ℂ := fun α =>
        ((∏ j : Fin (m + 1), w j (α j).1 (α j).2 : ℝ) : ℂ)
      have h_cont_x : Continuous (fun x : Fin n → Fin 4 → ℝ =>
          f x * ∑ α : Fin (m + 1) → Fin n × Fin 4,
            c_w α * (BoundedContinuousFunction.evalCLM ℂ p) (jetCoordLM n 0 (m + 1) α (ψ_x x))) :=
        f.continuous.mul (continuous_finsetSum Finset.univ fun α _ =>
          continuous_const.mul ((BoundedContinuousFunction.evalCLM ℂ p).continuous.comp
            (continuous_jetCoord_tubeApproach n hn v hv t ht 0 (m + 1) α)))
      have h_eq : F' 0 = fun x : Fin n → Fin 4 → ℝ =>
          f x * ∑ α : Fin (m + 1) → Fin n × Fin 4,
            c_w α * (BoundedContinuousFunction.evalCLM ℂ p) (jetCoordLM n 0 (m + 1) α (ψ_x x)) := by
        ext x
        dsimp [F']
        rw [zero_smul, add_zero]
        congr 1
        have hw_sum : w = fun j : Fin (m + 1) =>
            ∑ idx : Fin n × Fin 4, w j idx.1 idx.2 • stdBasisVec n idx :=
          funext fun j => vec_eq_sum_stdBasisVec n (w j)
        conv_lhs => rw [hw_sum]
        rw [ContinuousMultilinearMap.map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [ContinuousMultilinearMap.map_smul_univ]
        dsimp [c_w, jetCoordLM, jetCoordBCF]
        rw [BoundedContinuousFunction.evalCLM_apply]
        simp
      rw [h_eq]
      exact h_cont_x.aestronglyMeasurable
    obtain ⟨C1, hC1_nn, hC1⟩ := cone_psi_tubeApproach_poly_bound n hn v hv t ht 0 (m + 1)
    let W_prod : ℝ := ∏ j : Fin (m + 1), ‖w j‖
    let bound : (Fin n → Fin 4 → ℝ) → ℝ := fun x => (C1 * W_prod) * (1 + ‖x‖ ^ (m + 1)) * ‖f x‖
    have h_bound_int : Integrable bound volume :=
      integrable_polynomial_mul_schwartz n f (C1 * W_prod) (m + 1)
    have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s x‖ ≤ bound x := by
      refine ae_of_all _ fun x s _ => ?_
      dsimp [F']
      rw [norm_mul]
      have h_le := hC1 x (p + s • w 0)
      rw [pow_zero, one_mul] at h_le
      calc ‖f x‖ * ‖iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) (p + s • w 0) w‖
          ≤ ‖f x‖ * (‖iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) (p + s • w 0)‖ * W_prod) :=
            mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖f x‖ * ((C1 * (1 + ‖x‖ ^ (m + 1))) * W_prod) := by gcongr
        _ = bound x := by dsimp [bound]; ring
    have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => F r x) (F' s x) s := by
      refine ae_of_all _ fun x s _ => ?_
      have h_cd : ContDiffAt ℝ (m + 1) (⇑(ψ_x x)) (p + s • w 0) :=
        ((ψ_x x).smooth (m + 1)).contDiffAt
      have h_fd := (h_deriv_fun (⇑(ψ_x x)) (p + s • w 0) h_cd).comp_hasDerivAt s (hs_line s)
      have h_val : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → Fin 4 → ℝ) ℂ
          (Fin.tail w)).comp (fderiv ℝ (iteratedFDeriv ℝ m (⇑(ψ_x x))) (p + s • w 0))) (w 0) =
          iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) (p + s • w 0) w := by
        change (fderiv ℝ (iteratedFDeriv ℝ m (⇑(ψ_x x))) (p + s • w 0) (w 0)) (Fin.tail w) = _
        rw [← iteratedFDeriv_succ_apply_left w]
      rw [h_val] at h_fd
      exact h_fd.const_mul (f x)
    have h_int_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      hF_meas hF_int_0 hF'_meas h_bound h_bound_int h_diff
    have h_succ_int : Integrable (fun x : Fin n → Fin 4 → ℝ =>
        f x * iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) p w) volume := by
      simpa [F'] using h_int_deriv.1
    refine ⟨h_succ_int, ?_⟩
    have h_conv_cd : ContDiffAt ℝ (m + 1) (⇑(conv_schwartz n hn f v hv t ht))
        (p + (0 : ℝ) • w 0) := by
      rw [zero_smul, add_zero]
      exact ((conv_schwartz n hn f v hv t ht).smooth (m + 1)).contDiffAt
    have h_conv_deriv :=
      (h_deriv_fun (⇑(conv_schwartz n hn f v hv t ht))
        (p + (0 : ℝ) • w 0) h_conv_cd).comp_hasDerivAt
        0 (hs_line 0)
    have h_conv_val : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → Fin 4 → ℝ) ℂ
        (Fin.tail w)).comp
        (fderiv ℝ (iteratedFDeriv ℝ m (⇑(conv_schwartz n hn f v hv t ht)))
          (p + (0 : ℝ) • w 0))) (w 0) =
        iteratedFDeriv ℝ (m + 1) (⇑(conv_schwartz n hn f v hv t ht)) p w := by
      rw [zero_smul, add_zero]
      change (fderiv ℝ (iteratedFDeriv ℝ m (⇑(conv_schwartz n hn f v hv t ht))) p (w 0))
          (Fin.tail w) = _
      rw [← iteratedFDeriv_succ_apply_left w]
    rw [h_conv_val] at h_conv_deriv
    have h_eq_fn : (fun s : ℝ => ∫ x : Fin n → Fin 4 → ℝ, F s x) =
        fun s => iteratedFDeriv ℝ m (⇑(conv_schwartz n hn f v hv t ht)) (p + s • w 0)
          (Fin.tail w) := by
      ext s
      exact (ih (p + s • w 0) (Fin.tail w)).2.symm
    have h_int_deriv_0 : HasDerivAt
        (fun s : ℝ => iteratedFDeriv ℝ m (⇑(conv_schwartz n hn f v hv t ht)) (p + s • w 0)
          (Fin.tail w))
        (∫ x : Fin n → Fin 4 → ℝ, f x * iteratedFDeriv ℝ (m + 1) (⇑(ψ_x x)) p w) 0 := by
      have h2 := h_int_deriv.2
      rw [h_eq_fn] at h2
      simpa [F'] using h2
    exact h_conv_deriv.unique h_int_deriv_0

lemma clm_conv_schwartz_eq_integral (n : ℕ) (hn : ¬ n ≤ 1)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (t : ℝ) (ht : 0 < t) :
    T (conv_schwartz n hn f v hv t ht) =
      ∫ x : Fin n → Fin 4 → ℝ, f x * T (cone_psi_schwartz n hn (tubeApproach n x v t)
        (tubeApproach_mem_forward_tube_n n x v hv t ht)) := by
  obtain ⟨s, T_tilde, h_factor⟩ := clm_factors_through_jetSpace n T
  let ψ_x := fun x : Fin n → Fin 4 → ℝ =>
    cone_psi_schwartz n hn (tubeApproach n x v t) (tubeApproach_mem_forward_tube_n n x v hv t ht)
  let G : (Fin n → Fin 4 → ℝ) → JetSpace n s := fun x => f x • jetMap n s (ψ_x x)
  have hG_int : Integrable G volume := by
    let M : ℕ := s.sup Prod.snd
    let h_ex := fun km : { km : ℕ × ℕ // km ∈ s } =>
      cone_psi_tubeApproach_poly_bound n hn v hv t ht km.1.1 km.1.2
    let C_tot : ℝ := ∑ km : { km : ℕ × ℕ // km ∈ s }, (h_ex km).choose
    let E_lp := (PiLp.continuousLinearEquiv ⊤ ℂ (fun _ : JetIdx n s => JetBCF n)).symm
    have hG_eq : G = fun x => E_lp fun j =>
        f x • jetCoordLM n j.1.1.1 j.1.1.2 j.2 (ψ_x x) := by
      funext x
      change f x • E_lp (jetMapRaw n s (ψ_x x)) = _
      rw [← map_smul]
      rfl
    have h_cont : Continuous G := by
      rw [hG_eq]
      exact E_lp.continuous.comp (continuous_pi fun j =>
        f.continuous.smul (continuous_jetCoord_tubeApproach n hn v hv t ht j.1.1.1 j.1.1.2 j.2))
    have : SecondCountableTopologyEither (Fin n → Fin 4 → ℝ) (JetSpace n s) :=
      ⟨Or.inl inferInstance⟩
    have hC_nn : 0 ≤ C_tot :=
      Finset.sum_nonneg fun km _ => (h_ex km).choose_spec.1
    refine (integrable_polynomial_mul_schwartz n f (2 * C_tot) M).mono
      h_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp [G]
    rw [norm_smul]
    have h_lp_bnd : ‖jetMap n s (ψ_x x)‖ ≤ 2 * C_tot * (1 + ‖x‖ ^ M) := by
      by_cases h_ne : Nonempty (JetIdx n s)
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun j => ?_
        have hCkm_nn : 0 ≤ (h_ex j.1).choose := (h_ex j.1).choose_spec.1
        have h_bcf : ‖(jetMap n s (ψ_x x)).ofLp j‖ ≤
            (h_ex j.1).choose * (1 + ‖x‖ ^ j.1.1.2) := by
          refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun p => ?_
          change ‖((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
              iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p (fun r => stdBasisVec n (j.2 r))‖ ≤ _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) j.1.1.1)]
          have h_eval : ‖iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p
              (fun r => stdBasisVec n (j.2 r))‖ ≤
              ‖iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p‖ := by
            calc _ ≤ _ * ∏ r : Fin j.1.1.2, ‖stdBasisVec n (j.2 r)‖ :=
                  ContinuousMultilinearMap.le_opNorm _ _
              _ ≤ _ * ∏ _r : Fin j.1.1.2, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.prod_le_prod₀ (fun r _ => norm_nonneg _)
                      (fun r _ => norm_stdBasisVec_le_one n (j.2 r)))
                    (norm_nonneg _)
              _ = _ := by simp
          calc ‖p‖ ^ j.1.1.1 * ‖iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p
                  (fun r => stdBasisVec n (j.2 r))‖
              ≤ ‖p‖ ^ j.1.1.1 * ‖iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p‖ :=
                mul_le_mul_of_nonneg_left h_eval (pow_nonneg (norm_nonneg p) j.1.1.1)
            _ ≤ (h_ex j.1).choose * (1 + ‖x‖ ^ j.1.1.2) := (h_ex j.1).choose_spec.2 x p
        have hC_km_le : (h_ex j.1).choose ≤ C_tot :=
          Finset.single_le_sum (fun km _ => (h_ex km).choose_spec.1) (Finset.mem_univ j.1)
        have h_pow_le : 1 + ‖x‖ ^ j.1.1.2 ≤ 2 * (1 + ‖x‖ ^ M) := by
          have hk_le_M : j.1.1.2 ≤ M := Finset.le_sup (f := Prod.snd) j.1.2
          by_cases hx1 : ‖x‖ ≤ 1
          · have : ‖x‖ ^ j.1.1.2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
            linarith [pow_nonneg (norm_nonneg x) M]
          · push Not at hx1
            have : ‖x‖ ^ j.1.1.2 ≤ ‖x‖ ^ M := pow_le_pow_right₀ hx1.le hk_le_M
            linarith [pow_nonneg (norm_nonneg x) M]
        calc ‖(jetMap n s (ψ_x x)).ofLp j‖
            ≤ (h_ex j.1).choose * (1 + ‖x‖ ^ j.1.1.2) := h_bcf
          _ ≤ C_tot * (2 * (1 + ‖x‖ ^ M)) := by gcongr
          _ = 2 * C_tot * (1 + ‖x‖ ^ M) := by ring
      · rw [not_nonempty_iff] at h_ne
        have h0 : jetMap n s (ψ_x x) = 0 :=
          (WithLp.equiv ⊤ (JetIdx n s → JetBCF n)).injective (Subsingleton.elim _ _)
        rw [h0, norm_zero]
        positivity
    calc ‖f x‖ * ‖jetMap n s (ψ_x x)‖
        ≤ ‖f x‖ * (2 * C_tot * (1 + ‖x‖ ^ M)) :=
          mul_le_mul_of_nonneg_left h_lp_bnd (norm_nonneg _)
      _ = 2 * C_tot * (1 + ‖x‖ ^ M) * ‖f x‖ := by ring
  have h_jet_eq : jetMap n s (conv_schwartz n hn f v hv t ht) = ∫ x, G x := by
    apply (WithLp.equiv ⊤ (JetIdx n s → JetBCF n)).injective
    funext j
    ext p
    let E_jpC : JetSpace n s →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ p).comp
        (PiLp.proj ⊤ (𝕜 := ℂ) (fun _ : JetIdx n s => JetBCF n) j)
    let E_jp : JetSpace n s →L[ℝ] ℂ := E_jpC.restrictScalars ℝ
    have h_comm := ContinuousLinearMap.integral_comp_comm E_jp hG_int
    have h_rhs : ((∫ x, G x).ofLp j) p =
        ∫ x, f x * (((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
          iteratedFDeriv ℝ j.1.1.2 (⇑(ψ_x x)) p (fun r => stdBasisVec n (j.2 r))) := by
      change E_jp (∫ x, G x) = _
      rw [← h_comm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change E_jpC (f x • jetMap n s (ψ_x x)) = _
      rw [map_smul, smul_eq_mul]
      rfl
    change ((‖p‖ ^ j.1.1.1 : ℝ) : ℂ) *
        iteratedFDeriv ℝ j.1.1.2 (⇑(conv_schwartz n hn f v hv t ht)) p
          (fun r => stdBasisVec n (j.2 r)) = ((∫ x, G x).ofLp j) p
    rw [h_rhs, (iteratedFDeriv_conv_schwartz_eq_integral n hn f v hv t ht j.1.1.2 p
      (fun r => stdBasisVec n (j.2 r))).2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  rw [h_factor, h_jet_eq]
  have h_tilde_comm := ContinuousLinearMap.integral_comp_comm (T_tilde.restrictScalars ℝ) hG_int
  change (T_tilde.restrictScalars ℝ) (∫ x, G x) = _
  rw [← h_tilde_comm]
  congr 1
  ext x
  change T_tilde (f x • jetMap n s (ψ_x x)) = f x * T (ψ_x x)
  rw [map_smul, smul_eq_mul, ← h_factor]

noncomputable def cone_limit_schwartz (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => (coneSpectralCutoff n p : ℂ)) (minkowskiFourierCLM n f)

lemma cone_limit_schwartz_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) :
    cone_limit_schwartz n f p = (coneSpectralCutoff n p : ℂ) * minkowskiFourier f p := by
  dsimp [cone_limit_schwartz]
  have htg : Function.HasTemperateGrowth (fun p => (coneSpectralCutoff n p : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_coneSpectralCutoff n)
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, minkowskiFourierCLM_apply]

lemma cone_vladimirov_kernel_re_le_on_tsupport (n : ℕ) (hn : ¬ n ≤ 1)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ tsupport (coneSpectralCutoff n),
      (vladimirov_phase_CLM n (tubeApproach n 0 v 1) p).re ≤ B := by
  have hz1 : tubeApproach n 0 v 1 ∈ forward_tube_n n :=
    tubeApproach_mem_forward_tube_n n 0 v hv 1 one_pos
  obtain ⟨c₁, B₁, hc₁, h_dec⟩ := cone_vladimirov_kernel_exp_decay hn hz1
  refine ⟨max B₁ 0, le_max_right B₁ 0, fun p hp => ?_⟩
  have h_le_supp : ∀ q ∈ Function.support (coneSpectralCutoff n),
      (vladimirov_phase_CLM n (tubeApproach n 0 v 1) q).re ≤ max B₁ 0 := by
    intro q hq
    have h_norm := h_dec q hq
    have h_exp : Real.exp (vladimirov_phase_CLM n (tubeApproach n 0 v 1) q).re =
        ‖vladimirov_kernel n (tubeApproach n 0 v 1) q‖ := (Complex.norm_exp _).symm
    rw [← h_exp] at h_norm
    have h_le_exp : Real.exp (vladimirov_phase_CLM n (tubeApproach n 0 v 1) q).re ≤
        Real.exp (max B₁ 0) := by
      calc Real.exp (vladimirov_phase_CLM n (tubeApproach n 0 v 1) q).re
          ≤ Real.exp (B₁ - c₁ * ‖q‖) := h_norm
        _ ≤ Real.exp (max B₁ 0) :=
          Real.exp_le_exp.mpr (by linarith [le_max_left B₁ 0, mul_nonneg hc₁.le (norm_nonneg q)])
    exact Real.exp_le_exp.mp h_le_exp
  have h_cont_re : Continuous (fun q => (vladimirov_phase_CLM n (tubeApproach n 0 v 1) q).re) :=
    Complex.continuous_re.comp (vladimirov_phase_CLM n (tubeApproach n 0 v 1)).continuous
  exact (isClosed_le h_cont_re continuous_const).closure_subset_iff.mpr h_le_supp hp

lemma conv_schwartz_tendsto_limit (n : ℕ) (hn : ¬ n ≤ 1)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone)
    (km : ℕ × ℕ) :
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (conv_schwartz n hn f v hv t ht - cone_limit_schwartz n f)
      else 0) (𝓝[>] 0) (𝓝 0) := by
  let L_v := vladimirov_phase_CLM n (tubeApproach n 0 v 1)
  obtain ⟨B, hB_nn, hB_re⟩ := cone_vladimirov_kernel_re_le_on_tsupport n hn v hv
  let limit_s := cone_limit_schwartz n f
  let k := km.1
  let m := km.2
  let C_km : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
    (if m - i = 0 then 2 * Real.exp B * ‖L_v‖ * SchwartzMap.seminorm ℝ (k + 1) i limit_s
     else Real.exp B * (‖L_v‖ + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)
  have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  have h_bound_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (if ht : 0 < t then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (conv_schwartz n hn f v hv t ht - limit_s)
      else 0) ≤ t * C_km := by
    refine h_ev.mono fun t ht => ?_
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < 1 := ht.2
    rw [dite_eq_left ht_pos]
    change SchwartzMap.seminorm ℝ k m (conv_schwartz n hn f v hv t ht_pos - limit_s) ≤ t * C_km
    refine SchwartzMap.seminorm_le_bound ℝ k m _ (mul_nonneg ht_pos.le
      (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)) fun p => ?_
    by_cases hp_supp : p ∈ tsupport (coneSpectralCutoff n)
    · have h_Lv_eq : ∀ q : Fin n → Fin 4 → ℝ,
          vladimirov_phase_CLM n (tubeApproach n 0 v t) q = t • L_v q := by
        intro q
        rw [Complex.real_smul]
        dsimp [L_v, vladimirov_phase_CLM, vladimirov_phase_LM]
        have h_sum_t :
            (∑ r : Fin n, minkowskiInnerC (fun μ => (q r μ : ℂ)) (tubeApproach n 0 v t r)) =
            (t : ℂ) * ∑ r : Fin n,
              minkowskiInnerC (fun μ => (q r μ : ℂ)) (tubeApproach n 0 v 1 r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [minkowskiInnerC, tubeApproach, Pi.zero_apply]
          push_cast
          ring
        rw [h_sum_t]
        ring
      let δ_t : (Fin n → Fin 4 → ℝ) → ℂ := fun q => Complex.exp ((t • L_v) q) - 1
      have h_fn : ⇑(conv_schwartz n hn f v hv t ht_pos - limit_s) = fun q => limit_s q * δ_t q := by
        ext q
        change conv_schwartz n hn f v hv t ht_pos q - cone_limit_schwartz n f q = _
        rw [conv_schwartz_apply, cone_limit_schwartz_apply]
        dsimp [cone_psi, δ_t]
        rw [_root_.smul_apply, ← h_Lv_eq q]
        have hker : vladimirov_kernel n (tubeApproach n 0 v t) q =
            Complex.exp (vladimirov_phase_CLM n (tubeApproach n 0 v t) q) := rfl
        rw [hker]
        ring
      rw [h_fn]
      have hδ_cd : ContDiff ℝ (⊤ : ℕ∞) δ_t :=
        (Complex.contDiff_exp.comp (t • L_v).contDiff).sub contDiff_const
      have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ⇑limit_s) (g := δ_t)
        (n := m) (N := (⊤ : ℕ∞)) limit_s.smooth' hδ_cd p (WithTop.coe_le_coe.mpr le_top)
      have h_re_t : ((t • L_v) p).re ≤ B := by
        have hp_re := hB_re p hp_supp
        rw [_root_.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        calc t * (L_v p).re ≤ t * B := mul_le_mul_of_nonneg_left hp_re ht_pos.le
          _ ≤ 1 * B := mul_le_mul_of_nonneg_right ht_lt.le hB_nn
          _ = B := one_mul B
      have h_step : ∀ i ∈ Finset.range (m + 1),
          ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
            ‖iteratedFDeriv ℝ (m - i) δ_t p‖) ≤
          t * ((m.choose i : ℝ) *
            (if m - i = 0 then 2 * Real.exp B * ‖L_v‖ * SchwartzMap.seminorm ℝ (k + 1) i limit_s
             else Real.exp B * (‖L_v‖ + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)) := by
        intro i hi
        by_cases hmi : m - i = 0
        · rw [ite_eq_left hmi, hmi, norm_iteratedFDeriv_zero]
          have hδ0 := complex_norm_exp_sub_one_le_of_re_le hB_nn h_re_t
          have h_norm_tLp : ‖(t • L_v) p‖ ≤ t * (‖L_v‖ * ‖p‖) := by
            rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg ht_pos.le]
            exact mul_le_mul_of_nonneg_left (L_v.le_opNorm p) ht_pos.le
          have h_bnd : ‖δ_t p‖ ≤ t * (2 * Real.exp B * ‖L_v‖ * ‖p‖) := by
            calc ‖δ_t p‖ ≤ 2 * Real.exp B * ‖(t • L_v) p‖ := hδ0
              _ ≤ 2 * Real.exp B * (t * (‖L_v‖ * ‖p‖)) :=
                  mul_le_mul_of_nonneg_left h_norm_tLp (by positivity)
              _ = t * (2 * Real.exp B * ‖L_v‖ * ‖p‖) := by ring
          have h_pk1 := SchwartzMap.le_seminorm ℝ (k + 1) i limit_s p
          have h_ppow : ‖p‖ ^ k * ‖p‖ = ‖p‖ ^ (k + 1) := (pow_succ ‖p‖ k).symm
          calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ * ‖δ_t p‖)
              ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  (t * (2 * Real.exp B * ‖L_v‖ * ‖p‖))) := by gcongr
            _ = t * ((m.choose i : ℝ) * (2 * Real.exp B * ‖L_v‖ *
                  (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖))) := by
                rw [← h_ppow]
                ring
            _ ≤ t * ((m.choose i : ℝ) * (2 * Real.exp B * ‖L_v‖ *
                  SchwartzMap.seminorm ℝ (k + 1) i limit_s)) := by gcongr
        · rw [ite_eq_right hmi]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hmi
          have h_id : iteratedFDeriv ℝ (m - i) δ_t p =
              iteratedFDeriv ℝ (m - i) (Complex.exp ∘ (t • L_v)) p := by
            have h_sub_fn : δ_t = (Complex.exp ∘ (t • L_v)) - fun _ => (1 : ℂ) := rfl
            rw [h_sub_fn]
            have h_cd1 : ContDiffAt ℝ (m - i) (Complex.exp ∘ (t • L_v)) p :=
              (Complex.contDiff_exp.comp (t • L_v).contDiff).contDiffAt
            have h_cd2 : ContDiffAt ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p :=
              contDiff_const.contDiffAt
            have h_sub := iteratedFDeriv_sub_apply h_cd1 h_cd2
            have h_zero :
                iteratedFDeriv ℝ (m - i) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) p = 0 := by
              rw [hj, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
              rfl
            rw [h_sub, h_zero, sub_zero]
          rw [h_id]
          have h_le := norm_iteratedFDeriv_comp_clm_le
            (t • L_v) Complex.exp Complex.contDiff_exp p (m - i)
          rw [norm_iteratedFDeriv_real_exp] at h_le
          have h_exp_le : Real.exp ((t • L_v) p).re ≤ Real.exp B := Real.exp_le_exp.mpr h_re_t
          have h_op : ‖t • L_v‖ = t * ‖L_v‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have h_pow_t : ‖t • L_v‖ ^ (m - i) ≤ t * (‖L_v‖ + 1) ^ (m - i) := by
            rw [h_op, hj, pow_succ, pow_succ]
            have h1 : (t * ‖L_v‖) ^ j ≤ (‖L_v‖ + 1) ^ j :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [ht_pos, ht_lt, norm_nonneg L_v]) j
            have h2 : t * ‖L_v‖ ≤ t * (‖L_v‖ + 1) := by linarith [ht_pos]
            calc (t * ‖L_v‖) ^ j * (t * ‖L_v‖) ≤ (‖L_v‖ + 1) ^ j * (t * (‖L_v‖ + 1)) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = t * ((‖L_v‖ + 1) ^ j * (‖L_v‖ + 1)) := by ring
          have h_bnd : ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ (t • L_v)) p‖ ≤
              t * (Real.exp B * (‖L_v‖ + 1) ^ (m - i)) := by
            calc ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ (t • L_v)) p‖
                ≤ Real.exp ((t • L_v) p).re * ‖t • L_v‖ ^ (m - i) := h_le
              _ ≤ Real.exp B * (t * (‖L_v‖ + 1) ^ (m - i)) :=
                  mul_le_mul h_exp_le h_pow_t (by positivity) (Real.exp_pos B).le
              _ = t * (Real.exp B * (‖L_v‖ + 1) ^ (m - i)) := by ring
          have h_pk := SchwartzMap.le_seminorm ℝ k i limit_s p
          calc ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  ‖iteratedFDeriv ℝ (m - i) (Complex.exp ∘ (t • L_v)) p‖)
              ≤ ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                  (t * (Real.exp B * (‖L_v‖ + 1) ^ (m - i)))) := by gcongr
            _ = t * ((m.choose i : ℝ) * (Real.exp B * (‖L_v‖ + 1) ^ (m - i) *
                  (‖p‖ ^ k * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖))) := by ring
            _ ≤ t * ((m.choose i : ℝ) * (Real.exp B * (‖L_v‖ + 1) ^ (m - i) *
                  SchwartzMap.seminorm ℝ k i limit_s)) := by gcongr
      calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q => limit_s q * δ_t q) p‖
          ≤ ‖p‖ ^ k * ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                ‖iteratedFDeriv ℝ (m - i) δ_t p‖ :=
            mul_le_mul_of_nonneg_left h_leib (pow_nonneg (norm_nonneg p) k)
        _ = ∑ i ∈ Finset.range (m + 1),
              ‖p‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑limit_s) p‖ *
                ‖iteratedFDeriv ℝ (m - i) δ_t p‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1), t * ((m.choose i : ℝ) *
              (if m - i = 0 then 2 * Real.exp B * ‖L_v‖ * SchwartzMap.seminorm ℝ (k + 1) i limit_s
               else Real.exp B * (‖L_v‖ + 1) ^ (m - i) * SchwartzMap.seminorm ℝ k i limit_s)) :=
            Finset.sum_le_sum h_step
        _ = t * C_km := (Finset.mul_sum _ _ _).symm
    · have h_open : (tsupport (coneSpectralCutoff n))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hp_supp
      have h_ev0 : (⇑(conv_schwartz n hn f v hv t ht_pos - limit_s)) =ᶠ[𝓝 p]
          (fun _ : Fin n → Fin 4 → ℝ => (0 : ℂ)) := by
        filter_upwards [h_open] with q hq
        have h_cut0 : coneSpectralCutoff n q = 0 := image_eq_zero_of_notMem_tsupport hq
        change conv_schwartz n hn f v hv t ht_pos q - cone_limit_schwartz n f q = 0
        rw [conv_schwartz_apply, cone_limit_schwartz_apply]
        dsimp [cone_psi]
        rw [h_cut0]
        simp
      rw [(h_ev0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg ht_pos.le (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  have h_tend0 : Tendsto (fun t : ℝ => t * C_km) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * C_km) (𝓝[>] 0) (𝓝 (0 * C_km)) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    rwa [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend0 ?_ h_bound_t
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  rw [dite_eq_left ht_pos]
  exact apply_nonneg _ _

lemma cone_H_boundary_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WightmanFamily ι) (hspec : SpectrumCondition W)
    {n : ℕ} (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        cone_H W n α (tubeApproach n x v t) * f x)
      (𝓝[>] 0) (𝓝 (W n α f)) := by
  let T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  have h_limit_W : T (cone_limit_schwartz n f) = W n α f := by
    change W n α (invMinkowskiFourierCLM n (cone_limit_schwartz n f)) = W n α f
    refine W_eq_of_fourier_eq W hspec n α (invMinkowskiFourierCLM n (cone_limit_schwartz n f)) f
      (coneOpenNhd n) (isOpen_coneOpenNhd n) (spectralRegion_subset_coneOpenNhd n) fun p hp => ?_
    rw [minkowskiFourier_invMinkowskiFourierCLM_all, cone_limit_schwartz_apply,
      coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp, Complex.ofReal_one, one_mul]
  rw [← h_limit_W]
  have h_eq_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ x : Fin n → Fin 4 → ℝ, cone_H W n α (tubeApproach n x v t) * f x) =
      if ht : 0 < t then T (conv_schwartz n hn f v hv t ht) else 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [dite_eq_left ht_pos]
    have h_int_eq : (fun x : Fin n → Fin 4 → ℝ => cone_H W n α (tubeApproach n x v t) * f x) =
        fun x => f x * T (cone_psi_schwartz n hn (tubeApproach n x v t)
          (tubeApproach_mem_forward_tube_n n x v hv t ht_pos)) := by
      ext x
      have h_Hx : cone_H W n α (tubeApproach n x v t) =
          T (cone_psi_schwartz n hn (tubeApproach n x v t)
            (tubeApproach_mem_forward_tube_n n x v hv t ht_pos)) := by
        dsimp [cone_H, T]
        rw [dite_eq_right hn,
          cone_psi_schwartz_total_eq hn (tubeApproach_mem_forward_tube_n n x v hv t ht_pos)]
        rfl
      rw [h_Hx, mul_comm]
    rw [h_int_eq, clm_conv_schwartz_eq_integral n hn T f v hv t ht_pos]
  rw [tendsto_congr' h_eq_ev]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  have h_each : ∀ km ∈ s, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (if ht : 0 < t then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (conv_schwartz n hn f v hv t ht - cone_limit_schwartz n f)
      else 0) < ε / C_T := by
    intro km _
    exact (conv_schwartz_tendsto_limit n hn f v hv km).eventually
      (Iio_mem_nhds (div_pos hε hCT_pos))
  have h_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ km ∈ s,
      (if ht : 0 < t then
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (conv_schwartz n hn f v hv t ht - cone_limit_schwartz n f)
      else 0) < ε / C_T :=
    (Filter.eventually_all_finset s).mpr h_each
  filter_upwards [self_mem_nhdsWithin, h_all] with t ht h_km
  have ht_pos : 0 < t := ht
  rw [dite_eq_left ht_pos, dist_eq_norm, ← map_sub]
  have h_sup_lt : (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
      (conv_schwartz n hn f v hv t ht_pos - cone_limit_schwartz n f) < ε / C_T := by
    classical
    have h_sub : ∀ u : Finset (ℕ × ℕ), u ⊆ s →
        (u.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (conv_schwartz n hn f v hv t ht_pos - cone_limit_schwartz n f) < ε / C_T := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply]
        exact div_pos hε hCT_pos
      | @insert a u ha ih =>
        intro hu
        rw [Finset.sup_insert, Seminorm.sup_apply]
        have ha_lt := h_km a (hu (Finset.mem_insert_self a u))
        rw [dite_eq_left ht_pos] at ha_lt
        exact max_lt ha_lt (ih fun km hkm => hu (Finset.mem_insert_of_mem hkm))
    exact h_sub s (fun _ h => h)
  calc ‖T (conv_schwartz n hn f v hv t ht_pos - cone_limit_schwartz n f)‖
      ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (conv_schwartz n hn f v hv t ht_pos - cone_limit_schwartz n f) := hT_bound _
    _ < C_T * (ε / C_T) := mul_lt_mul_of_pos_left h_sup_lt hCT_pos
    _ = ε := mul_div_cancel₀ ε hCT_pos.ne'

theorem cone_H_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        cone_H W n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W n α f)) := by
  by_cases hn : n ≤ 1
  · have h_eq_fn : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        cone_H W n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
        fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x := by
      ext t
      congr 1
      ext x
      dsimp [cone_H]
      rw [dite_eq_left hn]
    rw [h_eq_fn]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact vladimirov_H_boundary_zero W α f v hv
    · exact vladimirov_H_boundary_one R W hP α f v hv (W_one_eq_integral R W hspec hP α f)
  · exact cone_H_boundary_step W hspec hn α f v hv

theorem cone_H_lorentz_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (hAz : spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n) :
    cone_H W n α (spinorPhi (A, sl2c_conj A) • z) =
      ∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * cone_H W n β z := by
  by_cases hn : n ≤ 1
  · have h_eq_rhs : ∀ β : Fin n → ι, cone_H W n β z = vladimirov_H W n β z := by
      intro β
      dsimp [cone_H]
      rw [dite_eq_left hn]
    have h_rhs : (∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * cone_H W n β z) =
        ∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * vladimirov_H W n β z :=
      Finset.sum_congr rfl fun β _ => by rw [h_eq_rhs β]
    rw [h_rhs]
    dsimp [cone_H]
    rw [dite_eq_left hn]
    have h_diff := vladimirov_cutoff_lorentz_diff W hspec n hn A z α
    have h_cov := wightman_lorentz_cov R W hP n A
      (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z)) α
    exact h_diff.trans h_cov
  · have h_eq_rhs : ∀ β : Fin n → ι,
        cone_H W n β z = W n β (invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz)) := by
      intro β
      dsimp [cone_H]
      rw [dite_eq_right hn, cone_psi_schwartz_total_eq hn hz]
    have h_rhs : (∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * cone_H W n β z) =
        ∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) *
          W n β (invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz)) :=
      Finset.sum_congr rfl fun β _ => by rw [h_eq_rhs β]
    rw [h_rhs]
    dsimp [cone_H]
    rw [dite_eq_right hn, cone_psi_schwartz_total_eq hn hAz]
    let f1 := invMinkowskiFourierCLM n (cone_psi_schwartz n hn (spinorPhi (A, sl2c_conj A) • z) hAz)
    let f2 := schwartzLorentzCLM n A⁻¹ (invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz))
    let U := coneOpenNhd n ∩ (lorentzEquiv n A⁻¹) ⁻¹' (coneOpenNhd n)
    have hU_open : IsOpen U :=
      (isOpen_coneOpenNhd n).inter ((isOpen_coneOpenNhd n).preimage (lorentzEquiv n A⁻¹).continuous)
    have hU_sub : spectralRegion n ⊆ U := fun p hp =>
      ⟨spectralRegion_subset_coneOpenNhd n hp,
       spectralRegion_subset_coneOpenNhd n (lorentzEquiv_preserves_spectralRegion n A⁻¹ hp)⟩
    have h_eq : W n α f1 = W n α f2 := by
      refine W_eq_of_fourier_eq W hspec n α f1 f2 U hU_open hU_sub fun p hp => ?_
      dsimp [f1, f2]
      rw [minkowskiFourier_invMinkowskiFourierCLM_all, minkowskiFourier_schwartzLorentzCLM_n,
        minkowskiFourier_invMinkowskiFourierCLM_all]
      change cone_psi n (spinorPhi (A, sl2c_conj A) • z) p =
        cone_psi n z ((lorentzEquiv n A⁻¹) p)
      dsimp [cone_psi]
      rw [coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp.1,
        coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp.2,
        vladimirov_kernel_lorentz_diff_inv n A z p]
    rw [h_eq]
    exact wightman_lorentz_cov R W hP n A (invMinkowskiFourierCLM n (cone_psi_schwartz n hn z hz)) α

noncomputable def coneVladimirovTubeExtension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) : TubeExtension W where
  H := cone_H W
  analytic := cone_H_analytic R W hspec hP
  boundary := cone_H_boundary R W hspec hP

lemma coneVladimirov_tubeCovariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    TubeCovariant R (coneVladimirovTubeExtension R W hspec hP) :=
  fun n A z hz hAz α => cone_H_lorentz_cov R W hspec hP n A α z hz hAz

lemma coneVladimirov_tubeTranslationInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    TubeTranslationInvariant (coneVladimirovTubeExtension R W hspec hP) :=
  fun n α z a hz => cone_H_translation_inv R W hspec hP n α z a hz

theorem exists_tube_extension_of_spectrumCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    ∃ E : TubeExtension W, TubeCovariant R E ∧ TubeTranslationInvariant E :=
  ⟨coneVladimirovTubeExtension R W hspec hP,
   coneVladimirov_tubeCovariant R W hspec hP,
   coneVladimirov_tubeTranslationInvariant R W hspec hP⟩


def HolomorphicLorentzRep.HasPTScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (δ : ℂ) : Prop :=
  R.σ (-1, 1) = δ • (1 : Matrix ι ι ℂ)

def HolomorphicLorentzRep.HasDiagInvolutivePT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) : Prop :=
  ∃ δ : ι → ℂ, (∀ c, δ c ^ 2 = 1) ∧ ∀ a b, R.σ (-1, 1) a b = if a = b then δ a else 0

lemma HolomorphicLorentzRep.HasPTScalar.toHasDiagInvolutivePT
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : HolomorphicLorentzRep ι} {δ : ℂ}
    (h : R.HasPTScalar δ) : R.HasDiagInvolutivePT := by
  refine ⟨fun _ => δ, ?_, ?_⟩
  · intro c
    have hsq : R.σ (-1, 1) * R.σ (-1, 1) = (1 : Matrix ι ι ℂ) := by
      rw [← map_mul]
      have h1 : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = 1 :=
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      rw [h1, map_one]
    have hcc := congr_fun (congr_fun hsq c) c
    rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
      mul_one, ← sq] at hcc
    exact hcc
  · intro a b
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp

lemma hasDiagInvolutivePT_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] (R : HolomorphicLorentzRep ι) : R.HasDiagInvolutivePT := by
  refine ⟨fun c => R.σ (-1, 1) c c, ?_, ?_⟩
  · intro c
    have hsq : R.σ (-1, 1) * R.σ (-1, 1) = (1 : Matrix ι ι ℂ) := by
      rw [← map_mul]
      have h1 : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = 1 :=
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      rw [h1, map_one]
    have hcc := congr_fun (congr_fun hsq c) c
    rw [Matrix.mul_apply,
      Fintype.sum_eq_single c (fun k hk => False.elim (hk (Subsingleton.elim k c))),
      Matrix.one_apply_eq, ← sq] at hcc
    exact hcc
  · intro a b
    split_ifs with h
    · subst h; rfl
    · exact False.elim (h (Subsingleton.elim a b))

lemma trivialRep_hasPTScalar : trivialRep.HasPTScalar 1 := by
  dsimp [HolomorphicLorentzRep.HasPTScalar, trivialRep]
  rw [one_smul]

lemma leftWeylRep_hasPTScalar : leftWeylRep.HasPTScalar (-1) := by
  dsimp [HolomorphicLorentzRep.HasPTScalar, leftWeylRep]
  change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1
  simp [Matrix.SpecialLinearGroup.coe_neg]

lemma stdRep_hasPTScalar : stdRep.HasPTScalar (-1) := by
  ext i j
  dsimp [HolomorphicLorentzRep.HasPTScalar, stdRep]
  have h : ∀ x : Fin 4 → ℂ,
      spinor_action ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ)
        ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) x = -x := by
    intro x
    dsimp [spinor_action]
    rw [Matrix.neg_mul, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      ← neg_one_smul ℂ (vec_to_spinor x), spinor_to_vec_smul,
      spinor_to_vec_left_inv, neg_one_smul]
  change spinorPhi_matrix (-1) 1 i j = ((-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j
  rw [spinorPhi_matrix_apply, h]
  simp only [Pi.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, neg_one_mul]

lemma trivialRep_hasDiagInvolutivePT : trivialRep.HasDiagInvolutivePT :=
  trivialRep_hasPTScalar.toHasDiagInvolutivePT

lemma stdRep_hasDiagInvolutivePT : stdRep.HasDiagInvolutivePT :=
  stdRep_hasPTScalar.toHasDiagInvolutivePT

noncomputable def schwartzConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ where
  toFun x := star (f x)
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k m := by
    let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    obtain ⟨C, hC⟩ := f.decay' k m
    refine ⟨‖L‖ * C, fun x => ?_⟩
    have h_cd : ContDiffAt ℝ (⊤ : ℕ∞) (f : E → ℂ) x := f.smooth'.contDiffAt
    have h_fn : (fun y => star (f y)) = L ∘ (f : E → ℂ) := rfl
    rw [h_fn, L.iteratedFDeriv_comp_left h_cd (WithTop.coe_le_coe.mpr le_top)]
    have h_op := L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ m (f : E → ℂ) x)
    calc ‖x‖ ^ k * ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (f : E → ℂ) x)‖
        ≤ ‖x‖ ^ k * (‖L‖ * ‖iteratedFDeriv ℝ m (f : E → ℂ) x‖) :=
          mul_le_mul_of_nonneg_left h_op (by positivity)
      _ = ‖L‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ m (f : E → ℂ) x‖) := by ring
      _ ≤ ‖L‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L)

@[simp]
lemma schwartzConj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (x : E) :
    schwartzConj f x = star (f x) := rfl

@[simp]
lemma schwartzConj_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) :
    schwartzConj (schwartzConj f) = f := by
  ext x
  simp

lemma schwartzConj_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : SchwartzMap E ℂ) :
    schwartzConj (f + g) = schwartzConj f + schwartzConj g := by
  ext x
  exact star_add (f x) (g x)

lemma schwartzConj_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (f : SchwartzMap E ℂ) :
    schwartzConj (c • f) = star c • schwartzConj f := by
  ext x
  change star (c * f x) = star c * star (f x)
  rw [star_mul, mul_comm]

noncomputable def schwartzNeg (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

@[simp]
lemma schwartzNeg_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzNeg n f x = f (-x) := rfl

@[simp]
lemma schwartzNeg_neg (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzNeg n (schwartzNeg n f) = f := by
  ext x
  simp

noncomputable def splitRevLeftCLM (j k : ℕ) :
    (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin j → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (j + k)) (φ := fun _ => Fin 4 → ℝ)
      (Fin.castAdd k (Fin.rev i))

noncomputable def splitRevRightCLM (j k : ℕ) :
    (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (j + k)) (φ := fun _ => Fin 4 → ℝ)
      (Fin.natAdd j i)

lemma norm_le_max_splitRevCLM (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖x‖ ≤ max ‖splitRevLeftCLM j k x‖ ‖splitRevRightCLM j k x‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun r => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · have h_eq : x (Fin.castAdd k i) = splitRevLeftCLM j k x (Fin.rev i) := by
      dsimp [splitRevLeftCLM]
      rw [Fin.rev_rev]
    rw [h_eq]
    exact (norm_le_pi_norm (splitRevLeftCLM j k x) (Fin.rev i)).trans (le_max_left _ _)
  · exact (norm_le_pi_norm (splitRevRightCLM j k x) i).trans (le_max_right _ _)

noncomputable def schwartzProdSplit (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ where
  toFun x := f (splitRevLeftCLM j k x) * g (splitRevRightCLM j k x)
  smooth' := (f.smooth'.comp (splitRevLeftCLM j k).contDiff).mul
    (g.smooth'.comp (splitRevRightCLM j k).contDiff)
  decay' r m := by
    let π₁ := splitRevLeftCLM j k
    let π₂ := splitRevRightCLM j k
    let Cf : ℕ → ℕ → ℝ := fun a b => max 0 (Classical.choose (f.decay' a b))
    let Cg : ℕ → ℕ → ℝ := fun a b => max 0 (Classical.choose (g.decay' a b))
    have hCf_nn : ∀ a b, 0 ≤ Cf a b := fun _ _ => le_max_left 0 _
    have hCg_nn : ∀ a b, 0 ≤ Cg a b := fun _ _ => le_max_left 0 _
    have hCf : ∀ a b y, ‖y‖ ^ a * ‖iteratedFDeriv ℝ b f y‖ ≤ Cf a b := fun a b y =>
      (Classical.choose_spec (f.decay' a b) y).trans (le_max_right 0 _)
    have hCg : ∀ a b z, ‖z‖ ^ a * ‖iteratedFDeriv ℝ b g z‖ ≤ Cg a b := fun a b z =>
      (Classical.choose_spec (g.decay' a b) z).trans (le_max_right 0 _)
    let M : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖π₁‖ ^ i * ‖π₂‖ ^ (m - i) *
      (Cf r i * Cg 0 (m - i) + Cf 0 i * Cg r (m - i))
    refine ⟨M, fun x => ?_⟩
    have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := f ∘ π₁) (g := g ∘ π₂)
      (n := m) (N := (⊤ : ℕ∞)) (f.smooth'.comp π₁.contDiff) (g.smooth'.comp π₂.contDiff) x
      (WithTop.coe_le_coe.mpr le_top)
    calc ‖x‖ ^ r * ‖iteratedFDeriv ℝ m (fun y => f (π₁ y) * g (π₂ y)) x‖
        ≤ ‖x‖ ^ r * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
              ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖ :=
          mul_le_mul_of_nonneg_left h_le (by positivity)
      _ = ∑ i ∈ Finset.range (m + 1),
            ‖x‖ ^ r * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
              ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖) := Finset.mul_sum _ _ _
      _ ≤ M := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hf_comp := norm_iteratedFDeriv_comp_clm_le π₁ f f.smooth' x i
          have hg_comp := norm_iteratedFDeriv_comp_clm_le π₂ g g.smooth' x (m - i)
          have hx_max : ‖x‖ ≤ max ‖π₁ x‖ ‖π₂ x‖ := norm_le_max_splitRevCLM j k x
          rcases le_total ‖π₂ x‖ ‖π₁ x‖ with h21 | h12
          · have hx_le : ‖x‖ ^ r ≤ ‖π₁ x‖ ^ r :=
              pow_le_pow_left₀ (norm_nonneg x) (hx_max.trans (max_eq_left h21).le) r
            have hf_r : ‖π₁ x‖ ^ r * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ ≤ Cf r i * ‖π₁‖ ^ i := by
              calc ‖π₁ x‖ ^ r * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖
                  ≤ ‖π₁ x‖ ^ r * (‖iteratedFDeriv ℝ i f (π₁ x)‖ * ‖π₁‖ ^ i) :=
                    mul_le_mul_of_nonneg_left hf_comp (by positivity)
                _ = (‖π₁ x‖ ^ r * ‖iteratedFDeriv ℝ i f (π₁ x)‖) * ‖π₁‖ ^ i := by ring
                _ ≤ Cf r i * ‖π₁‖ ^ i := mul_le_mul_of_nonneg_right (hCf r i (π₁ x)) (by positivity)
            have hg_0 : ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖ ≤ Cg 0 (m - i) * ‖π₂‖ ^ (m - i) := by
              have h0 := hCg 0 (m - i) (π₂ x)
              rw [pow_zero, one_mul] at h0
              exact hg_comp.trans (mul_le_mul_of_nonneg_right h0 (by positivity))
            have h_prod : (‖π₁ x‖ ^ r * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖) *
                ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖ ≤
                (Cf r i * ‖π₁‖ ^ i) * (Cg 0 (m - i) * ‖π₂‖ ^ (m - i)) :=
              mul_le_mul hf_r hg_0 (norm_nonneg _) (by positivity)
            have h_nonneg : 0 ≤ (m.choose i : ℝ) * ‖π₁‖ ^ i * ‖π₂‖ ^ (m - i) *
                (Cf 0 i * Cg r (m - i)) := by
              have h1 := hCf_nn 0 i
              have h2 := hCg_nn r (m - i)
              positivity
            calc ‖x‖ ^ r * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                    ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖)
                ≤ ‖π₁ x‖ ^ r * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                    ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖) :=
                  mul_le_mul_of_nonneg_right hx_le (by positivity)
              _ = (m.choose i : ℝ) * ((‖π₁ x‖ ^ r * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖) *
                    ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖) := by ring
              _ ≤ (m.choose i : ℝ) * ((Cf r i * ‖π₁‖ ^ i) * (Cg 0 (m - i) * ‖π₂‖ ^ (m - i))) :=
                  mul_le_mul_of_nonneg_left h_prod (Nat.cast_nonneg _)
              _ ≤ (m.choose i : ℝ) * ‖π₁‖ ^ i * ‖π₂‖ ^ (m - i) *
                    (Cf r i * Cg 0 (m - i) + Cf 0 i * Cg r (m - i)) := by linarith
          · have hx_le : ‖x‖ ^ r ≤ ‖π₂ x‖ ^ r :=
              pow_le_pow_left₀ (norm_nonneg x) (hx_max.trans (max_eq_right h12).le) r
            have hf_0 : ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ ≤ Cf 0 i * ‖π₁‖ ^ i := by
              have h0 := hCf 0 i (π₁ x)
              rw [pow_zero, one_mul] at h0
              exact hf_comp.trans (mul_le_mul_of_nonneg_right h0 (by positivity))
            have hg_r : ‖π₂ x‖ ^ r * ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖ ≤
                Cg r (m - i) * ‖π₂‖ ^ (m - i) := by
              calc ‖π₂ x‖ ^ r * ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖
                  ≤ ‖π₂ x‖ ^ r * (‖iteratedFDeriv ℝ (m - i) g (π₂ x)‖ * ‖π₂‖ ^ (m - i)) :=
                    mul_le_mul_of_nonneg_left hg_comp (by positivity)
                _ = (‖π₂ x‖ ^ r * ‖iteratedFDeriv ℝ (m - i) g (π₂ x)‖) * ‖π₂‖ ^ (m - i) := by ring
                _ ≤ Cg r (m - i) * ‖π₂‖ ^ (m - i) :=
                    mul_le_mul_of_nonneg_right (hCg r (m - i) (π₂ x)) (by positivity)
            have h_prod : ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                (‖π₂ x‖ ^ r * ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖) ≤
                (Cf 0 i * ‖π₁‖ ^ i) * (Cg r (m - i) * ‖π₂‖ ^ (m - i)) :=
              mul_le_mul hf_0 hg_r (by positivity) (mul_nonneg (hCf_nn 0 i) (by positivity))
            have h_nonneg : 0 ≤ (m.choose i : ℝ) * ‖π₁‖ ^ i * ‖π₂‖ ^ (m - i) *
                (Cf r i * Cg 0 (m - i)) := by
              have h1 := hCf_nn r i
              have h2 := hCg_nn 0 (m - i)
              positivity
            calc ‖x‖ ^ r * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                    ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖)
                ≤ ‖π₂ x‖ ^ r * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                    ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖) :=
                  mul_le_mul_of_nonneg_right hx_le (by positivity)
              _ = (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i (f ∘ π₁) x‖ *
                    (‖π₂ x‖ ^ r * ‖iteratedFDeriv ℝ (m - i) (g ∘ π₂) x‖)) := by ring
              _ ≤ (m.choose i : ℝ) * ((Cf 0 i * ‖π₁‖ ^ i) * (Cg r (m - i) * ‖π₂‖ ^ (m - i))) :=
                  mul_le_mul_of_nonneg_left h_prod (Nat.cast_nonneg _)
              _ ≤ (m.choose i : ℝ) * ‖π₁‖ ^ i * ‖π₂‖ ^ (m - i) *
                    (Cf r i * Cg 0 (m - i) + Cf 0 i * Cg r (m - i)) := by linarith

@[simp]
lemma schwartzProdSplit_apply (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    schwartzProdSplit j k f g x =
      f (fun i => x (Fin.castAdd k (Fin.rev i))) * g (fun i => x (Fin.natAdd j i)) := rfl

lemma schwartzProdSplit_one_one_apply (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (x : Fin 2 → Fin 4 → ℝ) :
    schwartzProdSplit 1 1 ψ₁ ψ₂ x = ψ₁ (fun _ => x 0) * ψ₂ (fun _ => x 1) := by
  rw [schwartzProdSplit_apply]
  have h1 : (fun i : Fin 1 => x (Fin.castAdd 1 (Fin.rev i))) = fun _ => x 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  have h2 : (fun i : Fin 1 => x (Fin.natAdd 1 i)) = fun _ => x 1 := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h1, h2]

lemma schwartzProdSplit_add_left (j k : ℕ)
    (f₁ f₂ : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzProdSplit j k (f₁ + f₂) g =
      schwartzProdSplit j k f₁ g + schwartzProdSplit j k f₂ g := by
  ext x
  exact add_mul _ _ _

lemma schwartzProdSplit_add_right (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g₁ g₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzProdSplit j k f (g₁ + g₂) =
      schwartzProdSplit j k f g₁ + schwartzProdSplit j k f g₂ := by
  ext x
  exact mul_add _ _ _

lemma schwartzProdSplit_smul_left (j k : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzProdSplit j k (c • f) g = c • schwartzProdSplit j k f g := by
  ext x
  exact mul_assoc c _ _

lemma schwartzProdSplit_smul_right (j k : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzProdSplit j k f (c • g) = c • schwartzProdSplit j k f g := by
  ext x
  exact mul_left_comm _ c _

noncomputable def schwartzSplitRevMul (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
  schwartzProdSplit j k (schwartzConj f) g

@[simp]
lemma schwartzSplitRevMul_apply (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    schwartzSplitRevMul j k f g x =
      (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i)) := by
  rw [schwartzSplitRevMul, schwartzProdSplit_apply, schwartzConj_apply, Complex.star_def]

def finSplitPairEquiv :
    ((Fin 1 → Fin 4 → ℝ) × (Fin 1 → Fin 4 → ℝ)) ≃ᵐ (Fin 2 → Fin 4 → ℝ) where
  toFun p r := if r = 0 then p.1 0 else p.2 0
  invFun x := (fun _ => x 0, fun _ => x 1)
  left_inv := by
    rintro ⟨y, z⟩
    ext i μ <;> rw [Subsingleton.elim i 0] <;> rfl
  right_inv x := by
    ext r μ
    fin_cases r <;> rfl
  measurable_toFun := by
    refine (continuous_pi fun r => ?_).measurable
    fin_cases r
    · exact (continuous_apply (0 : Fin 1)).comp continuous_fst
    · exact (continuous_apply (0 : Fin 1)).comp continuous_snd
  measurable_invFun := Measurable.prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply 0)
    (Measurable.of_eval fun _ => measurable_pi_apply 1)

lemma measurePreserving_finSplitPairEquiv :
    MeasurePreserving finSplitPairEquiv volume volume := by
  refine ⟨finSplitPairEquiv.measurable, ?_⟩
  refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
  rw [MeasureTheory.Measure.map_apply finSplitPairEquiv.measurable (MeasurableSet.univ_pi hs)]
  have h_pre : finSplitPairEquiv ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ (fun _ : Fin 1 => s 0)) ×ˢ (Set.pi Set.univ (fun _ : Fin 1 => s 1)) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact h 0,
             fun i => by rw [Subsingleton.elim i 0]; exact h 1⟩
    · rintro ⟨h0, h1⟩ r
      fin_cases r
      · exact h0 0
      · exact h1 0
  rw [h_pre, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  have h0 : (volume : MeasureTheory.Measure (Fin 1 → Fin 4 → ℝ))
      (Set.pi Set.univ (fun _ : Fin 1 => s 0)) = volume (s 0) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one]
  have h1 : (volume : MeasureTheory.Measure (Fin 1 → Fin 4 → ℝ))
      (Set.pi Set.univ (fun _ : Fin 1 => s 1)) = volume (s 1) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one]
  rw [h0, h1, Fin.prod_univ_two]

lemma integral_fin2_split_mul (f g : (Fin 1 → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin 2 → Fin 4 → ℝ, f (fun _ => x 0) * g (fun _ => x 1)) =
      (∫ y : Fin 1 → Fin 4 → ℝ, f y) * (∫ z : Fin 1 → Fin 4 → ℝ, g z) := by
  rw [← measurePreserving_finSplitPairEquiv.integral_comp finSplitPairEquiv.measurableEmbedding]
  have h_eq : (fun p : (Fin 1 → Fin 4 → ℝ) × (Fin 1 → Fin 4 → ℝ) =>
      f (fun _ => finSplitPairEquiv p 0) * g (fun _ => finSplitPairEquiv p 1)) =
      fun p => f p.1 * g p.2 := by
    ext ⟨y, z⟩
    have hy : (fun _ : Fin 1 => finSplitPairEquiv (y, z) 0) = y := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    have hz : (fun _ : Fin 1 => finSplitPairEquiv (y, z) 1) = z := by
      ext i; rw [Subsingleton.elim i 0]; rfl
    rw [hy, hz]
  rw [h_eq, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_mul]

lemma minkowskiFourier_schwartzProdSplit_two
    (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (p : Fin 2 → Fin 4 → ℝ) :
    minkowskiFourier (schwartzProdSplit 1 1 ψ₁ ψ₂) p =
      minkowskiFourier ψ₁ (fun _ => p 0) * minkowskiFourier ψ₂ (fun _ => p 1) := by
  dsimp [minkowskiFourier]
  let F₁ : (Fin 1 → Fin 4 → ℝ) → ℂ := fun y =>
    ψ₁ y * Complex.exp (-(Complex.I * ((∑ k : Fin 1, minkowskiInner (p 0) (y k) : ℝ) : ℂ)))
  let F₂ : (Fin 1 → Fin 4 → ℝ) → ℂ := fun z =>
    ψ₂ z * Complex.exp (-(Complex.I * ((∑ k : Fin 1, minkowskiInner (p 1) (z k) : ℝ) : ℂ)))
  have h_eq : (fun x : Fin 2 → Fin 4 → ℝ =>
      schwartzProdSplit 1 1 ψ₁ ψ₂ x *
        Complex.exp (-(Complex.I * ((∑ k : Fin 2, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
      fun x : Fin 2 → Fin 4 → ℝ => F₁ (fun _ => x 0) * F₂ (fun _ => x 1) := by
    ext x
    dsimp only [F₁, F₂]
    rw [schwartzProdSplit_one_one_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have h_exp :
        -(Complex.I * ((minkowskiInner (p 0) (x 0) + minkowskiInner (p 1) (x 1) : ℝ) : ℂ)) =
          (-(Complex.I * (minkowskiInner (p 0) (x 0) : ℂ))) +
            (-(Complex.I * (minkowskiInner (p 1) (x 1) : ℂ))) := by
      push_cast
      ring
    rw [h_exp, Complex.exp_add]
    ring
  rw [h_eq]
  exact integral_fin2_split_mul F₁ F₂

noncomputable def oneConeCutoff (q : Fin 1 → Fin 4 → ℝ) : ℝ :=
  Real.smoothTransition (coneStepArg (q 0))

lemma hasTemperateGrowth_oneConeCutoff :
    Function.HasTemperateGrowth oneConeCutoff := by
  have h_proj : Function.HasTemperateGrowth (fun q : Fin 1 → Fin 4 → ℝ => q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => Fin 4 → ℝ) 0).hasTemperateGrowth
  exact hasTemperateGrowth_smoothTransition.comp (hasTemperateGrowth_coneStepArg.comp h_proj)

noncomputable def oneConePsi (ζ : Fin 4 → ℂ) (q : Fin 1 → Fin 4 → ℝ) : ℂ :=
  ((oneConeCutoff q : ℝ) : ℂ) * vladimirov_kernel 1 (fun _ => ζ) q

lemma oneConePsi_contDiff (ζ : Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (oneConePsi ζ) :=
  (Complex.ofRealCLM.contDiff.comp hasTemperateGrowth_oneConeCutoff.1).mul
    (vladimirov_kernel_contDiff 1 (fun _ => ζ))

lemma oneConePsi_tsupport_subset (ζ : Fin 4 → ℂ) :
    tsupport (oneConePsi ζ) ⊆ tsupport oneConeCutoff := by
  apply closure_mono
  intro q hq
  rw [Function.mem_support] at hq ⊢
  intro h0
  apply hq
  dsimp [oneConePsi]
  rw [h0, Complex.ofReal_zero, zero_mul]

lemma oneCone_vladimirov_kernel_exp_decay {ζ : Fin 4 → ℂ}
    (hw : (fun μ => -(ζ μ).im) ∈ forward_light_cone) :
    ∃ (c₀ B₀ : ℝ), 0 < c₀ ∧ ∀ q ∈ Function.support oneConeCutoff,
      ‖vladimirov_kernel 1 (fun _ => ζ) q‖ ≤ Real.exp (B₀ - c₀ * ‖q‖) := by
  let w : Fin 4 → ℝ := fun μ => -(ζ μ).im
  have hc₀ : 0 < coneGap w := coneGap_pos w hw
  refine ⟨coneGap w, 3 * w 0 + 3 * coneGap w, hc₀, fun q hq => ?_⟩
  rw [Function.mem_support] at hq
  have h_pos : 0 < coneStepArg (q 0) := by
    by_contra h_le
    push Not at h_le
    exact hq (Real.smoothTransition.zero_of_nonpos h_le)
  obtain ⟨hq_cone, hq0_norm⟩ := shifted_mem_closed_cone_of_coneStepArg_pos h_pos
  have h_gap := minkowskiInner_ge_coneGap w (q 0 + (3 : ℝ) • unit_time_vector) hq_cone
  have h_lin : minkowskiInner (q 0 + (3 : ℝ) • unit_time_vector) w =
      minkowskiInner (q 0) w + 3 * w 0 := by
    simp [minkowskiInner_explicit, unit_time_vector]
    ring
  have h_q0 : (q 0 + (3 : ℝ) • unit_time_vector) 0 = q 0 0 + 3 := by
    simp [unit_time_vector]
  rw [h_lin, h_q0] at h_gap
  have hq_norm : ‖q‖ ≤ (q 0 0 + 3) + 3 := by
    have h_pi : ‖q‖ ≤ ‖q 0‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (q 0))).mpr fun i => by
        rw [Subsingleton.elim i 0]
    linarith
  have h_mul : coneGap w * ‖q‖ ≤ coneGap w * (q 0 0 + 3) + 3 * coneGap w := by
    have h1 := mul_le_mul_of_nonneg_left hq_norm hc₀.le
    linarith
  rw [vladimirov_kernel_norm]
  apply Real.exp_le_exp.mpr
  rw [Fin.sum_univ_one]
  have h_im : minkowskiInner (q 0) (fun μ => (ζ μ).im) = -minkowskiInner (q 0) w := by
    dsimp [w]
    simp [minkowskiInner_explicit]
    ring
  rw [h_im]
  linarith

lemma oneConePsi_iteratedFDeriv_exp_decay {ζ : Fin 4 → ℂ}
    (hw : (fun μ => -(ζ μ).im) ∈ forward_light_cone) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ q : Fin 1 → Fin 4 → ℝ,
        ‖iteratedFDeriv ℝ m (oneConePsi ζ) q‖ ≤ A * Real.exp (-c * ‖q‖) := by
  obtain ⟨c₀, B₀, hc₀_pos, h_ker_supp⟩ := oneCone_vladimirov_kernel_exp_decay hw
  have h_ker_tsupp : ∀ q ∈ tsupport oneConeCutoff,
      ‖vladimirov_kernel 1 (fun _ => ζ) q‖ ≤ Real.exp (B₀ - c₀ * ‖q‖) := by
    have h_closed : IsClosed { q : Fin 1 → Fin 4 → ℝ |
        ‖vladimirov_kernel 1 (fun _ => ζ) q‖ ≤ Real.exp (B₀ - c₀ * ‖q‖) } :=
      isClosed_le (vladimirov_kernel_contDiff 1 (fun _ => ζ)).continuous.norm
        (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_norm)))
    exact closure_minimal (fun q hq => h_ker_supp q hq) h_closed
  refine ⟨c₀ / 2, by positivity, fun m => ?_⟩
  let cutC : (Fin 1 → Fin 4 → ℝ) → ℂ := fun q => ((oneConeCutoff q : ℝ) : ℂ)
  have h_cut_temp : Function.HasTemperateGrowth cutC :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hasTemperateGrowth_oneConeCutoff
  obtain ⟨k_c, C_c, hCc_nn, h_cut_deriv⟩ := h_cut_temp.norm_iteratedFDeriv_le_uniform m
  obtain ⟨M_poly, hM_nn, hM_poly⟩ := poly_mul_neg_exp_bounded k_c (c₀ / 2) (by positivity)
  let Z : Fin 1 → Fin 4 → ℂ := fun _ => ζ
  let A : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ * ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i)
  refine ⟨A, Finset.sum_nonneg (fun _ _ => by positivity), fun q => ?_⟩
  by_cases hq_ts : q ∈ tsupport oneConeCutoff
  · have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := cutC) (g := vladimirov_kernel 1 Z)
      (n := m) (N := (⊤ : ℕ∞)) h_cut_temp.1 (vladimirov_kernel_contDiff 1 Z) q
      (WithTop.coe_le_coe.mpr le_top)
    have h_eq : (fun r => cutC r * vladimirov_kernel 1 Z r) = oneConePsi ζ := rfl
    rw [h_eq] at h_le
    refine h_le.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hf_i := h_cut_deriv i (by omega) q
    have hg_i : ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel 1 Z) q‖ ≤
        Real.exp (B₀ - c₀ * ‖q‖) * ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i) := by
      have h_comp : vladimirov_kernel 1 Z = Complex.exp ∘ (vladimirov_phase_CLM 1 Z) := rfl
      rw [h_comp]
      have h1 := norm_iteratedFDeriv_comp_clm_le (vladimirov_phase_CLM 1 Z)
        Complex.exp Complex.contDiff_exp q (m - i)
      rw [norm_iteratedFDeriv_real_exp, ← Complex.norm_exp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (h_ker_tsupp q hq_ts) (by positivity))
    have h_exp_split : Real.exp (B₀ - c₀ * ‖q‖) =
        Real.exp B₀ * Real.exp (-(c₀ / 2) * ‖q‖) * Real.exp (-(c₀ / 2) * ‖q‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h_poly_bound := hM_poly ‖q‖ (norm_nonneg q)
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC q‖ *
          ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel 1 Z) q‖
        ≤ (m.choose i : ℝ) * (C_c * (1 + ‖q‖) ^ k_c) *
          (Real.exp (B₀ - c₀ * ‖q‖) * ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i)) := by
            have h_a : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC q‖ ≤
                (m.choose i : ℝ) * (C_c * (1 + ‖q‖) ^ k_c) :=
              mul_le_mul_of_nonneg_left hf_i (Nat.cast_nonneg _)
            exact mul_le_mul h_a hg_i (norm_nonneg _) (by positivity)
      _ = ((m.choose i : ℝ) * C_c * Real.exp B₀ * ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i) *
            Real.exp (-(c₀ / 2) * ‖q‖)) *
          ((1 + ‖q‖) ^ k_c * Real.exp (-(c₀ / 2) * ‖q‖)) := by
            rw [h_exp_split]
            ring
      _ ≤ ((m.choose i : ℝ) * C_c * Real.exp B₀ * ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i) *
            Real.exp (-(c₀ / 2) * ‖q‖)) * M_poly :=
            mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
      _ = (m.choose i : ℝ) * C_c * M_poly * Real.exp B₀ *
            ‖vladimirov_phase_CLM 1 Z‖ ^ (m - i) * Real.exp (-(c₀ / 2) * ‖q‖) := by ring
  · have hq_not : q ∉ tsupport (oneConePsi ζ) := fun h => hq_ts (oneConePsi_tsupport_subset ζ h)
    have h_zero : iteratedFDeriv ℝ m (oneConePsi ζ) q = 0 := by
      by_contra h_ne
      exact hq_not (support_iteratedFDeriv_subset m (Function.mem_support.mpr h_ne))
    rw [h_zero, norm_zero]
    positivity

noncomputable def oneConePsiSchwartz (ζ : Fin 4 → ℂ)
    (hw : (fun μ => -(ζ μ).im) ∈ forward_light_cone) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ where
  toFun := oneConePsi ζ
  smooth' := oneConePsi_contDiff ζ
  decay' k m := by
    obtain ⟨c, hc_pos, h_dec⟩ := oneConePsi_iteratedFDeriv_exp_decay hw
    obtain ⟨A, hA_nn, hA⟩ := h_dec m
    obtain ⟨M_k, _, hMk⟩ := poly_mul_neg_exp_bounded k c hc_pos
    refine ⟨A * M_k, fun q => ?_⟩
    have h_qk : ‖q‖ ^ k ≤ (1 + ‖q‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg q) (by linarith) k
    calc ‖q‖ ^ k * ‖iteratedFDeriv ℝ m (oneConePsi ζ) q‖
        ≤ (1 + ‖q‖) ^ k * (A * Real.exp (-c * ‖q‖)) :=
          mul_le_mul h_qk (hA q) (norm_nonneg _) (by positivity)
      _ = A * ((1 + ‖q‖) ^ k * Real.exp (-c * ‖q‖)) := by ring
      _ ≤ A * M_k := mul_le_mul_of_nonneg_left (hMk ‖q‖ (norm_nonneg q)) hA_nn

@[simp]
lemma oneConePsiSchwartz_apply (ζ : Fin 4 → ℂ)
    (hw : (fun μ => -(ζ μ).im) ∈ forward_light_cone) (q : Fin 1 → Fin 4 → ℝ) :
    oneConePsiSchwartz ζ hw q =
      ((Real.smoothTransition (coneStepArg (q 0)) : ℝ) : ℂ) *
        vladimirov_kernel 1 (fun _ => ζ) q := rfl

theorem cone_H_two_eq_zero_of_schwartzProdSplit_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (β : Fin 2 → ι)
    (h_prod : ∀ ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
      W 2 β (schwartzProdSplit 1 1 ψ₁ ψ₂) = 0)
    (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    cone_H W 2 β z = 0 := by
  let a : Fin 4 → ℂ := fun μ => -(z 0 μ + z 1 μ) / 2
  let z' : Fin 2 → Fin 4 → ℂ := fun i μ => z i μ + a μ
  let ζ : Fin 4 → ℂ := fun μ => (z 0 μ - z 1 μ) / 2
  have hz' : z' ∈ forward_tube_n 2 := shift_mem_forward_tube_n hz a
  rw [← cone_H_translation_inv R W hspec hP 2 β z a hz]
  have hv : (fun μ => -((z 0 μ - z 1 μ).im)) ∈ forward_light_cone :=
    hz ⟨0, by omega⟩ (by dsimp; omega)
  have hw : (fun μ => -(ζ μ).im) ∈ forward_light_cone := by
    have h_half : (fun μ => -(ζ μ).im) = fun μ => -((z 0 μ - z 1 μ).im) / 2 := by
      ext μ
      dsimp [ζ]
      rw [Complex.div_ofNat_im, Complex.sub_im]
      ring
    rw [h_half]
    refine ⟨by linarith [hv.1], ?_⟩
    have h_inner : minkowskiInner (fun μ => -((z 0 μ - z 1 μ).im) / 2)
        (fun μ => -((z 0 μ - z 1 μ).im) / 2) =
        minkowskiInner (fun μ => -((z 0 μ - z 1 μ).im)) (fun μ => -((z 0 μ - z 1 μ).im)) / 4 := by
      simp [minkowskiInner_explicit]
      ring
    rw [h_inner]
    linarith [hv.2]
  have hn2 : ¬ (2 : ℕ) ≤ 1 := by omega
  let g₁ := oneConePsiSchwartz ζ hw
  let g₂ := schwartzNeg 1 g₁
  let f_cone := invMinkowskiFourierCLM 2 (cone_psi_schwartz 2 hn2 z' hz')
  let f_prod := schwartzProdSplit 1 1 (invMinkowskiFourierCLM 1 g₁) (invMinkowskiFourierCLM 1 g₂)
  have h_cone_eq : cone_H W 2 β z' = W 2 β f_cone := by
    unfold cone_H
    rw [dite_eq_right hn2, cone_psi_schwartz_total_eq hn2 hz']
  rw [h_cone_eq]
  let U : Set (Fin 2 → Fin 4 → ℝ) :=
    coneOpenNhd 2 ∩ { p | 3 / 2 < coneStepArg (p 0) } ∩ { p | 3 / 2 < coneStepArg (-p 1) }
  have hU_open : IsOpen U :=
    ((isOpen_coneOpenNhd 2).inter
      (isOpen_lt continuous_const (continuous_coneStepArg.comp (continuous_apply 0)))).inter
      (isOpen_lt continuous_const
        (continuous_coneStepArg.comp (continuous_neg.comp (continuous_apply 1))))
  have hU_sub : spectralRegion 2 ⊆ U := by
    intro p hp
    have hp0_cone : p 0 ∈ closed_forward_light_cone := by
      have h_part : partial_sum_p 2 p ⟨0, by omega⟩ ∈ closed_forward_light_cone :=
        closure_forward_light_cone_subset (hp.2 ⟨0, by omega⟩)
      rwa [partial_sum_p_zero_idx (by omega : 0 < 2) p] at h_part
    have hp0_step : 2 ≤ coneStepArg (p 0) := two_le_coneStepArg_of_closed_cone hp0_cone
    have hp1_neg : -p 1 = p 0 := by
      have h_sum := hp.1
      rw [Fin.sum_univ_two] at h_sum
      ext μ
      have hμ := congr_fun h_sum μ
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hμ ⊢
      linarith
    refine ⟨⟨spectralRegion_subset_coneOpenNhd 2 hp, ?_⟩, ?_⟩
    · change 3 / 2 < coneStepArg (p 0)
      linarith
    · change 3 / 2 < coneStepArg (-p 1)
      rw [hp1_neg]
      linarith
  have h_w_eq : W 2 β f_cone = W 2 β f_prod := by
    refine W_eq_of_fourier_eq W hspec 2 β f_cone f_prod U hU_open hU_sub fun p hp => ?_
    dsimp [f_cone, f_prod]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all, minkowskiFourier_schwartzProdSplit_two,
      minkowskiFourier_invMinkowskiFourierCLM_one, minkowskiFourier_invMinkowskiFourierCLM_one]
    change cone_psi 2 z' p = g₁ (fun _ => p 0) * g₂ (fun _ => p 1)
    dsimp [cone_psi, g₁, g₂]
    rw [coneSpectralCutoff_eq_one_of_mem_coneOpenNhd 2 hp.1.1]
    have h0_lt : 3 / 2 < coneStepArg (p 0) := hp.1.2
    have h1_lt : 3 / 2 < coneStepArg (-p 1) := hp.2
    have h_s0 : Real.smoothTransition (coneStepArg (p 0)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h_s1 : Real.smoothTransition (coneStepArg (-p 1)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h_s0, h_s1]
    dsimp [vladimirov_kernel]
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    push_cast
    rw [one_mul, one_mul, one_mul, ← Complex.exp_add]
    congr 1
    have hz0 : z' 0 = ζ := by
      ext μ; dsimp [z', a, ζ]; ring
    have hz1 : z' 1 = -ζ := by
      ext μ; dsimp [z', a, ζ]; ring
    rw [hz0, hz1]
    dsimp [minkowskiInnerC]
    ring
  rw [h_w_eq]
  exact h_prod _ _

theorem wightman_two_eq_zero_of_schwartzProdSplit_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (β : Fin 2 → ι)
    (h_prod : ∀ ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
      W 2 β (schwartzProdSplit 1 1 ψ₁ ψ₂) = 0) :
    W 2 β = 0 := by
  ext f
  rw [_root_.zero_apply]
  have h_lim := (coneVladimirovTubeExtension R W hspec hP).boundary 2 β f
    unit_time_vector unit_time_vector_mem_forward_light_cone
  have h_ev : (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
      (coneVladimirovTubeExtension R W hspec hP).H 2 β
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x)
      =ᶠ[𝓝[>] 0] fun _ : ℝ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h_zero_int : (fun x : Fin 2 → Fin 4 → ℝ =>
        cone_H W 2 β
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x)
        = fun _ => (0 : ℂ) := by
      ext x
      have hz_tube : tubeApproach 2 x unit_time_vector t ∈ forward_tube_n 2 :=
        tubeApproach_mem_forward_tube_n 2 x unit_time_vector
          unit_time_vector_mem_forward_light_cone t ht
      have hH0 : cone_H W 2 β
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) = 0 :=
        cone_H_two_eq_zero_of_schwartzProdSplit_eq_zero R W hspec hP β h_prod
          (tubeApproach 2 x unit_time_vector t) hz_tube
      rw [hH0, zero_mul]
    change (∫ x : Fin 2 → Fin 4 → ℝ, cone_H W 2 β
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) *
          f x) = 0
    rw [h_zero_int, integral_zero]
  exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' h_ev.symm)

end QFT
