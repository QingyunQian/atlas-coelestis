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
import QFT.Wightman.Framework.HadamardCutoff

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.SpinorTopology MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_deriv_zero_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z, ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ 0
          (fun q ↦ Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
            (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_ball_bound n R hR
  have hB_pos : 0 < B + 1 := by linarith
  have hδ_pos : 0 < (B + 1)⁻¹ := inv_pos.mpr hB_pos
  use B ^ 2
  refine ⟨sq_nonneg B, ?_⟩
  have h_nhds : Metric.closedBall z (B + 1)⁻¹ ∈ 𝓝 z := Metric.closedBall_mem_nhds z hδ_pos
  filter_upwards [h_nhds] with x' hx' p hp
  rw [norm_iteratedFDeriv_zero]
  have h_dist : ‖x' - z‖ ≤ (B + 1)⁻¹ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'
    exact hx'
  have h_phase := vladimirov_phase_bound (n + 1) (x' - z) p
  have h_Bp := hB p hp
  have h_u : ‖vladimirov_phase_CLM (n + 1) (x' - z) p‖ ≤ 1 := by
    calc ‖vladimirov_phase_CLM (n + 1) (x' - z) p‖
        ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖x' - z‖ := h_phase
      _ ≤ B * (B + 1)⁻¹ := by gcongr
      _ ≤ (B + 1) * (B + 1)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hB_pos)
  have h_taylor := vladimirov_taylor_kernel_norm_le n z x' p h_u
  calc ‖Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) p) - 1 -
        (vladimirov_phase_CLM (n + 1) (x' - z)) p‖
      ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 * ‖x' - z‖ ^ 2 := h_taylor
    _ ≤ B ^ 2 * ‖x' - z‖ ^ 2 := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_deriv_ge_two_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (j : ℕ) (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z, ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ j
          (fun q ↦ Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
            (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  obtain ⟨K, hK_pos, hK⟩ := taylor_kernel_1d_deriv_locally_bounded j
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hK
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_ball_bound n R hR
  obtain ⟨C_L, hC_L_nonneg, hC_L⟩ := vladimirov_phase_clm_norm_le n
  have hB_pos : 0 < B + 1 := by linarith
  have h_ratio_pos : 0 < ε / (B + 1) := div_pos hε_pos hB_pos
  let δ := min (1 : ℝ) (ε / (B + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one h_ratio_pos
  use K * C_L ^ j
  refine ⟨mul_nonneg (le_of_lt hK_pos) (pow_nonneg hC_L_nonneg j), ?_⟩
  have h_nhds : Metric.ball z δ ∈ 𝓝 z := Metric.ball_mem_nhds z hδ_pos
  filter_upwards [h_nhds] with x' hx' p hp
  have h_dist : ‖x' - z‖ < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    exact hx'
  have h_dist_one : ‖x' - z‖ ≤ 1 := (le_of_lt h_dist).trans (min_le_left 1 _)
  have h_dist_ε : ‖x' - z‖ < ε / (B + 1) := h_dist.trans_le (min_le_right 1 _)
  let L := vladimirov_phase_CLM (n + 1) (x' - z)
  have h_comp : (fun q ↦ Complex.exp (L q) - 1 - L q) = taylor_kernel_1d ∘ L := rfl
  rw [h_comp]
  have h_le := norm_iteratedFDeriv_comp_clm_le L taylor_kernel_1d taylor_kernel_1d_contDiff p j
  have h_Bp := hB p hp
  have h_phase := vladimirov_phase_bound (n + 1) (x' - z) p
  have h_Lp_lt : ‖L p‖ < ε := by
    have h1 : ‖L p‖ ≤ B * ‖x' - z‖ := by
      calc ‖L p‖ ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖x' - z‖ := h_phase
        _ ≤ B * ‖x' - z‖ := by gcongr
    have h2 : B * ‖x' - z‖ < ε := by
      calc B * ‖x' - z‖
          ≤ (B + 1) * ‖x' - z‖ := by nlinarith [norm_nonneg (x' - z)]
        _ < (B + 1) * (ε / (B + 1)) := by nlinarith [hB_pos, h_dist_ε]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hB_pos)
    exact h1.trans_lt h2
  have h_ball_ε : L p ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact h_Lp_lt
  have h_K_bound : ‖iteratedFDeriv ℝ j taylor_kernel_1d (L p)‖ ≤ K := hε h_ball_ε
  have hL_le : ‖L‖ ≤ C_L * ‖x' - z‖ := hC_L (x' - z)
  have hL_le_C : ‖L‖ ≤ C_L := by
    calc ‖L‖ ≤ C_L * ‖x' - z‖ := hL_le
      _ ≤ C_L * 1 := by gcongr
      _ = C_L := mul_one _
  rcases Nat.le.dest hj with ⟨k, rfl⟩
  rw [Nat.add_comm 2 k]
  rw [Nat.add_comm 2 k] at h_le h_K_bound
  have h_pow : ‖L‖ ^ k * ‖L‖ ^ 2 ≤ C_L ^ k * C_L ^ 2 * ‖x' - z‖ ^ 2 := by
    calc ‖L‖ ^ k * ‖L‖ ^ 2
        ≤ C_L ^ k * (C_L * ‖x' - z‖) ^ 2 := by gcongr
      _ = C_L ^ k * (C_L ^ 2 * ‖x' - z‖ ^ 2) := by ring
      _ = C_L ^ k * C_L ^ 2 * ‖x' - z‖ ^ 2 := by ring
  calc ‖iteratedFDeriv ℝ (k + 2) (taylor_kernel_1d ∘ L) p‖
      ≤ ‖iteratedFDeriv ℝ (k + 2) taylor_kernel_1d (L p)‖ * ‖L‖ ^ (k + 2) := h_le
    _ ≤ K * ‖L‖ ^ (k + 2) := by gcongr
    _ = K * (‖L‖ ^ k * ‖L‖ ^ 2) := by rw [pow_add]
    _ ≤ K * (C_L ^ k * C_L ^ 2 * ‖x' - z‖ ^ 2) := by gcongr
    _ = (K * (C_L ^ k * C_L ^ 2)) * ‖x' - z‖ ^ 2 := by ring
    _ = (K * C_L ^ (k + 2)) * ‖x' - z‖ ^ 2 := by rw [← pow_add]

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_deriv_one_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z, ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ 1
          (fun q ↦ Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
            (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_ball_bound n R hR
  obtain ⟨C_L, hC_L_nonneg, hC_L⟩ := vladimirov_phase_clm_norm_le n
  have hB_pos : 0 < B + 1 := by linarith
  have hδ_pos : 0 < (B + 1)⁻¹ := inv_pos.mpr hB_pos
  use 2 * B * C_L
  refine ⟨by positivity, ?_⟩
  have h_nhds : Metric.closedBall z (B + 1)⁻¹ ∈ 𝓝 z := Metric.closedBall_mem_nhds z hδ_pos
  filter_upwards [h_nhds] with x' hx' p hp
  have h_dist : ‖x' - z‖ ≤ (B + 1)⁻¹ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'
    exact hx'
  let L := vladimirov_phase_CLM (n + 1) (x' - z)
  have h_comp : (fun q ↦ Complex.exp (L q) - 1 - L q) = taylor_kernel_1d ∘ L := rfl
  rw [h_comp]
  have h_le := norm_iteratedFDeriv_comp_clm_le L taylor_kernel_1d taylor_kernel_1d_contDiff p 1
  have h_Bp := hB p hp
  have h_phase := vladimirov_phase_bound (n + 1) (x' - z) p
  have h_u : ‖L p‖ ≤ 1 := by
    calc ‖L p‖
        ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖x' - z‖ := h_phase
      _ ≤ B * (B + 1)⁻¹ := by gcongr
      _ ≤ (B + 1) * (B + 1)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hB_pos)
  have h_Lp_le : ‖L p‖ ≤ B * ‖x' - z‖ := by
    calc ‖L p‖ ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖x' - z‖ := h_phase
      _ ≤ B * ‖x' - z‖ := by gcongr
  have h_fderiv := taylor_kernel_1d_fderiv_norm_le h_u
  have hL_le : ‖L‖ ≤ C_L * ‖x' - z‖ := hC_L (x' - z)
  calc ‖iteratedFDeriv ℝ 1 (taylor_kernel_1d ∘ L) p‖
      ≤ ‖iteratedFDeriv ℝ 1 taylor_kernel_1d (L p)‖ * ‖L‖ ^ 1 := h_le
    _ = ‖fderiv ℝ taylor_kernel_1d (L p)‖ * ‖L‖ := by rw [norm_iteratedFDeriv_one, pow_one]
    _ ≤ (2 * ‖L p‖) * (C_L * ‖x' - z‖) := by gcongr
    _ ≤ (2 * (B * ‖x' - z‖)) * (C_L * ‖x' - z‖) := by gcongr
    _ = (2 * B * C_L) * ‖x' - z‖ ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_deriv_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z, ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ j
          (fun q ↦ Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
            (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  rcases j with _|j
  · exact taylor_kernel_deriv_zero_bound n R hR z
  · rcases j with _|j
    · exact taylor_kernel_deriv_one_bound n R hR z
    · exact taylor_kernel_deriv_ge_two_bound n R hR z (j + 2) (by omega)

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_ratio_bounded_zero_succ (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x' in 𝓝 z,
      schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M := by
  choose C hC using fun j => taylor_kernel_deriv_bound n R hR z j
  let M := ∑ i ∈ Finset.range (m + 2),
    ((m + 1).choose i : ℝ) *
      SchwartzMap.seminorm ℝ 0 i (vladimirov_psi_schwartz (n + 1) R hR z) *
      C (m + 1 - i)
  have hM_nonneg : 0 ≤ M := by
    refine Finset.sum_nonneg fun i _ => ?_
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (hC (m + 1 - i)).1
  use M
  refine ⟨hM_nonneg, ?_⟩
  apply schwartz_single_seminorm_ratio_bounded_of_pointwise_bound n R hR z m M hM_nonneg
  have h_all : ∀ᶠ x' in 𝓝 z, ∀ i ∈ Finset.range (m + 2), ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ (m + 1 - i)
          (fun q ↦ Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
            (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖ ≤
        C (m + 1 - i) * ‖x' - z‖ ^ 2 := by
    rw [eventually_all_finset]
    intro i _
    exact (hC (m + 1 - i)).2
  filter_upwards [h_all] with x' hx' p hp
  have h_mul_le := norm_iteratedFDeriv_mul_le (n := m + 1)
    (vladimirov_psi_contDiff (n + 1) R hR z)
    (taylor_kernel_contDiff n (x' - z)) p (WithTop.coe_le_coe.mpr le_top)
  rw [vladimirov_psi_taylor_succ_deriv_eq]
  refine h_mul_le.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h_psi := vladimirov_psi_deriv_norm_le_seminorm n R hR z i p
  have h_kernel := hx' i hi p hp
  calc ((m + 1).choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (vladimirov_psi (n + 1) R hR z) p‖ *
        ‖iteratedFDeriv ℝ (m + 1 - i)
            (fun q ↦
              Complex.exp ((vladimirov_phase_CLM (n + 1) (x' - z)) q) - 1 -
                (vladimirov_phase_CLM (n + 1) (x' - z)) q) p‖
      ≤ ((m + 1).choose i : ℝ) *
          SchwartzMap.seminorm ℝ 0 i (vladimirov_psi_schwartz (n + 1) R hR z) *
          (C (m + 1 - i) * ‖x' - z‖ ^ 2) := by gcongr
    _ = (((m + 1).choose i : ℝ) *
          SchwartzMap.seminorm ℝ 0 i (vladimirov_psi_schwartz (n + 1) R hR z) *
          C (m + 1 - i)) * ‖x' - z‖ ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_unif_bound_exists (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x' in 𝓝 z,
      ∀ p, ‖p‖ ≤ 2 * R →
        ‖iteratedFDeriv ℝ (m + 1)
           (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
              vladimirov_psi_schwartz (n + 1) R hR z -
              vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
          M * ‖x' - z‖ ^ 2 := by
  obtain ⟨M, hM_nonneg, hM⟩ := schwartz_single_seminorm_ratio_bounded_zero_succ n R hR z m
  use M
  refine ⟨hM_nonneg, ?_⟩
  filter_upwards [hM] with x' hx' p _hp
  have h_norm := norm_iteratedFDeriv_le_seminorm n R hR z x' p m
  have h_ratio := seminorm_le_single_ratio_mul_sq (n + 1) R hR z (0, m + 1) x'
  calc ‖iteratedFDeriv ℝ (m + 1)
         (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
            vladimirov_psi_schwartz (n + 1) R hR z -
            vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖
      ≤ (SchwartzMap.seminorm ℝ 0 (m + 1))
          (vladimirov_psi_schwartz (n + 1) R hR x' -
           vladimirov_psi_schwartz (n + 1) R hR z -
           vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) := h_norm
    _ ≤ (schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x') * ‖x' - z‖ ^ 2 := h_ratio
    _ ≤ M * ‖x' - z‖ ^ 2 := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_support_bound_exists (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      ∀ p, ‖p‖ ≤ 2 * R →
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ (m + 1)
           (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
              vladimirov_psi_schwartz (n + 1) R hR z -
              vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
          C * ‖x' - z‖ ^ 2 := by
  obtain ⟨M, hM_nonneg, hM⟩ := vladimirov_psi_taylor_succ_unif_bound_exists n R hR z m
  let C := (2 * R) ^ k * M
  use C
  refine ⟨by positivity, ?_⟩
  filter_upwards [hM] with x' hx' p hp
  have h_pk : ‖p‖ ^ k ≤ (2 * R) ^ k := by gcongr
  have h_deriv := hx' p hp
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ (m + 1)
         (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
            vladimirov_psi_schwartz (n + 1) R hR z -
            vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖
      ≤ (2 * R) ^ k * (M * ‖x' - z‖ ^ 2) := by gcongr
    _ = C * ‖x' - z‖ ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_seminorm_succ_pointwise_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k m : ℕ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      ∀ p, ‖p‖ ^ k * ‖iteratedFDeriv ℝ (m + 1)
         (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
            vladimirov_psi_schwartz (n + 1) R hR z -
            vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  obtain ⟨C, hC_nonneg, hC⟩ := vladimirov_psi_taylor_succ_support_bound_exists n R hR z k m
  use C
  refine ⟨hC_nonneg, ?_⟩
  filter_upwards [hC] with x' hx' p
  by_cases hp : ‖p‖ ≤ 2 * R
  · exact hx' p hp
  · have hp_lt : 2 * R < ‖p‖ := not_le.mp hp
    have hz := vladimirov_psi_taylor_succ_zero_of_lt n R hR z x' p m hp_lt
    rw [hz, norm_zero, mul_zero]
    positivity

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_quadratic_succ_deriv (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (SchwartzMap.seminorm ℝ k (m + 1))
        (vladimirov_psi_schwartz (n + 1) R hR x' -
         vladimirov_psi_schwartz (n + 1) R hR z -
         vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  obtain ⟨C, hC_nonneg, hC⟩ := vladimirov_psi_taylor_seminorm_succ_pointwise_bound n R hR z k m
  use C
  refine ⟨hC_nonneg, ?_⟩
  filter_upwards [hC] with x' hx'
  have h_bound_nonneg : 0 ≤ C * ‖x' - z‖ ^ 2 := mul_nonneg hC_nonneg (sq_nonneg _)
  exact seminorm_succ_le_of_pointwise_bound (n + 1) R hR z x' k m
    (C * ‖x' - z‖ ^ 2) h_bound_nonneg hx'

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_quadratic_succ (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (km : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ km)
        (vladimirov_psi_schwartz (n + 1) R hR x' -
         vladimirov_psi_schwartz (n + 1) R hR z -
         vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  rcases km with ⟨k, m⟩
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
    (SchwartzMap.seminorm ℝ k m)
      (vladimirov_psi_schwartz (n + 1) R hR x' -
       vladimirov_psi_schwartz (n + 1) R hR z -
       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2
  cases m with
  | zero => exact schwartz_single_seminorm_quadratic_zero_deriv n R hR z k
  | succ m' => exact schwartz_single_seminorm_quadratic_succ_deriv n R hR z k m'

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_ratio_bounded_succ (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (km : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      schwartz_single_seminorm_ratio (n + 1) R hR z km x' ≤ C := by
  obtain ⟨C, hC_nonneg, hC⟩ := schwartz_single_seminorm_quadratic_succ n R hR z km
  use C
  refine ⟨hC_nonneg, ?_⟩
  filter_upwards [hC] with x' hx'
  rw [schwartz_single_seminorm_ratio_le_iff _ _ _ _ _ _ _ hC_nonneg]
  exact hx'

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_ratio_bounded (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (km : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      schwartz_single_seminorm_ratio n R hR z km x' ≤ C := by
  cases n with
  | zero =>
    use 0
    refine ⟨le_rfl, ?_⟩
    filter_upwards with x'
    have h_eq : x' = z := Subsingleton.elim x' z
    dsimp [schwartz_single_seminorm_ratio]
    rw [ite_eq_left h_eq]
  | succ m =>
    exact schwartz_single_seminorm_ratio_bounded_succ m R hR z km

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_quadratic (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (km : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
        (vladimirov_psi_schwartz n R hR x' -
         vladimirov_psi_schwartz n R hR z -
         vladimirov_deriv_psi_schwartz n R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  obtain ⟨C, hC_nonneg, hC⟩ := schwartz_single_seminorm_ratio_bounded n R hR z km
  use C
  refine ⟨hC_nonneg, ?_⟩
  filter_upwards [hC] with x' hx'
  have h_le := seminorm_le_single_ratio_mul_sq n R hR z km x'
  calc (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
          (vladimirov_psi_schwartz n R hR x' -
           vladimirov_psi_schwartz n R hR z -
           vladimirov_deriv_psi_schwartz n R hR z (x' - z))
      ≤ (schwartz_single_seminorm_ratio n R hR z km x') * ‖x' - z‖ ^ 2 := h_le
    _ ≤ C * ‖x' - z‖ ^ 2 := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_finset_seminorm_quadratic (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
        (vladimirov_psi_schwartz n R hR x' -
         vladimirov_psi_schwartz n R hR z -
         vladimirov_deriv_psi_schwartz n R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    use 0
    refine ⟨le_rfl, ?_⟩
    filter_upwards with x'
    simp only [Finset.sup_empty, zero_mul]
    rfl
  | insert a s' ha ih =>
    obtain ⟨C1, hC1_nonneg, hC1⟩ := schwartz_single_seminorm_quadratic n R hR z a
    obtain ⟨C2, hC2_nonneg, hC2⟩ := ih
    use max C1 C2
    refine ⟨le_max_of_le_left hC1_nonneg, ?_⟩
    filter_upwards [hC1, hC2] with x' hx1 hx2
    rw [Finset.sup_insert]
    simp only [Seminorm.sup_apply]
    apply max_le
    · calc (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ a)
            (vladimirov_psi_schwartz n R hR x' -
             vladimirov_psi_schwartz n R hR z -
             vladimirov_deriv_psi_schwartz n R hR z (x' - z))
          ≤ C1 * ‖x' - z‖ ^ 2 := hx1
        _ ≤ max C1 C2 * ‖x' - z‖ ^ 2 := by
          gcongr
          exact le_max_left C1 C2
    · calc (s'.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
            (vladimirov_psi_schwartz n R hR x' -
             vladimirov_psi_schwartz n R hR z -
             vladimirov_deriv_psi_schwartz n R hR z (x' - z))
          ≤ C2 * ‖x' - z‖ ^ 2 := hx2
        _ ≤ max C1 C2 * ‖x' - z‖ ^ 2 := by
          gcongr
          exact le_max_right C1 C2

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_remainder_ratio_eventually_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    ∃ C : ℝ, ∀ᶠ x' in 𝓝 z, vladimirov_remainder_ratio n R hR z T x' ≤ C := by
  obtain ⟨s, C_T, hC_T_pos, hT_bound⟩ := schwartz_clm_bound n T
  obtain ⟨C_s, hC_s_nonneg, hC_s⟩ := schwartz_finset_seminorm_quadratic n R hR z s
  use C_T * C_s
  filter_upwards [hC_s] with x' hx'
  dsimp [vladimirov_remainder_ratio]
  split_ifs with h_eq
  · subst h_eq
    exact mul_nonneg hC_T_pos.le hC_s_nonneg
  · have h_ne : ‖x' - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h_eq)
    have h_sq_pos : 0 < ‖x' - z‖ ^ 2 := by
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h_eq))
    have hT_le := hT_bound (vladimirov_psi_schwartz n R hR x' -
        vladimirov_psi_schwartz n R hR z -
        vladimirov_deriv_psi_schwartz n R hR z (x' - z))
    have h_div_le : ‖T (vladimirov_psi_schwartz n R hR x' -
        vladimirov_psi_schwartz n R hR z -
        vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖ ≤
        (C_T * C_s) * ‖x' - z‖ ^ 2 := by
      calc ‖T (vladimirov_psi_schwartz n R hR x' -
               vladimirov_psi_schwartz n R hR z -
               vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖
          ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
            (vladimirov_psi_schwartz n R hR x' -
             vladimirov_psi_schwartz n R hR z -
             vladimirov_deriv_psi_schwartz n R hR z (x' - z)) := hT_le
        _ ≤ C_T * (C_s * ‖x' - z‖ ^ 2) := by gcongr
        _ = (C_T * C_s) * ‖x' - z‖ ^ 2 := by ring
    rw [div_le_iff₀ h_sq_pos]
    exact h_div_le

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_remainder_quadratic (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    ∃ C : ℝ, ∀ᶠ x' in 𝓝 z,
      ‖T (vladimirov_psi_schwartz n R hR x' -
          vladimirov_psi_schwartz n R hR z -
          vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖ ≤ C * ‖x' - z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := vladimirov_remainder_ratio_eventually_le n R hR z T
  use C
  filter_upwards [hC] with x' hx'
  have h_le := norm_le_ratio_mul_sq n R hR z T x'
  calc ‖T (vladimirov_psi_schwartz n R hR x' -
           vladimirov_psi_schwartz n R hR z -
           vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖
      ≤ (vladimirov_remainder_ratio n R hR z T x') * ‖x' - z‖ ^ 2 := h_le
    _ ≤ C * ‖x' - z‖ ^ 2 := by
      gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_remainder_isLittleO (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    (fun x' => T (vladimirov_psi_schwartz n R hR x' -
                  vladimirov_psi_schwartz n R hR z -
                  vladimirov_deriv_psi_schwartz n R hR z (x' - z))) =o[𝓝 z]
      fun x' => x' - z := by
  obtain ⟨C, hC⟩ := vladimirov_psi_schwartz_remainder_quadratic n R hR z T
  exact isLittleO_of_pow_two z _ C hC

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_hasFDerivAt_schwartz_family (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    HasFDerivAt (fun w => T (vladimirov_psi_schwartz n R hR w))
      (vladimirov_deriv_T_CLM n R hR z T) z := by
  rw [hasFDerivAt_iff_isLittleO]
  have h_rem : (fun x' =>
      T (vladimirov_psi_schwartz n R hR x') - T (vladimirov_psi_schwartz n R hR z) -
        (vladimirov_deriv_T_CLM n R hR z T) (x' - z)) =
      fun x' => T (vladimirov_psi_schwartz n R hR x' - vladimirov_psi_schwartz n R hR z -
        vladimirov_deriv_psi_schwartz n R hR z (x' - z)) := by
    ext x'
    exact vladimirov_fderiv_remainder_linear n R hR z T x'
  rw [h_rem]
  exact vladimirov_psi_schwartz_remainder_isLittleO n R hR z T

omit [Fintype ι] [DecidableEq ι] in
lemma differentiable_schwartz_family_ge_two (n : ℕ) (_hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    DifferentiableAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) z :=
  (vladimirov_hasFDerivAt_schwartz_family n R hR z T).differentiableAt

omit [Fintype ι] [DecidableEq ι] in
lemma slice_analytic_1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (z v : E)
    (hf : Differentiable ℂ (fun t : ℂ => f (z + t • v))) :
    AnalyticAt ℂ (fun t : ℂ => f (z + t • v)) 0 :=
  hf.analyticAt 0

omit [Fintype ι] [DecidableEq ι] in
lemma slice_differentiable_schwartz_family (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z v : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (h_diff : ∀ w, DifferentiableAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) w) :
    Differentiable ℂ
      (fun t : ℂ => (fun w => T (vladimirov_psi_schwartz n R hR w)) (z + t • v)) := by
  let F := fun w => T (vladimirov_psi_schwartz n R hR w)
  have hF : Differentiable ℂ F := fun w => h_diff w
  let L : ℂ → (Fin n → Fin 4 → ℂ) := fun t => z + t • v
  have hL : Differentiable ℂ L := by
    apply Differentiable.add
    · exact differentiable_const z
    · exact differentiable_id.smul_const v
  exact hF.comp hL

omit [Fintype ι] [DecidableEq ι] in
lemma slice_analytic_schwartz_family (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z v : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (h_diff : ∀ w, DifferentiableAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) w) :
    AnalyticAt ℂ (fun t : ℂ => (fun w => T (vladimirov_psi_schwartz n R hR w)) (z + t • v)) 0 :=
  slice_analytic_1d (fun w => T (vladimirov_psi_schwartz n R hR w)) z v
    (slice_differentiable_schwartz_family n R hR z v T h_diff)

omit [Fintype ι] [DecidableEq ι] in
lemma slice_fun_zero_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (z : E) :
    (fun t : ℂ => f (z + t • (0 : E))) = fun _ => f z := by
  ext t
  simp only [smul_zero, add_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma slice_analytic_zero_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (z : E) :
    AnalyticAt ℂ (fun t : ℂ => f (z + t • (0 : E))) 0 := by
  rw [slice_fun_zero_dir]
  exact analyticAt_const

omit [Fintype ι] [DecidableEq ι] in
lemma differentiableAt_slice_of_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (z v : E)
    (h_slice : AnalyticAt ℂ (fun t : ℂ => f (z + t • v)) 0) :
    DifferentiableAt ℂ (fun t : ℂ => f (z + t • v)) 0 :=
  h_slice.differentiableAt

section VladimirovMultilinearAnalytic
omit [Fintype ι] [DecidableEq ι]

noncomputable def vladimirov_iter_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (k : ℕ) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  (vladimirov_phase_CLM n h p) ^ k * vladimirov_psi n R hR z p

lemma vladimirov_iter_psi_contDiff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => vladimirov_iter_psi n R hR z h k p) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p => (vladimirov_phase_CLM n h p) ^ k * vladimirov_psi n R hR z p)
  apply ContDiff.mul
  · exact (vladimirov_phase_CLM n h).contDiff.pow k
  · exact vladimirov_psi_contDiff n R hR z

lemma vladimirov_iter_psi_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (k : ℕ) :
    HasCompactSupport (fun p => vladimirov_iter_psi n R hR z h k p) := by
  change HasCompactSupport (fun p => (vladimirov_phase_CLM n h p) ^ k * vladimirov_psi n R hR z p)
  have h_supp : HasCompactSupport (vladimirov_psi n R hR z) :=
    vladimirov_psi_hasCompactSupport n R hR z
  exact h_supp.mul_left

noncomputable def vladimirov_iter_psi_schwartz (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (k : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (vladimirov_iter_psi_hasCompactSupport n R hR z h k).toSchwartzMap
    (vladimirov_iter_psi_contDiff n R hR z h k)

lemma vladimirov_iter_psi_smul_eval (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (c : ℂ) (k : ℕ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_iter_psi n R hR z (c • h) k p =
      c ^ k * vladimirov_iter_psi n R hR z h k p := by
  dsimp [vladimirov_iter_psi]
  rw [vladimirov_phase_clm_eq_phase_z_clm n (c • h),
      vladimirov_phase_clm_eq_phase_z_clm n h]
  rw [vladimirov_phase_z_CLM_smul]
  dsimp [HSMul.hSMul, SMul.smul]
  rw [mul_pow]
  ring

lemma vladimirov_iter_psi_schwartz_smul (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) (c : ℂ) (k : ℕ) :
    vladimirov_iter_psi_schwartz n R hR z (c • h) k =
      c ^ k • vladimirov_iter_psi_schwartz n R hR z h k := by
  ext p
  exact vladimirov_iter_psi_smul_eval n R hR z h c k p

noncomputable def vladimirov_taylor_coeff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (h : Fin n → Fin 4 → ℂ) : ℂ :=
  ((Nat.factorial k : ℝ) : ℂ)⁻¹ * T (vladimirov_iter_psi_schwartz n R hR z h k)

lemma vladimirov_taylor_coeff_smul (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (c : ℂ) (h : Fin n → Fin 4 → ℂ) :
    vladimirov_taylor_coeff n R hR z T k (c • h) =
      c ^ k * vladimirov_taylor_coeff n R hR z T k h := by
  dsimp [vladimirov_taylor_coeff]
  rw [vladimirov_iter_psi_schwartz_smul]
  rw [map_smul, smul_eq_mul]
  ring

noncomputable def vladimirov_multilinear_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ))
    (p : Fin n → Fin 4 → ℝ) : ℂ :=
  (∏ j : Fin k, vladimirov_phase_CLM n (h j) p) * vladimirov_psi n R hR z p

lemma vladimirov_multilinear_psi_diag (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (v : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_multilinear_psi n R hR z k (fun _ => v) p =
      vladimirov_iter_psi n R hR z v k p := by
  dsimp [vladimirov_multilinear_psi, vladimirov_iter_psi]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma vladimirov_multilinear_psi_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (j : Fin 0 → (Fin n → Fin 4 → ℂ))
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_multilinear_psi n R hR z 0 j p = vladimirov_psi n R hR z p := by
  dsimp [vladimirov_multilinear_psi]
  rw [Fin.prod_univ_zero, one_mul]

lemma vladimirov_multilinear_psi_succ (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (j : Fin (k + 1) → (Fin n → Fin 4 → ℂ))
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_multilinear_psi n R hR z (k + 1) j p =
      vladimirov_phase_CLM n (j 0) p *
        vladimirov_multilinear_psi n R hR z k (fun m => j (Fin.succ m)) p := by
  dsimp [vladimirov_multilinear_psi]
  rw [Fin.prod_univ_succ]
  ring

lemma vladimirov_multilinear_psi_contDiff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => vladimirov_multilinear_psi n R hR z k h p) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p => (∏ j : Fin k, vladimirov_phase_CLM n (h j) p) *
    vladimirov_psi n R hR z p)
  apply ContDiff.mul
  · apply contDiff_prod
    intro j _
    exact (vladimirov_phase_CLM n (h j)).contDiff
  · exact vladimirov_psi_contDiff n R hR z

lemma vladimirov_multilinear_psi_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    HasCompactSupport (fun p => vladimirov_multilinear_psi n R hR z k h p) := by
  change HasCompactSupport (fun p => (∏ j : Fin k, vladimirov_phase_CLM n (h j) p) *
    vladimirov_psi n R hR z p)
  have h_supp : HasCompactSupport (vladimirov_psi n R hR z) :=
    vladimirov_psi_hasCompactSupport n R hR z
  exact h_supp.mul_left

noncomputable def vladimirov_multilinear_psi_schwartz (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (vladimirov_multilinear_psi_hasCompactSupport n R hR z k h).toSchwartzMap
    (vladimirov_multilinear_psi_contDiff n R hR z k h)

lemma vladimirov_multilinear_psi_schwartz_diag (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (v : Fin n → Fin 4 → ℂ) :
    vladimirov_multilinear_psi_schwartz n R hR z k (fun _ => v) =
      vladimirov_iter_psi_schwartz n R hR z v k := by
  ext p
  exact vladimirov_multilinear_psi_diag n R hR z k v p

noncomputable def vladimirov_phase_multilinear (n : ℕ) (p : Fin n → Fin 4 → ℝ) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => (Fin n → Fin 4 → ℂ)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    (fun _ => vladimirov_phase_z_CLM n p)

lemma vladimirov_phase_multilinear_diag (n : ℕ) (p : Fin n → Fin 4 → ℝ) (k : ℕ)
    (v : Fin n → Fin 4 → ℂ) :
    vladimirov_phase_multilinear n p k (fun _ => v) = (vladimirov_phase_CLM n v p) ^ k := by
  dsimp [vladimirov_phase_multilinear]
  simp only [vladimirov_phase_clm_eq_phase_z_clm]
  rw [List.ofFn_const, List.prod_replicate]

lemma vladimirov_phase_multilinear_norm_le (n : ℕ) (p : Fin n → Fin 4 → ℝ) (k : ℕ) :
    ‖vladimirov_phase_multilinear n p k‖ ≤ ‖vladimirov_phase_z_CLM n p‖ ^ k := by
  dsimp [vladimirov_phase_multilinear]
  have h_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ) (fun _ => vladimirov_phase_z_CLM n p)
  have h_prod : ∏ _i : Fin k, ‖vladimirov_phase_z_CLM n p‖ = ‖vladimirov_phase_z_CLM n p‖ ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_mk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
    cases k with
    | zero =>
      rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero]
      exact norm_one.le
    | succ m =>
      exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le
  calc ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
          (fun _ => vladimirov_phase_z_CLM n p)‖
      ≤ ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ *
          ∏ _i : Fin k, ‖vladimirov_phase_z_CLM n p‖ := h_le
    _ = ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ *
        ‖vladimirov_phase_z_CLM n p‖ ^ k := by rw [h_prod]
    _ ≤ 1 * ‖vladimirov_phase_z_CLM n p‖ ^ k := by gcongr
    _ = ‖vladimirov_phase_z_CLM n p‖ ^ k := one_mul _

noncomputable def vladimirov_proj (n : ℕ) (i : Fin n × Fin 4) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) i.2).comp
    (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) i.1)

lemma vladimirov_proj_apply (n : ℕ) (i : Fin n × Fin 4) (w : Fin n → Fin 4 → ℂ) :
    vladimirov_proj n i w = w i.1 i.2 := rfl

lemma vladimirov_proj_norm_le (n : ℕ) (i : Fin n × Fin 4) :
    ‖vladimirov_proj n i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  simp only [one_mul, vladimirov_proj_apply]
  exact (norm_le_pi_norm (w i.1) i.2).trans (norm_le_pi_norm w i.1)

noncomputable def vladimirov_monomial_multilinear (n : ℕ) (k : ℕ)
    (j : Fin k → Fin n × Fin 4) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => (Fin n → Fin 4 → ℂ)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    (fun m => vladimirov_proj n (j m))

lemma vladimirov_monomial_multilinear_diag (n : ℕ) (k : ℕ)
    (j : Fin k → Fin n × Fin 4) (w : Fin n → Fin 4 → ℂ) :
    vladimirov_monomial_multilinear n k j (fun _ => w) =
      ∏ m : Fin k, w (j m).1 (j m).2 := by
  dsimp [vladimirov_monomial_multilinear]
  rw [List.prod_ofFn]
  rfl

lemma vladimirov_monomial_multilinear_norm_le (n : ℕ) (k : ℕ)
    (j : Fin k → Fin n × Fin 4) :
    ‖vladimirov_monomial_multilinear n k j‖ ≤ 1 := by
  dsimp [vladimirov_monomial_multilinear]
  have h_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ) (fun m => vladimirov_proj n (j m))
  have h_mk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
    cases k with
    | zero =>
      rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero]
      exact norm_one.le
    | succ m =>
      exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le
  have h_prod : ∏ m : Fin k, ‖vladimirov_proj n (j m)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun (m : Fin k) _ => norm_nonneg (vladimirov_proj n (j m))) ?_
    intro m _
    exact vladimirov_proj_norm_le n (j m)
  calc ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
          (fun m => vladimirov_proj n (j m))‖
      ≤ ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ *
          ∏ m : Fin k, ‖vladimirov_proj n (j m)‖ := h_le
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := mul_one 1

noncomputable def vladimirov_basis (n : ℕ) (i : Fin n × Fin 4) : Fin n → Fin 4 → ℂ :=
  fun a mu => if a = i.1 ∧ mu = i.2 then (1 : ℂ) else 0

lemma vladimirov_basis_norm_le (n : ℕ) (i : Fin n × Fin 4) :
    ‖vladimirov_basis n i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro mu
  dsimp [vladimirov_basis]
  split_ifs with h
  · exact norm_one.le
  · simp only [norm_zero, zero_le_one]

lemma vladimirov_phase_basis_support_bound_all (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin (n + 1) × Fin 4) p,
      p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR) →
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i) p‖ ≤ B := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_support_bound n R hR
  use B
  refine ⟨hB_nonneg, ?_⟩
  intro i p hp
  rw [vladimirov_phase_clm_eq_phase_z_clm]
  have h_le := (vladimirov_phase_z_CLM (n + 1) p).le_opNorm (vladimirov_basis (n + 1) i)
  have h_basis := vladimirov_basis_norm_le (n + 1) i
  have h_p := hB p hp
  calc ‖(vladimirov_phase_z_CLM (n + 1) p) (vladimirov_basis (n + 1) i)‖
      ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖vladimirov_basis (n + 1) i‖ := h_le
    _ ≤ B * 1 := by gcongr
    _ = B := mul_one B

lemma vladimirov_phase_basis_prod_bound (n : ℕ) (R : ℝ) (hR : 0 < R) (k : ℕ)
    (j : Fin k → Fin (n + 1) × Fin 4) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)) (B : ℝ)
    (hB : ∀ (i : Fin (n + 1) × Fin 4) p,
      p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR) →
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i) p‖ ≤ B) :
    ‖∏ m : Fin k, vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j m)) p‖ ≤ B ^ k := by
  rw [norm_prod]
  have h_prod : (∏ m : Fin k, ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j m)) p‖) ≤
      ∏ _m : Fin k, B := by
    refine Finset.prod_le_prod₀ (fun m _ => norm_nonneg _) (fun m _ => hB (j m) p hp)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h_prod
  exact h_prod

lemma vladimirov_multilinear_psi_pointwise_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4)
    (p : Fin (n + 1) → Fin 4 → ℝ) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ (i : Fin (n + 1) × Fin 4) p,
      p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR) →
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i) p‖ ≤ B) :
    ‖vladimirov_multilinear_psi (n + 1) R hR z k (fun m => vladimirov_basis (n + 1) (j m)) p‖ ≤
      B ^ k * Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) := by
  dsimp [vladimirov_multilinear_psi]
  rw [norm_mul]
  by_cases hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)
  · have h_prod := vladimirov_phase_basis_prod_bound n R hR k j p hp B hB
    have h_psi := vladimirov_psi_bound_on_support n R hR z p hp
    have hB_pow : 0 ≤ B ^ k := pow_nonneg hB_nonneg k
    have h_exp_nonneg : 0 ≤ Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) :=
      (Real.exp_pos _).le
    exact mul_le_mul h_prod h_psi (norm_nonneg _) hB_pow
  · have h_zero := vladimirov_psi_eq_zero_of_not_mem_support (n + 1) R hR z p hp
    rw [h_zero, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg hB_nonneg k) (Real.exp_pos _).le

lemma vladimirov_basis_expansion (n : ℕ) (w : Fin n → Fin 4 → ℂ) :
    w = ∑ i : Fin n × Fin 4, w i.1 i.2 • vladimirov_basis n i := by
  ext a mu
  simp only [vladimirov_basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_single :
      (∑ i : Fin n × Fin 4, w i.1 i.2 * if i.1 = a ∧ i.2 = mu then 1 else 0) = w a mu := by
    rw [Finset.sum_eq_single (a, mu)]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro (b, ν) _ hne
      have : ¬(b = a ∧ ν = mu) := fun h => hne (Prod.ext h.1 h.2)
      simp only [this, ↓reduceIte, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have h_eq : (∑ i : Fin n × Fin 4, w i.1 i.2 * if a = i.1 ∧ mu = i.2 then 1 else 0) =
              (∑ i : Fin n × Fin 4, w i.1 i.2 * if i.1 = a ∧ i.2 = mu then 1 else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (a = i.1 ∧ mu = i.2)
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
    · have : ¬(i.1 = a ∧ i.2 = mu) := fun h2 => h ⟨h2.1.symm, h2.2.symm⟩
      rw [ite_eq_right h, ite_eq_right this]
  rw [h_eq, h_single]

lemma vladimirov_phase_basis_expansion (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (w : Fin n → Fin 4 → ℂ) :
    vladimirov_phase_z_CLM n p w =
      ∑ i : Fin n × Fin 4, w i.1 i.2 * vladimirov_phase_z_CLM n p (vladimirov_basis n i) := by
  conv_lhs => rw [vladimirov_basis_expansion n w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

lemma vladimirov_phase_pow_expansion (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (w : Fin n → Fin 4 → ℂ) (k : ℕ) :
    (vladimirov_phase_z_CLM n p w) ^ k =
      ∑ j : Fin k → Fin n × Fin 4,
        (∏ m : Fin k, w (j m).1 (j m).2) *
        (∏ m : Fin k, vladimirov_phase_z_CLM n p (vladimirov_basis n (j m))) := by
  rw [vladimirov_phase_basis_expansion n p w]
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]

noncomputable def vladimirov_basis_coeff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (j : Fin k → Fin n × Fin 4) : ℂ :=
  ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
    T (vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m)))

noncomputable def vladimirov_taylor_multilinear (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => (Fin n → Fin 4 → ℂ)) ℂ :=
  ∑ j : Fin k → Fin n × Fin 4,
    vladimirov_basis_coeff n R hR z T k j • vladimirov_monomial_multilinear n k j

noncomputable def schwartz_eval (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] ℂ where
  toFun f := f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vladimirov_basis_sum_schwartz_eq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (w : Fin n → Fin 4 → ℂ) :
    (∑ j : Fin k → Fin n × Fin 4,
      (∏ m : Fin k, w (j m).1 (j m).2) •
        vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m))) =
      vladimirov_iter_psi_schwartz n R hR z w k := by
  ext p
  have h_eval := map_sum (schwartz_eval n p)
    (fun j : Fin k → Fin n × Fin 4 =>
      (∏ m : Fin k, w (j m).1 (j m).2) •
        vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m)))
    Finset.univ
  change (schwartz_eval n p) (∑ j, _) = _
  rw [h_eval]
  dsimp [schwartz_eval]
  have h_term : (∑ j : Fin k → Fin n × Fin 4,
      ((∏ m : Fin k, w (j m).1 (j m).2) •
        vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m))) p) =
      ∑ j : Fin k → Fin n × Fin 4,
        (∏ m : Fin k, w (j m).1 (j m).2) *
          ((∏ m : Fin k, vladimirov_phase_CLM n (vladimirov_basis n (j m)) p) *
            vladimirov_psi n R hR z p) := by
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [h_term]
  dsimp [vladimirov_iter_psi_schwartz, HasCompactSupport.toSchwartzMap, vladimirov_iter_psi]
  simp only [vladimirov_phase_clm_eq_phase_z_clm]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  exact (vladimirov_phase_pow_expansion n p w k).symm

lemma vladimirov_taylor_multilinear_diag (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (w : Fin n → Fin 4 → ℂ) :
    vladimirov_taylor_multilinear n R hR z T k (fun _ => w) =
      vladimirov_taylor_coeff n R hR z T k w := by
  dsimp [vladimirov_taylor_multilinear, vladimirov_basis_coeff, vladimirov_taylor_coeff]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    vladimirov_monomial_multilinear_diag]
  have h_pull : (∑ j : Fin k → Fin n × Fin 4,
      ((k.factorial : ℂ)⁻¹ *
        T (vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m)))) *
        ∏ m : Fin k, w (j m).1 (j m).2) =
      (k.factorial : ℂ)⁻¹ *
        ∑ j : Fin k → Fin n × Fin 4,
          (∏ m : Fin k, w (j m).1 (j m).2) *
            T (vladimirov_multilinear_psi_schwartz n R hR z k
              (fun m => vladimirov_basis n (j m))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h_pull]
  congr 1
  have h_map : (∑ j : Fin k → Fin n × Fin 4,
      (∏ m : Fin k, w (j m).1 (j m).2) *
        T (vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m)))) =
      T (∑ j : Fin k → Fin n × Fin 4,
        (∏ m : Fin k, w (j m).1 (j m).2) •
          vladimirov_multilinear_psi_schwartz n R hR z k (fun m => vladimirov_basis n (j m))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [h_map, vladimirov_basis_sum_schwartz_eq]

lemma vladimirov_taylor_multilinear_norm_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) :
    ‖vladimirov_taylor_multilinear n R hR z T k‖ ≤
      ∑ j : Fin k → Fin n × Fin 4, ‖vladimirov_basis_coeff n R hR z T k j‖ := by
  dsimp [vladimirov_taylor_multilinear]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  have h_le := vladimirov_monomial_multilinear_norm_le n k j
  exact mul_le_of_le_one_right (norm_nonneg _) h_le

lemma vladimirov_basis_coeff_norm (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (j : Fin k → Fin n × Fin 4) :
    ‖vladimirov_basis_coeff n R hR z T k j‖ =
      (k.factorial : ℝ)⁻¹ *
        ‖T (vladimirov_multilinear_psi_schwartz n R hR z k
          (fun m => vladimirov_basis n (j m)))‖ := by
  dsimp [vladimirov_basis_coeff]
  rw [norm_mul, norm_inv, norm_natCast]

noncomputable def vladimirov_formal_series (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    FormalMultilinearSeries ℂ (Fin n → Fin 4 → ℂ) ℂ :=
  fun k => vladimirov_taylor_multilinear n R hR z T k

lemma vladimirov_formal_series_apply (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (w : Fin n → Fin 4 → ℂ) :
    (vladimirov_formal_series n R hR z T) k (fun _ => w) =
      vladimirov_taylor_coeff n R hR z T k w :=
  vladimirov_taylor_multilinear_diag n R hR z T k w

lemma vladimirov_multilinear_psi_schwartz_single_bound_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (l : ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4),
      (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ (l, 0))
        (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
          (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_basis_support_bound_all n R hR
  let C := (2 * R) ^ l * Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R))
  use C, B
  refine ⟨by positivity, hB_nonneg, ?_⟩
  intro k j
  change (SchwartzMap.seminorm ℝ l 0)
    (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
      (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * B ^ k
  refine SchwartzMap.seminorm_le_bound ℝ l 0 _ (by positivity) ?_
  intro p
  rw [norm_iteratedFDeriv_zero]
  change ‖p‖ ^ l *
    ‖vladimirov_multilinear_psi (n + 1) R hR z k (fun m => vladimirov_basis (n + 1) (j m)) p‖ ≤
    C * B ^ k
  by_cases hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)
  · have h_norm_p := vladimirov_support_norm_lt n R hR p hp
    have h_pl : ‖p‖ ^ l ≤ (2 * R) ^ l := by gcongr
    have h_psi := vladimirov_multilinear_psi_pointwise_bound n R hR z k j p B hB_nonneg hB
    calc ‖p‖ ^ l *
          ‖vladimirov_multilinear_psi (n + 1) R hR z k
            (fun m => vladimirov_basis (n + 1) (j m)) p‖
        ≤ (2 * R) ^ l * (B ^ k * Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R))) := by gcongr
      _ = C * B ^ k := by ring
  · have h_zero := vladimirov_psi_eq_zero_of_not_mem_support (n + 1) R hR z p hp
    have h_multi_zero :
        vladimirov_multilinear_psi (n + 1) R hR z k
          (fun m => vladimirov_basis (n + 1) (j m)) p = 0 := by
      dsimp [vladimirov_multilinear_psi]
      rw [h_zero, mul_zero]
    rw [h_multi_zero, norm_zero, mul_zero]
    positivity

lemma factorial_inv_mul_self (i : ℕ) (hi : 1 ≤ i) :
    (i.factorial : ℝ)⁻¹ * (i : ℝ) = ((i - 1).factorial : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [_root_.mul_inv_rev]
  calc (k.factorial : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)
      = (k.factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = (k.factorial : ℝ)⁻¹ * 1 := by rw [inv_mul_cancel₀ h_ne]
    _ = (k.factorial : ℝ)⁻¹ := mul_one _
    _ = ((k + 1 - 1).factorial : ℝ)⁻¹ := rfl

lemma taylor_sum_bound (m : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (B0 B1 : ℝ)
    (_hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    (∑ i ∈ Finset.range (m + 1),
      (i.factorial : ℝ)⁻¹ * (B0 * a i + (i : ℝ) * B1 * (if 1 ≤ i then a (i - 1) else 0))) ≤
      (B0 + B1) * (∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i) := by
  have h_split : ∀ i,
      (i.factorial : ℝ)⁻¹ * (B0 * a i + (i : ℝ) * B1 * (if 1 ≤ i then a (i - 1) else 0)) =
        B0 * ((i.factorial : ℝ)⁻¹ * a i) +
        B1 * ((i.factorial : ℝ)⁻¹ * (i : ℝ) * (if 1 ≤ i then a (i - 1) else 0)) := by
    intro i; ring
  simp_rw [h_split]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h_term2 :
      (∑ i ∈ Finset.range (m + 1),
        (i.factorial : ℝ)⁻¹ * (i : ℝ) * (if 1 ≤ i then a (i - 1) else 0)) ≤
      ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i := by
    cases m with
    | zero =>
      simpa using ha 0
    | succ m' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have h_step : ∀ j ∈ Finset.range (m' + 1),
          ((j + 1).factorial : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ) *
            (if 1 ≤ j + 1 then a (j + 1 - 1) else 0) =
          (j.factorial : ℝ)⁻¹ * a j := by
        intro j _
        have h1 : 1 ≤ j + 1 := by omega
        rw [ite_eq_left h1]
        have h_sub : j + 1 - 1 = j := rfl
        rw [h_sub]
        have h_fac := factorial_inv_mul_self (j + 1) h1
        have h_sub' : (j + 1 - 1) = j := rfl
        rw [h_sub'] at h_fac
        calc ((j + 1).factorial : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ) * a j
            = (((j + 1).factorial : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)) * a j := by ring
          _ = (j.factorial : ℝ)⁻¹ * a j := by rw [h_fac]
      rw [Finset.sum_congr rfl h_step]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (m' + 1)))
        (fun i _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ha i))
  calc B0 * (∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i) +
        B1 * (∑ i ∈ Finset.range (m + 1),
          (i.factorial : ℝ)⁻¹ * (i : ℝ) * (if 1 ≤ i then a (i - 1) else 0))
      ≤ B0 * (∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i) +
        B1 * (∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i) := by gcongr
    _ = (B0 + B1) * (∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * a i) := by ring

lemma fderiv_clm_eq_const {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) :
    fderiv ℝ L = fun _ => L := by
  funext x
  exact ContinuousLinearMap.fderiv L

lemma iteratedFDeriv_const_succ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (c : G) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ (m + 1) (fun _ => c) x = 0 := by
  rw [iteratedFDeriv_succ_const m c]
  rfl

lemma norm_iteratedFDeriv_clm_succ_succ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (x : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ (m + 2) L x‖ = 0 := by
  have h_norm : ‖iteratedFDeriv ℝ (m + 2) L x‖ = ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ L) x‖ := by
    rw [show m + 2 = (m + 1) + 1 from rfl]
    exact norm_iteratedFDeriv_fderiv.symm
  rw [fderiv_clm_eq_const, iteratedFDeriv_const_succ, norm_zero] at h_norm
  exact h_norm

lemma iteratedFDeriv_clm_ge_two {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (x : E) (i : ℕ) (hi : 2 ≤ i) :
    iteratedFDeriv ℝ i L x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h : ‖iteratedFDeriv ℝ (m + 2) L x‖ = 0 := norm_iteratedFDeriv_clm_succ_succ L x m
  have h_eq : 2 + m = m + 2 := add_comm 2 m
  rw [h_eq]
  exact norm_eq_zero.mp h

lemma norm_iteratedFDeriv_clm_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (g : E → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => L y * g y) p‖ ≤
      ‖L p‖ * ‖iteratedFDeriv ℝ m g p‖ +
        (m : ℝ) * ‖L‖ * (if 1 ≤ m then ‖iteratedFDeriv ℝ (m - 1) g p‖ else 0) := by
  cases m with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, add_zero]
    exact norm_mul_le (L p) (g p)
  | succ m' =>
    rw [ite_eq_left (by omega)]
    have h_sub : m' + 1 - 1 = m' := rfl
    rw [h_sub]
    have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ⇑L) (g := g)
      (n := m' + 1) (N := (⊤ : ℕ∞))
      L.contDiff hg p (WithTop.coe_le_coe.mpr le_top)
    refine h_le.trans ?_
    rw [Finset.sum_range_succ']
    have h0 : ((m' + 1).choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 L p‖ *
          ‖iteratedFDeriv ℝ (m' + 1 - 0) g p‖ =
        ‖L p‖ * ‖iteratedFDeriv ℝ (m' + 1) g p‖ := by
      rw [Nat.sub_zero]
      simp only [Nat.choose_zero_right, Nat.cast_one, norm_iteratedFDeriv_zero, one_mul]
    rw [h0]
    rw [Finset.sum_range_succ']
    have h1 : ((m' + 1).choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 L p‖ *
          ‖iteratedFDeriv ℝ (m' + 1 - 1) g p‖ =
        ((m' + 1 : ℕ) : ℝ) * ‖L‖ * ‖iteratedFDeriv ℝ m' g p‖ := by
      rw [Nat.choose_one_right, norm_iteratedFDeriv_one]
      have : fderiv ℝ L p = L := ContinuousLinearMap.fderiv L
      rw [this]
      have h_sub' : m' + 1 - 1 = m' := rfl
      rw [h_sub']
    rw [h1]
    have h_tail : ∀ i ∈ Finset.range m',
        ((m' + 1).choose (i + 1 + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1 + 1) L p‖ *
          ‖iteratedFDeriv ℝ (m' + 1 - (i + 1 + 1)) g p‖ = 0 := by
      intro i _
      have hi2 : 2 ≤ i + 1 + 1 := by omega
      have hz := iteratedFDeriv_clm_ge_two L p (i + 1 + 1) hi2
      rw [hz, norm_zero, mul_zero, zero_mul]
    have h_sum_zero : (∑ i ∈ Finset.range m', ((m' + 1).choose (i + 1 + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1 + 1) L p‖ * ‖iteratedFDeriv ℝ (m' + 1 - (i + 1 + 1)) g p‖) = 0 :=
      Finset.sum_eq_zero h_tail
    rw [h_sum_zero, zero_add, add_comm]

noncomputable def vladimirov_taylor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : E → ℂ) (p : E) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i f p‖

lemma vladimirov_taylor_norm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : E → ℂ) (p : E) :
    0 ≤ vladimirov_taylor_norm m f p := by
  refine Finset.sum_nonneg (fun i _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))

lemma norm_iteratedFDeriv_le_factorial_mul_taylor_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (f : E → ℂ) (p : E) :
    ‖iteratedFDeriv ℝ m f p‖ ≤ (m.factorial : ℝ) * vladimirov_taylor_norm m f p := by
  have h_in : m ∈ Finset.range (m + 1) := Finset.self_mem_range_succ m
  have h_term : (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m f p‖ ≤ vladimirov_taylor_norm m f p := by
    dsimp [vladimirov_taylor_norm]
    exact Finset.single_le_sum (f := fun i => (i.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i f p‖)
      (fun i _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) h_in
  have h_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  calc ‖iteratedFDeriv ℝ m f p‖
      = (m.factorial : ℝ) * ((m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m f p‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ h_pos.ne', one_mul]
    _ ≤ (m.factorial : ℝ) * vladimirov_taylor_norm m f p :=
        mul_le_mul_of_nonneg_left h_term (by positivity)

lemma vladimirov_taylor_norm_clm_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (L : E →L[ℝ] ℂ) (g : E → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (p : E) (B0 B1 : ℝ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hLp : ‖L p‖ ≤ B0) (hL : ‖L‖ ≤ B1) :
    vladimirov_taylor_norm m (fun y => L y * g y) p ≤
      (B0 + B1) * vladimirov_taylor_norm m g p := by
  have h_term : ∀ i ∈ Finset.range (m + 1),
      (i.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i (fun y => L y * g y) p‖ ≤
      (i.factorial : ℝ)⁻¹ * (B0 * ‖iteratedFDeriv ℝ i g p‖ +
        (i : ℝ) * B1 * (if 1 ≤ i then ‖iteratedFDeriv ℝ (i - 1) g p‖ else 0)) := by
    intro i _
    have h_le := norm_iteratedFDeriv_clm_mul_le L g hg p i
    have h_B0 : ‖L p‖ * ‖iteratedFDeriv ℝ i g p‖ ≤ B0 * ‖iteratedFDeriv ℝ i g p‖ := by gcongr
    have h_B1 : (i : ℝ) * ‖L‖ * (if 1 ≤ i then ‖iteratedFDeriv ℝ (i - 1) g p‖ else 0) ≤
        (i : ℝ) * B1 * (if 1 ≤ i then ‖iteratedFDeriv ℝ (i - 1) g p‖ else 0) := by gcongr
    have h_add := add_le_add h_B0 h_B1
    exact mul_le_mul_of_nonneg_left (h_le.trans h_add) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h_sum := Finset.sum_le_sum h_term
  have h_bound := taylor_sum_bound m (fun i => ‖iteratedFDeriv ℝ i g p‖)
    (fun i => norm_nonneg _) B0 B1 hB0 hB1
  exact h_sum.trans h_bound

lemma vladimirov_multilinear_psi_taylor_norm_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ) (B B_op : ℝ) (hB_nonneg : 0 ≤ B) (hB_op_nonneg : 0 ≤ B_op)
    (hB : ∀ (i : Fin (n + 1) × Fin 4) p,
      p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR) →
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i) p‖ ≤ B)
    (hB_op : ∀ i : Fin (n + 1) × Fin 4,
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i)‖ ≤ B_op)
    (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4)
    (p : Fin (n + 1) → Fin 4 → ℝ) (hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)) :
    vladimirov_taylor_norm m
      (vladimirov_multilinear_psi (n + 1) R hR z k (fun m => vladimirov_basis (n + 1) (j m))) p ≤
      (B + B_op) ^ k * vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have h_zero :
        vladimirov_multilinear_psi (n + 1) R hR z 0 (fun m => vladimirov_basis (n + 1) (j m)) =
        vladimirov_psi (n + 1) R hR z := by
      ext y
      exact vladimirov_multilinear_psi_zero (n + 1) R hR z
        (fun m => vladimirov_basis (n + 1) (j m)) y
    rw [h_zero]
  | succ k' ih =>
    rw [pow_succ]
    have h_succ := vladimirov_multilinear_psi_succ (n + 1) R hR z k'
      (fun m => vladimirov_basis (n + 1) (j m))
    have h_fun :
        (vladimirov_multilinear_psi (n + 1) R hR z (k' + 1)
          (fun m => vladimirov_basis (n + 1) (j m))) =
        fun y => (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) y) *
          (vladimirov_multilinear_psi (n + 1) R hR z k'
            (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))) y) := by
      ext y
      exact h_succ y
    rw [h_fun]
    have hg_diff : ContDiff ℝ (⊤ : ℕ∞)
      (vladimirov_multilinear_psi (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))) :=
      vladimirov_multilinear_psi_contDiff (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))
    have h_step := vladimirov_taylor_norm_clm_mul_le m
      (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)))
      (vladimirov_multilinear_psi (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))))
      hg_diff p B B_op hB_nonneg hB_op_nonneg (hB (j 0) p hp) (hB_op (j 0))
    have h_rec := ih (fun m => j (Fin.succ m))
    calc vladimirov_taylor_norm m
          (fun y => (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) y) *
            (vladimirov_multilinear_psi (n + 1) R hR z k'
              (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))) y)) p
        ≤ (B + B_op) * vladimirov_taylor_norm m
            (vladimirov_multilinear_psi (n + 1) R hR z k'
              (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))) p := h_step
      _ ≤ (B + B_op) *
          ((B + B_op) ^ k' * vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p) := by
        exact mul_le_mul_of_nonneg_left h_rec (by positivity)
      _ = (B + B_op) ^ (k' + 1) *
          vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p := by ring

lemma vladimirov_multilinear_psi_taylor_norm_ball_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ) (B_op : ℝ) (hB_op_nonneg : 0 ≤ B_op)
    (hB_op : ∀ i : Fin (n + 1) × Fin 4,
      ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i)‖ ≤ B_op)
    (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4)
    (p : Fin (n + 1) → Fin 4 → ℝ) (hp : ‖p‖ ≤ 2 * R) :
    vladimirov_taylor_norm m
      (vladimirov_multilinear_psi (n + 1) R hR z k (fun m => vladimirov_basis (n + 1) (j m))) p ≤
      (B_op * (2 * R) + B_op) ^ k * vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have h_zero :
        vladimirov_multilinear_psi (n + 1) R hR z 0 (fun m => vladimirov_basis (n + 1) (j m)) =
        vladimirov_psi (n + 1) R hR z := by
      ext y
      exact vladimirov_multilinear_psi_zero (n + 1) R hR z
        (fun m => vladimirov_basis (n + 1) (j m)) y
    rw [h_zero]
  | succ k' ih =>
    rw [pow_succ]
    have h_succ := vladimirov_multilinear_psi_succ (n + 1) R hR z k'
      (fun m => vladimirov_basis (n + 1) (j m))
    have h_fun :
        (vladimirov_multilinear_psi (n + 1) R hR z (k' + 1)
          (fun m => vladimirov_basis (n + 1) (j m))) =
        fun y => (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) y) *
          (vladimirov_multilinear_psi (n + 1) R hR z k'
            (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))) y) := by
      ext y
      exact h_succ y
    rw [h_fun]
    have hg_diff : ContDiff ℝ (⊤ : ℕ∞)
      (vladimirov_multilinear_psi (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))) :=
      vladimirov_multilinear_psi_contDiff (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))
    have h_Lp : ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) p‖ ≤
        B_op * (2 * R) := by
      have h1 := (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0))).le_opNorm p
      have h2 := hB_op (j 0)
      have hR_nonneg : 0 ≤ 2 * R := by linarith
      calc ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) p‖
          ≤ ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0))‖ * ‖p‖ := h1
        _ ≤ B_op * (2 * R) := by gcongr
    have hB0_nonneg : 0 ≤ B_op * (2 * R) := mul_nonneg hB_op_nonneg (by linarith)
    have h_step := vladimirov_taylor_norm_clm_mul_le m
      (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)))
      (vladimirov_multilinear_psi (n + 1) R hR z k'
        (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))))
      hg_diff p (B_op * (2 * R)) B_op hB0_nonneg hB_op_nonneg h_Lp (hB_op (j 0))
    have h_rec := ih (fun m => j (Fin.succ m))
    calc vladimirov_taylor_norm m
          (fun y => (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) (j 0)) y) *
            (vladimirov_multilinear_psi (n + 1) R hR z k'
              (fun m => vladimirov_basis (n + 1) (j (Fin.succ m))) y)) p
        ≤ (B_op * (2 * R) + B_op) * vladimirov_taylor_norm m
            (vladimirov_multilinear_psi (n + 1) R hR z k'
              (fun m => vladimirov_basis (n + 1) (j (Fin.succ m)))) p := h_step
      _ ≤ (B_op * (2 * R) + B_op) *
          ((B_op * (2 * R) + B_op) ^ k' *
            vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p) := by
        exact mul_le_mul_of_nonneg_left h_rec (by positivity)
      _ = (B_op * (2 * R) + B_op) ^ (k' + 1) *
          vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p := by ring

lemma vladimirov_multilinear_psi_schwartz_finset_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (s : Finset (ℕ × ℕ))
    (h_single : ∀ lm ∈ s, ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4),
        (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ lm)
          (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
            (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4),
      (s.sup (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ))
        (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
          (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k := by
  induction s using Finset.induction_on with
  | empty =>
    use 0, 0
    refine ⟨le_rfl, le_rfl, ?_⟩
    intro k j
    rw [Finset.sup_empty, Seminorm.bot_eq_zero]
    simp only [_root_.zero_apply, zero_mul, le_refl]
  | @insert a s' ha ih =>
    have h_single_a := h_single a (Finset.mem_insert_self a s')
    have h_single_s : ∀ lm ∈ s', _ := fun lm hlm => h_single lm (Finset.mem_insert_of_mem hlm)
    obtain ⟨Ca, Ma, hCa_nonneg, hMa_nonneg, h_a⟩ := h_single_a
    obtain ⟨Cs, Ms, hCs_nonneg, hMs_nonneg, h_s⟩ := ih h_single_s
    let C := max Ca Cs
    let M := max Ma Ms
    have hC_nonneg : 0 ≤ C := le_max_of_le_left hCa_nonneg
    have hM_nonneg : 0 ≤ M := le_max_of_le_left hMa_nonneg
    use C, M
    refine ⟨hC_nonneg, hM_nonneg, ?_⟩
    intro k j
    rw [Finset.sup_insert, Seminorm.sup_apply]
    have ha_le : Ca * Ma ^ k ≤ C * M ^ k := by
      gcongr
      · exact le_max_left Ca Cs
      · exact le_max_left Ma Ms
    have hs_le : Cs * Ms ^ k ≤ C * M ^ k := by
      gcongr
      · exact le_max_right Ca Cs
      · exact le_max_right Ma Ms
    exact max_le ((h_a k j).trans ha_le) ((h_s k j).trans hs_le)

lemma vladimirov_multilinear_psi_support_subset (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    Function.support (vladimirov_multilinear_psi n R hR z k h) ⊆
      Function.support (vladimirovCutoffBump n R hR) := by
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h_bump
  apply hp
  dsimp [vladimirov_multilinear_psi, vladimirov_psi]
  rw [h_bump, Complex.ofReal_zero, zero_mul, mul_zero]

lemma vladimirov_multilinear_psi_tsupport_subset (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    tsupport (vladimirov_multilinear_psi n R hR z k h) ⊆ Metric.closedBall 0 (2 * R) := by
  have h_sub := vladimirov_multilinear_psi_support_subset n R hR z k h
  have h_clos := closure_mono h_sub
  have h_tsupp : tsupport (vladimirovCutoffBump n R hR) = Metric.closedBall 0 (2 * R) :=
    (vladimirovCutoffBump n R hR).tsupport_eq
  exact h_clos.trans (le_of_eq h_tsupp)

lemma vladimirov_multilinear_psi_iteratedFDeriv_eq_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) (m : ℕ)
    (p : Fin n → Fin 4 → ℝ) (hp : 2 * R < ‖p‖) :
    iteratedFDeriv ℝ m (vladimirov_multilinear_psi n R hR z k h) p = 0 := by
  have h_supp : Function.support (iteratedFDeriv ℝ m (vladimirov_multilinear_psi n R hR z k h)) ⊆
      Metric.closedBall 0 (2 * R) :=
    (support_iteratedFDeriv_subset m).trans
      (vladimirov_multilinear_psi_tsupport_subset n R hR z k h)
  by_contra h_ne
  have h_in : p ∈ Function.support (iteratedFDeriv ℝ m (vladimirov_multilinear_psi n R hR z k h)) :=
    Function.mem_support.mpr h_ne
  have h_ball : p ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) (2 * R) := h_supp h_in
  rw [Metric.mem_closedBall, dist_zero_right] at h_ball
  linarith

lemma vladimirov_taylor_norm_psi_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ) (p : Fin (n + 1) → Fin 4 → ℝ) :
    vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p ≤
      ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ *
        (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ (0, i))
          (vladimirov_psi_schwartz (n + 1) R hR z) := by
  dsimp [vladimirov_taylor_norm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h_le := (vladimirov_psi_schwartz (n + 1) R hR z).le_seminorm (𝕜 := ℝ) 0 i p
  rw [pow_zero, one_mul] at h_le
  exact mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma vladimirov_multilinear_psi_schwartz_seminorm_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (l m : ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4),
      (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ (l, m))
        (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
          (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k := by
  let B_op : ℝ := ∑ i : Fin (n + 1) × Fin 4,
    ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i)‖
  have hB_op_nonneg : 0 ≤ B_op := by
    dsimp [B_op]
    exact Finset.sum_nonneg (fun (x : Fin (n + 1) × Fin 4) _ =>
      norm_nonneg (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) x)))
  have hB_op : ∀ i, ‖vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) i)‖ ≤ B_op := by
    intro i
    dsimp [B_op]
    exact Finset.single_le_sum (fun (x : Fin (n + 1) × Fin 4) _ =>
      norm_nonneg (vladimirov_phase_CLM (n + 1) (vladimirov_basis (n + 1) x))) (Finset.mem_univ i)
  let M := B_op * (2 * R) + B_op
  have hM_nonneg : 0 ≤ M := add_nonneg (mul_nonneg hB_op_nonneg (by linarith)) hB_op_nonneg
  let C_psi := ∑ i ∈ Finset.range (m + 1), (i.factorial : ℝ)⁻¹ *
    (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ (0, i))
      (vladimirov_psi_schwartz (n + 1) R hR z)
  have hC_psi_nonneg : 0 ≤ C_psi := by
    dsimp [C_psi]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (apply_nonneg _ _))
  let C := (2 * R) ^ l * (m.factorial : ℝ) * C_psi
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hC_psi_nonneg
  use C, M
  refine ⟨hC_nonneg, hM_nonneg, ?_⟩
  intro k j
  change (SchwartzMap.seminorm ℝ l m)
    (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
      (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k
  refine SchwartzMap.seminorm_le_bound ℝ l m _ (by positivity) ?_
  intro p
  have h_fun_eq :
      ⇑(vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
        (fun m => vladimirov_basis (n + 1) (j m))) =
      vladimirov_multilinear_psi (n + 1) R hR z k
        (fun m => vladimirov_basis (n + 1) (j m)) := rfl
  rw [h_fun_eq]
  by_cases hp : ‖p‖ ≤ 2 * R
  · have h_pl : ‖p‖ ^ l ≤ (2 * R) ^ l := by gcongr
    have h_deriv := norm_iteratedFDeriv_le_factorial_mul_taylor_norm m
      (vladimirov_multilinear_psi (n + 1) R hR z k (fun m => vladimirov_basis (n + 1) (j m))) p
    have h_taylor := vladimirov_multilinear_psi_taylor_norm_ball_le n R hR z m
      B_op hB_op_nonneg hB_op k j p hp
    have h_psi := vladimirov_taylor_norm_psi_le n R hR z m p
    calc ‖p‖ ^ l *
          ‖iteratedFDeriv ℝ m (vladimirov_multilinear_psi (n + 1) R hR z k
            (fun m => vladimirov_basis (n + 1) (j m))) p‖
        ≤ (2 * R) ^ l * ((m.factorial : ℝ) *
            vladimirov_taylor_norm m (vladimirov_multilinear_psi (n + 1) R hR z k
              (fun m => vladimirov_basis (n + 1) (j m))) p) := by gcongr
      _ ≤ (2 * R) ^ l * ((m.factorial : ℝ) *
            (M ^ k * vladimirov_taylor_norm m (vladimirov_psi (n + 1) R hR z) p)) := by gcongr
      _ ≤ (2 * R) ^ l * ((m.factorial : ℝ) * (M ^ k * C_psi)) := by gcongr
      _ = C * M ^ k := by ring
  · have hp_lt : 2 * R < ‖p‖ := not_le.mp hp
    have h_zero := vladimirov_multilinear_psi_iteratedFDeriv_eq_zero (n + 1) R hR z k
      (fun m => vladimirov_basis (n + 1) (j m)) m p hp_lt
    rw [h_zero, norm_zero, mul_zero]
    positivity

lemma vladimirov_multilinear_psi_schwartz_T_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (k : ℕ) (j : Fin k → Fin n × Fin 4),
      ‖T (vladimirov_multilinear_psi_schwartz n R hR z k
        (fun m => vladimirov_basis n (j m)))‖ ≤ C * M ^ k := by
  cases n with
  | zero =>
    let j0 : Fin 0 → Fin 0 × Fin 4 := Fin.elim0
    use ‖T (vladimirov_multilinear_psi_schwartz 0 R hR z 0 (fun m => vladimirov_basis 0 (j0 m)))‖, 0
    refine ⟨norm_nonneg _, le_rfl, ?_⟩
    intro k j
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      have : j = j0 := Subsingleton.elim _ _
      subst this
      exact le_rfl
    | succ k' =>
      exact False.elim (Fin.elim0 (j 0).1)
  | succ n =>
    obtain ⟨s, CT, hCT_pos, hT_bound⟩ := schwartz_clm_bound (n + 1) T
    have h_single_bound : ∀ lm ∈ s, ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
        ∀ (k : ℕ) (j : Fin k → Fin (n + 1) × Fin 4),
          (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ lm)
            (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
              (fun m => vladimirov_basis (n + 1) (j m))) ≤ C * M ^ k := by
      intro lm _
      exact vladimirov_multilinear_psi_schwartz_seminorm_bound n R hR z lm.1 lm.2
    obtain ⟨Cs, M, hCs_nonneg, hM_nonneg, h_sup_le⟩ :=
      vladimirov_multilinear_psi_schwartz_finset_bound n R hR z s h_single_bound
    use CT * Cs, M
    refine ⟨by positivity, hM_nonneg, ?_⟩
    intro k j
    have hT := hT_bound
      (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
        (fun m => vladimirov_basis (n + 1) (j m)))
    have h_sup := h_sup_le k j
    calc ‖T (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
          (fun m => vladimirov_basis (n + 1) (j m)))‖
        ≤ CT * (s.sup (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ))
            (vladimirov_multilinear_psi_schwartz (n + 1) R hR z k
              (fun m => vladimirov_basis (n + 1) (j m))) := hT
      _ ≤ CT * (Cs * M ^ k) := mul_le_mul_of_nonneg_left h_sup hCT_pos.le
      _ = (CT * Cs) * M ^ k := by ring

lemma vladimirov_formal_series_radius_pos (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    0 < (vladimirov_formal_series n R hR z T).radius := by
  let p := vladimirov_formal_series n R hR z T
  obtain ⟨C_bound, M, hC_nonneg, hM_nonneg, hM⟩ :=
    vladimirov_multilinear_psi_schwartz_T_bound n R hR z T
  let A : ℝ := (Fintype.card (Fin n × Fin 4) : ℝ) * M
  have h_bound : ∃ C : ℝ, ∀ k : ℕ, ‖p k‖ * (1 : ℝ) ^ k ≤ C := by
    use C_bound * Real.exp (max A 0)
    intro k
    rw [one_pow, mul_one]
    have h_le := vladimirov_taylor_multilinear_norm_le n R hR z T k
    refine h_le.trans ?_
    have h_term : ∀ j : Fin k → Fin n × Fin 4,
        ‖vladimirov_basis_coeff n R hR z T k j‖ ≤ C_bound * ((k.factorial : ℝ)⁻¹ * M ^ k) := by
      intro j
      rw [vladimirov_basis_coeff_norm]
      have hMj := hM k j
      calc (k.factorial : ℝ)⁻¹ *
            ‖T (vladimirov_multilinear_psi_schwartz n R hR z k
              (fun m => vladimirov_basis n (j m)))‖
          ≤ (k.factorial : ℝ)⁻¹ * (C_bound * M ^ k) :=
            mul_le_mul_of_nonneg_left hMj (by positivity)
        _ = C_bound * ((k.factorial : ℝ)⁻¹ * M ^ k) := by ring
    have h_sum_le : (∑ j : Fin k → Fin n × Fin 4, ‖vladimirov_basis_coeff n R hR z T k j‖) ≤
        ∑ j : Fin k → Fin n × Fin 4, C_bound * ((k.factorial : ℝ)⁻¹ * M ^ k) :=
      Finset.sum_le_sum fun j _ => h_term j
    refine h_sum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin]
    have h_card :
        ((Fintype.card (Fin n × Fin 4) ^ k : ℕ) : ℝ) = (Fintype.card (Fin n × Fin 4) : ℝ) ^ k := by
      push_cast; rfl
    rw [h_card]
    have h_reorder :
        (Fintype.card (Fin n × Fin 4) : ℝ) ^ k * (C_bound * ((k.factorial : ℝ)⁻¹ * M ^ k)) =
        C_bound * (((Fintype.card (Fin n × Fin 4) : ℝ) * M) ^ k / (k.factorial : ℝ)) := by
      rw [mul_pow]
      ring
    rw [h_reorder]
    change C_bound * (A ^ k / (k.factorial : ℝ)) ≤ C_bound * Real.exp (max A 0)
    have hA_le : A ^ k / (k.factorial : ℝ) ≤ (max A 0) ^ k / (k.factorial : ℝ) := by
      gcongr
      exact le_max_left A 0
    have h_nonneg : 0 ≤ max A 0 := le_max_right A 0
    have h_in : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
    have h_term_le_sum : max A 0 ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), max A 0 ^ i / (i.factorial : ℝ) := by
      refine Finset.single_le_sum (f := fun i => max A 0 ^ i / (i.factorial : ℝ)) ?_ h_in
      intro i _
      exact div_nonneg (pow_nonneg h_nonneg i) (Nat.cast_nonneg _)
    have h_exp := Real.sum_le_exp_of_nonneg h_nonneg (k + 1)
    have h_tot : A ^ k / (k.factorial : ℝ) ≤ Real.exp (max A 0) :=
      hA_le.trans (h_term_le_sum.trans h_exp)
    exact mul_le_mul_of_nonneg_left h_tot hC_nonneg
  obtain ⟨C, hC⟩ := h_bound
  have h_le : (1 : ENNReal) ≤ p.radius := by
    have h_le' := FormalMultilinearSeries.le_radius_of_bound (p := p) C (r := (1 : NNReal)) (by
      intro k
      simpa using hC k)
    exact h_le'
  exact lt_of_lt_of_le one_pos h_le

lemma vladimirov_slice_differentiable (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    Differentiable ℂ (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) := by
  apply slice_differentiable_schwartz_family n R hR z y T
  intro w
  exact differentiable_schwartz_family_ge_two n hn R hR w T

lemma vladimirov_slice_hasFPowerSeriesOnBall (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    HasFPowerSeriesOnBall (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
      (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
        (0 : ℂ) (1 : ℝ))
      0 ⊤ := by
  have hd := vladimirov_slice_differentiable n hn R hR z y T
  exact hd.hasFPowerSeriesOnBall (0 : ℂ) (R := (1 : NNReal)) zero_lt_one

lemma vladimirov_slice_eval_eq_sum (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    T (vladimirov_psi_schwartz n R hR (z + y)) =
      (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
        (0 : ℂ) (1 : ℝ)).sum 1 := by
  have hP := vladimirov_slice_hasFPowerSeriesOnBall n hn R hR z y T
  have h1 : (1 : ℂ) ∈ Metric.eball (0 : ℂ) ⊤ := by
    rw [Metric.eball_top]
    trivial
  have h_sum := hP.sum h1
  change (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) (0 + 1) = _ at h_sum
  rw [zero_add] at h_sum
  dsimp only at h_sum
  rw [one_smul] at h_sum
  exact h_sum

lemma cauchyPowerSeries_one_eq_iteratedDeriv
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) (k : ℕ) :
    (cauchyPowerSeries g 0 1 k (fun _ => 1)) =
      ((k.factorial : ℝ) : ℂ)⁻¹ * iteratedDeriv k g 0 := by
  have hP : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 1) 0 ⊤ :=
    hg.hasFPowerSeriesOnBall 0 (R := (1 : NNReal)) zero_lt_one
  have h_fact := hP.factorial_smul 1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at h_fact
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h_fact
  have h_ne : ((k.factorial : ℝ) : ℂ) ≠ 0 := by
    push_cast
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h_fact2 : (k.factorial : ℂ)⁻¹ • ((k.factorial : ℂ) • cauchyPowerSeries g 0 1 k (fun _ ↦ 1)) =
      (k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0 := by
    rw [h_fact]
  rw [inv_smul_smul₀ (by exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h_fact2
  rw [smul_eq_mul] at h_fact2
  push_cast
  exact h_fact2

lemma vladimirov_iter_psi_schwartz_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) :
    vladimirov_iter_psi_schwartz n R hR z y 0 = vladimirov_psi_schwartz n R hR z := by
  ext p
  dsimp [vladimirov_iter_psi_schwartz, HasCompactSupport.toSchwartzMap,
    vladimirov_psi_schwartz, vladimirov_iter_psi]
  simp only [pow_zero, one_mul]

lemma vladimirov_iter_psi_schwartz_one (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) :
    vladimirov_iter_psi_schwartz n R hR z y 1 = vladimirov_deriv_psi_schwartz n R hR z y := by
  ext p
  dsimp [vladimirov_iter_psi_schwartz, HasCompactSupport.toSchwartzMap, vladimirov_iter_psi]
  simp only [pow_one]
  rfl

lemma vladimirov_phase_clm_pow_temperate (n : ℕ) (y : Fin n → Fin 4 → ℂ) (m : ℕ) :
    Function.HasTemperateGrowth
      (fun p : Fin n → Fin 4 → ℝ => (vladimirov_phase_CLM n y p) ^ m) := by
  have h1 : Function.HasTemperateGrowth (vladimirov_phase_CLM n y) :=
    ContinuousLinearMap.hasTemperateGrowth (vladimirov_phase_CLM n y)
  exact h1.pow m

lemma smulLeftCLM_vladimirov_psi_eq_iter_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (m : ℕ) :
    SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ m)
      (vladimirov_psi_schwartz n R hR z) =
      vladimirov_iter_psi_schwartz n R hR z y m := by
  have h_temp := vladimirov_phase_clm_pow_temperate n y m
  ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply h_temp]
  dsimp [vladimirov_iter_psi_schwartz, HasCompactSupport.toSchwartzMap,
    vladimirov_iter_psi, vladimirov_psi_schwartz]
  rfl

lemma smulLeftCLM_vladimirov_deriv_psi_eq_iter_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (m : ℕ) :
    SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ m)
      (vladimirov_iter_psi_schwartz n R hR z y 1) =
      vladimirov_iter_psi_schwartz n R hR z y (m + 1) := by
  have h_temp := vladimirov_phase_clm_pow_temperate n y m
  ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply h_temp]
  change (vladimirov_phase_CLM n y p) ^ m *
      (vladimirov_iter_psi n R hR z y 1 p) =
    vladimirov_iter_psi n R hR z y (m + 1) p
  dsimp [vladimirov_iter_psi]
  rw [pow_succ]
  ring

lemma vladimirov_slice_hasDerivAt_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    HasDerivAt (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
      (T (vladimirov_iter_psi_schwartz n R hR z y 1)) 0 := by
  rw [vladimirov_iter_psi_schwartz_one]
  have hF : HasFDerivAt (fun w => T (vladimirov_psi_schwartz n R hR w))
      (vladimirov_deriv_T_CLM n R hR z T) z :=
    vladimirov_hasFDerivAt_schwartz_family n R hR z T
  have hL : HasDerivAt (fun t : ℂ => z + t • y) y 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t • y) y 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const y
    have h2 := h1.const_add z
    exact h2
  have h_comp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hF hL (by simp)
  rw [vladimirov_deriv_T_CLM_apply] at h_comp
  exact h_comp

lemma vladimirov_iter_psi_slice_hasDerivAt_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (m : ℕ) :
    HasDerivAt (fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y m))
      (T (vladimirov_iter_psi_schwartz n R hR z y (m + 1))) 0 := by
  let Tm : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    T.comp (SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ m))
  have h_deriv := vladimirov_slice_hasDerivAt_zero n R hR z y Tm
  have h_eq1 : (fun t : ℂ => Tm (vladimirov_psi_schwartz n R hR (z + t • y))) =
      fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y m) := by
    ext t
    dsimp [Tm]
    rw [smulLeftCLM_vladimirov_psi_eq_iter_psi]
  have h_eq2 : Tm (vladimirov_iter_psi_schwartz n R hR z y 1) =
      T (vladimirov_iter_psi_schwartz n R hR z y (m + 1)) := by
    dsimp [Tm]
    rw [smulLeftCLM_vladimirov_deriv_psi_eq_iter_psi]
  rw [h_eq1] at h_deriv
  rw [h_eq2] at h_deriv
  exact h_deriv

lemma vladimirov_iter_psi_slice_hasDerivAt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (m : ℕ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + s • y) y m))
      (T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y (m + 1))) t := by
  have h0 := vladimirov_iter_psi_slice_hasDerivAt_zero n R hR (z + t • y) y T m
  have h_arg : ∀ s : ℂ, (z + t • y) + (s - t) • y = z + s • y := by
    intro s
    rw [add_assoc, ← add_smul, add_comm t, sub_add_cancel]
  have h_comp :
      (fun s : ℂ =>
        (fun s' : ℂ =>
          T (vladimirov_iter_psi_schwartz n R hR ((z + t • y) + s' • y) y m)) (s - t)) =
      fun s : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + s • y) y m) := by
    ext s
    dsimp only
    rw [h_arg s]
  rw [← h_comp]
  have h_sub := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  exact h_sub

lemma vladimirov_iter_psi_slice_deriv (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (m : ℕ) :
    deriv (fun s : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + s • y) y m)) =
      fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y (m + 1)) := by
  ext t
  exact (vladimirov_iter_psi_slice_hasDerivAt n R hR z y T m t).deriv

lemma vladimirov_iter_psi_slice_iteratedDeriv (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k m : ℕ) :
    iteratedDeriv k (fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y m)) 0 =
      T (vladimirov_iter_psi_schwartz n R hR z y (m + k)) := by
  induction k generalizing m with
  | zero =>
    simp only [iteratedDeriv_zero, add_zero]
    change (fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y m)) 0 = _
    simp only [zero_smul, add_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    rw [vladimirov_iter_psi_slice_deriv]
    have h_idx : (m + 1) + k = m + (k + 1) := by omega
    rw [← h_idx]
    exact ih (m + 1)

lemma vladimirov_slice_iteratedDeriv_zero (n : ℕ) (_hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 =
      T (vladimirov_iter_psi_schwartz n R hR z y k) := by
  have h_zero : (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) =
      fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y 0) := by
    ext t
    rw [vladimirov_iter_psi_schwartz_zero]
  rw [h_zero]
  have h_iter := vladimirov_iter_psi_slice_iteratedDeriv n R hR z y T k 0
  rw [zero_add] at h_iter
  exact h_iter

lemma vladimirov_cauchy_coeff_eq_taylor_coeff (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) :
    (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 1)
        k (fun _ => 1) =
      (vladimirov_formal_series n R hR z T) k (fun _ => y) := by
  let g := fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))
  have hg : Differentiable ℂ g := vladimirov_slice_differentiable n hn R hR z y T
  rw [cauchyPowerSeries_one_eq_iteratedDeriv g hg k]
  rw [vladimirov_formal_series_apply]
  dsimp [vladimirov_taylor_coeff]
  congr 1
  exact vladimirov_slice_iteratedDeriv_zero n hn R hR z y T k

lemma vladimirov_formal_series_hasSum (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (r : ENNReal) (hr_le : r ≤ (vladimirov_formal_series n R hR z T).radius)
    {y : Fin n → Fin 4 → ℂ} (hy : y ∈ Metric.eball (0 : Fin n → Fin 4 → ℂ) r) :
    HasSum (fun k => (vladimirov_formal_series n R hR z T) k (fun _ => y))
      (T (vladimirov_psi_schwartz n R hR (z + y))) := by
  let p := vladimirov_formal_series n R hR z T
  have hy_p : y ∈ Metric.eball (0 : Fin n → Fin 4 → ℂ) p.radius :=
    Metric.eball_subset_eball hr_le hy
  have h_sum := p.hasSum hy_p
  have h_eq : p.sum y = T (vladimirov_psi_schwartz n R hR (z + y)) := by
    rw [vladimirov_slice_eval_eq_sum n hn R hR z y T]
    have h_coeff : ∀ k,
        (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 1)
          k (fun _ => 1) = p k (fun _ => y) :=
      fun k => vladimirov_cauchy_coeff_eq_taylor_coeff n hn R hR z y T k
    dsimp [FormalMultilinearSeries.sum]
    refine tsum_congr (fun k => (h_coeff k).symm)
  rw [← h_eq]
  exact h_sum

lemma vladimirov_psi_schwartz_analyticAt (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    AnalyticAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) z := by
  let p := vladimirov_formal_series n R hR z T
  have h_pos := vladimirov_formal_series_radius_pos n R hR z T
  use p
  use p.radius
  refine ⟨le_rfl, h_pos, ?_⟩
  intro y hy
  exact vladimirov_formal_series_hasSum n hn R hR z T p.radius le_rfl hy

lemma vladimirov_psi_schwartz_family_analyticAt (n : ℕ) (hn : ¬ n ≤ 1) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) :
    SchwartzFamilyAnalyticAt n R hR z := by
  intro T
  exact vladimirov_psi_schwartz_analyticAt n hn R hR z T

end VladimirovMultilinearAnalytic

lemma vladimirov_H_analytic_at (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (α : Fin n → ι)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    AnalyticAt ℂ (vladimirov_H W n α) z := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · exact vladimirov_H_analytic_at_zero W α z
    · exact vladimirov_H_analytic_at_one R W hP α z hz
        (fun f' => W_one_eq_integral R W hspec hP α f')
  · apply vladimirov_H_analyticAt_of_family
    exact vladimirov_psi_schwartz_family_analyticAt n hn 1 Real.zero_lt_one z

lemma vladimirov_H_analytic (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (vladimirov_H W n α) (forward_tube_n n) := by
  cases n with
  | zero => exact vladimirov_H_analytic_zero W α
  | succ m =>
    rw [vladimirov_H_analyticOn_iff]
    intro z hz
    exact vladimirov_H_analytic_at R W hspec hP (m + 1) α z hz

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_boundary_pointwise_limit (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)
      (𝓝[>] 0)
      (𝓝 (((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p)) :=
  tendsto_integral_f_mul_vladimirov_psi n 1 Real.zero_lt_one f p v

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_boundary_integrand_comm (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (t : ℝ) (v : Fin 4 → ℝ)
    (x : Fin n → Fin 4 → ℝ) :
    vladimirov_H W n α (fun i k => (x i k : ℂ) +
      Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x =
    f x * vladimirov_H W n α (fun i k => (x i k : ℂ) +
      Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) :=
  mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_of_sub_tendsto_zero {α : Type*} {E : Type*} [NormedAddCommGroup E]
    (F : α → E) (L : E) (l : Filter α)
    (h : Tendsto (fun a => F a - L) l (𝓝 0)) :
    Tendsto F l (𝓝 L) := by
  have h_add := Tendsto.add h (tendsto_const_nhds (x := L))
  simp only [sub_add_cancel, zero_add] at h_add
  exact h_add

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_analyticAt_entire (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (vladimirov_H W n α) z := by
  apply vladimirov_H_analyticAt_of_family
  exact vladimirov_psi_schwartz_family_analyticAt n hn 1 Real.zero_lt_one z

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_continuous (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι) :
    Continuous (vladimirov_H W n α) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (vladimirov_H_analyticAt_entire W n hn α z).continuousAt

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_vladimirov_H_pointwise (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 (vladimirov_H W n α (fun i k => (x i k : ℂ)))) := by
  have h_cont := (vladimirov_H_continuous W n hn α).continuousAt
    (x := fun i k => (x i k : ℂ))
  have h_shift : Tendsto (fun t : ℝ =>
      (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)))
      (𝓝[>] 0)
      (𝓝 (fun i k => (x i k : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    have h_eval : Tendsto (fun t : ℝ =>
        (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 ((x i k : ℂ) + Complex.I * ((0 * (i : ℕ) * v k : ℝ) : ℂ))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      have h_cont_t : Continuous (fun t : ℝ => ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) := by
        exact Complex.continuous_ofReal.comp
          ((continuous_id.mul continuous_const).mul continuous_const)
      exact h_cont_t.tendsto 0
    simp only [MulZeroClass.zero_mul, Complex.ofReal_zero, mul_zero, add_zero] at h_eval
    exact h_eval
  exact Tendsto.comp h_cont h_shift

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_vladimirov_H_mul_f_pointwise (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0)
      (𝓝 (vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) :=
  (tendsto_vladimirov_H_pointwise W n hn α x v).mul tendsto_const_nhds

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_vladimirov_H_integrand (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (t : ℝ) (v : Fin 4 → ℝ) :
    Continuous (fun x : Fin n → Fin 4 → ℝ =>
      vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) := by
  apply Continuous.mul
  · have h_H := vladimirov_H_continuous W n hn α
    have h_arg : Continuous (fun x : Fin n → Fin 4 → ℝ =>
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro k
      refine Continuous.add ?_ continuous_const
      exact Complex.continuous_ofReal.comp
        ((continuous_apply k).comp (continuous_apply i))
    exact h_H.comp h_arg
  · exact f.continuous

omit [Fintype ι] [DecidableEq ι] in
lemma aestronglyMeasurable_vladimirov_H_integrand (W : WightmanFamily ι)
    (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (t : ℝ) (v : Fin 4 → ℝ) :
    AEStronglyMeasurable (fun x : Fin n → Fin 4 → ℝ =>
      vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      volume :=
  (continuous_vladimirov_H_integrand W n hn α f t v).aestronglyMeasurable

omit [Fintype ι] [DecidableEq ι] in
lemma W_vanish_of_fourier_zero (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (U : Set (Fin n → Fin 4 → ℝ)) (hU : IsOpen U)
    (h_sub : spectralRegion n ⊆ U)
    (hf : ∀ p ∈ U, minkowskiFourier f p = 0) :
    W n α f = 0 :=
  hspec n α f ⟨U, hU, h_sub, hf⟩

omit [Fintype ι] [DecidableEq ι] in
lemma W_eq_of_fourier_eq (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (U : Set (Fin n → Fin 4 → ℝ)) (hU : IsOpen U)
    (h_sub : spectralRegion n ⊆ U)
    (hfg : ∀ p ∈ U, minkowskiFourier f p = minkowskiFourier g p) :
    W n α f = W n α g := by
  have h_diff : W n α f - W n α g = W n α (f - g) := (map_sub (W n α) f g).symm
  rw [← sub_eq_zero, h_diff]
  apply W_vanish_of_fourier_zero W hspec n α (f - g) U hU h_sub
  intro p hp
  rw [minkowskiFourier_sub]
  rw [hfg p hp, sub_self]

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_sub_zero_of_tendsto_and_eq {α : Type*} {E : Type*} [NormedAddCommGroup E]
    (F : α → E) (L L' : E) (l : Filter α)
    (h_tend : Tendsto F l (𝓝 L))
    (h_eq : L = L') :
    Tendsto (fun a => F a - L') l (𝓝 0) := by
  rw [← h_eq]
  have h_sub := Tendsto.sub h_tend (tendsto_const_nhds (x := L))
  rw [sub_self] at h_sub
  exact h_sub

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_mul_fourier_eq_on_ball (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1) :
    ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p =
    minkowskiFourier f p := by
  have h_bump : (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) = 1 :=
    vladimirov_cutoff_bump_one_of_mem_ball_gen n 1 le_rfl p hp
  rw [h_bump]
  push_cast
  exact one_mul _

noncomputable def vladimirov_boundary_F (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (t : ℝ)
    (p : Fin n → Fin 4 → ℝ) : ℂ :=
  ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
    (Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
      minkowskiFourier f p)

lemma vladimirov_boundary_F_eq_integral (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (t : ℝ)
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_boundary_F n R hR f v t p =
    ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n R hR
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p := by
  dsimp [vladimirov_boundary_F]
  rw [integral_f_mul_vladimirov_psi n R hR f p v t]

lemma vladimirov_boundary_F_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_boundary_F n R hR f v 0 p =
    ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * minkowskiFourier f p := by
  dsimp [vladimirov_boundary_F]
  simp only [MulZeroClass.zero_mul, Complex.exp_zero, one_mul]

lemma tendsto_vladimirov_boundary_F (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => vladimirov_boundary_F n R hR f v t p)
      (𝓝[>] 0)
      (𝓝 (((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * minkowskiFourier f p)) := by
  have h_eq : (fun t : ℝ => vladimirov_boundary_F n R hR f v t p) =
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n R hR
          (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) := by
    ext t
    rw [vladimirov_boundary_F_eq_integral]
  rw [h_eq]
  exact tendsto_integral_f_mul_vladimirov_psi n R hR f p v

omit [Fintype ι] [DecidableEq ι] in
lemma W_eq_of_cutoff_fourier_eq_on_ball (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (U : Set (Fin n → Fin 4 → ℝ)) (hU : IsOpen U)
    (h_sub : spectralRegion n ⊆ U)
    (hU_ball : U ⊆ Metric.ball 0 1)
    (hfg : ∀ p ∈ U, minkowskiFourier g p =
      ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p) :
    W n α g = W n α f := by
  apply W_eq_of_fourier_eq W hspec n α g f U hU h_sub
  intro p hp
  rw [hfg p hp]
  have hp_ball : p ∈ Metric.ball 0 1 := hU_ball hp
  exact vladimirov_cutoff_mul_fourier_eq_on_ball n f p hp_ball

omit [Fintype ι] [DecidableEq ι] in
lemma W_eq_of_boundary_F_zero (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ)
    (U : Set (Fin n → Fin 4 → ℝ)) (hU : IsOpen U)
    (h_sub : spectralRegion n ⊆ U)
    (hU_ball : U ⊆ Metric.ball 0 1)
    (hfg : ∀ p ∈ U, minkowskiFourier g p =
      vladimirov_boundary_F n 1 Real.zero_lt_one f v 0 p) :
    W n α g = W n α f := by
  apply W_eq_of_cutoff_fourier_eq_on_ball W hspec n α f g U hU h_sub hU_ball
  intro p hp
  rw [hfg p hp]
  exact vladimirov_boundary_F_zero n 1 Real.zero_lt_one f v p

omit [Fintype ι] [DecidableEq ι] in
lemma tendsto_vladimirov_boundary_F_on_ball (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1) :
    Tendsto (fun t : ℝ => vladimirov_boundary_F n 1 Real.zero_lt_one f v t p)
      (𝓝[>] 0)
      (𝓝 (minkowskiFourier f p)) := by
  have h_tend := tendsto_vladimirov_boundary_F n 1 Real.zero_lt_one f v p
  have h_eq := vladimirov_cutoff_mul_fourier_eq_on_ball n f p hp
  rw [← h_eq]
  exact h_tend

lemma vladimirov_boundary_F_zero_eq_integral (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) :
    vladimirov_boundary_F n 1 Real.zero_lt_one f v 0 p =
    ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p := by
  rw [vladimirov_boundary_F_eq_integral]
  refine congrArg (MeasureTheory.integral volume) (funext fun x => ?_)
  refine congrArg (f x * vladimirov_psi n 1 Real.zero_lt_one · p) ?_
  ext i k
  simp only [MulZeroClass.zero_mul, Complex.ofReal_zero, mul_zero, add_zero]

lemma integral_f_mul_psi_real_eq_fourier_on_ball (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1) :
    (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) = minkowskiFourier f p := by
  rw [← vladimirov_boundary_F_zero_eq_integral n f v p]
  rw [vladimirov_boundary_F_zero]
  exact vladimirov_cutoff_mul_fourier_eq_on_ball n f p hp

omit [Fintype ι] [DecidableEq ι] in
lemma W_eq_of_integral_psi_eq_on_ball (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (U : Set (Fin n → Fin 4 → ℝ)) (hU : IsOpen U)
    (h_sub : spectralRegion n ⊆ U)
    (hU_ball : U ⊆ Metric.ball 0 1)
    (hfg : ∀ p ∈ U, minkowskiFourier g p =
      ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) :
    W n α g = W n α f := by
  apply W_eq_of_fourier_eq W hspec n α g f U hU h_sub
  intro p hp
  rw [hfg p hp]
  have hp_ball : p ∈ Metric.ball 0 1 := hU_ball hp
  exact integral_f_mul_psi_real_eq_fourier_on_ball n f v p hp_ball

omit [Fintype ι] [DecidableEq ι] in
lemma close_lorentz_cov_step_general (W : WightmanFamily ι)
    (hspec : SpectrumCondition W)
    (n : ℕ) (α : Fin n → ι)
    (f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (h_vanish : ∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier (f1 - f2) p = 0) :
    W n α f1 - W n α f2 = 0 := by
  have h_sub : W n α f1 - W n α f2 = W n α (f1 - f2) := by rw [map_sub]
  rw [h_sub]
  exact hspec n α (f1 - f2) h_vanish

omit [Fintype ι] [DecidableEq ι] in
lemma close_lorentz_cov_step_R (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R) (α : Fin n → ι)
    (f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (h_fourier : ∀ p ∈ comNeighborhood n A R, minkowskiFourier (f1 - f2) p = 0) :
    W n α f1 - W n α f2 = 0 := by
  have h_sub : W n α f1 - W n α f2 = W n α (f1 - f2) := by rw [map_sub]
  rw [h_sub]
  exact hspec n α (f1 - f2) (h_fourier 0 (zero_mem_comNeighborhood n A R hR))

omit [Fintype ι] [DecidableEq ι] in
lemma close_lorentz_cov_step (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (n : ℕ) (A : SL2C) (α : Fin n → ι)
    (f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (h_fourier : ∀ p ∈ comNeighborhood n A 1, minkowskiFourier (f1 - f2) p = 0) :
    W n α f1 - W n α f2 = 0 :=
  close_lorentz_cov_step_R W hspec n A 1 Real.zero_lt_one α f1 f2 h_fourier

lemma fourier_invCLM_contDiff (n : ℕ) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => minkowskiFourier (invMinkowskiFourierCLM n g) p) := by
  have h_eq : (fun p => minkowskiFourier (invMinkowskiFourierCLM n g) p) = g := by
    ext p
    exact minkowskiFourier_invMinkowskiFourierCLM_all n g p
  rw [h_eq]
  exact g.smooth'

lemma vladimirov_cutoff_mul_fourier_invCLM_contDiff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
      minkowskiFourier (invMinkowskiFourierCLM n g) p) := by
  have h_bump : ContDiff ℝ (⊤ : ℕ∞) (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (vladimirovCutoffBump n R hR).contDiff
  exact h_bump.mul (fourier_invCLM_contDiff n g)

lemma vladimirov_cutoff_mul_fourier_invCLM_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    HasCompactSupport (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
      minkowskiFourier (invMinkowskiFourierCLM n g) p) := by
  have h_supp : HasCompactSupport (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ)) := by
    have h1 := (vladimirovCutoffBump n R hR).hasCompactSupport
    exact h1.comp_left (g := fun (r : ℝ) => (r : ℂ)) Complex.ofReal_zero
  exact h_supp.mul_right

noncomputable def vladimirov_cutoff_fourier_invCLM_schwartz (n : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (vladimirov_cutoff_mul_fourier_invCLM_hasCompactSupport n R hR g).toSchwartzMap
    (vladimirov_cutoff_mul_fourier_invCLM_contDiff n R hR g)

lemma integrable_polynomial_mul_schwartz (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (C : ℝ) (m : ℕ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ => C * (1 + ‖x‖ ^ m) * ‖f x‖) volume := by
  have h1 : Integrable (fun x => C * ‖f x‖) volume := f.integrable.norm.const_mul C
  have h2 : Integrable (fun x => C * (‖x‖ ^ m * ‖f x‖)) volume :=
    (f.integrable_pow_mul volume m).const_mul C
  have h_eq : (fun x => C * (1 + ‖x‖ ^ m) * ‖f x‖) =
      (fun x => C * ‖f x‖ + C * (‖x‖ ^ m * ‖f x‖)) := by
    ext x
    ring
  rw [h_eq]
  exact h1.add h2

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_boundary_step_h_tend_real_of_poly (W : WightmanFamily ι) (n : ℕ) (hn : ¬ n ≤ 1)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (_hv : v ∈ (forward_light_cone : Set (Fin 4 → ℝ)))
    (C : ℝ) (m : ℕ)
    (h_bound : ∀ᶠ (t : ℝ) in 𝓝[>] 0, ∀ (x : Fin n → Fin 4 → ℝ),
      ‖vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))‖ ≤ C * (1 + ‖x‖ ^ m)) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) := by
  let bound : (Fin n → Fin 4 → ℝ) → ℝ := fun x => C * (1 + ‖x‖ ^ m) * ‖f x‖
  have h_bound_integ : Integrable bound volume := integrable_polynomial_mul_schwartz n f C m
  have h_bnd : ∀ᶠ (t : ℝ) in 𝓝[>] 0, ∀ᵐ (x : Fin n → Fin 4 → ℝ),
      ‖vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x‖ ≤ bound x := by
    apply h_bound.mono
    intro t ht
    exact ae_of_all _ (fun x => by
      dsimp [bound]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _))
  have h_meas : ∀ᶠ (t : ℝ) in 𝓝[>] 0, AEStronglyMeasurable
      (fun x => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      volume :=
    Filter.Eventually.of_forall
      (fun t => aestronglyMeasurable_vladimirov_H_integrand W n hn α f t v)
  have h_lim : ∀ᵐ (x : Fin n → Fin 4 → ℝ), Tendsto
      (fun t : ℝ => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0)
      (𝓝 (vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) :=
    ae_of_all _ (fun x => tendsto_vladimirov_H_mul_f_pointwise W n hn α f x v)
  exact tendsto_integral_filter_of_dominated_convergence bound h_meas h_bnd h_bound_integ h_lim

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_boundary_step_h_tend_real_of_const (W : WightmanFamily ι) (n : ℕ) (hn : ¬ n ≤ 1)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (_hv : v ∈ (forward_light_cone : Set (Fin 4 → ℝ)))
    (C : ℝ)
    (hC : ∀ᶠ (t : ℝ) in 𝓝[>] 0, ∀ (x : Fin n → Fin 4 → ℝ),
      ‖vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))‖ ≤ C) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) := by
  let bound : (Fin n → Fin 4 → ℝ) → ℝ := fun x => C * ‖f x‖
  have h_bound_integ : Integrable bound volume := f.integrable.norm.const_mul C
  have h_bound : ∀ᶠ (t : ℝ) in 𝓝[>] 0, ∀ᵐ (x : Fin n → Fin 4 → ℝ),
      ‖vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x‖ ≤ bound x := by
    apply hC.mono
    intro t ht
    exact ae_of_all _ (fun x => by
      dsimp [bound]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _))
  have h_meas : ∀ᶠ (t : ℝ) in 𝓝[>] 0, AEStronglyMeasurable
      (fun x => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      volume :=
    Filter.Eventually.of_forall
      (fun t => aestronglyMeasurable_vladimirov_H_integrand W n hn α f t v)
  have h_lim : ∀ᵐ (x : Fin n → Fin 4 → ℝ), Tendsto
      (fun t : ℝ => vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0)
      (𝓝 (vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) :=
    ae_of_all _ (fun x => tendsto_vladimirov_H_mul_f_pointwise W n hn α f x v)
  exact tendsto_integral_filter_of_dominated_convergence bound h_meas h_bound h_bound_integ h_lim

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_le_norm (x y : Fin 4 → ℝ) :
    |minkowskiInner x y| ≤ 4 * ‖x‖ * ‖y‖ := by
  rw [minkowskiInner_explicit]
  have h_mul : ∀ i : Fin 4, |x i * y i| ≤ ‖x‖ * ‖y‖ := by
    intro i
    rw [abs_mul]
    have hx : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hy : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
    exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
  have h0 : |x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3| ≤
      |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| + |x 3 * y 3| := by
    have h1 : |x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3| =
        |(x 0 * y 0 - x 1 * y 1 - x 2 * y 2) - x 3 * y 3| := by ring_nf
    have h2 : |x 0 * y 0 - x 1 * y 1 - x 2 * y 2| =
        |(x 0 * y 0 - x 1 * y 1) - x 2 * y 2| := by ring_nf
    have ha1 := abs_sub (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) (x 3 * y 3)
    have ha2 := abs_sub (x 0 * y 0 - x 1 * y 1) (x 2 * y 2)
    have ha3 := abs_sub (x 0 * y 0) (x 1 * y 1)
    linarith
  have h_sum : |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| + |x 3 * y 3| ≤
      4 * ‖x‖ * ‖y‖ := by
    linarith [h_mul 0, h_mul 1, h_mul 2, h_mul 3]
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma sum_k_minkowskiInner_le (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : ‖p‖ ≤ 2)
    (v : Fin 4 → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤
      8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ) := by
  have ht1 : t ≤ 1 := le_of_lt ht.2
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have h_term : ∀ k : Fin n, minkowskiInner (p k) v ≤ 8 * ‖v‖ := by
    intro k
    have h_abs := minkowskiInner_le_norm (p k) v
    have hpk : ‖p k‖ ≤ 2 := (norm_le_pi_norm p k).trans hp
    have h_le : minkowskiInner (p k) v ≤ |minkowskiInner (p k) v| := le_abs_self _
    have h_mul : 4 * ‖p k‖ * ‖v‖ ≤ 8 * ‖v‖ := by
      calc 4 * ‖p k‖ * ‖v‖ ≤ 4 * 2 * ‖v‖ := by gcongr
        _ = 8 * ‖v‖ := by ring
    exact h_le.trans (h_abs.trans h_mul)
  have h_sum : ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤
      ∑ k : Fin n, ((k : ℕ) : ℝ) * (8 * ‖v‖) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left (h_term k) (Nat.cast_nonneg _)
  have h_pull : (∑ k : Fin n, ((k : ℕ) : ℝ) * (8 * ‖v‖)) =
      8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ) := by
    rw [← Finset.sum_mul]
    ring
  rw [h_pull] at h_sum
  have h_bound_nonneg : 0 ≤ 8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ) := by
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
  by_cases hs : 0 ≤ ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v
  · calc t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v
        ≤ 1 * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v :=
          mul_le_mul_of_nonneg_right ht1 hs
      _ = ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v := one_mul _
      _ ≤ 8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ) := h_sum
  · push Not at hs
    have h_prod_neg : t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_lt hs)
    exact h_prod_neg.trans h_bound_nonneg

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_bound_inside (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (hp : ‖p‖ ≤ 2)
    (v : Fin 4 → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ ≤
      Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) := by
  rw [vladimirov_kernel_line_norm]
  exact Real.exp_le_exp.mpr (sum_k_minkowskiInner_le n p hp v t ht)

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_bound_inside_zero (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (hp : ‖p‖ ≤ 2)
    (v : Fin 4 → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ ≤
      Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) := by
  dsimp [vladimirov_psi]
  rw [norm_mul]
  have h_bump : ‖((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    have h0 : 0 ≤ (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) :=
      (vladimirovCutoffBump n 1 Real.zero_lt_one).nonneg
    have h1 : (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) ≤ 1 :=
      (vladimirovCutoffBump n 1 Real.zero_lt_one).le_one
    rw [Real.norm_of_nonneg h0]
    exact h1
  have h_ker_bound := vladimirov_kernel_bound_inside n x p hp v t ht
  have h_ker_nonneg : 0 ≤ ‖vladimirov_kernel n
      (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ :=
    norm_nonneg _
  have h_mul := mul_le_mul h_bump h_ker_bound h_ker_nonneg zero_le_one
  rw [one_mul] at h_mul
  exact h_mul

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_inside_bound_zero (n : ℕ) (v : Fin 4 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ)
      (p : Fin n → Fin 4 → ℝ) (_hp : ‖p‖ ≤ 2),
      ‖iteratedFDeriv ℝ 0 (vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) p‖ ≤
        C * (1 + ‖x‖ ^ 0) := by
  use Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ))
  refine ⟨by positivity, fun t ht x p hp => ?_⟩
  rw [norm_iteratedFDeriv_zero]
  have h_bound := vladimirov_psi_bound_inside_zero n x p hp v t ht
  have h_poly : (1 : ℝ) ≤ 1 + ‖x‖ ^ 0 := by
    rw [pow_zero]
    linarith
  calc ‖vladimirov_psi n 1 Real.zero_lt_one
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) p‖
      ≤ Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) := h_bound
    _ = Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * 1 := by ring
    _ ≤ Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * (1 + ‖x‖ ^ 0) :=
        mul_le_mul_of_nonneg_left h_poly (by positivity)

lemma vladimirov_psi_norm_bound_of_spectralRegion (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ spectralRegion n) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 ≤ t) :
    ‖vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ ≤ 1 := by
  dsimp [vladimirov_psi]
  rw [norm_mul]
  have h_ker := vladimirov_kernel_line_norm_le_one n p hp x v hv t ht
  have h_bump : ‖((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    have h0 : 0 ≤ (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) :=
      (vladimirovCutoffBump n 1 Real.zero_lt_one).nonneg
    have h1 : (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) ≤ 1 :=
      (vladimirovCutoffBump n 1 Real.zero_lt_one).le_one
    rw [Real.norm_of_nonneg h0]
    exact h1
  refine le_trans (mul_le_mul_of_nonneg_left h_ker (norm_nonneg _)) ?_
  rw [mul_one]
  exact h_bump

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_iteratedFDeriv_zero (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (m : ℕ)
    (p : Fin n → Fin 4 → ℝ) (hp : 2 * R < ‖p‖) :
    iteratedFDeriv ℝ m (vladimirov_psi n R hR z) p = 0 := by
  have h_eq : vladimirov_psi n R hR z =
      vladimirov_multilinear_psi n R hR z 0 Fin.elim0 := by
    ext q
    exact (vladimirov_multilinear_psi_zero n R hR z Fin.elim0 q).symm
  rw [h_eq]
  exact vladimirov_multilinear_psi_iteratedFDeriv_eq_zero n R hR z 0 Fin.elim0 m p hp

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_bound_of_inside_bound (n : ℕ) (l m : ℕ) (v : Fin 4 → ℝ)
    (C_in : ℝ) (hC_in : 0 ≤ C_in)
    (h_in : ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ)
      (p : Fin n → Fin 4 → ℝ) (_hp : ‖p‖ ≤ 2),
      ‖iteratedFDeriv ℝ m (vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) p‖ ≤
        C_in * (1 + ‖x‖ ^ m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ),
      (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ (l, m))
        (vladimirov_psi_schwartz n 1 Real.zero_lt_one
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) ≤
        C * (1 + ‖x‖ ^ m) := by
  use (2 : ℝ) ^ l * C_in
  have hC : 0 ≤ (2 : ℝ) ^ l * C_in := mul_nonneg (by positivity) hC_in
  refine ⟨hC, fun t ht x => ?_⟩
  have h_bound_nonneg : 0 ≤ ((2 : ℝ) ^ l * C_in) * (1 + ‖x‖ ^ m) :=
    mul_nonneg hC (by positivity)
  refine SchwartzMap.seminorm_le_bound ℝ l m _ h_bound_nonneg ?_
  intro p
  have h_fun_eq : ⇑(vladimirov_psi_schwartz n 1 Real.zero_lt_one
      (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) =
      vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) := rfl
  rw [h_fun_eq]
  by_cases hp : ‖p‖ ≤ 2
  · have h_pl : ‖p‖ ^ l ≤ (2 : ℝ) ^ l := pow_le_pow_left₀ (norm_nonneg _) hp l
    have h_deriv := h_in t ht x p hp
    have h_mul := mul_le_mul h_pl h_deriv (norm_nonneg _) (by positivity)
    calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ m (vladimirov_psi n 1 Real.zero_lt_one
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) p‖
        ≤ (2 : ℝ) ^ l * (C_in * (1 + ‖x‖ ^ m)) := h_mul
      _ = ((2 : ℝ) ^ l * C_in) * (1 + ‖x‖ ^ m) := by ring
  · have hp_lt : 2 * 1 < ‖p‖ := by
      push Not at hp
      linarith
    have hz := vladimirov_psi_iteratedFDeriv_zero n 1 Real.zero_lt_one
      (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) m p hp_lt
    rw [hz, norm_zero, mul_zero]
    exact h_bound_nonneg

lemma iteratedDeriv_cexp (n : ℕ) (w : ℂ) :
    iteratedDeriv n Complex.exp w = Complex.exp w := by
  induction n generalizing w with
  | zero =>
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h_eq : iteratedDeriv n Complex.exp = Complex.exp := by
      ext y
      exact ih y
    rw [h_eq, Complex.deriv_exp]

lemma norm_iteratedFDeriv_complex_exp (n : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℂ n Complex.exp w‖ = Real.exp w.re := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp, Complex.norm_exp]

lemma norm_iteratedFDeriv_real_exp (n : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp w‖ = Real.exp w.re := by
  have h_cont : ContDiffAt ℂ n Complex.exp w := Complex.contDiff_exp.contDiffAt
  have h_eq := (ContDiffAt.restrictScalars_iteratedFDeriv
    (𝕜 := ℝ) (𝕜' := ℂ) (n := n) h_cont).symm
  rw [h_eq]
  rw [Function.comp_apply]
  rw [ContinuousMultilinearMap.norm_restrictScalars]
  exact norm_iteratedFDeriv_complex_exp n w

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_deriv_bound_inside (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (p : Fin n → Fin 4 → ℝ) (hp : ‖p‖ ≤ 2)
    (v : Fin 4 → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (vladimirov_kernel n
      (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ))) p‖ ≤
      Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
      ‖vladimirov_phase_CLM n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ))‖ ^ j := by
  let z : Fin n → Fin 4 → ℂ :=
    fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)
  have h_comp : (vladimirov_kernel n z) = Complex.exp ∘ (vladimirov_phase_CLM n z) := rfl
  rw [h_comp]
  have h_le := norm_iteratedFDeriv_comp_clm_le
    (vladimirov_phase_CLM n z) Complex.exp Complex.contDiff_exp p j
  have h_exp_norm := norm_iteratedFDeriv_real_exp j (vladimirov_phase_CLM n z p)
  have h_norm_exp : Real.exp (vladimirov_phase_CLM n z p).re =
      ‖Complex.exp (vladimirov_phase_CLM n z p)‖ :=
    (Complex.norm_exp _).symm
  rw [h_exp_norm, h_norm_exp] at h_le
  have h_ker_eq : Complex.exp (vladimirov_phase_CLM n z p) = vladimirov_kernel n z p := rfl
  rw [h_ker_eq] at h_le
  have h_ker_bound := vladimirov_kernel_bound_inside n x p hp v t ht
  have h_pow_nonneg : 0 ≤ ‖vladimirov_phase_CLM n z‖ ^ j := by positivity
  exact h_le.trans (mul_le_mul_of_nonneg_right h_ker_bound h_pow_nonneg)

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_clm_norm_le_all (n : ℕ) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ h, ‖vladimirov_phase_CLM n h‖ ≤ C_L * ‖h‖ := by
  cases n with
  | zero =>
    use 0
    refine ⟨le_rfl, fun h => ?_⟩
    have h_zero : vladimirov_phase_CLM 0 h = 0 := by
      ext p
      have hp : p = 0 := Subsingleton.elim _ 0
      subst hp
      simp only [map_zero]
    rw [h_zero, norm_zero, zero_mul]
  | succ n' =>
    exact vladimirov_phase_clm_norm_le n'

noncomputable def vladimirov_cutoff_bump_schwartz (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  have h_supp : HasCompactSupport
      (fun p => ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ)) := by
    have h1 := (vladimirovCutoffBump n 1 Real.zero_lt_one).hasCompactSupport
    exact h1.comp_left (g := fun (r : ℝ) => (r : ℂ)) Complex.ofReal_zero
  have h_diff : ContDiff ℝ (⊤ : ℕ∞)
      (fun p => ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (vladimirovCutoffBump n 1 Real.zero_lt_one).contDiff
  h_supp.toSchwartzMap h_diff

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_bump_deriv_bound (n : ℕ) (i : ℕ) (p : Fin n → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ i (fun q => ((vladimirovCutoffBump n 1 Real.zero_lt_one q : ℝ) : ℂ)) p‖ ≤
      SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) := by
  have h_coe : (fun q => ((vladimirovCutoffBump n 1 Real.zero_lt_one q : ℝ) : ℂ)) =
      ⇑(vladimirov_cutoff_bump_schwartz n) := rfl
  rw [h_coe]
  have h := SchwartzMap.le_seminorm (𝕜 := ℝ) 0 i (vladimirov_cutoff_bump_schwartz n) p
  simp only [pow_zero, one_mul] at h
  exact h

lemma norm_minkowskiInnerC_le (p_k : Fin 4 → ℝ) (x_k : Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ‖minkowskiInnerC (fun μ => (p_k μ : ℂ))
      (fun μ => (x_k μ : ℂ) + Complex.I * ((t * (k : ℝ) * v μ : ℝ) : ℂ))‖ ≤
      4 * ‖p_k‖ * (‖x_k‖ + (k : ℝ) * ‖v‖) := by
  dsimp [minkowskiInnerC]
  have ht1 : |t| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have h_comp : ∀ μ : Fin 4,
      ‖(p_k μ : ℂ) * ((x_k μ : ℂ) + Complex.I * ((t * (k : ℝ) * v μ : ℝ) : ℂ))‖ ≤
        ‖p_k‖ * (‖x_k‖ + (k : ℝ) * ‖v‖) := by
    intro μ
    rw [norm_mul, Complex.norm_real]
    have hp : |p_k μ| ≤ ‖p_k‖ := norm_le_pi_norm p_k μ
    have hz : ‖(x_k μ : ℂ) + Complex.I * ((t * (k : ℝ) * v μ : ℝ) : ℂ)‖ ≤
        ‖x_k‖ + (k : ℝ) * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hx : |x_k μ| ≤ ‖x_k‖ := norm_le_pi_norm x_k μ
      have hv : |v μ| ≤ ‖v‖ := norm_le_pi_norm v μ
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h_abs_tkv : |t * (k : ℝ) * v μ| ≤ (k : ℝ) * ‖v‖ := by
        calc |t * (k : ℝ) * v μ|
            = |t| * (k : ℝ) * |v μ| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hk_nonneg]
          _ ≤ 1 * (k : ℝ) * ‖v‖ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right ht1 hk_nonneg)
                hv (abs_nonneg _) (mul_nonneg zero_le_one hk_nonneg)
          _ = (k : ℝ) * ‖v‖ := by ring
      linarith
    exact mul_le_mul hp hz (norm_nonneg _) (norm_nonneg _)
  have h_sub4 : ∀ (a b c d : ℂ), ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc ‖a - b - c - d‖
        ≤ ‖a - b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by linarith [norm_sub_le (a - b) c]
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_sub_le a b]
  have h4 := h_sub4
    ((p_k 0 : ℂ) * ((x_k 0 : ℂ) + Complex.I * ((t * (k : ℝ) * v 0 : ℝ) : ℂ)))
    ((p_k 1 : ℂ) * ((x_k 1 : ℂ) + Complex.I * ((t * (k : ℝ) * v 1 : ℝ) : ℂ)))
    ((p_k 2 : ℂ) * ((x_k 2 : ℂ) + Complex.I * ((t * (k : ℝ) * v 2 : ℝ) : ℂ)))
    ((p_k 3 : ℂ) * ((x_k 3 : ℂ) + Complex.I * ((t * (k : ℝ) * v 3 : ℝ) : ℂ)))
  have h0 := h_comp 0
  have h1 := h_comp 1
  have h2 := h_comp 2
  have h3 := h_comp 3
  linarith


end QFT
