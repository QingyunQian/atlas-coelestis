import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Pi
import Math.SCV.Analysis.BochnerFourier

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
namespace Bochner
open Complex.HadamardThreeLines

lemma integrable_gaussian_mul_exp_poly (C α K₀ K₁ : ℝ) (hC : 0 ≤ C) (hα : 0 < α) :
    Integrable (fun ξ : Fin 2 → ℝ =>
      C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)) volume := by
  have h_pos : 0 < α / 2 := by linarith
  have hint_gauss :
      Integrable (fun ξ : Fin 2 → ℝ => Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) volume :=
    integrable_gaussian_2d (α / 2) h_pos
  let C' := C * Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α))
  have hint_bound :
      Integrable (fun ξ : Fin 2 → ℝ => C' * Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) volume :=
    hint_gauss.const_mul C'
  have h_cont : Continuous (fun ξ : Fin 2 → ℝ =>
      C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)) := by
    apply Continuous.mul
    · apply Continuous.mul
      · apply continuous_const.mul
        apply Real.continuous_exp.comp
        apply continuous_const.mul
        apply Continuous.add
        · exact (continuous_apply 0).pow 2
        · exact (continuous_apply 1).pow 2
      · apply Real.continuous_exp.comp
        apply Continuous.add
        · exact continuous_const.mul (continuous_apply 0).abs
        · exact continuous_const.mul (continuous_apply 1).abs
    · apply Continuous.add
      · apply Continuous.add
        · exact (continuous_apply 0).abs
        · exact (continuous_apply 1).abs
      · exact continuous_const
  have h_meas : AEStronglyMeasurable (fun ξ : Fin 2 → ℝ =>
      C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)) volume :=
    h_cont.aestronglyMeasurable
  have h_le : ∀ᵐ ξ : Fin 2 → ℝ,
      ‖C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)‖ ≤
        C' * Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
    apply ae_of_all
    intro ξ
    have h_nonneg : 0 ≤ C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
        Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1) := by
      positivity
    rw [Real.norm_of_nonneg h_nonneg]
    have h_ineq := gaussian_mul_exp_poly_le α K₀ K₁ hα ξ
    dsimp [C']
    calc C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
          Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)
      _ = C * (Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
          Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)) := by ring
      _ ≤ C * (Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) *
          Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2))) :=
        mul_le_mul_of_nonneg_left h_ineq hC
      _ = C * Real.exp ((K₀ + 1) ^ 2 / (2 * α) + (K₁ + 1) ^ 2 / (2 * α)) *
          Real.exp (- (α / 2) * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by ring
  exact Integrable.mono' hint_bound h_meas h_le

lemma bochner_F_eps_integrable_master_of_decay (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℂ)
    (h_decay : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ ξ : Fin 2 → ℝ,
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ ≤
        C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2))) :
    Integrable (fun ξ =>
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
        Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1)) volume := by
  rcases h_decay with ⟨C, α, hC, hα, h_decay_le⟩
  let K₀ := |(z 0).im| + 1
  let K₁ := |(z 1).im| + 1
  have hint_bound := integrable_gaussian_mul_exp_poly C α K₀ K₁ hC hα
  have h_cont_c : Continuous (fun ξ =>
      bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) :=
    continuous_bochner_c_eps r R hr hR f hf_holo hf_bound ε hε
  have h_cont : Continuous (fun ξ =>
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
      Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) * (|ξ 0| + |ξ 1| + 1)) := by
    apply Continuous.mul
    · apply Continuous.mul h_cont_c.norm
      apply Real.continuous_exp.comp
      apply Continuous.add
      · exact continuous_const.mul (continuous_apply 0).abs
      · exact continuous_const.mul (continuous_apply 1).abs
    · apply Continuous.add
      · apply Continuous.add
        · exact (continuous_apply 0).abs
        · exact (continuous_apply 1).abs
      · exact continuous_const
  have h_meas : AEStronglyMeasurable (fun ξ =>
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
        Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1)) volume :=
    h_cont.aestronglyMeasurable
  have h_le : ∀ᵐ ξ : Fin 2 → ℝ,
      ‖‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
        Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1)‖ ≤
        C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
          Real.exp (K₀ * |ξ 0| + K₁ * |ξ 1|) * (|ξ 0| + |ξ 1| + 1) := by
    apply ae_of_all
    intro ξ
    have h_nonneg : 0 ≤
        ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
          Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
          (|ξ 0| + |ξ 1| + 1) := by
      positivity
    rw [Real.norm_of_nonneg h_nonneg]
    have h_dec := h_decay_le ξ
    have h_exp_nonneg : 0 ≤ Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
        (|ξ 0| + |ξ 1| + 1) := by
      positivity
    dsimp [K₀, K₁]
    calc ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖ *
          Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
          (|ξ 0| + |ξ 1| + 1)
      _ = (‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
            Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)‖) *
          (Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
            (|ξ 0| + |ξ 1| + 1)) := by ring
      _ ≤ (C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2))) *
          (Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
            (|ξ 0| + |ξ 1| + 1)) :=
        mul_le_mul_of_nonneg_right h_dec h_exp_nonneg
      _ = C * Real.exp (- α * (ξ 0 ^ 2 + ξ 1 ^ 2)) *
          Real.exp ((|(z 0).im| + 1) * |ξ 0| + (|(z 1).im| + 1) * |ξ 1|) *
          (|ξ 0| + |ξ 1| + 1) := by ring
  exact Integrable.mono' hint_bound h_meas h_le

lemma bochner_F_eps_integrand_bound_integrable (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℂ) (hz : z ∈ TubeDomain (LShapeConvexHull r R)) :
    ∃ (bound : (Fin 2 → ℝ) → ℝ), Integrable bound volume ∧ ∃ s ∈ 𝓝 z,
      Integrable (fun ξ =>
        (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
        Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume ∧
      (∀ᵐ ξ, ∀ w ∈ s, ‖fderiv ℂ (fun (w' : Fin 2 → ℂ) =>
        (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
        Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1)))) w‖ ≤ bound ξ) := by
  let c : (Fin 2 → ℝ) → ℂ := fun ξ =>
    bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)
  have hc_eq (ξ : Fin 2 → ℝ) :
      bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
        ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) = c ξ := rfl
  let y' : Fin 2 → ℝ := fun i => (z i).im
  have hy' : y' ∈ LShapeConvexHull r R := hz
  rcases bochner_c_eps_local_exp_decay r R hr hR f hf_holo hf_bound ε hε y' hy' with
    ⟨C, δ, hC, hδ_pos, h_decay⟩
  let η := δ / 4
  have hη_pos : 0 < η := by positivity
  let s := Metric.closedBall z η
  have hs : s ∈ 𝓝 z := Metric.closedBall_mem_nhds z hη_pos
  let bound : (Fin 2 → ℝ) → ℝ := fun ξ =>
    C * (Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1))
  have hδ2_pos : 0 < δ / 2 := by positivity
  have h_int_poly := integrable_exp_neg_abs_poly_2d (δ / 2) hδ2_pos
  have hbound_int : Integrable bound volume := h_int_poly.const_mul C
  have hint_z :
      Integrable (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume := by
    have h_cont_c := continuous_bochner_c_eps r R hr hR f hf_holo hf_bound ε hε
    have h_cont : Continuous (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) := by
      apply Continuous.mul h_cont_c
      apply Complex.continuous_exp.comp
      apply continuous_const.mul
      apply Continuous.add
      · exact continuous_const.mul (continuous_ofReal.comp (continuous_apply 0))
      · exact continuous_const.mul (continuous_ofReal.comp (continuous_apply 1))
    have h_meas : AEStronglyMeasurable
        (fun ξ => c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume :=
      h_cont.aestronglyMeasurable
    have h_le : ∀ᵐ ξ, ‖c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ ≤ bound ξ := by
      apply ae_of_all
      intro ξ
      rw [norm_mul]
      have h_norm_exp : ‖Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))‖ =
          Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1)) := by
        have h_re : (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))).re = - (z 0).im * ξ 0 - (z 1).im * ξ 1 := by
          simp
          ring
        rw [Complex.norm_exp, h_re]
        dsimp [y']
        congr 1
        ring
      rw [h_norm_exp]
      have h_dec := h_decay ξ
      rw [hc_eq] at h_dec
      calc ‖c ξ‖ * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1))
        _ ≤ C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := h_dec
        _ ≤ C * (Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1)) := by
          have h_exp_le :
              Real.exp (-δ * (|ξ 0| + |ξ 1|)) ≤ Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) := by
            refine Real.exp_le_exp.mpr ?_
            have : 0 ≤ |ξ 0| + |ξ 1| := by positivity
            nlinarith
          have h_one_le : 1 ≤ |ξ 0| + |ξ 1| + 1 := by
            have : 0 ≤ |ξ 0| + |ξ 1| := by positivity
            linarith
          have : Real.exp (-δ * (|ξ 0| + |ξ 1|)) ≤
              Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1) := by
            calc Real.exp (-δ * (|ξ 0| + |ξ 1|))
              _ = Real.exp (-δ * (|ξ 0| + |ξ 1|)) * 1 := (mul_one _).symm
              _ ≤ Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1) := by
                exact mul_le_mul h_exp_le h_one_le zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_left this hC
    exact Integrable.mono' hbound_int h_meas h_le
  refine ⟨bound, hbound_int, s, hs, hint_z, ?_⟩
  apply ae_of_all
  intro ξ w hw
  rw [fourier_integrand_fderiv_eq c ξ w]
  have h_norm := norm_fourier_integrand_fderiv_clm_le c ξ w
  have h_exp_im := exp_im_diff_le hw ξ
  calc ‖fourier_integrand_fderiv_clm c ξ w‖
    _ ≤ ‖c ξ‖ * Real.exp (- (w 0).im * ξ 0 - (w 1).im * ξ 1) * (|ξ 0| + |ξ 1|) := h_norm
    _ ≤ ‖c ξ‖ * (Real.exp (-(z 0).im * ξ 0 - (z 1).im * ξ 1 + η * (|ξ 0| + |ξ 1|))) *
        (|ξ 0| + |ξ 1|) := by
      gcongr
    _ = (‖c ξ‖ * Real.exp (-(y' 0 * ξ 0 + y' 1 * ξ 1))) *
        Real.exp (η * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|) := by
      dsimp [y']
      rw [Real.exp_add]
      ring_nf
    _ ≤ (C * Real.exp (-δ * (|ξ 0| + |ξ 1|))) *
        Real.exp (η * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|) := by
      have h_dec := h_decay ξ
      rw [hc_eq] at h_dec
      gcongr
    _ = C * (Real.exp (-δ * (|ξ 0| + |ξ 1|)) * Real.exp (η * (|ξ 0| + |ξ 1|))) *
        (|ξ 0| + |ξ 1|) := by ring
    _ = C * Real.exp (-δ * (|ξ 0| + |ξ 1|) + η * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|) := by
      rw [← Real.exp_add]
    _ = C * Real.exp (-(δ - η) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|) := by
      congr 2
      ring_nf
    _ ≤ C * (Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1)) := by
      have h_exp_le :
          Real.exp (-(δ - η) * (|ξ 0| + |ξ 1|)) ≤ Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) := by
        refine Real.exp_le_exp.mpr ?_
        have : δ / 2 ≤ δ - η := by dsimp [η]; linarith
        have : 0 ≤ |ξ 0| + |ξ 1| := by positivity
        nlinarith
      have h_poly_le : |ξ 0| + |ξ 1| ≤ |ξ 0| + |ξ 1| + 1 := by linarith
      have : Real.exp (-(δ - η) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|) ≤
          Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1) := by
        exact mul_le_mul h_exp_le h_poly_le (by positivity) (by positivity)
      calc C * Real.exp (-(δ - η) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|)
        _ = C * (Real.exp (-(δ - η) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1|)) := by ring
        _ ≤ C * (Real.exp (-(δ / 2) * (|ξ 0| + |ξ 1|)) * (|ξ 0| + |ξ 1| + 1)) :=
          mul_le_mul_of_nonneg_left this hC

lemma bochner_F_eps_integrand_dom (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ z ∈ TubeDomain (LShapeConvexHull r R),
      ∃ (bound : (Fin 2 → ℝ) → ℝ), Integrable bound volume ∧ ∃ s ∈ 𝓝 z,
        (∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun ξ =>
          (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
            Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
          Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) volume) ∧
        Integrable (fun ξ =>
          (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
            Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
          Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) volume ∧
        AEStronglyMeasurable (fun ξ => fderiv ℂ (fun (w : Fin 2 → ℂ) =>
          (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
            Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
          Complex.exp (I * (w 0 * ↑(ξ 0) + w 1 * ↑(ξ 1)))) z) volume ∧
        (∀ᵐ ξ, ∀ w ∈ s, ‖fderiv ℂ (fun (w' : Fin 2 → ℂ) =>
          (bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
            Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1)) *
          Complex.exp (I * (w' 0 * ↑(ξ 0) + w' 1 * ↑(ξ 1)))) w‖ ≤ bound ξ) := by
  intro z hz
  rcases bochner_F_eps_integrand_bound_integrable r R hr hR f hf_holo hf_bound ε hε z hz with
    ⟨bound, bound_int, s, hs, hint, hle⟩
  refine ⟨bound, bound_int, s, hs, ?_, hint, ?_, hle⟩
  · exact Filter.Eventually.of_forall (fun w =>
      bochner_F_eps_integrand_aestronglyMeasurable r R hr hR f hf_holo hf_bound ε hε w)
  · exact bochner_F_eps_integrand_fderiv_aestronglyMeasurable r R hr hR f hf_holo hf_bound ε hε z

lemma bochner_F_eps_holo (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    DifferentiableOn ℂ (bochner_F_eps f ε r R) (TubeDomain (LShapeConvexHull r R)) := by
  let c : (Fin 2 → ℝ) → ℂ := fun ξ =>
    bochner_fourier_transform_eps f ε (fun _ => r / 2) ξ * ↑(Real.exp (r / 2 * ξ 0 + r / 2 * ξ 1))
  have h_dom := bochner_F_eps_integrand_dom r R hr hR f hf_holo hf_bound ε hε
  have h_int := bochner_fourier_integral_holo_of_bound c (TubeDomain (LShapeConvexHull r R)) h_dom
  unfold bochner_F_eps
  have h1 : DifferentiableOn ℂ
      (fun z => (2 * Real.pi)⁻¹ *
        ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))))
      (TubeDomain (LShapeConvexHull r R)) := h_int.const_mul _
  have h2 : DifferentiableOn ℂ
      (fun z => (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
        ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))))
      (TubeDomain (LShapeConvexHull r R)) := h1.const_mul _
  have h_eq : (fun z : Fin 2 → ℂ => (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
      (bochner_fourier_transform_eps f ε (fun x => r / 2) ξ *
        Real.exp (r / 2 * ξ 0 + r / 2 * ξ 1)) *
        Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))) =
      (fun z => (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
        ∫ (ξ : Fin 2 → ℝ), c ξ * Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))))) := by
    ext z
    ring
  rw [h_eq]
  exact h2

lemma bochner_F_eps_eq_standard_fourier_inv (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (z : Fin 2 → ℂ) (hz : z ∈ TubeDomain (LShape r R)) :
    bochner_F_eps f ε r R z =
    (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
      bochner_fourier_transform_eps f ε (fun i => (z i).im) ξ *
      Complex.exp (I * (↑(z 0).re * ↑(ξ 0) + ↑(z 1).re * ↑(ξ 1))) := by
  let y : Fin 2 → ℝ := fun i => (z i).im
  let x : Fin 2 → ℝ := fun i => (z i).re
  have hy : y ∈ LShape r R := hz
  have hy_tube : (fun i => ↑(0 : ℝ) + I * ↑(y i)) ∈ TubeDomain (LShape r R) := by
    simp [TubeDomain, y, hy]
  have hy0 : (fun _ : Fin 2 => r / 2) ∈ LShape r R := by
    unfold LShape
    left
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hy0_tube :
      (fun i => ↑(0 : ℝ) + I * ↑((fun _ : Fin 2 => r / 2) i)) ∈ TubeDomain (LShape r R) := by
    simp [TubeDomain, hy0]
  unfold bochner_F_eps
  refine congrArg ((↑(2 * Real.pi)⁻¹ * ↑(2 * Real.pi)⁻¹ : ℂ) * ·) ?_
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  have h_shift := bochner_fourier_transform_shift_eps r R hr hR f hf_holo hf_bound ε hε
    (fun _ => r/2) y hy0_tube hy_tube ξ
  have h_exp :
      (bochner_fourier_transform_eps f ε (fun _ => r / 2) ξ *
        ↑(Real.exp (r / 2 * ξ 0 + r / 2 * ξ 1))) *
        Complex.exp (I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1))) =
      bochner_fourier_transform_eps f ε y ξ *
      Complex.exp (I * (↑(z 0).re * ↑(ξ 0) + ↑(z 1).re * ↑(ξ 1))) := by
    rw [h_shift]
    rw [mul_assoc]
    refine congrArg (bochner_fourier_transform_eps f ε y ξ * ·) ?_
    have hz_rep : ∀ i, z i = ↑(x i) + I * ↑(y i) := by
      intro i
      dsimp [x, y]
      rw [mul_comm I ↑(z i).im, Complex.re_add_im]
    have h_cancel := fourier_inversion_integrand_cancel x y ξ
    have h_z0 : z 0 = ↑(x 0) + I * ↑(y 0) := hz_rep 0
    have h_z1 : z 1 = ↑(x 1) + I * ↑(y 1) := hz_rep 1
    rw [← h_z0, ← h_z1] at h_cancel
    exact h_cancel
  exact h_exp

noncomputable def fourier_transform_2d (φ : (Fin 2 → ℝ) → ℂ) (ξ : Fin 2 → ℝ) : ℂ :=
  ∫ (x : Fin 2 → ℝ), φ x * Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))

lemma bochner_fourier_transform_eps_eq (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y : Fin 2 → ℝ) :
    bochner_fourier_transform_eps f ε y =
    fourier_transform_2d (fun x => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) := by
  ext ξ
  rfl

open Real FiniteDimensional VectorFourier

lemma euclidean_inner_eq (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma euclidean_smul_apply (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (c • w) i = c * w i := rfl

lemma exp_inner_eq (v w : EuclideanSpace ℝ (Fin 2)) :
    Complex.exp ((↑(-2 * π * ⟪v, w⟫) * Complex.I)) =
    Complex.exp (-I * (↑(v 0) * ↑(((2 * π) • w : EuclideanSpace ℝ (Fin 2)) 0) +
                       ↑(v 1) * ↑(((2 * π) • w : EuclideanSpace ℝ (Fin 2)) 1))) := by
  rw [euclidean_inner_eq]
  congr 1
  simp only [euclidean_smul_apply]
  push_cast
  ring

lemma integral_euclidean_eq_integral (g : (Fin 2 → ℝ) → ℂ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), g v = ∫ x : Fin 2 → ℝ, g x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp' g

lemma integrable_euclidean_iff (g : (Fin 2 → ℝ) → ℂ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) => g v) ↔ Integrable g :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)

lemma fourier_eq_fourier_transform_2d (φ : (Fin 2 → ℝ) → ℂ) (w : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin 2) => φ v) w =
    fourier_transform_2d φ ((2 * π) • w) := by
  rw [fourier_eq']
  dsimp [fourier_transform_2d]
  rw [← integral_euclidean_eq_integral]
  congr 1
  ext v
  rw [exp_inner_eq v w]
  simp only [euclidean_smul_apply, mul_comm]

lemma euclidean_fourierInv_eq (g : EuclideanSpace ℝ (Fin 2) → ℂ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ g x₀ = ∫ w : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((↑(2 * π * ⟪w, x₀⟫) * Complex.I)) * g w := by
  rw [fourierInv_eq]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]

lemma integral_comp_two_pi_smul (H : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ w : EuclideanSpace ℝ (Fin 2), H ((2 * π) • w) =
    (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ := by
  have hR : 0 ≤ 2 * Real.pi := by positivity
  have h := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) H (2 * Real.pi) (hR := hR)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hdim] at h
  rw [h]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma fourier_comp_toLp_integrable (φ : (Fin 2 → ℝ) → ℂ)
    (hφ_hat_int : Integrable (fourier_transform_2d φ)) :
    Integrable (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) => φ v)) := by
  have h_ne : (2 * Real.pi) ≠ 0 := by positivity
  have h_hat_euc : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) => fourier_transform_2d φ ξ) :=
    (integrable_euclidean_iff (fourier_transform_2d φ)).2 hφ_hat_int
  have h_hat_smul : Integrable (fun w : EuclideanSpace ℝ (Fin 2) =>
      fourier_transform_2d φ (((2 * π) • w : EuclideanSpace ℝ (Fin 2)))) :=
    h_hat_euc.comp_smul h_ne
  have h_F_f : 𝓕 (fun v : EuclideanSpace ℝ (Fin 2) => φ v) =
      fun w : EuclideanSpace ℝ (Fin 2) =>
        fourier_transform_2d φ (((2 * π) • w : EuclideanSpace ℝ (Fin 2))) := by
    ext w
    exact fourier_eq_fourier_transform_2d φ w
  rw [h_F_f]
  exact h_hat_smul

lemma fourierInv_fourier_eval (φ : (Fin 2 → ℝ) → ℂ) (x₀ : Fin 2 → ℝ)
    (hφ_cont : Continuous φ)
    (hφ_int : Integrable φ)
    (hφ_hat_int : Integrable (fourier_transform_2d φ)) :
    𝓕⁻ (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) => φ v)) (WithLp.toLp 2 x₀) = φ x₀ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => φ v
  have hf_cont : Continuous f := hφ_cont.comp (PiLp.continuous_ofLp (p := 2) (β := fun _ => ℝ))
  have hf_int : Integrable f := (integrable_euclidean_iff φ).2 hφ_int
  have h_F_int : Integrable (𝓕 f) := fourier_comp_toLp_integrable φ hφ_hat_int
  have h_inv := Continuous.fourierInv_fourier_eq hf_cont hf_int h_F_int
  have h_inv_at := congr_fun h_inv (WithLp.toLp 2 x₀)
  exact h_inv_at

lemma fourierInv_as_integral_2d (φ : (Fin 2 → ℝ) → ℂ) (x₀ : Fin 2 → ℝ) :
    𝓕⁻ (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) => φ v)) (WithLp.toLp 2 x₀) =
    (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
      fourier_transform_2d φ ξ *
      Complex.exp (I * (↑(x₀ 0) * ↑(ξ 0) + ↑(x₀ 1) * ↑(ξ 1))) := by
  let x₀_euc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x₀
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => φ v
  rw [euclidean_fourierInv_eq]
  let H_fin : (Fin 2 → ℝ) → ℂ := fun ξ =>
    Complex.exp (I * (↑(x₀ 0) * ↑(ξ 0) + ↑(x₀ 1) * ↑(ξ 1))) * fourier_transform_2d φ ξ
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ => H_fin ξ
  have h_int_H : (∫ (w : EuclideanSpace ℝ (Fin 2)),
      Complex.exp (↑(2 * π * ⟪w, x₀_euc⟫) * I) * 𝓕 f w) =
      ∫ (w : EuclideanSpace ℝ (Fin 2)), H ((2 * π) • w) := by
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    have h_F_f : 𝓕 f w = fourier_transform_2d φ (((2 * π) • w : EuclideanSpace ℝ (Fin 2))) :=
      fourier_eq_fourier_transform_2d φ w
    rw [h_F_f]
    dsimp [H, H_fin]
    refine congrArg (· * fourier_transform_2d φ (⇑((2 * π) • w))) ?_
    refine congrArg Complex.exp ?_
    rw [euclidean_inner_eq]
    simp only [x₀_euc]
    push_cast
    ring
  rw [h_int_H]
  rw [integral_comp_two_pi_smul H]
  refine congrArg ((↑(2 * π)⁻¹ * ↑(2 * π)⁻¹ : ℂ) * ·) ?_
  dsimp [H]
  rw [integral_euclidean_eq_integral H_fin]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [H_fin]
  ring

lemma fourier_inversion_2d (φ : (Fin 2 → ℝ) → ℂ) (x₀ : Fin 2 → ℝ)
    (hφ_cont : Continuous φ)
    (hφ_int : Integrable φ)
    (hφ_hat_int : Integrable (fourier_transform_2d φ)) :
    (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
      fourier_transform_2d φ ξ *
      Complex.exp (I * (↑(x₀ 0) * ↑(ξ 0) + ↑(x₀ 1) * ↑(ξ 1))) = φ x₀ := by
  rw [← fourierInv_as_integral_2d]
  exact fourierInv_fourier_eval φ x₀ hφ_cont hφ_int hφ_hat_int

lemma bochner_f_eps_cont_of_holo (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (ε : ℝ) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    Continuous (fun x : Fin 2 → ℝ => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) := by
  have hf_cont := bochner_f_cont_of_holo r R f hf_holo y hy
  unfold bochner_f_eps
  have h_exp : Continuous (fun x : Fin 2 → ℝ =>
      Complex.exp (-↑ε * (((x 0 : ℂ) + I * (y 0 : ℂ)) ^ 2 + ((x 1 : ℂ) + I * (y 1 : ℂ)) ^ 2))) := by
    apply Complex.continuous_exp.comp
    apply continuous_const.mul
    apply Continuous.add
    · exact (((Complex.continuous_ofReal.comp (continuous_apply 0)).add continuous_const).pow 2)
    · exact (((Complex.continuous_ofReal.comp (continuous_apply 1)).add continuous_const).pow 2)
  exact hf_cont.mul h_exp

lemma bochner_f_eps_eq_integrand_zero (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (z : Fin 2 → ℂ) :
    bochner_integrand_F f ε 0 z = bochner_f_eps f ε z := by
  unfold bochner_integrand_F
  simp

lemma bochner_f_eps_integrable_of_holo (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    Integrable (fun x : Fin 2 → ℝ => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) := by
  have hint := bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε 0 y hy
  refine hint.congr (ae_of_all _ fun x => ?_)
  dsimp only
  unfold bochner_integrand_F
  simp

lemma bochner_fourier_transform_eps_integrable (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    Integrable
      (fourier_transform_2d (fun x => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i)))) := by
  have h_eq : fourier_transform_2d (fun x => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) =
      bochner_fourier_transform_eps f ε y := (bochner_fourier_transform_eps_eq f ε y).symm
  rw [h_eq]
  have hy_hull : y ∈ LShapeConvexHull r R := subset_convexHull _ _ hy
  rcases bochner_c_eps_local_exp_decay r R hr hR f hf_holo hf_bound ε hε y hy_hull with
    ⟨C, δ, hC, hδ_pos, h_decay⟩
  have h_bound : Integrable (fun ξ : Fin 2 → ℝ => C * Real.exp (-δ * (|ξ 0| + |ξ 1|))) volume :=
    (integrable_exp_neg_abs_2d δ hδ_pos).const_mul C
  have hint := bochner_f_eps_integrable_of_holo r R f hf_holo hf_bound ε hε y hy
  have h_cont_c : Continuous (bochner_fourier_transform_eps f ε y) :=
    continuous_bochner_fourier_transform_eps f ε y hint
  have h_meas : AEStronglyMeasurable (bochner_fourier_transform_eps f ε y) volume :=
    h_cont_c.aestronglyMeasurable
  have h_le : ∀ᵐ ξ,
      ‖bochner_fourier_transform_eps f ε y ξ‖ ≤ C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := by
    apply ae_of_all
    intro ξ
    have hy_tube : (fun i => ↑(0 : ℝ) + Complex.I * ↑(y i)) ∈ TubeDomain (LShape r R) :=
      (mem_TubeDomain_pure_imag (LShape r R) y).mpr hy
    have h_norm_shift := bochner_c_eps_norm_le r R hr hR f hf_holo hf_bound ε hε y hy_tube ξ
    have h_norm_prod :
        ‖bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1))‖ =
        ‖bochner_fourier_transform_eps f ε y ξ‖ * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h_norm_prod_r2 :
        ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
          ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ =
        ‖bochner_fourier_transform_eps f ε y ξ‖ * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
      rw [h_norm_shift, h_norm_prod]
    have h_dec := h_decay ξ
    rw [h_norm_prod_r2] at h_dec
    calc ‖bochner_fourier_transform_eps f ε y ξ‖
      _ = (‖bochner_fourier_transform_eps f ε y ξ‖ * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) *
          Real.exp (-(y 0 * ξ 0 + y 1 * ξ 1)) := by
        rw [mul_assoc, ← Real.exp_add]
        have : (y 0 * ξ 0 + y 1 * ξ 1) + -(y 0 * ξ 0 + y 1 * ξ 1) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-δ * (|ξ 0| + |ξ 1|)) := h_dec
  exact Integrable.mono' h_bound h_meas h_le

lemma bochner_fourier_inversion_2d (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) (x₀ : Fin 2 → ℝ) :
    (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ (ξ : Fin 2 → ℝ),
      bochner_fourier_transform_eps f ε y ξ *
      Complex.exp (I * (↑(x₀ 0) * ↑(ξ 0) + ↑(x₀ 1) * ↑(ξ 1))) =
    bochner_f_eps f ε (fun i => ↑(x₀ i) + I * ↑(y i)) := by
  have h_eq : bochner_fourier_transform_eps f ε y =
      fourier_transform_2d (fun x => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))) :=
    bochner_fourier_transform_eps_eq f ε y
  rw [h_eq]
  let φ : (Fin 2 → ℝ) → ℂ := fun x => bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i))
  exact fourier_inversion_2d φ x₀
    (bochner_f_eps_cont_of_holo r R f hf_holo ε y hy)
    (bochner_f_eps_integrable_of_holo r R f hf_holo hf_bound ε hε y hy)
    (bochner_fourier_transform_eps_integrable r R hr hR f hf_holo hf_bound ε hε y hy)

lemma bochner_F_eps_eq_f (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    EqOn (bochner_F_eps f ε r R) (bochner_f_eps f ε) (TubeDomain (LShape r R)) := by
  intro z hz
  rw [bochner_F_eps_eq_standard_fourier_inv r R hr hR f hf_holo hf_bound ε hε z hz]
  have hy : (fun i => (z i).im) ∈ LShape r R := hz
  have h_inv := bochner_fourier_inversion_2d r R hr hR f hf_holo hf_bound ε hε
    (fun i => (z i).im) hy (fun i => (z i).re)
  have hz_rep : (fun i => ↑((z i).re) + I * ↑((z i).im)) = z := by
    ext i
    rw [mul_comm I, Complex.re_add_im]
  rw [hz_rep] at h_inv
  exact h_inv

lemma bochner_f_eps_tendsto (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) :
    Tendsto (fun ε : ℝ => bochner_f_eps f ε z) (𝓝[>] 0) (𝓝 (f z)) := by
  unfold bochner_f_eps
  have h_exp : Tendsto (fun ε : ℝ => Complex.exp (-↑ε * (z 0 ^ 2 + z 1 ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have h_inner : Tendsto (fun ε : ℝ => - (ε : ℂ) * (z 0 ^ 2 + z 1 ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h_cont : Continuous (fun ε : ℝ => - (ε : ℂ) * (z 0 ^ 2 + z 1 ^ 2)) :=
        (Complex.continuous_ofReal.neg).mul continuous_const
      have ht := h_cont.tendsto (0 : ℝ)
      simp only [Complex.ofReal_zero, neg_zero, zero_mul] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have h_exp_cont := Complex.continuous_exp.tendsto (0 : ℂ)
    rw [Complex.exp_zero] at h_exp_cont
    exact h_exp_cont.comp h_inner
  have h_mul := h_exp.const_mul (f z)
  rw [mul_one] at h_mul
  exact h_mul

lemma bochner_F_eps_tendsto_on_tube (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (h_eq_eps : ∀ ε > 0, EqOn (bochner_F_eps f ε r R) (bochner_f_eps f ε) (TubeDomain (LShape r R)))
    (z : Fin 2 → ℂ) (hz : z ∈ TubeDomain (LShape r R)) :
    Tendsto (fun ε : ℝ => bochner_F_eps f ε r R z) (𝓝[>] 0) (𝓝 (f z)) := by
  have h_eq : (fun ε : ℝ => bochner_F_eps f ε r R z) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => bochner_f_eps f ε z) := by
    apply eventually_nhdsWithin_of_forall
    intro ε hε
    exact h_eq_eps ε hε hz
  exact (bochner_f_eps_tendsto f z).congr' h_eq.symm

noncomputable def bochner_F_limit (f : (Fin 2 → ℂ) → ℂ) (r R : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => bochner_F_eps f ε r R z)

lemma limUnder_congr {X α : Type*} [TopologicalSpace X] [Nonempty X]
    {F : Filter α} {g h : α → X} (h_eq : g =ᶠ[F] h) :
    limUnder F g = limUnder F h := by
  dsimp [limUnder]
  rw [Filter.map_congr h_eq]

lemma bochner_F_limit_eq_on_tube (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (h_eq_eps : ∀ ε > 0,
      EqOn (bochner_F_eps f ε r R) (bochner_f_eps f ε) (TubeDomain (LShape r R))) :
    EqOn (bochner_F_limit f r R) f (TubeDomain (LShape r R)) := by
  intro z hz
  dsimp [bochner_F_limit]
  have h_tendsto := bochner_F_eps_tendsto_on_tube r R f h_eq_eps z hz
  exact h_tendsto.limUnder_eq

lemma differentiableOn_cauchy_integral {f : ℂ → ℂ} {c : ℂ} {R : NNReal}
    (hf : CircleIntegrable f c R) (hR : 0 < R) :
    DifferentiableOn ℂ
      (fun w => (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) (Metric.ball c R) := by
  intro w hw
  have hw' : w ∈ Metric.eball c R := by
    rw [Metric.eball_coe]
    exact hw
  have h_series := hasFPowerSeriesOn_cauchy_integral hf hR
  have h_an : AnalyticAt ℂ (fun w => (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) w :=
    h_series.analyticAt_of_mem hw'
  exact h_an.differentiableAt.differentiableWithinAt

lemma differentiableOn_circleIntegral_sub_inv_smul {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hR : 0 < R) :
    DifferentiableOn ℂ
      (fun w => (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) (Metric.ball c R) := by
  lift R to NNReal using hR.le
  exact differentiableOn_cauchy_integral hf hR

lemma differentiableAt_circleIntegral_sub_inv_smul {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hR : 0 < R) {w : ℂ} (hw : w ∈ Metric.ball c R) :
    DifferentiableAt ℂ (fun w => (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) w := by
  have hd := differentiableOn_circleIntegral_sub_inv_smul hf hR
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)

lemma isOpen_slice0 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U) (z : Fin 2 → ℂ) :
    IsOpen {w : ℂ | (fun i => if i = 0 then w else z 1) ∈ U} := by
  let g : ℂ → (Fin 2 → ℂ) := fun w i => if i = 0 then w else z 1
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    dsimp [g]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  exact hU.preimage hg

lemma exists_ball_subset_slice0 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    (z : Fin 2 → ℂ) (hz : z ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (z 0) ρ ⊆
      {w : ℂ | (fun i => if i = 0 then w else z 1) ∈ U} := by
  have h_open := isOpen_slice0 hU z
  have hz0_mem : z 0 ∈ {w : ℂ | (fun i => if i = 0 then w else z 1) ∈ U} := by
    dsimp
    have hz_eq : (fun i => if i = 0 then z 0 else z 1) = z := by
      ext i
      fin_cases i <;> simp
    rw [hz_eq]
    exact hz
  rcases Metric.isOpen_iff.mp h_open (z 0) hz0_mem with ⟨ρ, hρ, h_sub⟩
  exact ⟨ρ, hρ, h_sub⟩

lemma isOpen_slice1 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U) (z : Fin 2 → ℂ) :
    IsOpen {w : ℂ | (fun i => if i = 1 then w else z 0) ∈ U} := by
  let g : ℂ → (Fin 2 → ℂ) := fun w i => if i = 1 then w else z 0
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    dsimp [g]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  exact hU.preimage hg

lemma exists_ball_subset_slice1 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    (z : Fin 2 → ℂ) (hz : z ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (z 1) ρ ⊆
      {w : ℂ | (fun i => if i = 1 then w else z 0) ∈ U} := by
  have h_open := isOpen_slice1 hU z
  have hz1_mem : z 1 ∈ {w : ℂ | (fun i => if i = 1 then w else z 0) ∈ U} := by
    dsimp
    have hz_eq : (fun i => if i = 1 then z 1 else z 0) = z := by
      ext i
      fin_cases i <;> simp
    rw [hz_eq]
    exact hz
  rcases Metric.isOpen_iff.mp h_open (z 1) hz1_mem with ⟨ρ, hρ, h_sub⟩
  exact ⟨ρ, hρ, h_sub⟩

lemma differentiable_slice_of_cauchy_representation (U : Set (Fin 2 → ℂ))
    (F : (Fin 2 → ℂ) → ℂ)
    (h_slice0 : ∀ z ∈ U, ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧
      z 0 ∈ Metric.ball c R ∧
      ∃ g : ℂ → ℂ, CircleIntegrable g c R ∧
        ∀ w ∈ Metric.ball c R, F (fun i => if i = 0 then w else z 1) =
          (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • g ζ) :
    ∀ z ∈ U, DifferentiableAt ℂ (fun w => F (fun i => if i = 0 then w else z 1)) (z 0) := by
  intro z hz
  rcases h_slice0 z hz with ⟨c, R, hR, hz0, g, hg, hF⟩
  have hd := differentiableAt_circleIntegral_sub_inv_smul hg hR hz0
  have h_nhds : Metric.ball c R ∈ 𝓝 (z 0) := Metric.isOpen_ball.mem_nhds hz0
  have h_eq : (fun w => F (fun i => if i = 0 then w else z 1)) =ᶠ[𝓝 (z 0)]
      (fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • g ζ) := by
    apply Filter.eventually_of_mem h_nhds
    intro w hw
    exact hF w hw
  exact hd.congr_of_eventuallyEq h_eq

lemma differentiable_slice1_of_cauchy_representation (U : Set (Fin 2 → ℂ))
    (F : (Fin 2 → ℂ) → ℂ)
    (h_slice1 : ∀ z ∈ U, ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧
      z 1 ∈ Metric.ball c R ∧
      ∃ g : ℂ → ℂ, CircleIntegrable g c R ∧
        ∀ w ∈ Metric.ball c R, F (fun i => if i = 1 then w else z 0) =
          (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • g ζ) :
    ∀ z ∈ U, DifferentiableAt ℂ (fun w => F (fun i => if i = 1 then w else z 0)) (z 1) := by
  intro z hz
  rcases h_slice1 z hz with ⟨c, R, hR, hz1, g, hg, hF⟩
  have hd := differentiableAt_circleIntegral_sub_inv_smul hg hR hz1
  have h_nhds : Metric.ball c R ∈ 𝓝 (z 1) := Metric.isOpen_ball.mem_nhds hz1
  have h_eq : (fun w => F (fun i => if i = 1 then w else z 0)) =ᶠ[𝓝 (z 1)]
      (fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • g ζ) := by
    apply Filter.eventually_of_mem h_nhds
    intro w hw
    exact hF w hw
  exact hd.congr_of_eventuallyEq h_eq

lemma differentiableOn_of_differentiableAt_all (U : Set (Fin 2 → ℂ))
    (F : (Fin 2 → ℂ) → ℂ) (h_diff : ∀ z ∈ U, DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F U := by
  intro z hz
  exact (h_diff z hz).differentiableWithinAt

lemma bochner_F_eps_slice0_cauchy_rep (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_holo_eps : ∀ ε > 0,
      DifferentiableOn ℂ (bochner_F_eps f ε r R) (TubeDomain (LShapeConvexHull r R)))
    (z : Fin 2 → ℂ) (hz : z ∈ TubeDomain (LShapeConvexHull r R))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧
      z 0 ∈ Metric.ball c ρ ∧
      let F_slice := fun w => bochner_F_eps f ε r R (fun i => if i = 0 then w else z 1)
      CircleIntegrable F_slice c ρ ∧
      ∀ w ∈ Metric.ball c ρ, F_slice w =
        (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, ρ), (ζ - w)⁻¹ • F_slice ζ := by
  have hU_open : IsOpen (TubeDomain (LShapeConvexHull r R)) :=
    isOpen_TubeDomain (isOpen_LShapeConvexHull r R)
  rcases exists_ball_subset_slice0 hU_open z hz with ⟨ρ0, hρ0, h_sub0⟩
  let ρ := ρ0 / 2
  have hρ : 0 < ρ := half_pos hρ0
  refine ⟨z 0, ρ, hρ, Metric.mem_ball_self hρ, ?_⟩
  dsimp
  let F_slice := fun w => bochner_F_eps f ε r R (fun i => if i = 0 then w else z 1)
  have h_cball : Metric.closedBall (z 0) ρ ⊆ Metric.ball (z 0) ρ0 := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    dsimp [ρ] at hw
    linarith
  have h_cball_sub : Metric.closedBall (z 0) ρ ⊆
      {w : ℂ | (fun i => if i = 0 then w else z 1) ∈ TubeDomain (LShapeConvexHull r R)} :=
    h_cball.trans h_sub0
  have h_diff_slice : DifferentiableOn ℂ F_slice (Metric.closedBall (z 0) ρ) := by
    let φ : ℂ → (Fin 2 → ℂ) := fun w i => if i = 0 then w else z 1
    have hφ_diff : Differentiable ℂ φ := by
      apply differentiable_pi.mpr
      intro i
      dsimp [φ]
      split_ifs
      · exact differentiable_id
      · exact differentiable_const _
    have h_comp : F_slice = (bochner_F_eps f ε r R) ∘ φ := rfl
    rw [h_comp]
    apply (h_holo_eps ε hε).comp hφ_diff.differentiableOn h_cball_sub
  have h_ci : CircleIntegrable F_slice (z 0) ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    exact h_diff_slice.continuousOn.mono Metric.sphere_subset_closedBall
  refine ⟨h_ci, ?_⟩
  intro w hw
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_diff_slice hw
  have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  calc F_slice w
    _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ((2 * ↑Real.pi * Complex.I : ℂ) • F_slice w) := by
      rw [← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]
    _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(z 0, ρ), (ζ - w)⁻¹ • F_slice ζ := by
      rw [h_cauchy]

lemma bochner_F_eps_slice1_cauchy_rep (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ)
    (h_holo_eps : ∀ ε > 0,
      DifferentiableOn ℂ (bochner_F_eps f ε r R) (TubeDomain (LShapeConvexHull r R)))
    (z : Fin 2 → ℂ) (hz : z ∈ TubeDomain (LShapeConvexHull r R))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧
      z 1 ∈ Metric.ball c ρ ∧
      let F_slice := fun w => bochner_F_eps f ε r R (fun i => if i = 1 then w else z 0)
      CircleIntegrable F_slice c ρ ∧
      ∀ w ∈ Metric.ball c ρ, F_slice w =
        (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, ρ), (ζ - w)⁻¹ • F_slice ζ := by
  have hU_open : IsOpen (TubeDomain (LShapeConvexHull r R)) :=
    isOpen_TubeDomain (isOpen_LShapeConvexHull r R)
  rcases exists_ball_subset_slice1 hU_open z hz with ⟨ρ0, hρ0, h_sub0⟩
  let ρ := ρ0 / 2
  have hρ : 0 < ρ := half_pos hρ0
  refine ⟨z 1, ρ, hρ, Metric.mem_ball_self hρ, ?_⟩
  dsimp
  let F_slice := fun w => bochner_F_eps f ε r R (fun i => if i = 1 then w else z 0)
  have h_cball : Metric.closedBall (z 1) ρ ⊆ Metric.ball (z 1) ρ0 := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    dsimp [ρ] at hw
    linarith
  have h_cball_sub : Metric.closedBall (z 1) ρ ⊆
      {w : ℂ | (fun i => if i = 1 then w else z 0) ∈ TubeDomain (LShapeConvexHull r R)} :=
    h_cball.trans h_sub0
  have h_diff_slice : DifferentiableOn ℂ F_slice (Metric.closedBall (z 1) ρ) := by
    let φ : ℂ → (Fin 2 → ℂ) := fun w i => if i = 1 then w else z 0
    have hφ_diff : Differentiable ℂ φ := by
      apply differentiable_pi.mpr
      intro i
      dsimp [φ]
      split_ifs
      · exact differentiable_id
      · exact differentiable_const _
    have h_comp : F_slice = (bochner_F_eps f ε r R) ∘ φ := rfl
    rw [h_comp]
    apply (h_holo_eps ε hε).comp hφ_diff.differentiableOn h_cball_sub
  have h_ci : CircleIntegrable F_slice (z 1) ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    exact h_diff_slice.continuousOn.mono Metric.sphere_subset_closedBall
  refine ⟨h_ci, ?_⟩
  intro w hw
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_diff_slice hw
  have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  calc F_slice w
    _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ((2 * ↑Real.pi * Complex.I : ℂ) • F_slice w) := by
      rw [← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]
    _ = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(z 1, ρ), (ζ - w)⁻¹ • F_slice ζ := by
      rw [h_cauchy]

lemma osgood_fin2 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ) (h_cont : ContinuousOn f U)
    (h_diff0 : ∀ z ∈ U,
      DifferentiableAt ℂ (fun w => f (fun i => if i = 0 then w else z 1)) (z 0))
    (h_diff1 : ∀ z ∈ U,
      DifferentiableAt ℂ (fun w => f (fun i => if i = 1 then w else z 0)) (z 1))
    (z : Fin 2 → ℂ) (hz : z ∈ U) : DifferentiableAt ℂ f z := by
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let U' : Set (ℂ × ℂ) := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  let f' : ℂ × ℂ → ℂ := f ∘ e.symm
  have h_cont' : ContinuousOn f' U' :=
    h_cont.comp e.symm.continuous.continuousOn (fun _ hx => hx)
  have h_holo_x : ∀ (y : ℂ), DifferentiableOn ℂ (fun x => f' (x, y)) {x | (x, y) ∈ U'} := by
    intro y x hx
    have hx_U : (e.symm (x, y)) ∈ U := hx
    have hd := h_diff0 (e.symm (x, y)) hx_U
    have heq : (fun w => f' (w, y)) =
        (fun w => f (fun i => if i = 0 then w else (e.symm (x, y)) 1)) := by
      ext w
      change f (e.symm (w, y)) = f (fun i => if i = 0 then w else (e.symm (x, y)) 1)
      congr 1
      ext i
      fin_cases i <;> simp [e]
    rw [heq]
    have hz0 : (e.symm (x, y)) 0 = x := by simp [e]
    rw [← hz0]
    exact hd.differentiableWithinAt
  have h_holo_y : ∀ (x : ℂ), DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'} := by
    intro x y hy
    have hy_U : (e.symm (x, y)) ∈ U := hy
    have hd := h_diff1 (e.symm (x, y)) hy_U
    have heq : (fun w => f' (x, w)) =
        (fun w => f (fun i => if i = 1 then w else (e.symm (x, y)) 0)) := by
      ext w
      change f (e.symm (x, w)) = f (fun i => if i = 1 then w else (e.symm (x, y)) 0)
      congr 1
      ext i
      fin_cases i <;> simp [e]
    rw [heq]
    have hz1 : (e.symm (x, y)) 1 = y := by simp [e]
    rw [← hz1]
    exact hd.differentiableWithinAt
  have h_diff_f' : DifferentiableOn ℂ f' U' := Analysis.osgood_2d hU' f' h_cont' h_holo_x h_holo_y
  have hz_U' : e z ∈ U' := by
    simp only [U', mem_preimage, ContinuousLinearEquiv.symm_apply_apply, hz]
  have hd_at' : DifferentiableAt ℂ f' (e z) :=
    (h_diff_f' (e z) hz_U').differentiableAt (hU'.mem_nhds hz_U')
  have heq : f = f' ∘ e := by
    ext w
    change f w = f (e.symm (e w))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  exact hd_at'.comp z e.differentiableAt

lemma norm_le_on_horizontal_strip_of_bdd {a b C K : ℝ} (hab : a < b)
    {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.im ⁻¹' Set.Ioo a b))
    (hg_cont : ContinuousOn g (Complex.im ⁻¹' Set.Icc a b))
    (hg_bdd : ∀ w : ℂ, w.im ∈ Set.Ioo a b → ‖g w‖ ≤ K)
    (hle_a : ∀ w : ℂ, w.im = a → ‖g w‖ ≤ C)
    (hle_b : ∀ w : ℂ, w.im = b → ‖g w‖ ≤ C)
    {z : ℂ} (hza : a ≤ z.im) (hzb : z.im ≤ b) :
    ‖g z‖ ≤ C := by
  have h_cl : closure (Complex.im ⁻¹' Set.Ioo a b) ⊆ Complex.im ⁻¹' Set.Icc a b :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage Complex.continuous_im)
  have hfd : DiffContOnCl ℂ g (Complex.im ⁻¹' Set.Ioo a b) := ⟨hg_diff, hg_cont.mono h_cl⟩
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      g =O[Filter.comap (abs ∘ Complex.re) Filter.atTop ⊓ 𝓟 (Complex.im ⁻¹' Set.Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.re|)) := by
    refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K 0,
      Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun w hw => ?_)⟩
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hg_bdd w hw).trans (le_max_left K 0)
  exact PhragmenLindelof.horizontal_strip hfd hB hle_a hle_b hza hzb

def bochner_diag_map (z : Fin 2 → ℂ) (w : ℂ) : Fin 2 → ℂ :=
  ![z 0 + w, z 1 - w]

lemma differentiable_bochner_diag_map (z : Fin 2 → ℂ) :
    Differentiable ℂ (bochner_diag_map z) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact (differentiable_const (z 0)).add differentiable_id
  · exact (differentiable_const (z 1)).sub differentiable_id

lemma bochner_diag_map_zero (z : Fin 2 → ℂ) :
    bochner_diag_map z 0 = z := by
  ext i
  fin_cases i <;> simp [bochner_diag_map]

lemma bochner_diag_map_im (z : Fin 2 → ℂ) (w : ℂ) :
    (fun i => (bochner_diag_map z w i).im) = ![(z 0).im + w.im, (z 1).im - w.im] := by
  ext i
  fin_cases i <;> simp [bochner_diag_map]

lemma bochner_F_eps_strip_bdd_fixed_eps (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℂ) {t₁ t₂ : ℝ}
    (ht_hull : ∀ t ∈ Set.Icc t₁ t₂, ![(z 0).im + t, (z 1).im - t] ∈ LShapeConvexHull r R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ →
      ‖bochner_F_eps f ε r R (bochner_diag_map z w)‖ ≤ K := by
  let c : (Fin 2 → ℝ) → ℂ := fun ξ =>
    bochner_fourier_transform_eps f ε (fun _ => r / 2) ξ *
      ↑(Real.exp ((r / 2) * ξ 0 + (r / 2) * ξ 1))
  have h_loc : ∀ t : Set.Icc t₁ t₂, ∃ ρ > 0, ∃ B ≥ 0,
      ∀ w : ℂ, w.im ∈ Metric.ball (t : ℝ) ρ →
        ‖bochner_F_eps f ε r R (bochner_diag_map z w)‖ ≤ B := by
    intro ⟨t, ht⟩
    let yt : Fin 2 → ℝ := ![(z 0).im + t, (z 1).im - t]
    rcases bochner_c_eps_local_exp_decay r R hr hR f hf_holo hf_bound ε hε yt (ht_hull t ht) with
      ⟨Ct, δt, hCt, hδt, h_dec⟩
    let ρ := δt / 4
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hδt2 : 0 < δt / 2 := half_pos hδt
    let g_dom : (Fin 2 → ℝ) → ℝ := fun ξ => Ct * Real.exp (-(δt / 2) * (|ξ 0| + |ξ 1|))
    have hg_int : Integrable g_dom volume := (integrable_exp_neg_abs_2d (δt / 2) hδt2).const_mul Ct
    let B := (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ∫ ξ, g_dom ξ
    have hB : 0 ≤ B := by
      have h_int_nn : 0 ≤ ∫ ξ, g_dom ξ :=
        integral_nonneg fun ξ => mul_nonneg hCt (Real.exp_pos _).le
      dsimp [B]
      positivity
    refine ⟨ρ, hρ, B, hB, ?_⟩
    intro w hw
    have hw_abs : |w.im - t| < δt / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq, ρ] using hw
    unfold bochner_F_eps
    have h_pi_nn : 0 ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ := by positivity
    have h_inv_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_inv_nn]
    refine mul_le_mul_of_nonneg_left ?_ h_pi_nn
    refine norm_integral_le_of_norm_le hg_int (Filter.Eventually.of_forall fun ξ => ?_)
    have hc_eq : bochner_fourier_transform_eps f ε (fun _ => r / 2) ξ *
        ↑(Real.exp (r / 2 * ξ 0 + r / 2 * ξ 1)) = c ξ := rfl
    rw [hc_eq, norm_mul]
    have h_exp_norm : ‖Complex.exp (I * (bochner_diag_map z w 0 * ↑(ξ 0) +
        bochner_diag_map z w 1 * ↑(ξ 1)))‖ =
        Real.exp (-(((z 0).im + w.im) * ξ 0 + ((z 1).im - w.im) * ξ 1)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [bochner_diag_map]
    rw [h_exp_norm]
    have h_diff_im : -(((z 0).im + w.im) * ξ 0 + ((z 1).im - w.im) * ξ 1) ≤
        -(yt 0 * ξ 0 + yt 1 * ξ 1) + (δt / 2) * (|ξ 0| + |ξ 1|) := by
      have h0 : -(w.im - t) * ξ 0 ≤ |w.im - t| * |ξ 0| := by
        calc -(w.im - t) * ξ 0 ≤ |-(w.im - t) * ξ 0| := le_abs_self _
          _ = |w.im - t| * |ξ 0| := by rw [abs_mul, abs_neg]
      have h1 : (w.im - t) * ξ 1 ≤ |w.im - t| * |ξ 1| := by
        calc (w.im - t) * ξ 1 ≤ |(w.im - t) * ξ 1| := le_abs_self _
          _ = |w.im - t| * |ξ 1| := abs_mul _ _
      have h_lin : -(((z 0).im + w.im) * ξ 0 + ((z 1).im - w.im) * ξ 1) =
          -(yt 0 * ξ 0 + yt 1 * ξ 1) + (-(w.im - t) * ξ 0 + (w.im - t) * ξ 1) := by
        dsimp [yt]
        ring
      rw [h_lin]
      have h_nonneg : 0 ≤ |ξ 0| + |ξ 1| := by positivity
      nlinarith
    calc ‖c ξ‖ * Real.exp (-(((z 0).im + w.im) * ξ 0 + ((z 1).im - w.im) * ξ 1))
      _ ≤ ‖c ξ‖ * Real.exp (-(yt 0 * ξ 0 + yt 1 * ξ 1) + (δt / 2) * (|ξ 0| + |ξ 1|)) := by
        gcongr
      _ = (‖c ξ‖ * Real.exp (-(yt 0 * ξ 0 + yt 1 * ξ 1))) *
          Real.exp ((δt / 2) * (|ξ 0| + |ξ 1|)) := by
        rw [Real.exp_add, mul_assoc]
      _ ≤ (Ct * Real.exp (-δt * (|ξ 0| + |ξ 1|))) *
          Real.exp ((δt / 2) * (|ξ 0| + |ξ 1|)) :=
        mul_le_mul_of_nonneg_right (h_dec ξ) (Real.exp_pos _).le
      _ = g_dom ξ := by
        dsimp [g_dom]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  choose ρ hρ B hB hB_bd using h_loc
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Set.Icc t₁ t₂ => Metric.ball (i : ℝ) (ρ i))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ ⟨x, hx⟩)⟩)
  refine ⟨∑ i ∈ s, B i, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro w hw
  have hw_cov := hs hw
  rw [Set.mem_iUnion₂] at hw_cov
  rcases hw_cov with ⟨i, hi_s, hw_ball⟩
  exact (hB_bd i w hw_ball).trans (Finset.single_le_sum (fun j _ => hB j) hi_s)


end Bochner

end QFT
