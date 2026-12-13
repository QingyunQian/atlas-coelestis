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
import Math.SCV.Analysis.OsgoodHartogs

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis
section Phase1MidpointTube

lemma mzParamLim_diag_shift_invariant {D : ℕ} {δ r M : ℝ}
    {U_A U_B : Set (Fin D → ℝ)} {yA yB : Fin D → ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (hFB_bdd : ∀ w ∈ TubeDomain U_B, ‖F_B w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    (h_shift_B : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamMap yA yB z ζ ∈ TubeDomain U_B)
    (h_agree : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ x : Fin 2 → ℝ,
      F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
        F_B (mzParamMap yA yB z (fun k => (x k : ℂ))))
    {z : Fin D → ℂ} (hz : z ∈ TubeDomain (Metric.ball 0 δ))
    {s₁ s₂ : ℝ} (hs₁ : |s₁| < r) (hs₂ : |s₂| < r)
    (hz' : (fun j => z j - (I * ((s₂ - s₁ : ℝ) : ℂ)) * (((yA j + yB j) / 2 : ℝ) : ℂ)) ∈
      TubeDomain (Metric.ball 0 δ)) :
    mzParamLim F_A yA yB
        (fun j => z j - (I * ((s₂ - s₁ : ℝ) : ℂ)) * (((yA j + yB j) / 2 : ℝ) : ℂ))
        (fun _ => I * ((s₂ : ℂ) / 2)) =
      mzParamLim F_A yA yB z (fun _ => I * ((s₁ : ℂ) / 2)) := by
  obtain ⟨hG_holo, _, hG_A, _⟩ := mzParam_limit_props Metric.isOpen_ball hr hM
    hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
  let y₀ : Fin D → ℝ := fun j => (yA j + yB j) / 2
  have h_diag_mem : ∀ μ : ℂ, |μ.im| < r →
      (fun _ : Fin 2 => μ / 2) ∈ TubeDomain (Octahedron 2 r) := by
    intro μ hμ
    change ∑ _ : Fin 2, |(μ / 2).im| < r
    have h_im : (μ / 2).im = μ.im / 2 := by simp
    simp only [h_im, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h_real_shift : ∀ (z₁ : Fin D → ℂ), z₁ ∈ TubeDomain (Metric.ball 0 δ) →
      ∀ (μ₁ : ℂ), |μ₁.im| < r → ∀ (h : ℝ),
        mzParamLim F_A yA yB (fun j => z₁ j - (h : ℂ) * (y₀ j : ℂ))
          (fun _ => (μ₁ + (h : ℂ)) / 2) =
          mzParamLim F_A yA yB z₁ (fun _ => μ₁ / 2) := by
    intro z₁ hz₁ μ₁ hμ₁ h
    have hz₁_norm : ‖fun j => (z₁ j).im‖ < δ := by
      simpa [TubeDomain, Metric.mem_ball, dist_zero_right] using hz₁
    let R_s : ℝ := min ((δ - ‖fun j => (z₁ j).im‖) / (2 * (‖fun j => (z₁ j).im‖ + 1)) + 1)
      ((r - |μ₁.im|) / (2 * (|μ₁.im| + 1)) + 1)
    have hRs_gt : 1 < R_s := by
      have h1 : 0 < (δ - ‖fun j => (z₁ j).im‖) / (2 * (‖fun j => (z₁ j).im‖ + 1)) :=
        div_pos (sub_pos.mpr hz₁_norm) (by positivity)
      have h2 : 0 < (r - |μ₁.im|) / (2 * (|μ₁.im| + 1)) :=
        div_pos (sub_pos.mpr hμ₁) (by positivity)
      dsimp [R_s]
      exact lt_min (by linarith) (by linarith)
    have hRs_z : R_s * ‖fun j => (z₁ j).im‖ < δ := by
      have hle : R_s ≤ (δ - ‖fun j => (z₁ j).im‖) / (2 * (‖fun j => (z₁ j).im‖ + 1)) + 1 :=
        min_le_left _ _
      have hnn : 0 ≤ ‖fun j => (z₁ j).im‖ := norm_nonneg _
      have hden : 0 < 2 * (‖fun j => (z₁ j).im‖ + 1) := by positivity
      have h_mul := mul_le_mul_of_nonneg_right hle hnn
      have h_lt : ((δ - ‖fun j => (z₁ j).im‖) / (2 * (‖fun j => (z₁ j).im‖ + 1)) + 1) *
          ‖fun j => (z₁ j).im‖ < δ := by
        have h_num : (δ - ‖fun j => (z₁ j).im‖) * ‖fun j => (z₁ j).im‖ <
            (δ - ‖fun j => (z₁ j).im‖) * (2 * (‖fun j => (z₁ j).im‖ + 1)) := by nlinarith
        have h_div : (δ - ‖fun j => (z₁ j).im‖) / (2 * (‖fun j => (z₁ j).im‖ + 1)) *
            ‖fun j => (z₁ j).im‖ < δ - ‖fun j => (z₁ j).im‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          exact h_num
        linarith
      exact h_mul.trans_lt h_lt
    have hRs_μ : R_s * |μ₁.im| < r := by
      have hle : R_s ≤ (r - |μ₁.im|) / (2 * (|μ₁.im| + 1)) + 1 := min_le_right _ _
      have hnn : 0 ≤ |μ₁.im| := abs_nonneg _
      have hden : 0 < 2 * (|μ₁.im| + 1) := by positivity
      have h_mul := mul_le_mul_of_nonneg_right hle hnn
      have h_lt : ((r - |μ₁.im|) / (2 * (|μ₁.im| + 1)) + 1) * |μ₁.im| < r := by
        have h_num : (r - |μ₁.im|) * |μ₁.im| < (r - |μ₁.im|) * (2 * (|μ₁.im| + 1)) := by nlinarith
        have h_div : (r - |μ₁.im|) / (2 * (|μ₁.im| + 1)) * |μ₁.im| < r - |μ₁.im| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          exact h_num
        linarith
      exact h_mul.trans_lt h_lt
    let S : Set ℂ := {s : ℂ | |s.re| < R_s}
    have hS_open : IsOpen S :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)
    have hS_conv : Convex ℝ S := by
      intro s₁ hs₁ s₂ hs₂ a b ha hb hab
      simp only [S, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hs₁' : |s₁.re| < R_s := hs₁
      have hs₂' : |s₂.re| < R_s := hs₂
      calc |a * s₁.re + b * s₂.re| ≤ |a * s₁.re| + |b * s₂.re| := abs_add_le _ _
        _ = a * |s₁.re| + b * |s₂.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * R_s + b * R_s := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; nlinarith [hs₂']
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; nlinarith [hs₁']
              · nlinarith [hs₁', hs₂']
        _ = R_s := by nlinarith
    let zMap : ℂ → (Fin D → ℂ) := fun s j => ((z₁ j).re : ℂ) + s * (I * ((z₁ j).im : ℂ))
    let μMap : ℂ → ℂ := fun s => (μ₁.re : ℂ) + s * (I * (μ₁.im : ℂ))
    have hzMap_im : ∀ s j, (zMap s j).im = s.re * (z₁ j).im := fun s j => by
      dsimp [zMap]; simp [Complex.mul_im]
    have hμMap_im : ∀ s, (μMap s).im = s.re * μ₁.im := fun s => by
      dsimp [μMap]; simp [Complex.mul_im]
    have hzMap_in : ∀ s ∈ S, zMap s ∈ TubeDomain (Metric.ball 0 δ) := by
      intro s hs
      change (fun j => (zMap s j).im) ∈ Metric.ball 0 δ
      rw [Metric.mem_ball, dist_zero_right]
      have h_eq : (fun j => (zMap s j).im) = s.re • (fun j => (z₁ j).im) := by
        ext j; exact hzMap_im s j
      rw [h_eq, norm_smul, Real.norm_eq_abs]
      calc |s.re| * ‖fun j => (z₁ j).im‖ ≤ R_s * ‖fun j => (z₁ j).im‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt hs) (norm_nonneg _)
        _ < δ := hRs_z
    have hμMap_in : ∀ s ∈ S, |(μMap s).im| < r := by
      intro s hs
      rw [hμMap_im, abs_mul]
      calc |s.re| * |μ₁.im| ≤ R_s * |μ₁.im| :=
            mul_le_mul_of_nonneg_right (le_of_lt hs) (abs_nonneg _)
        _ < r := hRs_μ
    let φ₁ : ℂ → (Fin D → ℂ) × (Fin 2 → ℂ) :=
      fun s => (fun j => zMap s j - (h : ℂ) * (y₀ j : ℂ), fun _ => (μMap s + (h : ℂ)) / 2)
    let φ₂ : ℂ → (Fin D → ℂ) × (Fin 2 → ℂ) :=
      fun s => (zMap s, fun _ => μMap s / 2)
    have hzMap_diff : Differentiable ℂ zMap :=
      differentiable_pi.mpr fun j =>
        (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    have hμMap_diff : Differentiable ℂ μMap :=
      (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    have hφ₁_diff : Differentiable ℂ φ₁ :=
      (differentiable_pi.mpr fun j =>
        ((differentiable_apply j).comp hzMap_diff).sub (differentiable_const _)).prodMk
        (differentiable_pi.mpr fun _ => (hμMap_diff.add (differentiable_const _)).div_const 2)
    have hφ₂_diff : Differentiable ℂ φ₂ :=
      hzMap_diff.prodMk (differentiable_pi.mpr fun _ => hμMap_diff.div_const 2)
    let g₁ : ℂ → ℂ := fun s => mzParamLim F_A yA yB (φ₁ s).1 (φ₁ s).2
    let g₂ : ℂ → ℂ := fun s => mzParamLim F_A yA yB (φ₂ s).1 (φ₂ s).2
    have hg₁_holo : DifferentiableOn ℂ g₁ S :=
      hG_holo.comp hφ₁_diff.differentiableOn fun s hs => by
        refine ⟨?_, h_diag_mem _ ?_⟩
        · change (fun j => (zMap s j - (h : ℂ) * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
          have h_im_eq : (fun j => (zMap s j - (h : ℂ) * (y₀ j : ℂ)).im) =
              fun j => (zMap s j).im := by ext j; simp
          rw [h_im_eq]; exact hzMap_in s hs
        · simpa using hμMap_in s hs
    have hg₂_holo : DifferentiableOn ℂ g₂ S :=
      hG_holo.comp hφ₂_diff.differentiableOn fun s hs =>
        ⟨hzMap_in s hs, h_diag_mem _ (hμMap_in s hs)⟩
    have h_eq_im_axis : ∀ t : ℝ, g₁ (I * (t : ℂ)) = g₂ (I * (t : ℂ)) := by
      intro t
      have ht_S : I * (t : ℂ) ∈ S := by
        change |(I * (t : ℂ)).re| < R_s
        simp; linarith
      have h_z1_in : (φ₁ (I * (t : ℂ))).1 ∈ TubeDomain (Metric.ball 0 δ) := by
        change (fun j => (zMap (I * (t : ℂ)) j - (h : ℂ) * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
        have h_im_eq : (fun j => (zMap (I * (t : ℂ)) j - (h : ℂ) * (y₀ j : ℂ)).im) =
            fun j => (zMap (I * (t : ℂ)) j).im := by ext j; simp
        rw [h_im_eq]; exact hzMap_in _ ht_S
      have h_z2_in : (φ₂ (I * (t : ℂ))).1 ∈ TubeDomain (Metric.ball 0 δ) := hzMap_in _ ht_S
      have h_μ_im0 : (μMap (I * (t : ℂ))).im = 0 := by rw [hμMap_im]; simp
      have h_f1 : (φ₁ (I * (t : ℂ))).2 ∈ FlatStrip 2 r 0 := by
        refine ⟨?_, fun j _ => ?_⟩
        · simp [φ₁, h_μ_im0, hr]
        · simp [φ₁, h_μ_im0]
      have h_f2 : (φ₂ (I * (t : ℂ))).2 ∈ FlatStrip 2 r 0 := by
        refine ⟨?_, fun j _ => ?_⟩
        · simp [φ₂, h_μ_im0, hr]
        · simp [φ₂, h_μ_im0]
      dsimp only [g₁, g₂]
      rw [hG_A _ h_z1_in _ h_f1, hG_A _ h_z2_in _ h_f2]
      congr 1
      ext j
      simp only [φ₁, φ₂, mzParamMap, y₀, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_ofNat]
      ring
    have h_freq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), g₁ s = g₂ s := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      rcases hU with ⟨V, hV_open, h0V, hV_sub⟩
      rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨η, hη, h_ball⟩
      let s₀ : ℂ := I * ((η / 2 : ℝ) : ℂ)
      have hs₀_ne : s₀ ≠ 0 := by
        intro heq
        have h1 : ‖s₀‖ = η / 2 := by
          dsimp [s₀]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [heq, norm_zero] at h1
        linarith
      have hs₀_V : s₀ ∈ V := h_ball (by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [s₀]
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith)
      exact ⟨s₀, hV_sub ⟨hs₀_V, hs₀_ne⟩, h_eq_im_axis (η / 2)⟩
    have h_eqOn := (hg₁_holo.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
      (hg₂_holo.analyticOnNhd hS_open) hS_conv.isPreconnected
      (by change |(0 : ℂ).re| < R_s; simp; linarith)
      h_freq
    have h1_S : (1 : ℂ) ∈ S := by change |(1 : ℂ).re| < R_s; simp [hRs_gt]
    have h_at1 := h_eqOn h1_S
    have hzMap1 : zMap 1 = z₁ := by
      ext j; dsimp [zMap]; rw [one_mul, mul_comm I, Complex.re_add_im]
    have hμMap1 : μMap 1 = μ₁ := by
      dsimp [μMap]; rw [one_mul, mul_comm I, Complex.re_add_im]
    simpa [g₁, g₂, φ₁, φ₂, hzMap1, hμMap1] using h_at1
  let H : Set ℂ := {w : ℂ |
    (fun j => (z j).im - w.im * y₀ j) ∈ Metric.ball 0 δ ∧ |s₁ + w.im| < r}
  have hH_open : IsOpen H := by
    have h1 : Continuous (fun w : ℂ => fun j : Fin D => (z j).im - w.im * y₀ j) :=
      continuous_pi fun j => continuous_const.sub (Complex.continuous_im.mul continuous_const)
    have h2 : Continuous (fun w : ℂ => |s₁ + w.im|) :=
      continuous_abs.comp (continuous_const.add Complex.continuous_im)
    exact (Metric.isOpen_ball.preimage h1).inter (isOpen_lt h2 continuous_const)
  have hH_conv : Convex ℝ H := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have h_eq : (fun j => (z j).im - (a • w₁ + b • w₂).im * y₀ j) =
          a • (fun j => (z j).im - w₁.im * y₀ j) + b • (fun j => (z j).im - w₂.im * y₀ j) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero]
        have : (z j).im = (a + b) * (z j).im := by rw [hab, one_mul]
        linarith
      rw [h_eq]
      exact (convex_ball (0 : Fin D → ℝ) δ) hw₁.1 hw₂.1 ha hb hab
    · have h_eq : s₁ + (a • w₁ + b • w₂).im = a * (s₁ + w₁.im) + b * (s₁ + w₂.im) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have : s₁ = (a + b) * s₁ := by rw [hab, one_mul]
        linarith
      rw [h_eq]
      calc |a * (s₁ + w₁.im) + b * (s₁ + w₂.im)|
          ≤ |a * (s₁ + w₁.im)| + |b * (s₁ + w₂.im)| := abs_add_le _ _
        _ = a * |s₁ + w₁.im| + b * |s₁ + w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * r + b * r := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; nlinarith [hw₂.2]
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; nlinarith [hw₁.2]
              · nlinarith [hw₁.2, hw₂.2]
        _ = r := by nlinarith
  let ψ : ℂ → (Fin D → ℂ) × (Fin 2 → ℂ) :=
    fun w => (fun j => z j - w * (y₀ j : ℂ), fun _ => (I * (s₁ : ℂ) + w) / 2)
  have hψ_diff : Differentiable ℂ ψ :=
    (differentiable_pi.mpr fun j =>
      (differentiable_const _).sub (differentiable_id.mul (differentiable_const _))).prodMk
      (differentiable_pi.mpr fun _ => ((differentiable_const _).add differentiable_id).div_const 2)
  let Fh : ℂ → ℂ := fun w => mzParamLim F_A yA yB (ψ w).1 (ψ w).2
  have hFh_holo : DifferentiableOn ℂ Fh H :=
    hG_holo.comp hψ_diff.differentiableOn fun w hw => by
      refine ⟨?_, h_diag_mem _ ?_⟩
      · change (fun j => (z j - w * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
        simpa [Complex.sub_im, Complex.mul_im] using hw.1
      · simpa [Complex.add_im, Complex.mul_im] using hw.2
  have h0_H : (0 : ℂ) ∈ H := by
    refine ⟨?_, by simpa using hs₁⟩
    simpa [TubeDomain] using hz
  have h_freq_h : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      Fh w = mzParamLim F_A yA yB z (fun _ => I * ((s₁ : ℂ) / 2)) := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hV_open, h0V, hV_sub⟩
    rcases Metric.isOpen_iff.mp hV_open 0 h0V with ⟨η, hη, h_ball⟩
    let w₀ : ℂ := ((η / 2 : ℝ) : ℂ)
    have hw₀_ne : w₀ ≠ 0 := by
      dsimp [w₀]; exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hw₀_V : w₀ ∈ V := h_ball (by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [w₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    refine ⟨w₀, hV_sub ⟨hw₀_V, hw₀_ne⟩, ?_⟩
    have h_r := h_real_shift z hz (I * (s₁ : ℂ)) (by simpa using hs₁) (η / 2)
    have h_div : (fun _ : Fin 2 => I * (s₁ : ℂ) / 2) = fun _ : Fin 2 => I * ((s₁ : ℂ) / 2) := by
      ext _; ring
    simpa [Fh, ψ, w₀, h_div] using h_r
  have h_eqOn_H := (hFh_holo.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const) hH_conv.isPreconnected h0_H h_freq_h
  have hw_target : I * ((s₂ - s₁ : ℝ) : ℂ) ∈ H := by
    refine ⟨?_, ?_⟩
    · have h_im : (I * ((s₂ - s₁ : ℝ) : ℂ)).im = s₂ - s₁ := by simp
      rw [h_im]
      simpa [TubeDomain, y₀, Complex.sub_im, Complex.mul_im] using hz'
    · have h_im : (I * ((s₂ - s₁ : ℝ) : ℂ)).im = s₂ - s₁ := by simp
      rw [h_im]
      simpa [add_sub_cancel] using hs₂
  have h_res := h_eqOn_H hw_target
  have h_arg2 : (fun _ : Fin 2 => (I * (s₁ : ℂ) + I * ((s₂ - s₁ : ℝ) : ℂ)) / 2) =
      fun _ : Fin 2 => I * ((s₂ : ℂ) / 2) := by
    ext _
    rw [Complex.ofReal_sub]
    ring
  dsimp only [Fh, ψ] at h_res
  rw [h_arg2] at h_res
  exact h_res

lemma exists_midpoint_pair_radius {D : ℕ} {U_A U_B : Set (Fin D → ℝ)}
    (hA_open : IsOpen U_A) (hB_open : IsOpen U_B)
    (hA_conv : Convex ℝ U_A) (hB_conv : Convex ℝ U_B)
    (hA_symm : ∀ y ∈ U_A, -y ∈ U_A) (hB_symm : ∀ y ∈ U_B, -y ∈ U_B)
    (hA_zero : (0 : Fin D → ℝ) ∈ U_A) (hB_zero : (0 : Fin D → ℝ) ∈ U_B)
    {yA yB : Fin D → ℝ} (hyA : yA ∈ U_A) (hyB : yB ∈ U_B) :
    ∃ r > (1 : ℝ), ∃ δ > (0 : ℝ),
      Metric.ball (0 : Fin D → ℝ) δ ⊆ U_A ∩ U_B ∧
      (∀ w ∈ Metric.ball (0 : Fin D → ℝ) δ, ∀ t ∈ Set.Ioo (-r) r, w + t • yA ∈ U_A) ∧
      (∀ w ∈ Metric.ball (0 : Fin D → ℝ) δ, ∀ t ∈ Set.Ioo (-r) r, w + t • yB ∈ U_B) := by
  have h_scale_A : ∃ rA > (1 : ℝ), rA • yA ∈ U_A := by
    have h_cont : Continuous (fun t : ℝ => t • yA) := continuous_id.smul continuous_const
    have h_open : IsOpen ((fun t : ℝ => t • yA) ⁻¹' U_A) := hA_open.preimage h_cont
    have h1_mem : (1 : ℝ) ∈ (fun t : ℝ => t • yA) ⁻¹' U_A := by simpa using hyA
    rcases Metric.isOpen_iff.mp h_open 1 h1_mem with ⟨ε, hε, hsub⟩
    refine ⟨1 + ε / 2, by linarith, hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 + ε / 2 - 1)]
    linarith
  have h_scale_B : ∃ rB > (1 : ℝ), rB • yB ∈ U_B := by
    have h_cont : Continuous (fun t : ℝ => t • yB) := continuous_id.smul continuous_const
    have h_open : IsOpen ((fun t : ℝ => t • yB) ⁻¹' U_B) := hB_open.preimage h_cont
    have h1_mem : (1 : ℝ) ∈ (fun t : ℝ => t • yB) ⁻¹' U_B := by simpa using hyB
    rcases Metric.isOpen_iff.mp h_open 1 h1_mem with ⟨ε, hε, hsub⟩
    refine ⟨1 + ε / 2, by linarith, hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < 1 + ε / 2 - 1)]
    linarith
  rcases h_scale_A with ⟨rA, hrA, hrA_mem⟩
  rcases h_scale_B with ⟨rB, hrB, hrB_mem⟩
  let r : ℝ := min rA rB
  have hr_gt1 : 1 < r := lt_min hrA hrB
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_yA : r • yA ∈ U_A := by
    have h_eq : r • yA = (1 - r / rA) • (0 : Fin D → ℝ) + (r / rA) • (rA • yA) := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (by linarith)]
    rw [h_eq]
    refine hA_conv hA_zero hrA_mem ?_ (by positivity) (by ring)
    have hle : r ≤ rA := min_le_left _ _
    have hdiv : r / rA ≤ 1 := (div_le_one (by linarith)).mpr hle
    linarith
  have hr_yB : r • yB ∈ U_B := by
    have h_eq : r • yB = (1 - r / rB) • (0 : Fin D → ℝ) + (r / rB) • (rB • yB) := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (by linarith)]
    rw [h_eq]
    refine hB_conv hB_zero hrB_mem ?_ (by positivity) (by ring)
    have hle : r ≤ rB := min_le_right _ _
    have hdiv : r / rB ≤ 1 := (div_le_one (by linarith)).mpr hle
    linarith
  rcases Metric.isOpen_iff.mp (hA_open.inter hB_open) 0 ⟨hA_zero, hB_zero⟩ with ⟨δ₀, hδ₀, hsub₀⟩
  rcases Metric.isOpen_iff.mp hA_open (r • yA) hr_yA with ⟨δ₁, hδ₁, hsub₁⟩
  rcases Metric.isOpen_iff.mp hA_open (-(r • yA)) (hA_symm _ hr_yA) with ⟨δ₂, hδ₂, hsub₂⟩
  rcases Metric.isOpen_iff.mp hB_open (r • yB) hr_yB with ⟨δ₃, hδ₃, hsub₃⟩
  rcases Metric.isOpen_iff.mp hB_open (-(r • yB)) (hB_symm _ hr_yB) with ⟨δ₄, hδ₄, hsub₄⟩
  let δ : ℝ := min δ₀ (min (min δ₁ δ₂) (min δ₃ δ₄))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
  refine ⟨r, hr_gt1, δ, hδ_pos, ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₀
  · intro w hw t ht
    have hw_norm : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_pos : w + r • yA ∈ U_A := hsub₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hw_norm.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hw_neg : w - r • yA ∈ U_A := hsub₂ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
      exact hw_norm.trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have h_comb : w + t • yA =
        ((r + t) / (2 * r)) • (w + r • yA) + ((r - t) / (2 * r)) • (w - r • yA) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr_pos.ne']
      ring
    rw [h_comb]
    refine hA_conv hw_pos hw_neg (div_nonneg (by linarith [ht.1]) (by positivity))
      (div_nonneg (by linarith [ht.2]) (by positivity)) ?_
    field_simp [hr_pos.ne']
    ring
  · intro w hw t ht
    have hw_norm : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_pos : w + r • yB ∈ U_B := hsub₃ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hw_norm.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hw_neg : w - r • yB ∈ U_B := hsub₄ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
      exact hw_norm.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h_comb : w + t • yB =
        ((r + t) / (2 * r)) • (w + r • yB) + ((r - t) / (2 * r)) • (w - r • yB) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr_pos.ne']
      ring
    rw [h_comb]
    refine hB_conv hw_pos hw_neg (div_nonneg (by linarith [ht.1]) (by positivity))
      (div_nonneg (by linarith [ht.2]) (by positivity)) ?_
    field_simp [hr_pos.ne']
    ring

theorem symmetric_tube_midpoint_extension {D : ℕ} {U_A U_B : Set (Fin D → ℝ)} {M : ℝ}
    (hA_open : IsOpen U_A) (hB_open : IsOpen U_B)
    (hA_conv : Convex ℝ U_A) (hB_conv : Convex ℝ U_B)
    (hA_symm : ∀ y ∈ U_A, -y ∈ U_A) (hB_symm : ∀ y ∈ U_B, -y ∈ U_B)
    (hA_zero : (0 : Fin D → ℝ) ∈ U_A) (hB_zero : (0 : Fin D → ℝ) ∈ U_B)
    (hM : 0 ≤ M)
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ z ∈ TubeDomain U_A, ‖F_A z‖ ≤ M)
    (hFB_bdd : ∀ z ∈ TubeDomain U_B, ‖F_B z‖ ≤ M)
    (h_agree : ∀ z ∈ TubeDomain (U_A ∩ U_B), F_A z = F_B z) :
    ∃ F : (Fin D → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain (MidpointSet U_A U_B)) ∧
      (∀ z ∈ TubeDomain (MidpointSet U_A U_B), ‖F z‖ ≤ M) ∧
      (∀ z ∈ TubeDomain (U_A ∩ U_B), F z = F_A z) ∧
      (∀ z ∈ TubeDomain (MidpointSet U_A U_B ∩ U_A), F z = F_A z) ∧
      (∀ z ∈ TubeDomain (MidpointSet U_A U_B ∩ U_B), F z = F_B z) := by
  classical
  have h_local : ∀ yA ∈ U_A, ∀ yB ∈ U_B,
      ∃ (T : Set (Fin D → ℝ)) (G : (Fin D → ℂ) → ℂ) (δ : ℝ),
        IsOpen T ∧ Convex ℝ T ∧ (0 : Fin D → ℝ) ∈ T ∧
        ((fun j => (yA j + yB j) / 2) ∈ T) ∧
        0 < δ ∧ Metric.ball (0 : Fin D → ℝ) δ ⊆ T ∩ (U_A ∩ U_B) ∧
        DifferentiableOn ℂ G (TubeDomain T) ∧
        (∀ w ∈ TubeDomain T, ‖G w‖ ≤ M) ∧
        (∀ w ∈ TubeDomain (Metric.ball 0 δ), G w = F_A w) := by
    intro yA hyA yB hyB
    obtain ⟨r, hr1, δ, hδ, hball_sub, hshiftA, hshiftB⟩ :=
      exists_midpoint_pair_radius hA_open hB_open hA_conv hB_conv hA_symm hB_symm hA_zero hB_zero
        hyA hyB
    have hr : 0 < r := zero_lt_one.trans hr1
    let y₀ : Fin D → ℝ := fun j => (yA j + yB j) / 2
    have h_shA : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ ζ ∈ FlatStrip 2 r 0,
        mzParamMap yA yB z ζ ∈ TubeDomain U_A := by
      intro z hz ζ hζ
      change (fun j => (mzParamMap yA yB z ζ j).im) ∈ U_A
      have h_eq : (fun j => (mzParamMap yA yB z ζ j).im) =
          (fun j => (z j).im) + (ζ 0).im • yA := by
        ext j; rw [mzParamMap_im, hζ.2 1 (by decide)]; simp
      rw [h_eq]
      exact hshiftA (fun j => (z j).im) hz (ζ 0).im (abs_lt.mp hζ.1)
    have h_shB : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ ζ ∈ FlatStrip 2 r 1,
        mzParamMap yA yB z ζ ∈ TubeDomain U_B := by
      intro z hz ζ hζ
      change (fun j => (mzParamMap yA yB z ζ j).im) ∈ U_B
      have h_eq : (fun j => (mzParamMap yA yB z ζ j).im) =
          (fun j => (z j).im) + (ζ 1).im • yB := by
        ext j; rw [mzParamMap_im, hζ.2 0 (by decide)]; simp
      rw [h_eq]
      exact hshiftB (fun j => (z j).im) hz (ζ 1).im (abs_lt.mp hζ.1)
    have h_agr : ∀ z ∈ TubeDomain (Metric.ball 0 δ), ∀ x : Fin 2 → ℝ,
        F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
          F_B (mzParamMap yA yB z (fun k => (x k : ℂ))) := by
      intro z hz x
      refine h_agree _ ?_
      change (fun j => (mzParamMap yA yB z (fun k => (x k : ℂ)) j).im) ∈ U_A ∩ U_B
      have h_eq : (fun j => (mzParamMap yA yB z (fun k => (x k : ℂ)) j).im) =
          fun j => (z j).im := by ext j; rw [mzParamMap_im]; simp
      rw [h_eq]
      exact hball_sub hz
    obtain ⟨hL_holo, hL_bdd, hL_A, _⟩ := mzParam_limit_props Metric.isOpen_ball hr hM
      hFA_holo hFB_holo hFA_bdd hFB_bdd h_shA h_shB h_agr
    let T : Set (Fin D → ℝ) := {y : Fin D → ℝ | ∃ t ∈ Set.Ioo (-r) r, y - t • y₀ ∈ Metric.ball 0 δ}
    have hT_open : IsOpen T := by
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨t, ht, hyt⟩
      let S_t : Set (Fin D → ℝ) := {y' | y' - t • y₀ ∈ Metric.ball 0 δ}
      refine ⟨S_t, fun y' hy' => ⟨t, ht, hy'⟩,
        Metric.isOpen_ball.preimage (continuous_id.sub continuous_const), hyt⟩
    have hT_conv : Convex ℝ T := by
      rintro y₁ ⟨t₁, ht₁, hy₁⟩ y₂ ⟨t₂, ht₂, hy₂⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
      · exact convex_Ioo (-r) r ht₁ ht₂ ha hb hab
      · have h_eq : (a • y₁ + b • y₂) - (a * t₁ + b * t₂) • y₀ =
            a • (y₁ - t₁ • y₀) + b • (y₂ - t₂ • y₀) := by
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h_eq]
        exact (convex_ball (0 : Fin D → ℝ) δ) hy₁ hy₂ ha hb hab
    have h0_T : (0 : Fin D → ℝ) ∈ T := ⟨0, ⟨by linarith, hr⟩, by simp [hδ]⟩
    have hy₀_T : y₀ ∈ T := ⟨1, ⟨by linarith, hr1⟩, by simp [hδ]⟩
    have hball_T : Metric.ball (0 : Fin D → ℝ) δ ⊆ T :=
      fun y hy => ⟨0, ⟨by linarith, hr⟩, by simpa using hy⟩
    let G : (Fin D → ℂ) → ℂ := fun w =>
      if h : ∃ t ∈ Set.Ioo (-r) r, (fun j => (w j).im) - t • y₀ ∈ Metric.ball 0 δ then
        let t := Classical.choose h
        mzParamLim F_A yA yB (fun j => w j - (I * (t : ℂ)) * (y₀ j : ℂ))
          (fun _ => I * ((t : ℂ) / 2))
      else 0
    have hG_eval : ∀ w : Fin D → ℂ, ∀ t ∈ Set.Ioo (-r) r,
        (fun j => (w j).im) - t • y₀ ∈ Metric.ball 0 δ →
        G w = mzParamLim F_A yA yB (fun j => w j - (I * (t : ℂ)) * (y₀ j : ℂ))
          (fun _ => I * ((t : ℂ) / 2)) := by
      intro w t ht hwt
      have hex : ∃ s ∈ Set.Ioo (-r) r, (fun j => (w j).im) - s • y₀ ∈ Metric.ball 0 δ :=
        ⟨t, ht, hwt⟩
      dsimp only [G]
      simp only [hex, ↓reduceDIte]
      set t₀ := Classical.choose hex
      have ht₀ : t₀ ∈ Set.Ioo (-r) r := (Classical.choose_spec hex).1
      have hwt₀ : (fun j => (w j).im) - t₀ • y₀ ∈ Metric.ball 0 δ := (Classical.choose_spec hex).2
      let z₁ : Fin D → ℂ := fun j => w j - (I * (t : ℂ)) * (y₀ j : ℂ)
      have hz₁_in : z₁ ∈ TubeDomain (Metric.ball 0 δ) := by
        change (fun j => (z₁ j).im) ∈ Metric.ball 0 δ
        have h_im_eq : (fun j => (z₁ j).im) = (fun j => (w j).im) - t • y₀ := by
          ext j; simp [z₁, Complex.mul_im]
        rw [h_im_eq]; exact hwt
      have hz₂_eq : (fun j => z₁ j - (I * ((t₀ - t : ℝ) : ℂ)) * (((yA j + yB j) / 2 : ℝ) : ℂ)) =
          fun j => w j - (I * (t₀ : ℂ)) * (y₀ j : ℂ) := by
        ext j; dsimp [z₁, y₀]; rw [Complex.ofReal_sub]; ring
      have hz₂_in : (fun j => z₁ j - (I * ((t₀ - t : ℝ) : ℂ)) * (((yA j + yB j) / 2 : ℝ) : ℂ)) ∈
          TubeDomain (Metric.ball 0 δ) := by
        rw [hz₂_eq]
        change (fun j => (w j - (I * (t₀ : ℂ)) * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
        have h_im_eq : (fun j => (w j - (I * (t₀ : ℂ)) * (y₀ j : ℂ)).im) =
            (fun j => (w j).im) - t₀ • y₀ := by ext j; simp [Complex.mul_im]
        rw [h_im_eq]; exact hwt₀
      have h_inv := mzParamLim_diag_shift_invariant hr hM hFA_holo hFB_holo hFA_bdd hFB_bdd
        h_shA h_shB h_agr hz₁_in (abs_lt.mpr ht) (abs_lt.mpr ht₀) hz₂_in
      rw [hz₂_eq] at h_inv
      exact h_inv
    have hG_holo : DifferentiableOn ℂ G (TubeDomain T) := by
      intro w₀ hw₀
      rcases hw₀ with ⟨t, ht, hwt⟩
      let V : Set (Fin D → ℂ) :=
        {w : Fin D → ℂ | (fun j => (w j).im) - t • y₀ ∈ Metric.ball 0 δ}
      have hV_open : IsOpen V :=
        Metric.isOpen_ball.preimage
          ((continuous_pi fun j => Complex.continuous_im.comp (continuous_apply j)).sub
            continuous_const)
      have hw₀_V : w₀ ∈ V := hwt
      let φ : (Fin D → ℂ) → (Fin D → ℂ) × (Fin 2 → ℂ) :=
        fun w => (fun j => w j - (I * (t : ℂ)) * (y₀ j : ℂ), fun _ => I * ((t : ℂ) / 2))
      have hφ_diff : Differentiable ℂ φ :=
        (differentiable_pi.mpr fun j =>
          (differentiable_apply j).sub (differentiable_const _)).prodMk (differentiable_const _)
      have h_comp : DifferentiableOn ℂ (fun w => mzParamLim F_A yA yB (φ w).1 (φ w).2) V :=
        hL_holo.comp hφ_diff.differentiableOn fun w hw => by
          refine ⟨?_, ?_⟩
          · change (fun j => (w j - (I * (t : ℂ)) * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
            have h_im_eq : (fun j => (w j - (I * (t : ℂ)) * (y₀ j : ℂ)).im) =
                (fun j => (w j).im) - t • y₀ := by ext j; simp [Complex.mul_im]
            rw [h_im_eq]; exact hw
          · change ∑ _ : Fin 2, |(I * ((t : ℂ) / 2)).im| < r
            have h_im : (I * ((t : ℂ) / 2)).im = t / 2 := by simp
            simp only [h_im, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith [abs_lt.mpr ht]
      have h_da : DifferentiableAt ℂ (fun w => mzParamLim F_A yA yB (φ w).1 (φ w).2) w₀ :=
        (h_comp w₀ hw₀_V).differentiableAt (hV_open.mem_nhds hw₀_V)
      have h_ev : G =ᶠ[𝓝 w₀] fun w => mzParamLim F_A yA yB (φ w).1 (φ w).2 :=
        Filter.eventually_of_mem (hV_open.mem_nhds hw₀_V) fun w hw => hG_eval w t ht hw
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
    have hG_bdd : ∀ w ∈ TubeDomain T, ‖G w‖ ≤ M := by
      rintro w ⟨t, ht, hwt⟩
      rw [hG_eval w t ht hwt]
      refine hL_bdd _ ?_ _ ?_
      · change (fun j => (w j - (I * (t : ℂ)) * (y₀ j : ℂ)).im) ∈ Metric.ball 0 δ
        have h_im_eq : (fun j => (w j - (I * (t : ℂ)) * (y₀ j : ℂ)).im) =
            (fun j => (w j).im) - t • y₀ := by ext j; simp [Complex.mul_im]
        rw [h_im_eq]; exact hwt
      · change ∑ _ : Fin 2, |(I * ((t : ℂ) / 2)).im| < r
        have h_im : (I * ((t : ℂ) / 2)).im = t / 2 := by simp
        simp only [h_im, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [abs_lt.mpr ht]
    have hG_eqA : ∀ w ∈ TubeDomain (Metric.ball 0 δ), G w = F_A w := by
      intro w hw
      rw [hG_eval w 0 ⟨by linarith, hr⟩ (by simpa [TubeDomain] using hw)]
      have h0_flat : (fun _ : Fin 2 => I * ((0 : ℂ) / 2)) ∈ FlatStrip 2 r 0 := by
        refine ⟨by simp [hr], fun _ _ => by simp⟩
      have h_eq := hL_A w hw _ h0_flat
      have h_w_eq : (fun j => w j - (I * ((0 : ℝ) : ℂ)) * (y₀ j : ℂ)) = w := by ext j; simp
      have h_map_eq : mzParamMap yA yB w (fun _ : Fin 2 => I * ((0 : ℂ) / 2)) = w := by
        ext j; simp [mzParamMap]
      rw [h_w_eq]
      simp only [Complex.ofReal_zero]
      rw [h_eq, h_map_eq]
    exact ⟨T, G, δ, hT_open, hT_conv, h0_T, hy₀_T, hδ,
      fun y hy => ⟨hball_T hy, hball_sub hy⟩, hG_holo, hG_bdd, hG_eqA⟩
  let P : Set ((Fin D → ℝ) × (Fin D → ℝ)) := U_A ×ˢ U_B
  let chartT : ∀ p : (Fin D → ℝ) × (Fin D → ℝ), p ∈ P → Set (Fin D → ℝ) :=
    fun p hp => Classical.choose (h_local p.1 hp.1 p.2 hp.2)
  let chartG : ∀ p : (Fin D → ℝ) × (Fin D → ℝ), p ∈ P → (Fin D → ℂ) → ℂ :=
    fun p hp => Classical.choose (Classical.choose_spec (h_local p.1 hp.1 p.2 hp.2))
  let chartδ : ∀ p : (Fin D → ℝ) × (Fin D → ℝ), p ∈ P → ℝ :=
    fun p hp => Classical.choose (Classical.choose_spec
      (Classical.choose_spec (h_local p.1 hp.1 p.2 hp.2)))
  have hchart_spec : ∀ p (hp : p ∈ P),
      IsOpen (chartT p hp) ∧ Convex ℝ (chartT p hp) ∧ (0 : Fin D → ℝ) ∈ chartT p hp ∧
      ((fun j => (p.1 j + p.2 j) / 2) ∈ chartT p hp) ∧
      0 < chartδ p hp ∧ Metric.ball (0 : Fin D → ℝ) (chartδ p hp) ⊆ chartT p hp ∩ (U_A ∩ U_B) ∧
      DifferentiableOn ℂ (chartG p hp) (TubeDomain (chartT p hp)) ∧
      (∀ w ∈ TubeDomain (chartT p hp), ‖chartG p hp w‖ ≤ M) ∧
      (∀ w ∈ TubeDomain (Metric.ball 0 (chartδ p hp)), chartG p hp w = F_A w) :=
    fun p hp => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h_local p.1 hp.1 p.2 hp.2)))
  have h_chart_agree : ∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P),
      ∀ w ∈ TubeDomain (chartT p₁ hp₁ ∩ chartT p₂ hp₂), chartG p₁ hp₁ w = chartG p₂ hp₂ w := by
    intro p₁ hp₁ p₂ hp₂ w hw
    obtain ⟨hT1_o, hT1_c, h0_1, _, hδ1, _, hG1_h, _, hG1_A⟩ := hchart_spec p₁ hp₁
    obtain ⟨hT2_o, hT2_c, h0_2, _, hδ2, _, hG2_h, _, hG2_A⟩ := hchart_spec p₂ hp₂
    let δm : ℝ := min (chartδ p₁ hp₁) (chartδ p₂ hp₂)
    have hδm : 0 < δm := lt_min hδ1 hδ2
    have h_star : ∀ y ∈ chartT p₁ hp₁ ∩ chartT p₂ hp₂, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        s • y ∈ chartT p₁ hp₁ ∩ chartT p₂ hp₂ := by
      intro y hy s hs
      have h_eq : s • y = (1 - s) • (0 : Fin D → ℝ) + s • y := by rw [smul_zero, zero_add]
      rw [h_eq]
      exact ⟨hT1_c h0_1 hy.1 (by linarith [hs.2]) hs.1 (by ring),
        hT2_c h0_2 hy.2 (by linarith [hs.2]) hs.1 (by ring)⟩
    have h_eq_ball : Set.EqOn (chartG p₁ hp₁) (chartG p₂ hp₂) (TubeDomain (Metric.ball 0 δm)) := by
      intro z hz
      have hz' : (fun j => (z j).im) ∈ Metric.ball 0 δm := hz
      have hz1 : z ∈ TubeDomain (Metric.ball 0 (chartδ p₁ hp₁)) :=
        Metric.ball_subset_ball (min_le_left (chartδ p₁ hp₁) (chartδ p₂ hp₂)) hz'
      have hz2 : z ∈ TubeDomain (Metric.ball 0 (chartδ p₂ hp₂)) :=
        Metric.ball_subset_ball (min_le_right (chartδ p₁ hp₁) (chartδ p₂ hp₂)) hz'
      rw [hG1_A z hz1, hG2_A z hz2]
    exact tubeDomain_eqOn_of_starShaped (hT1_o.inter hT2_o) hδm h_star
      (hG1_h.mono fun _ h => h.1) (hG2_h.mono fun _ h => h.2) h_eq_ball hw
  let F : (Fin D → ℂ) → ℂ := fun w =>
    if h : ∃ p : (Fin D → ℝ) × (Fin D → ℝ), ∃ hp : p ∈ P, w ∈ TubeDomain (chartT p hp) then
      let p := Classical.choose h
      let hp := Classical.choose (Classical.choose_spec h)
      chartG p hp w
    else 0
  have hF_eval : ∀ p (hp : p ∈ P), ∀ w ∈ TubeDomain (chartT p hp), F w = chartG p hp w := by
    intro p hp w hw
    have hex : ∃ q : (Fin D → ℝ) × (Fin D → ℝ), ∃ hq : q ∈ P, w ∈ TubeDomain (chartT q hq) :=
      ⟨p, hp, hw⟩
    dsimp only [F]
    simp only [hex, ↓reduceDIte]
    set q := Classical.choose hex
    set hq := Classical.choose (Classical.choose_spec hex)
    have hwq : w ∈ TubeDomain (chartT q hq) := Classical.choose_spec (Classical.choose_spec hex)
    exact h_chart_agree q hq p hp w ⟨hwq, hw⟩
  have h_mid_cover : ∀ w ∈ TubeDomain (MidpointSet U_A U_B),
      ∃ p : (Fin D → ℝ) × (Fin D → ℝ), ∃ hp : p ∈ P, w ∈ TubeDomain (chartT p hp) := by
    rintro w ⟨yA, hyA, yB, hyB, hy_eq⟩
    have hp : (yA, yB) ∈ P := ⟨hyA, hyB⟩
    refine ⟨(yA, yB), hp, ?_⟩
    change (fun j => (w j).im) ∈ chartT (yA, yB) hp
    have h_mid_eq : (fun j => (w j).im) = fun j => (yA j + yB j) / 2 := by
      rw [hy_eq]; ext j; simp; ring
    rw [h_mid_eq]
    exact (hchart_spec (yA, yB) hp).2.2.2.1
  have hF_holo : DifferentiableOn ℂ F (TubeDomain (MidpointSet U_A U_B)) := by
    intro w₀ hw₀
    obtain ⟨p, hp, hwp⟩ := h_mid_cover w₀ hw₀
    have hT_open : IsOpen (TubeDomain (chartT p hp)) :=
      isOpen_TubeDomain (hchart_spec p hp).1
    have h_da : DifferentiableAt ℂ (chartG p hp) w₀ :=
      ((hchart_spec p hp).2.2.2.2.2.2.1 w₀ hwp).differentiableAt (hT_open.mem_nhds hwp)
    have h_ev : F =ᶠ[𝓝 w₀] chartG p hp :=
      Filter.eventually_of_mem (hT_open.mem_nhds hwp) fun w hw => hF_eval p hp w hw
    exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
  have hF_bdd : ∀ w ∈ TubeDomain (MidpointSet U_A U_B), ‖F w‖ ≤ M := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := h_mid_cover w hw
    rw [hF_eval p hp w hwp]
    exact (hchart_spec p hp).2.2.2.2.2.2.2.1 w hwp
  have h0_P : ((0 : Fin D → ℝ), (0 : Fin D → ℝ)) ∈ P := ⟨hA_zero, hB_zero⟩
  let δ₀ : ℝ := chartδ (0, 0) h0_P
  have hδ₀_pos : 0 < δ₀ := (hchart_spec (0, 0) h0_P).2.2.2.2.1
  have hF_ball : Set.EqOn F F_A (TubeDomain (Metric.ball 0 δ₀)) := by
    intro w hw
    have hwT : w ∈ TubeDomain (chartT (0, 0) h0_P) :=
      ((hchart_spec (0, 0) h0_P).2.2.2.2.2.1 hw).1
    rw [hF_eval (0, 0) h0_P w hwT]
    exact (hchart_spec (0, 0) h0_P).2.2.2.2.2.2.2.2 w hw
  have hF_ball_B : Set.EqOn F F_B (TubeDomain (Metric.ball 0 δ₀)) := by
    intro w hw
    rw [hF_ball hw]
    exact h_agree w ((hchart_spec (0, 0) h0_P).2.2.2.2.2.1 hw).2
  have hMid_open : IsOpen (MidpointSet U_A U_B) := isOpen_midpointSet hB_open
  have hMid_conv : Convex ℝ (MidpointSet U_A U_B) := convex_midpointSet hA_conv hB_conv
  have h0_Mid : (0 : Fin D → ℝ) ∈ MidpointSet U_A U_B :=
    inter_subset_midpointSet ⟨hA_zero, hB_zero⟩
  have hF_eq_A : ∀ w ∈ TubeDomain (MidpointSet U_A U_B ∩ U_A), F w = F_A w := by
    have h_star : ∀ y ∈ MidpointSet U_A U_B ∩ U_A, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        s • y ∈ MidpointSet U_A U_B ∩ U_A := by
      intro y hy s hs
      have h_eq : s • y = (1 - s) • (0 : Fin D → ℝ) + s • y := by rw [smul_zero, zero_add]
      rw [h_eq]
      exact ⟨hMid_conv h0_Mid hy.1 (by linarith [hs.2]) hs.1 (by ring),
        hA_conv hA_zero hy.2 (by linarith [hs.2]) hs.1 (by ring)⟩
    exact tubeDomain_eqOn_of_starShaped (hMid_open.inter hA_open) hδ₀_pos h_star
      (hF_holo.mono fun _ h => h.1) (hFA_holo.mono fun _ h => h.2) hF_ball
  have hF_eq_B : ∀ w ∈ TubeDomain (MidpointSet U_A U_B ∩ U_B), F w = F_B w := by
    have h_star : ∀ y ∈ MidpointSet U_A U_B ∩ U_B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        s • y ∈ MidpointSet U_A U_B ∩ U_B := by
      intro y hy s hs
      have h_eq : s • y = (1 - s) • (0 : Fin D → ℝ) + s • y := by rw [smul_zero, zero_add]
      rw [h_eq]
      exact ⟨hMid_conv h0_Mid hy.1 (by linarith [hs.2]) hs.1 (by ring),
        hB_conv hB_zero hy.2 (by linarith [hs.2]) hs.1 (by ring)⟩
    exact tubeDomain_eqOn_of_starShaped (hMid_open.inter hB_open) hδ₀_pos h_star
      (hF_holo.mono fun _ h => h.1) (hFB_holo.mono fun _ h => h.2) hF_ball_B
  refine ⟨F, hF_holo, hF_bdd, ?_, hF_eq_A, hF_eq_B⟩
  intro w hw
  exact hF_eq_A w ⟨inter_subset_midpointSet hw, hw.1⟩

end Phase1MidpointTube

end QFT
