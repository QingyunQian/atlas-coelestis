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
import Math.SCV.Analysis.BochnerKernel

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
namespace Bochner
open Complex.HadamardThreeLines
open Real FiniteDimensional VectorFourier

lemma bochner_F_eps_norm_le_on_LShape (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    {M : ℝ} (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    {z : Fin 2 → ℂ} (hz : z ∈ TubeDomain (LShape r R)) :
    ‖bochner_F_eps f ε r R z‖ ≤ max M 0 * Real.exp (2 * R ^ 2) := by
  rw [bochner_F_eps_eq_f r R hr hR f hf_holo ⟨M, hM⟩ ε hε hz]
  unfold bochner_f_eps
  rw [norm_mul]
  let x : Fin 2 → ℝ := fun i => (z i).re
  let y : Fin 2 → ℝ := fun i => (z i).im
  have hz_rep : z = fun i => (x i : ℂ) + I * (y i : ℂ) := by
    ext i
    dsimp [x, y]
    rw [mul_comm I, Complex.re_add_im]
  have h_gauss : ‖Complex.exp (-↑ε * (z 0 ^ 2 + z 1 ^ 2))‖ =
      Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) := by
    conv_lhs => rw [hz_rep]
    exact norm_exp_gaussian_decay ε x y
  rw [h_gauss]
  have hy_box := LShape_subset_box hR (show y ∈ LShape r R from hz)
  have hy0_pos : 0 < y 0 := (hy_box 0).1
  have hy0_lt : y 0 < R := (hy_box 0).2
  have hy1_pos : 0 < y 1 := (hy_box 1).1
  have hy1_lt : y 1 < R := (hy_box 1).2
  have h_re_le : Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    nlinarith
  have h_im_le : Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) ≤ Real.exp (2 * R ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hy0_sq : y 0 ^ 2 ≤ R ^ 2 := by nlinarith
    have hy1_sq : y 1 ^ 2 ≤ R ^ 2 := by nlinarith
    nlinarith
  have hf_le : ‖f z‖ ≤ max M 0 := (hM z).trans (le_max_left M 0)
  calc ‖f z‖ * (Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)))
    _ ≤ max M 0 * (1 * Real.exp (2 * R ^ 2)) := by
      refine mul_le_mul hf_le (mul_le_mul h_re_le h_im_le (Real.exp_pos _).le zero_le_one)
        (by positivity) (le_max_right M 0)
    _ = max M 0 * Real.exp (2 * R ^ 2) := by ring

lemma bochner_f_eps_diff_le_on_LShape (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    {M : ℝ} (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    {ε₁ ε₂ S : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hS₁ : ε₁ * S ≤ 1) (hS₂ : ε₂ * S ≤ 1)
    {z : Fin 2 → ℂ} (hz : z ∈ TubeDomain (LShape r R))
    (hz_sq : ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ S) :
    ‖bochner_F_eps f ε₁ r R z - bochner_F_eps f ε₂ r R z‖ ≤
      max M 0 * (2 * (ε₁ * S) + 2 * (ε₂ * S)) := by
  rw [bochner_F_eps_eq_f r R hr hR f hf_holo ⟨M, hM⟩ ε₁ hε₁ hz,
      bochner_F_eps_eq_f r R hr hR f hf_holo ⟨M, hM⟩ ε₂ hε₂ hz]
  unfold bochner_f_eps
  let s : ℂ := z 0 ^ 2 + z 1 ^ 2
  have h_alg : f z * Complex.exp (-↑ε₁ * s) - f z * Complex.exp (-↑ε₂ * s) =
      f z * ((Complex.exp (-↑ε₁ * s) - 1) - (Complex.exp (-↑ε₂ * s) - 1)) := by ring
  change ‖f z * Complex.exp (-↑ε₁ * s) - f z * Complex.exp (-↑ε₂ * s)‖ ≤ _
  rw [h_alg, norm_mul]
  have hn1 : ‖-↑ε₁ * s‖ ≤ ε₁ * S := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε₁.le]
    exact mul_le_mul_of_nonneg_left hz_sq hε₁.le
  have hn2 : ‖-↑ε₂ * s‖ ≤ ε₂ * S := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε₂.le]
    exact mul_le_mul_of_nonneg_left hz_sq hε₂.le
  have he1 : ‖Complex.exp (-↑ε₁ * s) - 1‖ ≤ 2 * (ε₁ * S) :=
    (Complex.norm_exp_sub_one_le (hn1.trans hS₁)).trans (by linarith)
  have he2 : ‖Complex.exp (-↑ε₂ * s) - 1‖ ≤ 2 * (ε₂ * S) :=
    (Complex.norm_exp_sub_one_le (hn2.trans hS₂)).trans (by linarith)
  have h_sub : ‖(Complex.exp (-↑ε₁ * s) - 1) - (Complex.exp (-↑ε₂ * s) - 1)‖ ≤
      2 * (ε₁ * S) + 2 * (ε₂ * S) :=
    (norm_sub_le _ _).trans (add_le_add he1 he2)
  exact mul_le_mul ((hM z).trans (le_max_left M 0)) h_sub (norm_nonneg _) (le_max_right M 0)

lemma bochner_F_eps_hull_strip_setup (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    {M : ℝ} (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (zstar : Fin 2 → ℂ) (hzstar : zstar ∈ TubeDomain (LShapeConvexHull r R))
    (hz_LS : zstar ∉ TubeDomain (LShape r R)) :
    ∃ (t₁ t₂ σ η : ℝ), t₁ < 0 ∧ 0 < t₂ ∧ 0 < σ ∧ 0 < η ∧
      Metric.ball zstar η ⊆ TubeDomain (LShapeConvexHull r R) ∧
      (∀ z ∈ Metric.ball zstar η,
        ![(z 0).im + t₁, (z 1).im - t₁] ∈ LShape r R ∧
        ![(z 0).im + t₂, (z 1).im - t₂] ∈ LShape r R) ∧
      (∀ ε > 0, ∀ z ∈ Metric.ball zstar η,
        DifferentiableOn ℂ (fun w => bochner_F_eps f ε r R (bochner_diag_map z w))
          (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ))) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Metric.ball zstar η, ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ →
        ‖bochner_F_eps f ε r R (bochner_diag_map z w)‖ ≤ max M 0 * Real.exp (2 * R ^ 2)) := by
  have h_holo_eps : ∀ ε > 0,
      DifferentiableOn ℂ (bochner_F_eps f ε r R) (TubeDomain (LShapeConvexHull r R)) :=
    fun ε hε => bochner_F_eps_holo r R hr hR f hf_holo ⟨M, hM⟩ ε hε
  let ystar : Fin 2 → ℝ := fun i => (zstar i).im
  have hystar_bounds := mem_LShapeConvexHull_bounds hR hzstar
  have hystar_sum := mem_LShapeConvexHull_sum_lt hzstar
  have hystar0_ge_r : r ≤ ystar 0 := by
    by_contra hlt
    push Not at hlt
    exact hz_LS (Or.inl ⟨hystar_bounds.1, hlt, hystar_bounds.2.2.1, hystar_bounds.2.2.2⟩)
  have hystar1_ge_r : r ≤ ystar 1 := by
    by_contra hlt
    push Not at hlt
    exact hz_LS (Or.inr ⟨hystar_bounds.1, hystar_bounds.2.1, hystar_bounds.2.2.1, hlt⟩)
  let rem := r + R - (ystar 0 + ystar 1)
  have hrem_pos : 0 < rem := by dsimp [rem]; linarith
  let δ := (1 / 8 : ℝ) * min r rem
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h8δ_r : 8 * δ ≤ r := by
    have : min r rem ≤ r := min_le_left _ _
    dsimp [δ]; linarith
  have h8δ_rem : 8 * δ ≤ rem := by
    have : min r rem ≤ rem := min_le_right _ _
    dsimp [δ]; linarith
  let t₁ := (r - 2 * δ) - ystar 0
  let t₂ := ystar 1 - (r - 2 * δ)
  have ht₁_neg : t₁ < 0 := by dsimp [t₁]; linarith
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
  have ht₁_lt_t₂ : t₁ < t₂ := ht₁_neg.trans ht₂_pos
  let σ := δ / 2
  have hσ_pos : 0 < σ := half_pos hδ_pos
  have h_open_hull : IsOpen (TubeDomain (LShapeConvexHull r R)) :=
    isOpen_TubeDomain (isOpen_LShapeConvexHull r R)
  rcases Metric.isOpen_iff.mp h_open_hull zstar hzstar with ⟨η_open, hη_open, h_sub_hull0⟩
  let η := min (δ / 2) η_open
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) hη_open
  have h_sub_hull : Metric.ball zstar η ⊆ TubeDomain (LShapeConvexHull r R) :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans h_sub_hull0
  have hz_im_close : ∀ z ∈ Metric.ball zstar η,
      |(z 0).im - ystar 0| < δ / 2 ∧ |(z 1).im - ystar 1| < δ / 2 := by
    intro z hz
    have hdist : ‖z - zstar‖ < δ / 2 := by
      have hlt := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
      simpa [dist_eq_norm] using hlt
    constructor
    · calc |(z 0).im - ystar 0| = |(z 0 - zstar 0).im| := by simp [ystar]
        _ ≤ ‖z 0 - zstar 0‖ := Complex.abs_im_le_norm _
        _ ≤ ‖z - zstar‖ := norm_le_pi_norm (z - zstar) 0
        _ < δ / 2 := hdist
    · calc |(z 1).im - ystar 1| = |(z 1 - zstar 1).im| := by simp [ystar]
        _ ≤ ‖z 1 - zstar 1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖z - zstar‖ := norm_le_pi_norm (z - zstar) 1
        _ < δ / 2 := hdist
  have h_end_low : ∀ z ∈ Metric.ball zstar η, ∀ s ∈ Set.Icc (t₁ - σ) t₁,
      ![(z 0).im + s, (z 1).im - s] ∈ LShape r R := by
    intro z hz s ⟨hs1, hs2⟩
    have ⟨hc0, hc1⟩ := hz_im_close z hz
    have hc0' := abs_lt.mp hc0
    have hc1' := abs_lt.mp hc1
    left
    dsimp [LShape, t₁, σ, rem, ystar] at hs1 hs2 h8δ_rem hystar0_ge_r hystar1_ge_r hc0' hc1' ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h_end_high : ∀ z ∈ Metric.ball zstar η, ∀ s ∈ Set.Icc t₂ (t₂ + σ),
      ![(z 0).im + s, (z 1).im - s] ∈ LShape r R := by
    intro z hz s ⟨hs1, hs2⟩
    have ⟨hc0, hc1⟩ := hz_im_close z hz
    have hc0' := abs_lt.mp hc0
    have hc1' := abs_lt.mp hc1
    right
    dsimp [LShape, t₂, σ, rem, ystar] at hs1 hs2 h8δ_rem hystar0_ge_r hystar1_ge_r hc0' hc1' ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h_seg_hull : ∀ z ∈ Metric.ball zstar η, ∀ t ∈ Set.Icc (t₁ - σ) (t₂ + σ),
      ![(z 0).im + t, (z 1).im - t] ∈ LShapeConvexHull r R := by
    intro z hz t ht
    let a := t₁ - σ
    let b := t₂ + σ
    have hab : a < b := by dsimp [a, b]; linarith
    have ha_LS : ![(z 0).im + a, (z 1).im - a] ∈ LShapeConvexHull r R :=
      subset_convexHull ℝ (LShape r R) (h_end_low z hz a ⟨le_rfl, by dsimp [a]; linarith⟩)
    have hb_LS : ![(z 0).im + b, (z 1).im - b] ∈ LShapeConvexHull r R :=
      subset_convexHull ℝ (LShape r R) (h_end_high z hz b ⟨by dsimp [b]; linarith, le_rfl⟩)
    let θ := (t - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [a] at ht ⊢; linarith [ht.1]) (sub_nonneg.mpr hab.le)
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by dsimp [b] at ht ⊢; linarith [ht.2])
      linarith
    have h_conv := (convex_convexHull ℝ (LShape r R)) ha_LS hb_LS hθ1 hθ0 (by ring)
    have h_pt_eq : (1 - θ) • ![(z 0).im + a, (z 1).im - a] +
        θ • ![(z 0).im + b, (z 1).im - b] = ![(z 0).im + t, (z 1).im - t] := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      ext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [θ]
        field_simp [hba]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [θ]
        field_simp [hba]
        ring
    rwa [h_pt_eq] at h_conv
  have h_strip_diff : ∀ ε > 0, ∀ z ∈ Metric.ball zstar η,
      DifferentiableOn ℂ (fun w => bochner_F_eps f ε r R (bochner_diag_map z w))
        (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ)) := by
    intro ε hε z hz
    apply (h_holo_eps ε hε).comp (differentiable_bochner_diag_map z).differentiableOn
    intro w hw
    change (fun i => (bochner_diag_map z w i).im) ∈ LShapeConvexHull r R
    rw [bochner_diag_map_im]
    exact h_seg_hull z hz w.im ⟨hw.1.le, hw.2.le⟩
  refine ⟨t₁, t₂, σ, η, ht₁_neg, ht₂_pos, hσ_pos, hη_pos, h_sub_hull,
    fun z hz => ⟨h_end_low z hz t₁ ⟨by linarith, le_rfl⟩,
      h_end_high z hz t₂ ⟨le_rfl, by linarith⟩⟩,
    h_strip_diff, ?_⟩
  intro ε ⟨hε_pos, hε_le⟩ z hz w hw
  have hd_wide := h_strip_diff ε hε_pos z hz
  have h_sub_Ioo : Complex.im ⁻¹' Set.Ioo t₁ t₂ ⊆ Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h_sub_Icc : Complex.im ⁻¹' Set.Icc t₁ t₂ ⊆ Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rcases bochner_F_eps_strip_bdd_fixed_eps r R hr hR f hf_holo ⟨M, hM⟩ ε hε_pos z
    (t₁ := t₁) (t₂ := t₂)
    (fun t ht => h_seg_hull z hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩) with ⟨K, _, hK⟩
  refine norm_le_on_horizontal_strip_of_bdd ht₁_lt_t₂
    (hd_wide.mono h_sub_Ioo)
    (hd_wide.continuousOn.mono h_sub_Icc)
    (fun u hu => hK u ⟨hu.1.le, hu.2.le⟩)
    (fun u hu => ?_) (fun u hu => ?_) hw.1 hw.2
  · apply bochner_F_eps_norm_le_on_LShape r R hr hR f hf_holo hM hε_pos hε_le
    change (fun i => (bochner_diag_map z u i).im) ∈ LShape r R
    rw [bochner_diag_map_im, hu]
    exact h_end_low z hz t₁ ⟨by linarith, le_rfl⟩
  · apply bochner_F_eps_norm_le_on_LShape r R hr hR f hf_holo hM hε_pos hε_le
    change (fun i => (bochner_diag_map z u i).im) ∈ LShape r R
    rw [bochner_diag_map_im, hu]
    exact h_end_high z hz t₂ ⟨le_rfl, by linarith⟩

lemma bochner_F_eps_local_uniform_cauchy (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (zstar : Fin 2 → ℂ) (hzstar : zstar ∈ TubeDomain (LShapeConvexHull r R)) :
    ∃ η > 0, Metric.ball zstar η ⊆ TubeDomain (LShapeConvexHull r R) ∧
      ∀ γ > 0, ∃ ε₀ > 0, ∀ ε₁ ∈ Set.Ioo 0 ε₀, ∀ ε₂ ∈ Set.Ioo 0 ε₀,
        ∀ z ∈ Metric.ball zstar η,
          ‖bochner_F_eps f ε₁ r R z - bochner_F_eps f ε₂ r R z‖ ≤ γ := by
  rcases hf_bound with ⟨M, hM⟩
  by_cases hz_LS : zstar ∈ TubeDomain (LShape r R)
  · have h_open_LS : IsOpen (TubeDomain (LShape r R)) := isOpen_TubeDomain (isOpen_LShape r R)
    rcases Metric.isOpen_iff.mp h_open_LS zstar hz_LS with ⟨η, hη, h_sub_LS⟩
    have h_sub_hull : Metric.ball zstar η ⊆ TubeDomain (LShapeConvexHull r R) :=
      fun z hz => subset_convexHull ℝ (LShape r R) (h_sub_LS hz)
    refine ⟨η, hη, h_sub_hull, ?_⟩
    intro γ hγ
    let S : ℝ := 2 * (‖zstar‖ + η) ^ 2 + 1
    have hS_pos : 0 < S := by dsimp [S]; positivity
    let ε₀ : ℝ := min (1 / S) (γ / (4 * (max M 0 + 1) * S))
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε₁ hε₁ ε₂ hε₂ z hz
    have hz_in_LS : z ∈ TubeDomain (LShape r R) := h_sub_LS hz
    have hz_norm : ‖z‖ < ‖zstar‖ + η := by
      have hd : ‖z - zstar‖ < η := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - zstar) + zstar‖ := by ring_nf
        _ ≤ ‖z - zstar‖ + ‖zstar‖ := norm_add_le _ _
        _ < η + ‖zstar‖ := by linarith
        _ = ‖zstar‖ + η := by ring
    have hz0 : ‖z 0‖ ≤ ‖zstar‖ + η := (norm_le_pi_norm z 0).trans hz_norm.le
    have hz1 : ‖z 1‖ ≤ ‖zstar‖ + η := (norm_le_pi_norm z 1).trans hz_norm.le
    have hz_sq : ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ S := by
      calc ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ ‖z 0 ^ 2‖ + ‖z 1 ^ 2‖ := norm_add_le _ _
        _ = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by simp [norm_pow]
        _ ≤ (‖zstar‖ + η) ^ 2 + (‖zstar‖ + η) ^ 2 := by
          nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
        _ ≤ S := by dsimp [S]; linarith
    have hε₁_S : ε₁ * S ≤ 1 := by
      have hle : ε₁ ≤ 1 / S := hε₁.2.le.trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
        (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
    have hε₂_S : ε₂ * S ≤ 1 := by
      have hle : ε₂ ≤ 1 / S := hε₂.2.le.trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
        (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
    have h_bd := bochner_f_eps_diff_le_on_LShape r R hr hR f hf_holo hM hε₁.1 hε₂.1
      hε₁_S hε₂_S hz_in_LS hz_sq
    have h_lt_cap : ε₀ ≤ γ / (4 * (max M 0 + 1) * S) := min_le_right _ _
    have h_denom_pos : 0 < 4 * (max M 0 + 1) * S := by positivity
    have h_cap : 4 * (max M 0 + 1) * S * ε₀ ≤ γ := by
      have := (le_div_iff₀ h_denom_pos).mp h_lt_cap
      linarith
    calc ‖bochner_F_eps f ε₁ r R z - bochner_F_eps f ε₂ r R z‖
      _ ≤ max M 0 * (2 * (ε₁ * S) + 2 * (ε₂ * S)) := h_bd
      _ ≤ (max M 0 + 1) * (2 * (ε₀ * S) + 2 * (ε₀ * S)) := by
        have hε₁_pos : 0 < ε₁ := hε₁.1
        have hε₂_pos : 0 < ε₂ := hε₂.1
        have h1 : ε₁ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₁.2.le hS_pos.le
        have h2 : ε₂ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₂.2.le hS_pos.le
        have h_sum_le : 2 * (ε₁ * S) + 2 * (ε₂ * S) ≤ 2 * (ε₀ * S) + 2 * (ε₀ * S) := by linarith
        exact mul_le_mul (by linarith) h_sum_le (by positivity) (by positivity)
      _ = 4 * (max M 0 + 1) * S * ε₀ := by ring
      _ ≤ γ := h_cap
  · rcases bochner_F_eps_hull_strip_setup r R hr hR f hf_holo hM zstar hzstar hz_LS with
      ⟨t₁, t₂, σ, η, ht₁_neg, ht₂_pos, hσ_pos, hη_pos, h_sub_hull, h_ends,
        h_strip_diff, h_strip_unif_bd⟩
    have ht₁_lt_t₂ : t₁ < t₂ := ht₁_neg.trans ht₂_pos
    let M₀ := max M 0 * Real.exp (2 * R ^ 2)
    have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀]; positivity
    refine ⟨η, hη_pos, h_sub_hull, ?_⟩
    intro γ hγ
    let T := max |t₁| |t₂|
    let E_T := Real.exp (T ^ 2)
    have hE_T_pos : 0 < E_T := Real.exp_pos _
    let L := max 1 ((2 * M₀ * E_T + 1) / γ)
    have hL_ge1 : 1 ≤ L := le_max_left _ _
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    let S := 2 * (‖zstar‖ + η + L + T) ^ 2 + 1
    have hS_pos : 0 < S := by dsimp [S]; positivity
    let ε₀ := min (1 : ℝ) (min (1 / S) (γ / (4 * (max M 0 + 1) * S * E_T)))
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    refine ⟨ε₀, hε₀_pos, ?_⟩
    intro ε₁ hε₁ ε₂ hε₂ z hz
    have hε₁_pos : 0 < ε₁ := hε₁.1
    have hε₂_pos : 0 < ε₂ := hε₂.1
    have hε₁_le1 : ε₁ ≤ 1 := hε₁.2.le.trans (min_le_left _ _)
    have hε₂_le1 : ε₂ ≤ 1 := hε₂.2.le.trans (min_le_left _ _)
    let d : ℂ → ℂ := fun w =>
      (bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
        bochner_F_eps f ε₂ r R (bochner_diag_map z w)) * Complex.exp (- w ^ 2)
    have hd_zero : bochner_F_eps f ε₁ r R z - bochner_F_eps f ε₂ r R z = d 0 := by
      simp [d, bochner_diag_map_zero]
    rw [hd_zero]
    have hd_wide : DifferentiableOn ℂ d (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ)) := by
      have hexp : Differentiable ℂ (fun w : ℂ => Complex.exp (- w ^ 2)) :=
        Complex.differentiable_exp.comp ((differentiable_id.pow 2).neg)
      exact ((h_strip_diff ε₁ hε₁.1 z hz).sub
        (h_strip_diff ε₂ hε₂.1 z hz)).mul hexp.differentiableOn
    have h_sub_Ioo : Complex.im ⁻¹' Set.Ioo t₁ t₂ ⊆ Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h_sub_Icc : Complex.im ⁻¹' Set.Icc t₁ t₂ ⊆ Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h_im_T : ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ → w.im ^ 2 ≤ T ^ 2 := by
      intro w hw
      have habs : |w.im| ≤ T := by
        rw [abs_le]
        constructor
        · have : -T ≤ -|t₁| := neg_le_neg (le_max_left _ _)
          linarith [le_abs_self (-t₁), abs_neg t₁, hw.1]
        · have : |t₂| ≤ T := le_max_right _ _
          linarith [le_abs_self t₂, hw.2]
      have hT_nn : 0 ≤ T := (abs_nonneg t₁).trans (le_max_left _ _)
      nlinarith [abs_nonneg w.im, sq_abs w.im]
    have hexp_norm : ∀ w : ℂ, ‖Complex.exp (- w ^ 2)‖ = Real.exp (- w.re ^ 2 + w.im ^ 2) := by
      intro w
      rw [Complex.norm_exp]
      congr 1
      have hw_eq : w = ↑w.re + I * ↑w.im := by rw [mul_comm I, Complex.re_add_im]
      conv_lhs => rw [hw_eq]
      rw [neg_re, sq_add_I_mul_re]
      ring
    have hd_bdd : ∀ w : ℂ, w.im ∈ Set.Ioo t₁ t₂ → ‖d w‖ ≤ 2 * M₀ * E_T := by
      intro w hw
      have hw_Icc : w.im ∈ Set.Icc t₁ t₂ := ⟨hw.1.le, hw.2.le⟩
      have hb1 := h_strip_unif_bd ε₁ ⟨hε₁.1, hε₁_le1⟩ z hz w hw_Icc
      have hb2 := h_strip_unif_bd ε₂ ⟨hε₂.1, hε₂_le1⟩ z hz w hw_Icc
      have hsub : ‖bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
          bochner_F_eps f ε₂ r R (bochner_diag_map z w)‖ ≤ 2 * M₀ :=
        (norm_sub_le _ _).trans (by linarith)
      have hexp_le : ‖Complex.exp (- w ^ 2)‖ ≤ E_T := by
        rw [hexp_norm]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ w.re ^ 2 := sq_nonneg _
        linarith [h_im_T w hw_Icc]
      dsimp [d]
      rw [norm_mul]
      calc ‖bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
            bochner_F_eps f ε₂ r R (bochner_diag_map z w)‖ * ‖Complex.exp (- w ^ 2)‖
        _ ≤ (2 * M₀) * E_T := mul_le_mul hsub hexp_le (norm_nonneg _) (by positivity)
        _ = 2 * M₀ * E_T := by ring
    have hd_edge : ∀ w : ℂ,
        (w.im = t₁ ∨ w.im = t₂) →
        bochner_diag_map z w ∈ TubeDomain (LShape r R) →
        ‖d w‖ ≤ γ := by
      intro w hw_im hw_LS
      have hw_Icc : w.im ∈ Set.Icc t₁ t₂ := by
        rcases hw_im with h | h <;> rw [h]
        · exact ⟨le_rfl, ht₁_lt_t₂.le⟩
        · exact ⟨ht₁_lt_t₂.le, le_rfl⟩
      by_cases hw_re : L ≤ |w.re|
      · have hb1 := h_strip_unif_bd ε₁ ⟨hε₁.1, hε₁_le1⟩ z hz w hw_Icc
        have hb2 := h_strip_unif_bd ε₂ ⟨hε₂.1, hε₂_le1⟩ z hz w hw_Icc
        have hsub : ‖bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
            bochner_F_eps f ε₂ r R (bochner_diag_map z w)‖ ≤ 2 * M₀ :=
          (norm_sub_le _ _).trans (by linarith)
        have hre_sq : L ^ 2 ≤ w.re ^ 2 := by
          have := mul_le_mul hw_re hw_re hL_pos.le (abs_nonneg w.re)
          rwa [← sq, ← sq, sq_abs] at this
        have hexp_le : ‖Complex.exp (- w ^ 2)‖ ≤ E_T * Real.exp (- L ^ 2) := by
          rw [hexp_norm, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [h_im_T w hw_Icc]
        have hL_exp : L ≤ Real.exp (L ^ 2) := by
          have h1 : L ≤ L ^ 2 := by nlinarith
          have h2 : L ^ 2 + 1 ≤ Real.exp (L ^ 2) := Real.add_one_le_exp (L ^ 2)
          linarith
        have hL_cap : 2 * M₀ * E_T ≤ γ * L := by
          have hdiv : (2 * M₀ * E_T + 1) / γ ≤ L := le_max_right _ _
          have := (div_le_iff₀ hγ).mp hdiv
          linarith
        have h_tail : 2 * M₀ * E_T * Real.exp (- L ^ 2) ≤ γ := by
          have h_le_prod : 2 * M₀ * E_T ≤ γ * Real.exp (L ^ 2) :=
            hL_cap.trans (mul_le_mul_of_nonneg_left hL_exp hγ.le)
          calc 2 * M₀ * E_T * Real.exp (- L ^ 2)
            _ ≤ (γ * Real.exp (L ^ 2)) * Real.exp (- L ^ 2) :=
              mul_le_mul_of_nonneg_right h_le_prod (Real.exp_pos _).le
            _ = γ * Real.exp (L ^ 2 + (- L ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
            _ = γ := by simp
        dsimp [d]
        rw [norm_mul]
        calc ‖bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
              bochner_F_eps f ε₂ r R (bochner_diag_map z w)‖ * ‖Complex.exp (- w ^ 2)‖
          _ ≤ (2 * M₀) * (E_T * Real.exp (- L ^ 2)) :=
            mul_le_mul hsub hexp_le (norm_nonneg _) (by positivity)
          _ = 2 * M₀ * E_T * Real.exp (- L ^ 2) := by ring
          _ ≤ γ := h_tail
      · push Not at hw_re
        have hw_norm : ‖w‖ ≤ L + T := by
          have hw_im_abs : |w.im| ≤ T := by
            rcases hw_im with h | h <;> rw [h]
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hw_eq : w = ↑w.re + I * ↑w.im := by rw [mul_comm I, Complex.re_add_im]
          calc ‖w‖ = ‖(w.re : ℂ) + I * (w.im : ℂ)‖ := by conv_lhs => rw [hw_eq]
            _ ≤ ‖(w.re : ℂ)‖ + ‖I * (w.im : ℂ)‖ := norm_add_le _ _
            _ = |w.re| + |w.im| := by simp [Complex.norm_real]
            _ ≤ L + T := by linarith
        have hz_norm : ‖z‖ ≤ ‖zstar‖ + η := by
          have hd : ‖z - zstar‖ < η := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
          calc ‖z‖ = ‖(z - zstar) + zstar‖ := by ring_nf
            _ ≤ ‖z - zstar‖ + ‖zstar‖ := norm_add_le _ _
            _ ≤ η + ‖zstar‖ := by linarith
            _ = ‖zstar‖ + η := by ring
        have h_zw0 : ‖bochner_diag_map z w 0‖ ≤ ‖zstar‖ + η + L + T := by
          dsimp [bochner_diag_map]
          calc ‖z 0 + w‖ ≤ ‖z 0‖ + ‖w‖ := norm_add_le _ _
            _ ≤ ‖z‖ + ‖w‖ := add_le_add (norm_le_pi_norm z 0) le_rfl
            _ ≤ (‖zstar‖ + η) + (L + T) := add_le_add hz_norm hw_norm
            _ = ‖zstar‖ + η + L + T := by ring
        have h_zw1 : ‖bochner_diag_map z w 1‖ ≤ ‖zstar‖ + η + L + T := by
          dsimp [bochner_diag_map]
          calc ‖z 1 - w‖ ≤ ‖z 1‖ + ‖w‖ := norm_sub_le _ _
            _ ≤ ‖z‖ + ‖w‖ := add_le_add (norm_le_pi_norm z 1) le_rfl
            _ ≤ (‖zstar‖ + η) + (L + T) := add_le_add hz_norm hw_norm
            _ = ‖zstar‖ + η + L + T := by ring
        have hz_sq : ‖bochner_diag_map z w 0 ^ 2 + bochner_diag_map z w 1 ^ 2‖ ≤ S := by
          calc ‖bochner_diag_map z w 0 ^ 2 + bochner_diag_map z w 1 ^ 2‖
            _ ≤ ‖bochner_diag_map z w 0 ^ 2‖ + ‖bochner_diag_map z w 1 ^ 2‖ := norm_add_le _ _
            _ = ‖bochner_diag_map z w 0‖ ^ 2 + ‖bochner_diag_map z w 1‖ ^ 2 := by simp [norm_pow]
            _ ≤ (‖zstar‖ + η + L + T) ^ 2 + (‖zstar‖ + η + L + T) ^ 2 :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg _) h_zw0 2)
                (pow_le_pow_left₀ (norm_nonneg _) h_zw1 2)
            _ ≤ S := by dsimp [S]; linarith
        have hε₁_S : ε₁ * S ≤ 1 := by
          have hle : ε₁ ≤ 1 / S :=
            hε₁.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
            (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
        have hε₂_S : ε₂ * S ≤ 1 := by
          have hle : ε₂ ≤ 1 / S :=
            hε₂.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
            (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
        have h_bd := bochner_f_eps_diff_le_on_LShape r R hr hR f hf_holo hM hε₁.1 hε₂.1
          hε₁_S hε₂_S hw_LS hz_sq
        have hexp_le : ‖Complex.exp (- w ^ 2)‖ ≤ E_T := by
          rw [hexp_norm]
          apply Real.exp_le_exp.mpr
          have : 0 ≤ w.re ^ 2 := sq_nonneg _
          linarith [h_im_T w hw_Icc]
        have h_lt_cap : ε₀ ≤ γ / (4 * (max M 0 + 1) * S * E_T) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h_denom_pos : 0 < 4 * (max M 0 + 1) * S * E_T := by positivity
        have h_cap : 4 * (max M 0 + 1) * S * E_T * ε₀ ≤ γ := by
          have := (le_div_iff₀ h_denom_pos).mp h_lt_cap
          linarith
        dsimp [d]
        rw [norm_mul]
        calc ‖bochner_F_eps f ε₁ r R (bochner_diag_map z w) -
              bochner_F_eps f ε₂ r R (bochner_diag_map z w)‖ * ‖Complex.exp (- w ^ 2)‖
          _ ≤ (max M 0 * (2 * (ε₁ * S) + 2 * (ε₂ * S))) * E_T :=
            mul_le_mul h_bd hexp_le (norm_nonneg _) (by positivity)
          _ ≤ (max M 0 + 1) * (4 * (ε₀ * S)) * E_T := by
            have h1 : ε₁ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₁.2.le hS_pos.le
            have h2 : ε₂ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₂.2.le hS_pos.le
            have h_sum_le : 2 * (ε₁ * S) + 2 * (ε₂ * S) ≤ 4 * (ε₀ * S) := by linarith
            have h_prod : max M 0 * (2 * (ε₁ * S) + 2 * (ε₂ * S)) ≤
                (max M 0 + 1) * (4 * (ε₀ * S)) :=
              mul_le_mul (by linarith) h_sum_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h_prod hE_T_pos.le
          _ = 4 * (max M 0 + 1) * S * E_T * ε₀ := by ring
          _ ≤ γ := h_cap
    refine norm_le_on_horizontal_strip_of_bdd ht₁_lt_t₂
      (hd_wide.mono h_sub_Ioo)
      (hd_wide.continuousOn.mono h_sub_Icc)
      hd_bdd
      (fun u hu => hd_edge u (Or.inl hu) ?_)
      (fun u hu => hd_edge u (Or.inr hu) ?_)
      (by simpa using ht₁_neg.le) (by simpa using ht₂_pos.le)
    · change (fun i => (bochner_diag_map z u i).im) ∈ LShape r R
      rw [bochner_diag_map_im, hu]
      exact (h_ends z hz).1
    · change (fun i => (bochner_diag_map z u i).im) ∈ LShape r R
      rw [bochner_diag_map_im, hu]
      exact (h_ends z hz).2

lemma tendstoUniformlyOn_limUnder_of_uniform_cauchy {α : Type*} {s : Set α}
    (F : ℝ → α → ℂ)
    (h_cauchy : ∀ γ > 0, ∃ ε₀ > 0, ∀ ε₁ ∈ Set.Ioo 0 ε₀, ∀ ε₂ ∈ Set.Ioo 0 ε₀,
      ∀ z ∈ s, ‖F ε₁ z - F ε₂ z‖ ≤ γ) :
    TendstoUniformlyOn F (fun z => limUnder (𝓝[>] (0 : ℝ)) (fun ε => F ε z))
      (𝓝[>] (0 : ℝ)) s := by
  have h_ioo_mem : ∀ ε₀ > 0, Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := fun ε₀ hε₀ =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio ε₀, Iio_mem_nhds hε₀, fun x hx => ⟨hx.2, hx.1⟩⟩
  have h_pt : ∀ z ∈ s,
      Tendsto (fun ε => F ε z) (𝓝[>] (0 : ℝ))
        (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun ε => F ε z))) := by
    intro z hz
    have hcau : Cauchy (Filter.map (fun ε => F ε z) (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun γ hγ => ?_⟩
      rcases h_cauchy (γ / 2) (half_pos hγ) with ⟨ε₀, hε₀, hbd⟩
      refine ⟨(fun ε => F ε z) '' Set.Ioo 0 ε₀,
        Filter.image_mem_map (h_ioo_mem ε₀ hε₀), ?_⟩
      rintro _ ⟨ε₁, hε₁, rfl⟩ _ ⟨ε₂, hε₂, rfl⟩
      rw [dist_eq_norm]
      exact (hbd ε₁ hε₁ ε₂ hε₂ z hz).trans_lt (half_lt_self hγ)
    rcases cauchy_map_iff_exists_tendsto.mp hcau with ⟨L, hL⟩
    rwa [hL.limUnder_eq]
  rw [Metric.tendstoUniformlyOn_iff]
  intro γ hγ
  rcases h_cauchy (γ / 2) (half_pos hγ) with ⟨ε₀, hε₀, hbd⟩
  filter_upwards [h_ioo_mem ε₀ hε₀] with ε₁ hε₁ z hz
  have h_le : dist (limUnder (𝓝[>] (0 : ℝ)) (fun ε => F ε z)) (F ε₁ z) ≤ γ / 2 := by
    refine le_of_tendsto ((h_pt z hz).dist tendsto_const_nhds) ?_
    filter_upwards [h_ioo_mem ε₀ hε₀] with ε₂ hε₂
    rw [dist_eq_norm]
    exact hbd ε₂ hε₂ ε₁ hε₁ z hz
  exact h_le.trans_lt (half_lt_self hγ)

lemma bochner_F_eps_tendstoLocallyUniformlyOn (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M) :
    TendstoLocallyUniformlyOn (fun ε z => bochner_F_eps f ε r R z) (bochner_F_limit f r R)
      (𝓝[>] (0 : ℝ)) (TubeDomain (LShapeConvexHull r R)) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun zstar hzstar => ?_
  rcases bochner_F_eps_local_uniform_cauchy r R hr hR f hf_holo hf_bound zstar hzstar with
    ⟨η, hη, _, h_cauchy⟩
  refine ⟨Metric.ball zstar η, nhdsWithin_le_nhds (Metric.ball_mem_nhds zstar hη), ?_⟩
  exact tendstoUniformlyOn_limUnder_of_uniform_cauchy (fun ε z => bochner_F_eps f ε r R z) h_cauchy

lemma bochner_F_limit_holo (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M) :
    DifferentiableOn ℂ (bochner_F_limit f r R) (TubeDomain (LShapeConvexHull r R)) := by
  have hU_open : IsOpen (TubeDomain (LShapeConvexHull r R)) :=
    isOpen_TubeDomain (isOpen_LShapeConvexHull r R)
  have h_loc := bochner_F_eps_tendstoLocallyUniformlyOn r R hr hR f hf_holo hf_bound
  have h_ev_holo : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DifferentiableOn ℂ (bochner_F_eps f ε r R) (TubeDomain (LShapeConvexHull r R)) :=
    eventually_nhdsWithin_of_forall fun ε hε => bochner_F_eps_holo r R hr hR f hf_holo hf_bound ε hε
  have h_cont : ContinuousOn (bochner_F_limit f r R) (TubeDomain (LShapeConvexHull r R)) := by
    intro zstar hzstar
    rcases bochner_F_eps_local_uniform_cauchy r R hr hR f hf_holo hf_bound zstar hzstar with
      ⟨η, hη, h_sub, h_cauchy⟩
    have h_unif := tendstoUniformlyOn_limUnder_of_uniform_cauchy
      (fun ε z => bochner_F_eps f ε r R z) h_cauchy
    have h_ev_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ContinuousOn (bochner_F_eps f ε r R) (Metric.ball zstar η) :=
      h_ev_holo.mono fun ε hε => hε.continuousOn.mono h_sub
    have h_cont_ball : ContinuousOn (bochner_F_limit f r R) (Metric.ball zstar η) :=
      h_unif.continuousOn h_ev_cont.frequently
    exact (h_cont_ball.continuousAt (Metric.ball_mem_nhds zstar hη)).continuousWithinAt
  have h_diff0 : ∀ z ∈ TubeDomain (LShapeConvexHull r R),
      DifferentiableAt ℂ
        (fun w => bochner_F_limit f r R (fun i => if i = 0 then w else z 1)) (z 0) := by
    intro z hz
    let φ : ℂ → (Fin 2 → ℂ) := fun w i => if i = 0 then w else z 1
    let S : Set ℂ := {w : ℂ | φ w ∈ TubeDomain (LShapeConvexHull r R)}
    have hS_open : IsOpen S := isOpen_slice0 hU_open z
    have hφ_diff : Differentiable ℂ φ := by
      apply differentiable_pi.mpr
      intro i
      dsimp [φ]
      split_ifs
      · exact differentiable_id
      · exact differentiable_const _
    have h_loc_slice : TendstoLocallyUniformlyOn
        (fun ε w => bochner_F_eps f ε r R (φ w))
        (fun w => bochner_F_limit f r R (φ w)) (𝓝[>] (0 : ℝ)) S :=
      h_loc.comp φ (fun _ hw => hw) hφ_diff.continuous.continuousOn
    have h_ev_slice : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (fun w => bochner_F_eps f ε r R (φ w)) S :=
      h_ev_holo.mono fun ε hε => hε.comp hφ_diff.differentiableOn (fun _ hw => hw)
    have h_diffOn := h_loc_slice.differentiableOn h_ev_slice hS_open
    have hz0_S : z 0 ∈ S := by
      change φ (z 0) ∈ TubeDomain (LShapeConvexHull r R)
      have hφz : φ (z 0) = z := by ext i; fin_cases i <;> simp [φ]
      rwa [hφz]
    exact (h_diffOn (z 0) hz0_S).differentiableAt (hS_open.mem_nhds hz0_S)
  have h_diff1 : ∀ z ∈ TubeDomain (LShapeConvexHull r R),
      DifferentiableAt ℂ
        (fun w => bochner_F_limit f r R (fun i => if i = 1 then w else z 0)) (z 1) := by
    intro z hz
    let φ : ℂ → (Fin 2 → ℂ) := fun w i => if i = 1 then w else z 0
    let S : Set ℂ := {w : ℂ | φ w ∈ TubeDomain (LShapeConvexHull r R)}
    have hS_open : IsOpen S := isOpen_slice1 hU_open z
    have hφ_diff : Differentiable ℂ φ := by
      apply differentiable_pi.mpr
      intro i
      dsimp [φ]
      split_ifs
      · exact differentiable_id
      · exact differentiable_const _
    have h_loc_slice : TendstoLocallyUniformlyOn
        (fun ε w => bochner_F_eps f ε r R (φ w))
        (fun w => bochner_F_limit f r R (φ w)) (𝓝[>] (0 : ℝ)) S :=
      h_loc.comp φ (fun _ hw => hw) hφ_diff.continuous.continuousOn
    have h_ev_slice : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (fun w => bochner_F_eps f ε r R (φ w)) S :=
      h_ev_holo.mono fun ε hε => hε.comp hφ_diff.differentiableOn (fun _ hw => hw)
    have h_diffOn := h_loc_slice.differentiableOn h_ev_slice hS_open
    have hz1_S : z 1 ∈ S := by
      change φ (z 1) ∈ TubeDomain (LShapeConvexHull r R)
      have hφz : φ (z 1) = z := by ext i; fin_cases i <;> simp [φ]
      rwa [hφz]
    exact (h_diffOn (z 1) hz1_S).differentiableAt (hS_open.mem_nhds hz1_S)
  apply differentiableOn_of_differentiableAt_all
  intro z hz
  exact osgood_fin2 hU_open (bochner_F_limit f r R) h_cont h_diff0 h_diff1 z hz

theorem bochner_tube_theorem (r R M : ℝ) (hr : 0 < r) (hR : r < R) (hM_nn : 0 ≤ M)
    (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∀ z ∈ TubeDomain (LShape r R), ‖f z‖ ≤ M) :
    ∃ (F : (Fin 2 → ℂ) → ℂ),
      DifferentiableOn ℂ F (TubeDomain (LShapeConvexHull r R)) ∧
      (∀ z ∈ TubeDomain (LShapeConvexHull r R), ‖F z‖ ≤ M) ∧
      EqOn F f (TubeDomain (LShape r R)) := by
  classical
  let f₀ : (Fin 2 → ℂ) → ℂ := fun z => if z ∈ TubeDomain (LShape r R) then f z else 0
  have hf₀_holo : DifferentiableOn ℂ f₀ (TubeDomain (LShape r R)) :=
    hf_holo.congr (fun z hz => by simp only [f₀, hz, ↓reduceIte])
  have hf₀_all : ∀ z : Fin 2 → ℂ, ‖f₀ z‖ ≤ M := by
    intro z
    dsimp [f₀]
    split_ifs with hz
    · exact hf_bound z hz
    · rw [norm_zero]
      exact hM_nn
  let F := bochner_F_limit f₀ r R
  have hF_holo : DifferentiableOn ℂ F (TubeDomain (LShapeConvexHull r R)) :=
    bochner_F_limit_holo r R hr hR f₀ hf₀_holo ⟨M, hf₀_all⟩
  have hF_eq : EqOn F f (TubeDomain (LShape r R)) := by
    intro z hz
    have h1 := bochner_F_limit_eq_on_tube r R f₀
      (fun ε hε => bochner_F_eps_eq_f r R hr hR f₀ hf₀_holo ⟨M, hf₀_all⟩ ε hε) hz
    exact h1.trans (by simp only [f₀, hz, ↓reduceIte])
  refine ⟨F, hF_holo, ?_, hF_eq⟩
  intro zstar hzstar
  by_cases hz_LS : zstar ∈ TubeDomain (LShape r R)
  · rw [hF_eq hz_LS]
    exact hf_bound zstar hz_LS
  · rcases bochner_F_eps_hull_strip_setup r R hr hR f₀ hf₀_holo hf₀_all zstar hzstar hz_LS with
      ⟨t₁, t₂, _, η, ht₁_neg, ht₂_pos, _, hη_pos, _, h_ends, _, h_strip_unif_bd⟩
    have ht₁_lt_t₂ : t₁ < t₂ := ht₁_neg.trans ht₂_pos
    have hz_ball : zstar ∈ Metric.ball zstar η := Metric.mem_ball_self hη_pos
    have h_seg : ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ →
        bochner_diag_map zstar w ∈ TubeDomain (LShapeConvexHull r R) := by
      intro w hw
      change (fun i => (bochner_diag_map zstar w i).im) ∈ LShapeConvexHull r R
      rw [bochner_diag_map_im]
      have ha_LS : ![(zstar 0).im + t₁, (zstar 1).im - t₁] ∈ LShapeConvexHull r R :=
        subset_convexHull ℝ (LShape r R) (h_ends zstar hz_ball).1
      have hb_LS : ![(zstar 0).im + t₂, (zstar 1).im - t₂] ∈ LShapeConvexHull r R :=
        subset_convexHull ℝ (LShape r R) (h_ends zstar hz_ball).2
      let θ := (w.im - t₁) / (t₂ - t₁)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr ht₁_lt_t₂.le)
      have hθ1 : 0 ≤ 1 - θ := by
        have hle1 : θ ≤ 1 := (div_le_one (sub_pos.mpr ht₁_lt_t₂)).mpr (sub_le_sub_right hw.2 t₁)
        linarith
      have h_conv := (convex_convexHull ℝ (LShape r R)) ha_LS hb_LS hθ1 hθ0 (by ring)
      have hba : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht₁_lt_t₂.ne'
      have h_pt_eq : (1 - θ) • ![(zstar 0).im + t₁, (zstar 1).im - t₁] +
          θ • ![(zstar 0).im + t₂, (zstar 1).im - t₂] =
          ![(zstar 0).im + w.im, (zstar 1).im - w.im] := by
        ext i
        fin_cases i <;>
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp [θ]
          field_simp [hba]
          ring
      rwa [h_pt_eq] at h_conv
    let g : ℂ → ℂ := fun w => F (bochner_diag_map zstar w)
    have hg_diff : DifferentiableOn ℂ g (Complex.im ⁻¹' Set.Ioo t₁ t₂) :=
      hF_holo.comp (differentiable_bochner_diag_map zstar).differentiableOn
        (fun w hw => h_seg w ⟨hw.1.le, hw.2.le⟩)
    have hg_cont : ContinuousOn g (Complex.im ⁻¹' Set.Icc t₁ t₂) :=
      hF_holo.continuousOn.comp (differentiable_bochner_diag_map zstar).continuous.continuousOn
        h_seg
    have h_loc := bochner_F_eps_tendstoLocallyUniformlyOn r R hr hR f₀ hf₀_holo ⟨M, hf₀_all⟩
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have hg_bdd : ∀ w : ℂ, w.im ∈ Set.Ioo t₁ t₂ →
        ‖g w‖ ≤ max M 0 * Real.exp (2 * R ^ 2) := by
      intro w hw
      have hw_Icc : w.im ∈ Set.Icc t₁ t₂ := ⟨hw.1.le, hw.2.le⟩
      have h_tend := (h_loc.tendsto_at (h_seg w hw_Icc)).norm
      refine le_of_tendsto h_tend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact h_strip_unif_bd ε ⟨hε.1, hε.2.le⟩ zstar hz_ball w hw_Icc
    have h_ed1 : ∀ w : ℂ, w.im = t₁ → ‖g w‖ ≤ M := by
      intro w hw
      have hw_LS : bochner_diag_map zstar w ∈ TubeDomain (LShape r R) := by
        change (fun i => (bochner_diag_map zstar w i).im) ∈ LShape r R
        rw [bochner_diag_map_im, hw]
        exact (h_ends zstar hz_ball).1
      dsimp [g]
      rw [hF_eq hw_LS]
      exact hf_bound _ hw_LS
    have h_ed2 : ∀ w : ℂ, w.im = t₂ → ‖g w‖ ≤ M := by
      intro w hw
      have hw_LS : bochner_diag_map zstar w ∈ TubeDomain (LShape r R) := by
        change (fun i => (bochner_diag_map zstar w i).im) ∈ LShape r R
        rw [bochner_diag_map_im, hw]
        exact (h_ends zstar hz_ball).2
      dsimp [g]
      rw [hF_eq hw_LS]
      exact hf_bound _ hw_LS
    have hg0 := norm_le_on_horizontal_strip_of_bdd ht₁_lt_t₂ hg_diff hg_cont hg_bdd h_ed1 h_ed2
      (z := 0) (by simp [ht₁_neg.le]) (by simp [ht₂_pos.le])
    simpa [g, bochner_diag_map_zero] using hg0
end Bochner

lemma isOpen_TubeDomain_minus (V_plus : Set (Fin n → ℝ)) (hV_open : IsOpen V_plus) :
    IsOpen (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) := by
  have h_img : ((fun v => -v) '' V_plus) = (fun v => -v) ⁻¹' V_plus := by
    ext v
    simp
  rw [h_img]
  have h_minus_open : IsOpen ((fun v => -v) ⁻¹' V_plus) := hV_open.preimage continuous_neg
  exact isOpen_TubeDomain h_minus_open

lemma isOpen_wedge_neighborhood (V_plus U : Set (Fin n → ℝ)) (hV_open : IsOpen V_plus)
    (r : (Fin n → ℝ) → ℝ) :
    IsOpen (TubeDomain V_plus ∪ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∪
    ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x)) := by
  apply IsOpen.union
  · exact (isOpen_TubeDomain hV_open).union (isOpen_TubeDomain_minus V_plus hV_open)
  · exact isOpen_biUnion (fun x _ => Metric.isOpen_ball)

lemma wedge_subset_union_balls (V_plus U : Set (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ U, 0 < r x) :
    WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U ⊆
    TubeDomain V_plus ∪ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∪
    ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x) := by
  intro z hz
  rcases hz with (hz_plus | hz_minus) | hz_edge
  · left; left; exact hz_plus
  · left; right; exact hz_minus
  · right
    rcases hz_edge with ⟨hx_U, hx_im⟩
    let x : Fin n → ℝ := fun i => (z i).re
    have hx_eq : (fun i => (x i : ℂ)) = z := by
      ext i
      have h_im : (z i).im = 0 := congr_fun hx_im i
      exact Complex.ext rfl (by simp [x, h_im])
    simp only [mem_iUnion]
    refine ⟨x, hx_U, ?_⟩
    rw [hx_eq]
    exact Metric.mem_ball_self (hr x hx_U)

lemma dist_real_le_dist {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) :
    dist (fun i => (((z i).re : ℝ) : ℂ)) (fun i => (x i : ℂ)) ≤ dist z (fun i => (x i : ℂ)) := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h_le : dist (((z i).re : ℝ) : ℂ) (x i : ℂ) ≤ dist (z i) (x i : ℂ) := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : (((z i).re : ℝ) : ℂ) - (x i : ℂ) = (((z i - (x i : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_real]
    exact Complex.abs_re_le_norm (z i - (x i : ℂ))
  exact h_le.trans (dist_le_pi_dist z (fun i => (x i : ℂ)) i)


end QFT
