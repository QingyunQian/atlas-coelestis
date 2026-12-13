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
import Math.SCV.Analysis.IteratedCauchy

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

lemma orthant_kernel_nd_diag_eval_eq (n : ℕ) (hn : 0 < n)
    (w : Fin n → ℂ) (hdiag : ∀ i, w i = w ⟨0, hn⟩) :
    (fun _ => w ⟨0, hn⟩) = w := by
  ext i
  exact (hdiag i).symm

lemma orthant_kernel_nd_eval_on_diag (n : ℕ) (hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ))
    (w : Fin n → ℂ) (hdiag : ∀ i, w i = w ⟨0, hn⟩) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) w =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, hn⟩ : (Fin n → ℂ) →L[ℂ] ℂ))) w := by
  have heq := orthant_kernel_nd_diag_eval_eq n hn w hdiag
  rw [← heq]
  have hcomp := congr_fun (orthant_kernel_nd_diag_proj_comp n hn f x v) w
  exact hcomp

lemma orthant_kernel_2d_eq_slice
    (f : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ))
    (_ρ : ℝ)
    (_hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 _ρ))
    (w : Fin 2 → ℂ) (_hw : w ∈ Metric.ball 0 _ρ) (hdiag : w 0 = w 1) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) w =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, by decide⟩ : (Fin 2 → ℂ) →L[ℂ] ℂ))) w :=
  orthant_kernel_2d_eval_on_diag f x v w hdiag

lemma orthant_kernel_nd_eq_slice (n : ℕ) (hn : 0 < n)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (v : Fin n → (Fin n → ℝ))
    (_ρ : ℝ)
    (_hg_an : AnalyticOnNhd ℂ (slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) (Metric.ball 0 _ρ))
    (w : Fin n → ℂ) (_hw : w ∈ Metric.ball 0 _ρ) (hdiag : ∀ i, w i = w ⟨0, hn⟩) :
    (f ∘ cAffine (Matrix.of fun i j => v j i) x) w =
      ((slice_fun f (fun i => (x i : ℂ)) (∑ j, v j)) ∘
        ((ContinuousLinearMap.proj ⟨0, hn⟩ : (Fin n → ℂ) →L[ℂ] ℂ))) w :=
  orthant_kernel_nd_eval_on_diag n hn f x v w hdiag

lemma orthant_kernel_cauchy_2d_eq
    (g : (Fin 2 → ℂ) → ℂ) (c : Fin 2 → ℂ) (r : Fin 2 → ℝ)
    (_hr_pos : ∀ i, 0 < r i) (w : Fin 2 → ℂ) (hw : ∀ i, w i ∈ Metric.ball (c i) (r i))
    (h_rep : ∀ u, (∀ i, u i ∈ Metric.ball (c i) (r i)) → iteratedCauchyIntegral2 g c r u = g u) :
    iteratedCauchyIntegral2 g c r =ᶠ[nhds w] g := by
  have heq : {u : Fin 2 → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} =
      Set.pi Set.univ (fun i => Metric.ball (c i) (r i)) := by
    ext u; simp
  have h_open : IsOpen {u : Fin 2 → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} := by
    rw [heq]
    exact isOpen_set_pi Set.finite_univ (fun i _ => Metric.isOpen_ball)
  have h_mem : w ∈ {u : Fin 2 → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} := hw
  have h_nhds := h_open.mem_nhds h_mem
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, h_nhds, fun u hu => h_rep u hu⟩

lemma orthant_kernel_cauchy_nd_eq (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (r : Fin n → ℝ)
    (_hr_pos : ∀ i, 0 < r i) (w : Fin n → ℂ) (hw : ∀ i, w i ∈ Metric.ball (c i) (r i))
    (h_rep : ∀ u, (∀ i, u i ∈ Metric.ball (c i) (r i)) → iteratedCauchy n g c r u = g u) :
    iteratedCauchy n g c r =ᶠ[nhds w] g := by
  have heq : {u : Fin n → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} =
      Set.pi Set.univ (fun i => Metric.ball (c i) (r i)) := by
    ext u; simp
  have h_open : IsOpen {u : Fin n → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} := by
    rw [heq]
    exact isOpen_set_pi Set.finite_univ (fun i _ => Metric.isOpen_ball)
  have h_mem : w ∈ {u : Fin n → ℂ | ∀ i, u i ∈ Metric.ball (c i) (r i)} := hw
  have h_nhds := h_open.mem_nhds h_mem
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, h_nhds, fun u hu => h_rep u hu⟩

def OrthantEOWData (n : ℕ) (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) ∧
  DifferentiableOn ℂ g (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) ∧
  ContinuousOn g (Metric.ball 0 ρ ∩
    (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
      {w : Fin n → ℂ | ∀ i, (w i).im = 0}))

lemma orthant_eowData_of_wedge (n : ℕ) (hn : 0 < n)
    (V_plus U : Set (Fin n → ℝ))
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U)
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ j, v j ∈ V_plus) :
    ∃ ρ : ℝ, 0 < ρ ∧
      OrthantEOWData n (f ∘ cAffine (Matrix.of fun i j => v j i) x) ρ := by
  have hcont_aff : Continuous (cAffine (Matrix.of fun i j => v j i) x) :=
    (differentiable_cAffine _ x).continuous
  have hre_cont : Continuous
      (fun w : Fin n → ℂ => fun i => (cAffine (Matrix.of fun i j => v j i) x w i).re) :=
    continuous_pi fun i =>
      Complex.continuous_re.comp ((continuous_apply i).comp hcont_aff)
  have hA_open : IsOpen {w : Fin n → ℂ |
      (fun i => (cAffine (Matrix.of fun i j => v j i) x w i).re) ∈ U} :=
    IsOpen.preimage hre_cont hU_open
  have h0 : (0 : Fin n → ℂ) ∈ {w : Fin n → ℂ |
      (fun i => (cAffine (Matrix.of fun i j => v j i) x w i).re) ∈ U} := by
    change (fun i => (cAffine (Matrix.of fun i j => v j i) x 0 i).re) ∈ U
    rw [cAffine_re]
    have hz : (fun j : Fin n => ((0 : Fin n → ℂ) j).re) = 0 := by
      ext j; simp
    rw [hz, Matrix.mulVec_zero, add_zero]
    exact hx_U
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hA_open 0 h0
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · have hmaps : Set.MapsTo (cAffine (Matrix.of fun i j => v j i) x)
        (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) (TubeDomain V_plus) :=
      fun w hw => cAffine_mem_tube_plus hn hV_plus_convex hV_plus_cone v hv x w hw.2
    exact h_holo_plus.comp (differentiable_cAffine _ x).differentiableOn hmaps
  · have hmaps : Set.MapsTo (cAffine (Matrix.of fun i j => v j i) x)
        (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n))
        (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) :=
      fun w hw => cAffine_mem_tube_minus hn hV_plus_convex hV_plus_cone v hv x w hw.2
    exact h_holo_minus.comp (differentiable_cAffine _ x).differentiableOn hmaps
  · have hmaps : Set.MapsTo (cAffine (Matrix.of fun i j => v j i) x)
        (Metric.ball 0 ρ ∩
          (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
            {w : Fin n → ℂ | ∀ i, (w i).im = 0}))
        (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
      intro w hw
      obtain ⟨hwb, hw'⟩ := hw
      rcases hw' with (hp | hm) | hr
      · exact Or.inl (Or.inl (cAffine_mem_tube_plus hn hV_plus_convex hV_plus_cone v hv x w hp))
      · exact Or.inl (Or.inr (cAffine_mem_tube_minus hn hV_plus_convex hV_plus_cone v hv x w hm))
      · refine Or.inr ⟨hball hwb, ?_⟩
        rw [cAffine_im]
        have hzero : (fun j => (w j).im) = 0 := by
          ext j; exact hr j
        rw [hzero, Matrix.mulVec_zero]
    exact h_cont.comp hcont_aff.continuousOn hmaps

lemma orthant_eowData_bounded_on_compact (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (hdata : OrthantEOWData n g ρ)
    (K : Set (Fin n → ℂ)) (hK : IsCompact K)
    (hK_sub : K ⊆ Metric.ball 0 ρ ∩
      (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
        {w : Fin n → ℂ | ∀ i, (w i).im = 0})) :
    ∃ M : ℝ, ∀ w ∈ K, ‖g w‖ ≤ M := by
  have hcont : ContinuousOn g K := hdata.2.2.mono hK_sub
  have h_img : IsCompact (g '' K) := hK.image_of_continuousOn hcont
  rcases h_img.isBounded.exists_norm_le with ⟨M, hM⟩
  refine ⟨M, fun w hw => ?_⟩
  exact hM (g w) (mem_image_of_mem g hw)

noncomputable def diagCLM (n : ℕ) : ℂ →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

lemma diagCLM_apply (n : ℕ) (t : ℂ) (i : Fin n) :
    diagCLM n t i = t := rfl

lemma diagCLM_mem_ball (n : ℕ) {ρ : ℝ} {t : ℂ} (ht : t ∈ Metric.ball 0 ρ) :
    diagCLM n t ∈ Metric.ball (0 : Fin n → ℂ) ρ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : ¬ (t ∈ Metric.ball (0 : ℂ) ρ) := by
      rw [Metric.mem_ball]
      intro h
      have := lt_of_le_of_lt dist_nonneg h
      linarith
    contradiction
  · rw [Metric.mem_ball]
    apply (dist_pi_lt_iff hρ).mpr
    intro i
    dsimp [diagCLM]
    exact Metric.mem_ball.mp ht

lemma diagCLM_mem_posOrthant (n : ℕ) {t : ℂ} (ht : 0 < t.im) :
    diagCLM n t ∈ TubeDomain (PosOrthant n) := by
  intro i
  simpa [diagCLM_apply] using ht

lemma diagCLM_mem_negOrthant (n : ℕ) {t : ℂ} (ht : t.im < 0) :
    diagCLM n t ∈ TubeDomain (NegOrthant n) := by
  intro i
  simpa [diagCLM_apply] using ht

lemma diagCLM_im_zero (n : ℕ) {t : ℂ} (ht : t.im = 0) :
    ∀ i, (diagCLM n t i).im = 0 := by
  intro i
  simpa [diagCLM_apply] using ht

lemma orthant_eowData_diag_diff_upper (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (hdata : OrthantEOWData n g ρ) :
    DifferentiableOn ℂ (g ∘ diagCLM n) (Metric.ball 0 ρ ∩ upperHalfPlane) := by
  have hmaps : Set.MapsTo (diagCLM n) (Metric.ball 0 ρ ∩ upperHalfPlane)
      (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) := by
    intro t ht
    exact ⟨diagCLM_mem_ball n ht.1, diagCLM_mem_posOrthant n ht.2⟩
  exact hdata.1.comp (diagCLM n).differentiable.differentiableOn hmaps

lemma orthant_eowData_diag_diff_lower (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (hdata : OrthantEOWData n g ρ) :
    DifferentiableOn ℂ (g ∘ diagCLM n) (Metric.ball 0 ρ ∩ lowerHalfPlane) := by
  have hmaps : Set.MapsTo (diagCLM n) (Metric.ball 0 ρ ∩ lowerHalfPlane)
      (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) := by
    intro t ht
    exact ⟨diagCLM_mem_ball n ht.1, diagCLM_mem_negOrthant n ht.2⟩
  exact hdata.2.1.comp (diagCLM n).differentiable.differentiableOn hmaps

lemma orthant_eowData_diag_continuousOn (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (hdata : OrthantEOWData n g ρ) :
    ContinuousOn (g ∘ diagCLM n)
      (Metric.ball 0 ρ ∩ (upperHalfPlane ∪ lowerHalfPlane ∪ {t : ℂ | t.im = 0})) := by
  have hmaps : Set.MapsTo (diagCLM n)
      (Metric.ball 0 ρ ∩ (upperHalfPlane ∪ lowerHalfPlane ∪ {t : ℂ | t.im = 0}))
      (Metric.ball 0 ρ ∩
        (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
          {w : Fin n → ℂ | ∀ i, (w i).im = 0})) := by
    intro t ht
    refine ⟨diagCLM_mem_ball n ht.1, ?_⟩
    rcases ht.2 with (hp | hm) | hr
    · exact Or.inl (Or.inl (diagCLM_mem_posOrthant n hp))
    · exact Or.inl (Or.inr (diagCLM_mem_negOrthant n hm))
    · exact Or.inr (diagCLM_im_zero n hr)
  exact hdata.2.2.comp (diagCLM n).continuous.continuousOn hmaps

lemma bogoliubov_partial_fraction (ζ₀ ζ₁ w₀ w₁ : ℂ)
    (h0 : ζ₀ - w₀ ≠ 0) (h1 : ζ₁ - w₁ ≠ 0)
    (h_diff : (w₀ - w₁) - (ζ₀ - ζ₁) ≠ 0) :
    (ζ₀ - w₀)⁻¹ * (ζ₁ - w₁)⁻¹ =
      ((w₀ - w₁) - (ζ₀ - ζ₁))⁻¹ * ((ζ₀ - w₀)⁻¹ - (ζ₁ - w₁)⁻¹) := by
  have heq : ((w₀ - w₁) - (ζ₀ - ζ₁)) = (ζ₁ - w₁) - (ζ₀ - w₀) := by ring
  rw [heq] at h_diff ⊢
  have h_sub : (ζ₀ - w₀)⁻¹ - (ζ₁ - w₁)⁻¹ =
      ((ζ₁ - w₁) - (ζ₀ - w₀)) * ((ζ₀ - w₀)⁻¹ * (ζ₁ - w₁)⁻¹) := by
    field_simp
  rw [h_sub, ← mul_assoc, inv_mul_cancel₀ h_diff, one_mul]

lemma analyticAt_bogoliubov_kernel (ζ₀ ζ₁ : ℂ) (w : Fin 2 → ℂ)
    (h0 : ζ₀ - w 0 ≠ 0) (h1 : ζ₁ - w 1 ≠ 0)
    (h_diff : (w 0 - w 1) - (ζ₀ - ζ₁) ≠ 0) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ =>
      ((u 0 - u 1) - (ζ₀ - ζ₁))⁻¹ * ((ζ₀ - u 0)⁻¹ - (ζ₁ - u 1)⁻¹)) w := by
  let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hP0 : AnalyticAt ℂ P0 w := P0.analyticAt w
  have hP1 : AnalyticAt ℂ P1 w := P1.analyticAt w
  have han_diff : AnalyticAt ℂ (fun u : Fin 2 → ℂ => ((u 0 - u 1) - (ζ₀ - ζ₁))) w := by
    change AnalyticAt ℂ (fun u => P0 u - P1 u - (ζ₀ - ζ₁)) w
    exact (hP0.sub hP1).sub analyticAt_const
  have han_diff_inv : AnalyticAt ℂ (fun u : Fin 2 → ℂ => ((u 0 - u 1) - (ζ₀ - ζ₁))⁻¹) w :=
    han_diff.inv h_diff
  have han0 : AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹) w := by
    have h : AnalyticAt ℂ (fun u => ζ₀ - P0 u) w := analyticAt_const.sub hP0
    exact h.inv h0
  have han1 : AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₁ - u 1)⁻¹) w := by
    have h : AnalyticAt ℂ (fun u => ζ₁ - P1 u) w := analyticAt_const.sub hP1
    exact h.inv h1
  exact han_diff_inv.mul (han0.sub han1)

lemma analyticAt_cauchy_prod_via_bogoliubov (ζ₀ ζ₁ : ℂ) (w : Fin 2 → ℂ)
    (h0 : ζ₀ - w 0 ≠ 0) (h1 : ζ₁ - w 1 ≠ 0)
    (h_diff : (w 0 - w 1) - (ζ₀ - ζ₁) ≠ 0) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹ * (ζ₁ - u 1)⁻¹) w := by
  have h_bog := analyticAt_bogoliubov_kernel ζ₀ ζ₁ w h0 h1 h_diff
  have h_open : IsOpen
      {u : Fin 2 → ℂ | ζ₀ - u 0 ≠ 0 ∧ ζ₁ - u 1 ≠ 0 ∧ (u 0 - u 1) - (ζ₀ - ζ₁) ≠ 0} := by
    let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
    have h1_op : IsOpen {u : Fin 2 → ℂ | ζ₀ - u 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub P0.continuous)
    have h2_op : IsOpen {u : Fin 2 → ℂ | ζ₁ - u 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub P1.continuous)
    have h3_op : IsOpen {u : Fin 2 → ℂ | (u 0 - u 1) - (ζ₀ - ζ₁) ≠ 0} :=
      isOpen_ne.preimage ((P0.continuous.sub P1.continuous).sub continuous_const)
    exact h1_op.inter (h2_op.inter h3_op)
  have hw_mem : w ∈ {u : Fin 2 → ℂ | ζ₀ - u 0 ≠ 0 ∧ ζ₁ - u 1 ≠ 0 ∧ (u 0 - u 1) - (ζ₀ - ζ₁) ≠ 0} :=
    ⟨h0, h1, h_diff⟩
  have h_ev : (fun u : Fin 2 → ℂ => ((u 0 - u 1) - (ζ₀ - ζ₁))⁻¹ * ((ζ₀ - u 0)⁻¹ - (ζ₁ - u 1)⁻¹))
      =ᶠ[nhds w] (fun u : Fin 2 → ℂ => (ζ₀ - u 0)⁻¹ * (ζ₁ - u 1)⁻¹) := by
    apply Filter.eventuallyEq_iff_exists_mem.mpr
    refine ⟨_, h_open.mem_nhds hw_mem, ?_⟩
    intro u hu
    exact (bogoliubov_partial_fraction ζ₀ ζ₁ (u 0) (u 1) hu.1 hu.2.1 hu.2.2).symm
  exact h_bog.congr h_ev

noncomputable def diagMeanCLM2 : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (1/2 : ℂ) • ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ) +
               (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ))

noncomputable def transverseDiffCLM2 : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (1/2 : ℂ) • ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ) -
               (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ))

lemma diagMeanCLM2_apply (w : Fin 2 → ℂ) :
    diagMeanCLM2 w = (w 0 + w 1) / 2 := by
  change (1/2 : ℂ) * (w 0 + w 1) = (w 0 + w 1) / 2
  ring

lemma transverseDiffCLM2_apply (w : Fin 2 → ℂ) :
    transverseDiffCLM2 w = (w 0 - w 1) / 2 := by
  change (1/2 : ℂ) * (w 0 - w 1) = (w 0 - w 1) / 2
  ring

lemma coord_reconstruction (w : Fin 2 → ℂ) :
    w 0 = diagMeanCLM2 w + transverseDiffCLM2 w ∧
    w 1 = diagMeanCLM2 w - transverseDiffCLM2 w := by
  simp only [diagMeanCLM2_apply, transverseDiffCLM2_apply]
  constructor <;> ring

lemma norm_half_c : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by
  norm_num

lemma diagMeanCLM2_mem_ball {ρ : ℝ} {w : Fin 2 → ℂ} (hw : w ∈ Metric.ball 0 ρ) :
    diagMeanCLM2 w ∈ Metric.ball (0 : ℂ) ρ := by
  rw [Metric.mem_ball] at hw ⊢
  have h0 : ‖w 0‖ < ρ := by
    rw [← dist_zero_right]
    exact lt_of_le_of_lt (dist_le_pi_dist w 0 0) hw
  have h1 : ‖w 1‖ < ρ := by
    rw [← dist_zero_right]
    exact lt_of_le_of_lt (dist_le_pi_dist w 0 1) hw
  rw [diagMeanCLM2_apply, dist_zero_right]
  calc ‖(w 0 + w 1) / 2‖
    _ = ‖(w 0 + w 1) * (1/2 : ℂ)‖ := by ring_nf
    _ = ‖w 0 + w 1‖ * ‖(1/2 : ℂ)‖ := norm_mul _ _
    _ = ‖w 0 + w 1‖ * (1/2) := by rw [norm_half_c]
    _ ≤ (‖w 0‖ + ‖w 1‖) * (1/2) := by gcongr; exact norm_add_le (w 0) (w 1)
    _ < (ρ + ρ) * (1/2) := by gcongr
    _ = ρ := by ring

lemma transverseDiffCLM2_mem_ball {ρ : ℝ} {w : Fin 2 → ℂ} (hw : w ∈ Metric.ball 0 ρ) :
    transverseDiffCLM2 w ∈ Metric.ball (0 : ℂ) ρ := by
  rw [Metric.mem_ball] at hw ⊢
  have h0 : ‖w 0‖ < ρ := by
    rw [← dist_zero_right]
    exact lt_of_le_of_lt (dist_le_pi_dist w 0 0) hw
  have h1 : ‖w 1‖ < ρ := by
    rw [← dist_zero_right]
    exact lt_of_le_of_lt (dist_le_pi_dist w 0 1) hw
  rw [transverseDiffCLM2_apply, dist_zero_right]
  calc ‖(w 0 - w 1) / 2‖
    _ = ‖(w 0 - w 1) * (1/2 : ℂ)‖ := by ring_nf
    _ = ‖w 0 - w 1‖ * ‖(1/2 : ℂ)‖ := norm_mul _ _
    _ = ‖w 0 - w 1‖ * (1/2) := by rw [norm_half_c]
    _ ≤ (‖w 0‖ + ‖w 1‖) * (1/2) := by
      gcongr
      exact norm_sub_le (w 0) (w 1)
    _ < (ρ + ρ) * (1/2) := by gcongr
    _ = ρ := by ring

lemma circleIntegrable_of_continuous {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (h_cont : ContinuousOn f (Metric.sphere c |R|)) :
    CircleIntegrable f c R :=
  ContinuousOn.circleIntegrable' h_cont

lemma continuousOn_cauchy_kernel {w c : ℂ} {R : ℝ}
    (hw : w ∉ Metric.sphere c |R|) :
    ContinuousOn (fun ζ => (ζ - w)⁻¹) (Metric.sphere c |R|) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · exact continuous_id.continuousOn.sub continuousOn_const
  · intro ζ hζ h_eq
    have : ζ = w := sub_eq_zero.mp h_eq
    subst this
    exact hw hζ

lemma circleIntegrable_cauchy_kernel {w c : ℂ} {R : ℝ}
    (hw : w ∉ Metric.sphere c |R|) :
    CircleIntegrable (fun ζ => (ζ - w)⁻¹) c R :=
  circleIntegrable_of_continuous (continuousOn_cauchy_kernel hw)

noncomputable def diagTransCLM2 : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (ContinuousLinearMap.fst ℂ ℂ ℂ) + (ContinuousLinearMap.snd ℂ ℂ ℂ)
    else
      (ContinuousLinearMap.fst ℂ ℂ ℂ) - (ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma diagTransCLM2_apply (p : ℂ × ℂ) (i : Fin 2) :
    diagTransCLM2 p i = if i = 0 then p.1 + p.2 else p.1 - p.2 := by
  simp only [diagTransCLM2, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

lemma diagTransCLM2_apply_zero (p : ℂ × ℂ) :
    diagTransCLM2 p 0 = p.1 + p.2 := by
  rw [diagTransCLM2_apply]
  simp

lemma diagTransCLM2_apply_one (p : ℂ × ℂ) :
    diagTransCLM2 p 1 = p.1 - p.2 := by
  rw [diagTransCLM2_apply]
  simp

lemma diagTrans_reconstruction (w : Fin 2 → ℂ) :
    diagTransCLM2 (diagMeanCLM2 w, transverseDiffCLM2 w) = w := by
  ext i
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp [(coord_reconstruction w).1.symm]
  · simp [(coord_reconstruction w).2.symm]

lemma diagMean_diagTrans (u v : ℂ) :
    diagMeanCLM2 (diagTransCLM2 (u, v)) = u := by
  rw [diagMeanCLM2_apply, diagTransCLM2_apply_zero, diagTransCLM2_apply_one]
  ring

lemma transverseDiff_diagTrans (u v : ℂ) :
    transverseDiffCLM2 (diagTransCLM2 (u, v)) = v := by
  rw [transverseDiffCLM2_apply, diagTransCLM2_apply_zero, diagTransCLM2_apply_one]
  ring

lemma diagTrans_im_zero (u v : ℂ) :
    (diagTransCLM2 (u, v) 0).im = u.im + v.im := by
  rw [diagTransCLM2_apply_zero, Complex.add_im]

lemma diagTrans_im_one (u v : ℂ) :
    (diagTransCLM2 (u, v) 1).im = u.im - v.im := by
  rw [diagTransCLM2_apply_one, Complex.sub_im]

lemma diagTrans_mem_posOrthant (u : ℂ) (v : ℂ) (hv : v.im = 0) (hu : 0 < u.im) :
    diagTransCLM2 (u, v) ∈ TubeDomain (PosOrthant 2) := by
  intro i
  dsimp
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp [hv, hu]
  · simp [hv, hu]

lemma diagTrans_mem_negOrthant (u : ℂ) (v : ℂ) (hv : v.im = 0) (hu : u.im < 0) :
    diagTransCLM2 (u, v) ∈ TubeDomain (NegOrthant 2) := by
  intro i
  dsimp
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp [hv, hu]
  · simp [hv, hu]

lemma diagTrans_im_both_zero (u : ℂ) (v : ℂ) (hu : u.im = 0) (hv : v.im = 0) :
    ∀ i, (diagTransCLM2 (u, v) i).im = 0 := by
  intro i
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp [hu, hv]
  · simp [hu, hv]

lemma diagTrans_mem_ball {u v : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ‖u‖ < ρ / 2) (hv : ‖v‖ < ρ / 2) :
    diagTransCLM2 (u, v) ∈ Metric.ball (0 : Fin 2 → ℂ) ρ := by
  rw [Metric.mem_ball, dist_zero_right]
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ < ρ / 2 + ρ / 2 := add_lt_add hu hv
      _ = ρ := add_halves ρ
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ < ρ / 2 + ρ / 2 := add_lt_add hu hv
      _ = ρ := add_halves ρ

lemma differentiable_diagTrans_left (v : ℂ) :
    Differentiable ℂ (fun (u : ℂ) => diagTransCLM2 (u, v)) := by
  have hd : Differentiable ℂ (fun (u : ℂ) => (u, v)) :=
    (differentiable_id : Differentiable ℂ (fun u : ℂ => u)).prodMk (differentiable_const v)
  exact diagTransCLM2.differentiable.comp hd

lemma diagTrans_slice_diff_upper (g : (Fin 2 → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData 2 g ρ) (v : ℂ) (hv : v.im = 0) (hv_norm : ‖v‖ < ρ / 2) :
    DifferentiableOn ℂ (fun u => g (diagTransCLM2 (u, v)))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ upperHalfPlane) := by
  have hmaps : Set.MapsTo (fun u => diagTransCLM2 (u, v))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ upperHalfPlane)
      (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant 2)) := by
    intro u hu
    refine ⟨diagTrans_mem_ball hρ (by simpa using hu.1) hv_norm, ?_⟩
    exact diagTrans_mem_posOrthant u v hv hu.2
  exact hdata.1.comp (differentiable_diagTrans_left v).differentiableOn hmaps

lemma diagTrans_slice_diff_lower (g : (Fin 2 → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData 2 g ρ) (v : ℂ) (hv : v.im = 0) (hv_norm : ‖v‖ < ρ / 2) :
    DifferentiableOn ℂ (fun u => g (diagTransCLM2 (u, v)))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ lowerHalfPlane) := by
  have hmaps : Set.MapsTo (fun u => diagTransCLM2 (u, v))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ lowerHalfPlane)
      (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant 2)) := by
    intro u hu
    refine ⟨diagTrans_mem_ball hρ (by simpa using hu.1) hv_norm, ?_⟩
    exact diagTrans_mem_negOrthant u v hv hu.2
  exact hdata.2.1.comp (differentiable_diagTrans_left v).differentiableOn hmaps

lemma diagTrans_slice_continuousOn (g : (Fin 2 → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData 2 g ρ) (v : ℂ) (hv : v.im = 0) (hv_norm : ‖v‖ < ρ / 2) :
    ContinuousOn (fun u => g (diagTransCLM2 (u, v)))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ (upperHalfPlane ∪ lowerHalfPlane ∪ {t : ℂ | t.im = 0})) := by
  have hmaps : Set.MapsTo (fun u => diagTransCLM2 (u, v))
      (Metric.ball (0 : ℂ) (ρ / 2) ∩ (upperHalfPlane ∪ lowerHalfPlane ∪ {t : ℂ | t.im = 0}))
      (Metric.ball 0 ρ ∩
        (TubeDomain (PosOrthant 2) ∪ TubeDomain (NegOrthant 2) ∪
          {w : Fin 2 → ℂ | ∀ i, (w i).im = 0})) := by
    intro u hu
    refine ⟨diagTrans_mem_ball hρ (by simpa using hu.1) hv_norm, ?_⟩
    rcases hu.2 with (h_up | h_low) | h_real
    · exact Or.inl (Or.inl (diagTrans_mem_posOrthant u v hv h_up))
    · exact Or.inl (Or.inr (diagTrans_mem_negOrthant u v hv h_low))
    · exact Or.inr (diagTrans_im_both_zero u v h_real hv)
  exact hdata.2.2.comp (differentiable_diagTrans_left v).continuous.continuousOn hmaps

lemma diagTrans_zero_eq_diag (u : ℂ) :
    diagTransCLM2 (u, 0) = fun _ => u := by
  ext i
  rw [diagTransCLM2_apply]
  fin_cases i
  · simp
  · simp

noncomputable def diagCauchy1 (g : (Fin 2 → ℂ) → ℂ) (R : ℝ) (u : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - u)⁻¹ • g (fun _ => ζ)

lemma analyticAt_diagCauchy1 (g : (Fin 2 → ℂ) → ℂ) {R : ℝ} (hR : 0 < R)
    (h_int : CircleIntegrable (fun ζ => g (fun _ => ζ)) 0 R)
    {u : ℂ} (hu : u ∈ Metric.ball 0 R) :
    AnalyticAt ℂ (diagCauchy1 g R) u := by
  lift R to NNReal using hR.le with R_nn
  have hu' : u ∈ Metric.eball 0 R_nn := by
    rw [Metric.eball_coe]
    exact hu
  have h_series := hasFPowerSeriesOn_cauchy_integral h_int hR
  exact h_series.analyticAt_of_mem hu'

lemma circleIntegrable_diagSlice (g : (Fin 2 → ℂ) → ℂ) {ρ : ℝ} (_hρ : 0 < ρ)
    (hdata : OrthantEOWData 2 g ρ) {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < ρ) :
    CircleIntegrable (fun ζ => g (fun _ => ζ)) 0 R := by
  have hmaps : Set.MapsTo (fun ζ : ℂ => (fun _ : Fin 2 => ζ))
      (Metric.sphere (0 : ℂ) |R|)
      (Metric.ball 0 ρ ∩ (TubeDomain (PosOrthant 2) ∪ TubeDomain (NegOrthant 2) ∪
        {w : Fin 2 → ℂ | ∀ i, (w i).im = 0})) := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hζ_ball : (fun _ : Fin 2 => ζ) ∈ Metric.ball (0 : Fin 2 → ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      apply (pi_norm_lt_iff (by linarith)).mpr
      intro i
      rw [hζ, abs_of_pos hR_pos]
      exact hR_lt
    refine ⟨hζ_ball, ?_⟩
    rcases lt_trichotomy (0 : ℝ) ζ.im with h_pos | h_zero | h_neg
    · left; left
      intro i; exact h_pos
    · right
      intro i; exact h_zero.symm
    · left; right
      intro i; exact h_neg
  have h_cont_sphere : ContinuousOn (fun ζ => g (fun _ => ζ)) (Metric.sphere 0 |R|) := by
    have hd_cont : Continuous (fun ζ : ℂ => (fun _ : Fin 2 => ζ)) :=
      continuous_pi fun _ => continuous_id
    exact hdata.2.2.comp hd_cont.continuousOn hmaps
  exact circleIntegrable_of_continuous h_cont_sphere

lemma diagCauchy1_eq_of_differentiableOn
    (g : (Fin 2 → ℂ) → ℂ) {R : ℝ} (_hR : 0 < R)
    (h_diff : DifferentiableOn ℂ (fun ζ => g (fun _ => ζ)) (Metric.closedBall 0 R))
    {u : ℂ} (hu : u ∈ Metric.ball 0 R) :
    diagCauchy1 g R u = g (fun _ => u) := by
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_diff hu
  have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  change (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - u)⁻¹ • g (fun _ => ζ) = _
  rw [h_cauchy, ← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]

noncomputable def eowAnalyticKernel2 (g : (Fin 2 → ℂ) → ℂ) (R : ℝ) (w : Fin 2 → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ ζ in C(0, R), (ζ - diagMeanCLM2 w)⁻¹ • g (diagTransCLM2 (ζ, transverseDiffCLM2 w))

theorem eowAnalyticKernel2_eq_of_differentiableOn
    (g : (Fin 2 → ℂ) → ℂ) {R : ℝ} (_hR : 0 < R)
    (w : Fin 2 → ℂ)
    (h_diff : DifferentiableOn ℂ (fun ζ => g (diagTransCLM2 (ζ, transverseDiffCLM2 w)))
      (Metric.closedBall 0 R))
    (hw_mean : diagMeanCLM2 w ∈ Metric.ball 0 R) :
    eowAnalyticKernel2 g R w = g w := by
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_diff hw_mean
  have h_2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  change (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R),
    (ζ - diagMeanCLM2 w)⁻¹ • g (diagTransCLM2 (ζ, transverseDiffCLM2 w)) = _
  rw [h_cauchy, ← mul_smul, inv_mul_cancel₀ h_2piI_ne, one_smul]
  exact congr_arg g (diagTrans_reconstruction w)

lemma analyticOnNhd_diagMean_comp (G1 : ℂ → ℂ) {ρ : ℝ}
    (hG1 : AnalyticOnNhd ℂ G1 (Metric.ball 0 ρ)) :
    AnalyticOnNhd ℂ (G1 ∘ diagMeanCLM2) (Metric.ball (0 : Fin 2 → ℂ) ρ) := by
  intro w hw
  have hw_mean := diagMeanCLM2_mem_ball hw
  exact (hG1 (diagMeanCLM2 w) hw_mean).comp (diagMeanCLM2.analyticAt w)

lemma analyticOnNhd_of_continuousOn_upper_lower {U : Set ℂ} (hU : IsOpen U) (φ : ℂ → ℂ)
    (h_cont : ContinuousOn φ U)
    (h_pos : DifferentiableOn ℂ φ (U ∩ Analysis.upperHalfPlane))
    (h_neg : DifferentiableOn ℂ φ (U ∩ Analysis.lowerHalfPlane)) :
    AnalyticOnNhd ℂ φ U := by
  have h_diff_split : ∀ (x1 x2 y : ℝ),
      Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0) ⊆ U →
      DifferentiableOn ℂ φ (Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0)) := by
    intro x1 x2 y hsubU
    rcases lt_trichotomy y 0 with h | h | h
    · have h_min : min y 0 = y := min_eq_left h.le
      have h_max : max y 0 = 0 := max_eq_right h.le
      exact h_neg.mono fun z hz => ⟨hsubU hz, by
        rw [mem_reProdIm, h_min, h_max] at hz
        exact hz.2.2⟩
    · have h_min : min y 0 = 0 := by rw [h]; exact min_self 0
      have h_max : max y 0 = 0 := by rw [h]; exact max_self 0
      have h_empty : Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0) = ∅ := by
        ext z; simp [mem_reProdIm, h_min, h_max]
      rw [h_empty]
      exact differentiableOn_empty
    · have h_min : min y 0 = 0 := min_eq_right h.le
      have h_max : max y 0 = y := max_eq_left h.le
      exact h_pos.mono fun z hz => ⟨hsubU hz, by
        rw [mem_reProdIm, h_min, h_max] at hz
        exact hz.2.1⟩
  have h_cons : IsConservativeOn φ U := by
    intro z w hzw
    rw [eq_neg_iff_add_eq_zero]
    have h_cont_rect : ContinuousOn φ (z.Rectangle w) := h_cont.mono hzw
    have h_open_rect_sub : ∀ (a1 a2 b1 b2 : ℝ),
        Ioo a1 a2 ⊆ uIcc z.re w.re → Ioo b1 b2 ⊆ uIcc z.im w.im →
        Ioo a1 a2 ×ℂ Ioo b1 b2 ⊆ U := by
      intro a1 a2 b1 b2 ha hb v hv
      rw [mem_reProdIm] at hv
      exact hzw (by rw [Complex.Rectangle, mem_reProdIm]; exact ⟨ha hv.1, hb hv.2⟩)
    have h_min_max_sub : ∀ (p q : ℝ), Ioo (min p q) (max p q) ⊆ uIcc p q := by
      intro p q t ht
      rw [uIcc]
      exact ⟨ht.1.le, ht.2.le⟩
    by_cases h0 : (0 : ℝ) ∈ uIcc z.im w.im
    · have hf_int_w : IntervalIntegrable (fun y => φ (w.re + y * I)) volume z.im 0 ∧
          IntervalIntegrable (fun y => φ (w.re + y * I)) volume 0 w.im :=
        ⟨Analysis.intervalIntegrable_of_continuousOn_rect z w φ w.re right_mem_uIcc z.im 0
            left_mem_uIcc h0 h_cont_rect,
          Analysis.intervalIntegrable_of_continuousOn_rect z w φ w.re right_mem_uIcc 0 w.im
            h0 right_mem_uIcc h_cont_rect⟩
      have hf_int_z : IntervalIntegrable (fun y => φ (z.re + y * I)) volume z.im 0 ∧
          IntervalIntegrable (fun y => φ (z.re + y * I)) volume 0 w.im :=
        ⟨Analysis.intervalIntegrable_of_continuousOn_rect z w φ z.re left_mem_uIcc z.im 0
            left_mem_uIcc h0 h_cont_rect,
          Analysis.intervalIntegrable_of_continuousOn_rect z w φ z.re left_mem_uIcc 0 w.im
            h0 right_mem_uIcc h_cont_rect⟩
      rw [Analysis.wedgeIntegral_split_y z w 0 φ hf_int_w hf_int_z]
      have h1 : wedgeIntegral z (w.re + (0 : ℝ) * I) φ +
          wedgeIntegral (w.re + (0 : ℝ) * I) z φ = 0 := by
        apply Analysis.wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn
        · apply h_cont_rect.mono
          intro v hv
          rw [Complex.Rectangle, mem_reProdIm] at hv ⊢
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
            mul_im, I_im, mul_one, add_zero] at hv
          exact ⟨hv.1, uIcc_subset_uIcc left_mem_uIcc h0 hv.2⟩
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
            mul_im, I_im, mul_one, add_zero]
          exact h_diff_split (min z.re w.re) (max z.re w.re) z.im
            (h_open_rect_sub _ _ _ _ (h_min_max_sub z.re w.re)
              ((h_min_max_sub z.im 0).trans (uIcc_subset_uIcc left_mem_uIcc h0)))
      have h2 : wedgeIntegral (z.re + (0 : ℝ) * I) w φ +
          wedgeIntegral w (z.re + (0 : ℝ) * I) φ = 0 := by
        apply Analysis.wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn
        · apply h_cont_rect.mono
          intro v hv
          rw [Complex.Rectangle, mem_reProdIm] at hv ⊢
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
            mul_im, I_im, mul_one, add_zero] at hv
          exact ⟨hv.1, uIcc_subset_uIcc h0 right_mem_uIcc hv.2⟩
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
            mul_im, I_im, mul_one, add_zero, min_comm 0 w.im, max_comm 0 w.im]
          exact h_diff_split (min z.re w.re) (max z.re w.re) w.im
            (h_open_rect_sub _ _ _ _ (h_min_max_sub z.re w.re)
              (by rw [min_comm w.im 0, max_comm w.im 0]
                  exact (h_min_max_sub 0 w.im).trans (uIcc_subset_uIcc h0 right_mem_uIcc)))
      rw [h1, h2, add_zero]
    · apply Analysis.wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn φ z w h_cont_rect
      have h_in_U := h_open_rect_sub _ _ _ _ (h_min_max_sub z.re w.re) (h_min_max_sub z.im w.im)
      rcases lt_trichotomy 0 z.im with h | h | h
      · have hw_im : 0 < w.im := by
          by_contra h_contra
          push Not at h_contra
          exact h0 (mem_uIcc.mpr (Or.inr ⟨h_contra, h.le⟩))
        exact h_pos.mono fun v hv => ⟨h_in_U hv, lt_trans (lt_min h hw_im) (mem_reProdIm.mp hv).2.1⟩
      · exact False.elim (h0 (h ▸ left_mem_uIcc))
      · have hw_im : w.im < 0 := by
          by_contra h_contra
          push Not at h_contra
          exact h0 (mem_uIcc.mpr (Or.inl ⟨h.le, h_contra⟩))
        exact h_neg.mono fun v hv => ⟨h_in_U hv, lt_trans (mem_reProdIm.mp hv).2.2 (max_lt h hw_im)⟩
  have h_diff : DifferentiableOn ℂ φ U :=
    (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨h_cons, h_cont⟩
  exact h_diff.analyticOnNhd hU

theorem orthant_eowData_diag_analyticOnNhd (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (hdata : OrthantEOWData n g ρ) :
    AnalyticOnNhd ℂ (g ∘ diagCLM n) (Metric.ball 0 ρ) := by
  refine analyticOnNhd_of_continuousOn_upper_lower Metric.isOpen_ball (g ∘ diagCLM n) ?_
    (orthant_eowData_diag_diff_upper n g ρ hdata)
    (orthant_eowData_diag_diff_lower n g ρ hdata)
  refine (orthant_eowData_diag_continuousOn n g ρ hdata).mono fun t ht => ⟨ht, ?_⟩
  rcases lt_trichotomy 0 t.im with hp | hz | hm
  · exact Or.inl (Or.inl hp)
  · exact Or.inr hz.symm
  · exact Or.inl (Or.inr hm)

theorem orthant_eowData_directional_slice_analyticOnNhd (n : ℕ)
    (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hdata : OrthantEOWData n g ρ)
    (x y : Fin n → ℝ) (hx : ‖x‖ < ρ / 2) (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ < ρ / 2) :
    AnalyticOnNhd ℂ (fun ζ : ℂ => g (fun i => (x i : ℂ) + ζ * (y i : ℂ)))
      (Metric.ball (0 : ℂ) 1) := by
  let γ : ℂ → (Fin n → ℂ) := fun ζ i => (x i : ℂ) + ζ * (y i : ℂ)
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun i =>
      (differentiable_const (x i : ℂ)).add (differentiable_id.mul (differentiable_const (y i : ℂ)))
  have hγ_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, γ ζ ∈ Metric.ball (0 : Fin n → ℂ) ρ := by
    intro ζ hζ
    have hζ_lt : ‖ζ‖ < 1 := by simpa using hζ
    rw [Metric.mem_ball, dist_zero_right]
    apply (pi_norm_lt_iff hρ).mpr
    intro i
    have hxi : |x i| < ρ / 2 := (norm_le_pi_norm x i).trans_lt hx
    have hyi : |y i| < ρ / 2 := (norm_le_pi_norm y i).trans_lt hy
    dsimp [γ]
    calc ‖(x i : ℂ) + ζ * (y i : ℂ)‖
      _ ≤ ‖(x i : ℂ)‖ + ‖ζ * (y i : ℂ)‖ := norm_add_le _ _
      _ = |x i| + ‖ζ‖ * |y i| := by simp [Complex.norm_real]
      _ ≤ |x i| + 1 * |y i| := by nlinarith [abs_nonneg (y i)]
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := add_halves ρ
  refine analyticOnNhd_of_continuousOn_upper_lower Metric.isOpen_ball (g ∘ γ) ?_ ?_ ?_
  · refine hdata.2.2.comp hγ_diff.continuous.continuousOn fun ζ hζ => ⟨hγ_ball ζ hζ, ?_⟩
    rcases lt_trichotomy 0 ζ.im with hp | hz | hm
    · refine Or.inl (Or.inl fun i => ?_)
      dsimp [γ]
      simp [Complex.mul_im, mul_pos hp (hy_pos i)]
    · refine Or.inr fun i => ?_
      dsimp [γ]
      simp [Complex.mul_im, hz.symm]
    · refine Or.inl (Or.inr fun i => ?_)
      dsimp [γ]
      simp [Complex.mul_im, mul_neg_of_neg_of_pos hm (hy_pos i)]
  · refine hdata.1.comp hγ_diff.differentiableOn fun ζ hζ => ⟨hγ_ball ζ hζ.1, fun i => ?_⟩
    dsimp [γ]
    have hp : 0 < ζ.im := hζ.2
    simp [Complex.mul_im, mul_pos hp (hy_pos i)]
  · refine hdata.2.1.comp hγ_diff.differentiableOn fun ζ hζ => ⟨hγ_ball ζ hζ.1, fun i => ?_⟩
    dsimp [γ]
    have hm : ζ.im < 0 := hζ.2
    simp [Complex.mul_im, mul_neg_of_neg_of_pos hm (hy_pos i)]

theorem orthant_eow_extension_1d
    (g : (Fin 1 → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hdata : OrthantEOWData 1 g ρ) :
    OrthantEOWCore 1 g := by
  let P0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let G : (Fin 1 → ℂ) → ℂ := (g ∘ diagCLM 1) ∘ P0
  have h_diag_an := orthant_eowData_diag_analyticOnNhd 1 g ρ hdata
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 ρ) := by
    intro w hw
    have hw0 : P0 w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      exact (norm_le_pi_norm w 0).trans_lt hw
    exact (h_diag_an (P0 w) hw0).comp (P0.analyticAt w)
  have hG_eq : ∀ w : Fin 1 → ℂ, G w = g w := by
    intro w
    dsimp [G, P0]
    congr 1
    ext i
    fin_cases i
    rfl
  obtain ⟨z₁, hz₁_b, hz₁_pos⟩ := posOrthant_ball_inter_nonempty 1 ρ hρ
  obtain ⟨z₂, hz₂_b, hz₂_neg⟩ := negOrthant_ball_inter_nonempty 1 ρ hρ
  have h_open1 : IsOpen (Metric.ball (0 : Fin 1 → ℂ) ρ ∩ TubeDomain (PosOrthant 1)) :=
    Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant 1))
  have h_open2 : IsOpen (Metric.ball (0 : Fin 1 → ℂ) ρ ∩ TubeDomain (NegOrthant 1)) :=
    Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_NegOrthant 1))
  exact ⟨ρ, hρ, G, hG_an,
    ⟨_, h_open1, ⟨z₁, hz₁_b, hz₁_pos⟩, subset_rfl, fun w _ => hG_eq w⟩,
    ⟨_, h_open2, ⟨z₂, hz₂_b, hz₂_neg⟩, subset_rfl, fun w _ => hG_eq w⟩⟩


lemma alternating_sum_powerset {α : Type*} [DecidableEq α] (B : Finset α) :
    (∑ T ∈ B.powerset, (-1 : ℝ) ^ T.card) = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · simp only [Finset.insert_ne_empty, ↓reduceIte]
      have h_im : (∑ T ∈ Finset.image (insert a) s.powerset, (-1 : ℝ) ^ T.card) =
          - ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ h_eq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have h_er := congr_arg (fun U => Finset.erase U a) h_eq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h_er
      rw [h_im, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))

lemma alternating_sum_superset (m : ℕ) (A : Finset (Fin m)) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => A ⊆ S), (-1 : ℝ) ^ (m - S.card)) =
      if A = Finset.univ then 1 else 0 := by
  have h_bij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => A ⊆ S), (-1 : ℝ) ^ (m - S.card)) =
        ∑ T ∈ (Aᶜ).powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset, Finset.compl_subset_compl]
      exact (Finset.mem_filter.mp hS).2
    · intro S₁ _ S₂ _ h_eq
      exact compl_injective h_eq
    · intro T hT
      refine ⟨Tᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, compl_compl T⟩
      rw [← Finset.compl_subset_compl, compl_compl]
      exact Finset.mem_powerset.mp hT
    · intro S _
      rw [Finset.card_compl, Fintype.card_fin]
  rw [h_bij, alternating_sum_powerset]
  have h_iff : Aᶜ = ∅ ↔ A = Finset.univ := by
    constructor
    · intro hc
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hxc : x ∈ Aᶜ := Finset.mem_compl.mpr hx
      rw [hc] at hxc
      exact Finset.notMem_empty x hxc
    · rintro rfl
      simp
  by_cases h : A = Finset.univ
  · simp only [h, Finset.compl_univ, ↓reduceIte]
  · have h2 : Aᶜ ≠ ∅ := fun hc => h (h_iff.mp hc)
    simp only [h2, ↓reduceIte, h]

def optReq {m : ℕ} (f : Fin m → Option (Fin m)) : Finset (Fin m) :=
  Finset.univ.biUnion fun i => match f i with | none => ∅ | some k => {k}

lemma optReq_eq_univ_iff {m : ℕ} (f : Fin m → Option (Fin m)) :
    optReq f = Finset.univ ↔ ∃ σ : Equiv.Perm (Fin m), f = fun i => some (σ i) := by
  constructor
  · intro h_univ
    have h_surj : ∀ k : Fin m, ∃ i : Fin m, f i = some k := by
      intro k
      have hk : k ∈ optReq f := by rw [h_univ]; exact Finset.mem_univ k
      rcases Finset.mem_biUnion.mp hk with ⟨i, _, hi⟩
      cases hfi : f i with
      | none => simp [hfi] at hi
      | some j =>
        rw [hfi, Finset.mem_singleton] at hi
        exact ⟨i, by rw [hfi, hi]⟩
    choose g hg using h_surj
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ h_eq
      have h1 := hg k₁
      rw [h_eq, hg k₂] at h1
      exact Option.some.inj h1.symm
    let σ_inv : Equiv.Perm (Fin m) :=
      Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
    refine ⟨σ_inv.symm, ?_⟩
    ext i
    obtain ⟨k, hk⟩ := σ_inv.surjective i
    have hgk : g k = i := hk
    have h_app : σ_inv.symm i = k := by
      rw [← hk]
      exact σ_inv.symm_apply_apply k
    rw [h_app, ← hgk, hg k]
  · rintro ⟨σ, rfl⟩
    ext k
    simp only [optReq, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and,
      iff_true]
    exact ⟨σ.symm k, (Equiv.apply_symm_apply σ k).symm⟩

lemma multilinear_polarization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (p : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
    (y₀ : E) (w : Fin m → E) :
    (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * p (fun _ => y₀ + ∑ k ∈ S, w k)) =
      ∑ σ : Equiv.Perm (Fin m), p (fun i => w (σ i)) := by
  let term : Finset (Fin m) → Option (Fin m) → E := fun S o =>
    match o with
    | none => y₀
    | some k => if k ∈ S then w k else 0
  have h_sum_term :
      ∀ S : Finset (Fin m), y₀ + (∑ k ∈ S, w k) = ∑ o : Option (Fin m), term S o := by
    intro S
    rw [Fintype.sum_option]
    dsimp [term]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp
  have h_expand : ∀ S : Finset (Fin m),
      p (fun _ => y₀ + ∑ k ∈ S, w k) =
        ∑ f : Fin m → Option (Fin m), p (fun i => term S (f i)) := by
    intro S
    rw [h_sum_term S]
    have h := p.toMultilinearMap.map_sum_finset (fun _ o => term S o) (fun _ => Finset.univ)
    simpa [Fintype.piFinset_univ] using h
  have h_term_eq : ∀ (S : Finset (Fin m)) (f : Fin m → Option (Fin m)),
      p (fun i => term S (f i)) =
        if optReq f ⊆ S then p (fun i => term Finset.univ (f i)) else 0 := by
    intro S f
    by_cases hsub : optReq f ⊆ S
    · simp only [hsub, ↓reduceIte]
      congr 1
      ext i
      cases hfi : f i with
      | none => rfl
      | some k =>
        have hk : k ∈ optReq f := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hfi]⟩
        simp [term, hsub hk]
    · simp only [hsub, ↓reduceIte]
      rcases Finset.not_subset.mp hsub with ⟨k, hk_req, hk_not⟩
      rcases Finset.mem_biUnion.mp hk_req with ⟨i, _, hi⟩
      have hfi : f i = some k := by
        cases h : f i with
        | none => simp [h] at hi
        | some j =>
          rw [h, Finset.mem_singleton] at hi
          exact congr_arg some hi.symm
      exact p.map_coord_zero i (by rw [hfi]; simp only [term, hk_not, ↓reduceIte])
  simp_rw [h_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_inner : ∀ f : Fin m → Option (Fin m),
      (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * p (fun i => term S (f i))) =
        if optReq f = Finset.univ then p (fun i => term Finset.univ (f i)) else 0 := by
    intro f
    have h_congr_S :
        (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * p (fun i => term S (f i))) =
        ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
          (if optReq f ⊆ S then p (fun i => term Finset.univ (f i)) else 0) :=
      Finset.sum_congr rfl fun S _ => by rw [h_term_eq S f]
    rw [h_congr_S]
    have h_fil : (∑ S : Finset (Fin m),
        (-1 : ℝ) ^ (m - S.card) *
          (if optReq f ⊆ S then p (fun i => term Finset.univ (f i)) else 0)) =
        (∑ S ∈ Finset.univ.filter (fun S => optReq f ⊆ S), (-1 : ℝ) ^ (m - S.card)) *
          p (fun i => term Finset.univ (f i)) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [h_fil, alternating_sum_superset]
    split_ifs <;> ring
  simp_rw [h_inner, ← Finset.sum_filter]
  have h_perm_sum :
      (∑ f ∈ Finset.univ.filter (fun f : Fin m → Option (Fin m) => optReq f = Finset.univ),
        p (fun i => term Finset.univ (f i))) =
      ∑ σ : Equiv.Perm (Fin m), p (fun i => w (σ i)) := by
    refine Finset.sum_bij
      (fun f hf => Classical.choose ((optReq_eq_univ_iff f).mp (Finset.mem_filter.mp hf).2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ h_eq
      have h1 := Classical.choose_spec ((optReq_eq_univ_iff f₁).mp (Finset.mem_filter.mp hf₁).2)
      have h2 := Classical.choose_spec ((optReq_eq_univ_iff f₂).mp (Finset.mem_filter.mp hf₂).2)
      rw [h1, h2, h_eq]
    · intro σ _
      let f : Fin m → Option (Fin m) := fun i => some (σ i)
      have hf : f ∈ Finset.univ.filter (fun f => optReq f = Finset.univ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (optReq_eq_univ_iff f).mpr ⟨σ, rfl⟩⟩
      refine ⟨f, hf, ?_⟩
      have hspec := Classical.choose_spec ((optReq_eq_univ_iff f).mp (Finset.mem_filter.mp hf).2)
      apply Equiv.ext
      intro i
      have hi : some (σ i) = some ((Classical.choose
          ((optReq_eq_univ_iff f).mp (Finset.mem_filter.mp hf).2)) i) := congr_fun hspec i
      exact (Option.some.inj hi).symm
    · intro f hf
      have hspec := Classical.choose_spec ((optReq_eq_univ_iff f).mp (Finset.mem_filter.mp hf).2)
      conv_lhs => rw [hspec]
      congr 1
      ext i
      simp [term]
  exact h_perm_sum

lemma sum_perm_multilinear_basis (n k : ℕ)
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ) (y : Fin n → ℝ) :
    (∑ α : Fin k → Fin n, (∏ j : Fin k, y (α j)) *
        ∑ σ : Equiv.Perm (Fin k), p (fun j => Pi.single (α (σ j)) (1 : ℝ))) =
      (k.factorial : ℝ) * p (fun _ => y) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hy_basis : y = ∑ i : Fin n, y i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h_diag : (∑ β : Fin k → Fin n, (∏ j : Fin k, y (β j)) *
      p (fun j => Pi.single (β j) (1 : ℝ))) = p (fun _ => y) := by
    have h_map := p.toMultilinearMap.map_sum_finset
      (fun _ i => y i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) (fun _ => Finset.univ)
    simp only [Fintype.piFinset_univ] at h_map
    have h_lhs : p (fun _ => y) =
        p.toMultilinearMap (fun _ => ∑ i : Fin n, y i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
      rw [← hy_basis]; rfl
    rw [h_lhs, h_map]
    refine Finset.sum_congr rfl fun β _ => ?_
    change (∏ j : Fin k, y (β j)) * p (fun j => Pi.single (β j) (1 : ℝ)) =
      p (fun j => y (β j) • (Pi.single (β j) (1 : ℝ) : Fin n → ℝ))
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  have h_each_σ : ∀ σ : Equiv.Perm (Fin k),
      (∑ α : Fin k → Fin n, (∏ j : Fin k, y (α j)) *
          p (fun j => Pi.single (α (σ j)) (1 : ℝ))) = p (fun _ => y) := by
    intro σ
    rw [← h_diag]
    refine Finset.sum_bij (fun α _ => α ∘ σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro α₁ _ α₂ _ h_eq
      funext j
      have := congr_fun h_eq (σ.symm j)
      simpa using this
    · intro β _
      refine ⟨β ∘ σ.symm, Finset.mem_univ _, ?_⟩
      ext j
      simp
    · intro α _
      dsimp only [Function.comp_apply]
      congr 1
      exact (Equiv.prod_comp σ (fun j => y (α j))).symm
  simp_rw [h_each_σ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def orthantSlice {n : ℕ} (g : (Fin n → ℂ) → ℂ) (x y : Fin n → ℝ) (ζ : ℂ) : ℂ :=
  g (fun i => (x i : ℂ) + ζ * (y i : ℂ))

noncomputable def orthantSliceCoeff {n : ℕ} (g : (Fin n → ℂ) → ℂ) (x y : Fin n → ℝ)
    (m : ℕ) : ℂ :=
  (cauchyPowerSeries (orthantSlice g x y) 0 (5 / 4) m) (fun _ => 1)

def orthantBox (n : ℕ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, ρ / 8 ≤ y i ∧ y i ≤ 3 * ρ / 8}

lemma isCompact_orthantBox (n : ℕ) (ρ : ℝ) : IsCompact (orthantBox n ρ) := by
  have heq : orthantBox n ρ = Set.pi Set.univ (fun _ => Set.Icc (ρ / 8) (3 * ρ / 8)) := by
    ext y
    simp only [orthantBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [heq]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma orthantBox_subset_posOrthant (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    orthantBox n ρ ⊆ PosOrthant n := by
  intro y hy i
  linarith [(hy i).1]

lemma orthantBox_norm_le {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin n → ℝ} (hy : y ∈ orthantBox n ρ) :
    ‖y‖ ≤ 3 * ρ / 8 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hy i).1], (hy i).2⟩

lemma orthantSlice_mem_wedge {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {x y : Fin n → ℝ} (hx : ‖x‖ ≤ ρ / 8) (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8)
    {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) :
    (fun i => (x i : ℂ) + ζ * (y i : ℂ)) ∈
      Metric.ball (0 : Fin n → ℂ) ρ ∩
        (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
          {w : Fin n → ℂ | ∀ i, (w i).im = 0}) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff hρ).mpr fun i => ?_
    have hxi : |x i| ≤ ρ / 8 := (norm_le_pi_norm x i).trans hx
    have hyi : |y i| ≤ 3 * ρ / 8 := (norm_le_pi_norm y i).trans hy
    calc ‖(x i : ℂ) + ζ * (y i : ℂ)‖
        ≤ ‖(x i : ℂ)‖ + ‖ζ * (y i : ℂ)‖ := norm_add_le _ _
      _ = |x i| + ‖ζ‖ * |y i| := by simp [Complex.norm_real]
      _ ≤ ρ / 8 + (3 / 2) * (3 * ρ / 8) := by nlinarith [abs_nonneg (y i)]
      _ < ρ := by linarith
  · rcases lt_trichotomy 0 ζ.im with hp | hz | hm
    · exact Or.inl (Or.inl fun i => by simp [Complex.mul_im, mul_pos hp (hy_pos i)])
    · exact Or.inr fun i => by simp [Complex.mul_im, hz.symm]
    · exact Or.inl (Or.inr fun i => by simp [Complex.mul_im, mul_neg_of_neg_of_pos hm (hy_pos i)])

lemma orthantSlice_analyticOnNhd (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {x y : Fin n → ℝ}
    (hx : ‖x‖ ≤ ρ / 8) (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) :
    AnalyticOnNhd ℂ (orthantSlice g x y) (Metric.ball (0 : ℂ) (3 / 2)) := by
  let γ : ℂ → (Fin n → ℂ) := fun ζ i => (x i : ℂ) + ζ * (y i : ℂ)
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun i =>
      (differentiable_const (x i : ℂ)).add (differentiable_id.mul (differentiable_const (y i : ℂ)))
  refine analyticOnNhd_of_continuousOn_upper_lower Metric.isOpen_ball (g ∘ γ) ?_ ?_ ?_
  · refine hdata.2.2.comp hγ_diff.continuous.continuousOn fun ζ hζ => ?_
    exact orthantSlice_mem_wedge hρ hx hy_pos hy (by simpa using hζ)
  · refine hdata.1.comp hγ_diff.differentiableOn fun ζ hζ => ⟨?_, fun i => ?_⟩
    · exact (orthantSlice_mem_wedge hρ hx hy_pos hy (by simpa using hζ.1)).1
    · have hp : 0 < ζ.im := hζ.2
      simp [γ, Complex.mul_im, mul_pos hp (hy_pos i)]
  · refine hdata.2.1.comp hγ_diff.differentiableOn fun ζ hζ => ⟨?_, fun i => ?_⟩
    · exact (orthantSlice_mem_wedge hρ hx hy_pos hy (by simpa using hζ.1)).1
    · have hm : ζ.im < 0 := hζ.2
      simp [γ, Complex.mul_im, mul_neg_of_neg_of_pos hm (hy_pos i)]

lemma orthantSlice_hasFPowerSeriesOnBall (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {x y : Fin n → ℝ}
    (hx : ‖x‖ ≤ ρ / 8) (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) :
    HasFPowerSeriesOnBall (orthantSlice g x y)
      (cauchyPowerSeries (orthantSlice g x y) 0 (5 / 4)) 0 (5 / 4 : NNReal) := by
  have han := orthantSlice_analyticOnNhd n g hρ hdata hx hy_pos hy
  have h_coe : ((5 / 4 : NNReal) : ℝ) = 5 / 4 := by norm_num
  have hdiff : DifferentiableOn ℂ (orthantSlice g x y)
      (Metric.closedBall 0 ((5 / 4 : NNReal) : ℝ)) := by
    refine han.differentiableOn.mono fun ζ hζ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, h_coe] at hζ
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hζ (by norm_num)
  have hP := hdiff.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 5 / 4)
  rwa [h_coe] at hP

lemma orthant_eowData_uniform_box_bound (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (ρ / 8),
      ∀ y ∈ orthantBox n ρ,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) (5 / 4),
        ‖orthantSlice g x y ζ‖ ≤ M := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × ℂ) :=
    Metric.closedBall 0 (ρ / 8) ×ˢ (orthantBox n ρ ×ˢ Metric.closedBall 0 (5 / 4))
  have hS_comp : IsCompact S :=
    (isCompact_closedBall _ _).prod ((isCompact_orthantBox n ρ).prod (isCompact_closedBall _ _))
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) × ℂ → (Fin n → ℂ) :=
    fun p i => (p.1 i : ℂ) + p.2.2 * (p.2.1 i : ℂ)
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
      ((continuous_snd.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))
  have h_sub : Φ '' S ⊆ Metric.ball 0 ρ ∩
      (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
        {w : Fin n → ℂ | ∀ i, (w i).im = 0}) := by
    rintro _ ⟨⟨x, y, ζ⟩, ⟨hx, hy, hζ⟩, rfl⟩
    have hx' : ‖x‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall] using hx
    have hζ' : ‖ζ‖ < 3 / 2 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hζ) (by norm_num)
    exact orthantSlice_mem_wedge hρ hx' (orthantBox_subset_posOrthant n hρ hy)
      (orthantBox_norm_le hρ hy) hζ'
  rcases orthant_eowData_bounded_on_compact n g ρ hdata (Φ '' S) (hS_comp.image hΦ_cont) h_sub with
    ⟨M₀, hM₀⟩
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx y hy ζ hζ => ?_⟩
  exact (hM₀ (Φ (x, y, ζ)) ⟨(x, y, ζ), ⟨hx, hy, hζ⟩, rfl⟩).trans (le_max_left _ _)

lemma orthant_eowData_fixed_y_bound (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {y : Fin n → ℝ}
    (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (ρ / 8),
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) (5 / 4),
        ‖orthantSlice g x y ζ‖ ≤ M := by
  let S : Set ((Fin n → ℝ) × ℂ) :=
    Metric.closedBall 0 (ρ / 8) ×ˢ Metric.closedBall 0 (5 / 4)
  have hS_comp : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let Φ : (Fin n → ℝ) × ℂ → (Fin n → ℂ) := fun p i => (p.1 i : ℂ) + p.2 * (y i : ℂ)
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
      (continuous_snd.mul continuous_const)
  have h_sub : Φ '' S ⊆ Metric.ball 0 ρ ∩
      (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
        {w : Fin n → ℂ | ∀ i, (w i).im = 0}) := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    have hx' : ‖x‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall] using hx
    have hζ' : ‖ζ‖ < 3 / 2 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hζ) (by norm_num)
    exact orthantSlice_mem_wedge hρ hx' hy_pos hy hζ'
  rcases orthant_eowData_bounded_on_compact n g ρ hdata (Φ '' S) (hS_comp.image hΦ_cont) h_sub with
    ⟨M₀, hM₀⟩
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ζ hζ => ?_⟩
  exact (hM₀ (Φ (x, ζ)) ⟨(x, ζ), ⟨hx, hζ⟩, rfl⟩).trans (le_max_left _ _)

lemma norm_orthantSliceCoeff_le {n : ℕ} {g : (Fin n → ℂ) → ℂ} {x y : Fin n → ℝ} {M : ℝ}
    (_hM_nn : 0 ≤ M)
    (h_bd : ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ‖orthantSlice g x y ζ‖ ≤ M) (m : ℕ) :
    ‖orthantSliceCoeff g x y m‖ ≤ M := by
  dsimp [orthantSliceCoeff]
  rw [cauchyPowerSeries_apply]
  simp only [sub_zero, smul_eq_mul]
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h_int : ‖∮ z in C(0, 5 / 4), (1 / z) ^ m * (z⁻¹ * orthantSlice g x y z)‖ ≤
      2 * Real.pi * (5 / 4) * ((4 / 5) * M) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun z hz => ?_
    have hz_norm : ‖z‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_mul, norm_mul, one_div, norm_pow, norm_inv, hz_norm]
    have h_inv : (5 / 4 : ℝ)⁻¹ = 4 / 5 := by norm_num
    rw [h_inv]
    have h_pow : (4 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (4 / 5 : ℝ) ^ m * ((4 / 5) * ‖orthantSlice g x y z‖)
        ≤ 1 * ((4 / 5) * M) := by
          refine mul_le_mul h_pow (mul_le_mul_of_nonneg_left (h_bd z hz) (by norm_num))
            (by positivity) zero_le_one
      _ = (4 / 5) * M := one_mul _
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, 5 / 4), (1 / z) ^ m * (z⁻¹ * orthantSlice g x y z)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (5 / 4) * ((4 / 5) * M)) :=
        mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr h2pi_pos.le)
    _ = M := by field_simp [h2pi_pos.ne']


end QFT
