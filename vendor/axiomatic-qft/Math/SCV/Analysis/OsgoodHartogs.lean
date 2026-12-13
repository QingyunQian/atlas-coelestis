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
import Math.SCV.Analysis.MalgrangeZernerAnalytic

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

section Phase1MidpointTube

def MidpointSet {D : ℕ} (U_A U_B : Set (Fin D → ℝ)) : Set (Fin D → ℝ) :=
  { y | ∃ yA ∈ U_A, ∃ yB ∈ U_B, y = (1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB }

lemma isOpen_midpointSet {D : ℕ} {U_A U_B : Set (Fin D → ℝ)}
    (hB : IsOpen U_B) :
    IsOpen (MidpointSet U_A U_B) := by
  have h_eq : MidpointSet U_A U_B =
      ⋃ yA ∈ U_A, (fun y => (2 : ℝ) • (y - (1 / 2 : ℝ) • yA)) ⁻¹' U_B := by
    ext y
    simp only [MidpointSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨yA, hyA, yB, hyB, rfl⟩
      refine ⟨yA, hyA, ?_⟩
      have h_simp : (2 : ℝ) • (((1 / 2 : ℝ) • yA + (1 / 2 : ℝ) • yB) - (1 / 2 : ℝ) • yA) = yB := by
        ext j; simp
      rwa [h_simp]
    · rintro ⟨yA, hyA, hyB⟩
      refine ⟨yA, hyA, (2 : ℝ) • (y - (1 / 2 : ℝ) • yA), hyB, ?_⟩
      ext j; simp
  rw [h_eq]
  refine isOpen_biUnion fun yA _ => hB.preimage ?_
  fun_prop

lemma convex_midpointSet {D : ℕ} {U_A U_B : Set (Fin D → ℝ)}
    (hA : Convex ℝ U_A) (hB : Convex ℝ U_B) :
    Convex ℝ (MidpointSet U_A U_B) := by
  rintro x ⟨xA, hxA, xB, hxB, rfl⟩ y ⟨yA, hyA, yB, hyB, rfl⟩ a b ha hb hab
  refine ⟨a • xA + b • yA, hA hxA hyA ha hb hab, a • xB + b • yB, hB hxB hyB ha hb hab, ?_⟩
  ext j; simp; ring

lemma inter_subset_midpointSet {D : ℕ} {U_A U_B : Set (Fin D → ℝ)} :
    U_A ∩ U_B ⊆ MidpointSet U_A U_B := by
  intro y ⟨hyA, hyB⟩
  refine ⟨y, hyA, y, hyB, ?_⟩
  ext j; simp; ring

lemma symmetric_midpointSet {D : ℕ} {U_A U_B : Set (Fin D → ℝ)}
    (hA : ∀ y ∈ U_A, -y ∈ U_A) (hB : ∀ y ∈ U_B, -y ∈ U_B) :
    ∀ y ∈ MidpointSet U_A U_B, -y ∈ MidpointSet U_A U_B := by
  rintro y ⟨yA, hyA, yB, hyB, rfl⟩
  refine ⟨-yA, hA yA hyA, -yB, hB yB hyB, ?_⟩
  ext j; simp; ring

lemma tubeDomain_eqOn_of_starShaped {D : ℕ} {V : Set (Fin D → ℝ)} {δ : ℝ}
    (hV_open : IsOpen V) (hδ : 0 < δ)
    (hV_star : ∀ y ∈ V, ∀ s ∈ Set.Icc (0 : ℝ) 1, s • y ∈ V)
    {f g : (Fin D → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (TubeDomain V))
    (hg : DifferentiableOn ℂ g (TubeDomain V))
    (h_eq_ball : Set.EqOn f g (TubeDomain (Metric.ball 0 δ))) :
    Set.EqOn f g (TubeDomain V) := by
  intro z₀ hz₀
  let γ : ℂ → (Fin D → ℂ) := fun ζ j => ((z₀ j).re : ℂ) + ζ * (I * ((z₀ j).im : ℂ))
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun j =>
      (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  have hγ_im : ∀ (ζ : ℂ) (j : Fin D), (γ ζ j).im = ζ.re * (z₀ j).im := by
    intro ζ j
    dsimp [γ]
    simp [Complex.mul_im]
  have hγ_mem : ∀ ζ : ℂ, ζ.re • (fun j => (z₀ j).im) ∈ V → γ ζ ∈ TubeDomain V := by
    intro ζ hζ
    change (fun j => (γ ζ j).im) ∈ V
    have h_eq : (fun j => (γ ζ j).im) = ζ.re • (fun j => (z₀ j).im) := by
      ext j; exact hγ_im ζ j
    rw [h_eq]
    exact hζ
  let K : Set ℝ := Set.Icc 0 1
  have h_sub_Icc : ∀ s ∈ K, s • (fun j => (z₀ j).im) ∈ V := fun s hs => hV_star _ hz₀ s hs
  have h_open_pre : IsOpen { s : ℝ | s • (fun j => (z₀ j).im) ∈ V } :=
    hV_open.preimage (continuous_id.smul continuous_const)
  have h_exists_eps : ∃ η > 0, Set.Ioo (-η) (1 + η) ⊆ { s : ℝ | s • (fun j => (z₀ j).im) ∈ V } := by
    have h0 : (0 : ℝ) ∈ { s : ℝ | s • (fun j => (z₀ j).im) ∈ V } := by
      simpa using h_sub_Icc 0 ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ { s : ℝ | s • (fun j => (z₀ j).im) ∈ V } := by
      simpa using h_sub_Icc 1 ⟨zero_le_one, le_rfl⟩
    rcases Metric.isOpen_iff.mp h_open_pre 0 h0 with ⟨η₀, hη₀, hsub₀⟩
    rcases Metric.isOpen_iff.mp h_open_pre 1 h1 with ⟨η₁, hη₁, hsub₁⟩
    refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun s hs => ?_⟩
    by_cases hs0 : s < 0
    · refine hsub₀ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hs0]
      linarith [hs.1, min_le_left η₀ η₁]
    · by_cases hs1 : s ≤ 1
      · exact h_sub_Icc s ⟨not_lt.mp hs0, hs1⟩
      · refine hsub₁ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [hs.2, min_le_right η₀ η₁]
  obtain ⟨η, hη_pos, hη_sub⟩ := h_exists_eps
  let S : Set ℂ := { ζ : ℂ | -η < ζ.re ∧ ζ.re < 1 + η }
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    have ha1 : -η < a.re := ha.1
    have ha2 : a.re < 1 + η := ha.2
    have hb1 : -η < b.re := hb.1
    have hb2 : b.re < 1 + η := hb.2
    refine ⟨?_, ?_⟩
    · change -η < (u • a + v • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
    · change (u • a + v • b).re < 1 + η
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
  have hγ_maps : Set.MapsTo γ S (TubeDomain V) := fun ζ hζ => hγ_mem ζ (hη_sub ⟨hζ.1, hζ.2⟩)
  have hfγ : AnalyticOnNhd ℂ (f ∘ γ) S :=
    (Complex.analyticOnNhd_iff_differentiableOn hS_open).mpr
      (hf.comp hγ_diff.differentiableOn hγ_maps)
  have hgγ : AnalyticOnNhd ℂ (g ∘ γ) S :=
    (Complex.analyticOnNhd_iff_differentiableOn hS_open).mpr
      (hg.comp hγ_diff.differentiableOn hγ_maps)
  have h0_mem : (0 : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, Complex.zero_re]
    exact ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, Complex.one_re]
    exact ⟨by linarith, by linarith⟩
  have h_ev : (f ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (g ∘ γ) := by
    let r₀ : ℝ := min η (δ / (‖fun j => (z₀ j).im‖ + 1))
    have hr₀ : 0 < r₀ := lt_min hη_pos (div_pos hδ (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with ζ hζ
    have hζ_norm : ‖ζ‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have hζ_re : |ζ.re| < r₀ := (Complex.abs_re_le_norm ζ).trans_lt hζ_norm
    refine h_eq_ball ?_
    change (fun j => (γ ζ j).im) ∈ Metric.ball 0 δ
    rw [Metric.mem_ball, dist_zero_right]
    have h_eq_im : (fun j => (γ ζ j).im) = ζ.re • (fun j => (z₀ j).im) := by
      ext j; exact hγ_im ζ j
    rw [h_eq_im, norm_smul, Real.norm_eq_abs]
    have h1 : |ζ.re| < δ / (‖fun j => (z₀ j).im‖ + 1) :=
      lt_of_lt_of_le hζ_re (min_le_right _ _)
    have h_den : 0 < ‖fun j => (z₀ j).im‖ + 1 := by positivity
    have h2 := (lt_div_iff₀ h_den).mp h1
    nlinarith [abs_nonneg ζ.re]
  have h_eq_all := hfγ.eqOn_of_preconnected_of_eventuallyEq hgγ hS_conv.isPreconnected h0_mem h_ev
  have h_at_1 := h_eq_all h1_mem
  have hγ1 : γ 1 = z₀ := by
    ext j
    dsimp [γ]
    rw [one_mul, mul_comm I, Complex.re_add_im]
  simpa only [Function.comp_apply, hγ1] using h_at_1

def mzParamMap {D : ℕ} (yA yB : Fin D → ℝ) (z : Fin D → ℂ) (ζ : Fin 2 → ℂ) : Fin D → ℂ :=
  fun j => z j + ζ 0 * (yA j : ℂ) + ζ 1 * (yB j : ℂ)

def mzParamF0 {D : ℕ} (F_A : (Fin D → ℂ) → ℂ) (yA yB : Fin D → ℝ)
    (z : Fin D → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  F_A (mzParamMap yA yB z (fun k => (x k : ℂ)))

def mzParamBr {D : ℕ} (F_A F_B : (Fin D → ℂ) → ℂ) (yA yB : Fin D → ℝ)
    (z : Fin D → ℂ) (m : Fin 2) (ζ : Fin 2 → ℂ) : ℂ :=
  if m = 0 then F_A (mzParamMap yA yB z ζ) else F_B (mzParamMap yA yB z ζ)

lemma mzParamMap_im {D : ℕ} (yA yB : Fin D → ℝ) (z : Fin D → ℂ) (ζ : Fin 2 → ℂ) (j : Fin D) :
    (mzParamMap yA yB z ζ j).im = (z j).im + (ζ 0).im * yA j + (ζ 1).im * yB j := by
  dsimp [mzParamMap]
  simp [Complex.mul_im]

lemma differentiable_mzParamMap_left {D : ℕ} (yA yB : Fin D → ℝ) (ζ : Fin 2 → ℂ) :
    Differentiable ℂ (fun z : Fin D → ℂ => mzParamMap yA yB z ζ) :=
  differentiable_pi.mpr fun j =>
    ((differentiable_apply j).add (differentiable_const _)).add (differentiable_const _)

lemma differentiable_mzParamMap_right {D : ℕ} (yA yB : Fin D → ℝ) (z : Fin D → ℂ) :
    Differentiable ℂ (fun ζ : Fin 2 → ℂ => mzParamMap yA yB z ζ) :=
  differentiable_pi.mpr fun _ =>
    ((differentiable_const _).add ((differentiable_apply 0).mul (differentiable_const _))).add
      ((differentiable_apply 1).mul (differentiable_const _))

lemma differentiable_mzParamMap_uncurry {D : ℕ} (yA yB : Fin D → ℝ) :
    Differentiable ℂ (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzParamMap yA yB p.1 p.2) := by
  refine differentiable_pi.mpr fun j => ?_
  dsimp [mzParamMap]
  fun_prop

lemma norm_deriv_le_of_ball_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c (2 * R)))
    (hbdd : ∀ u ∈ Metric.ball c (2 * R), ‖f u‖ ≤ M)
    {u : ℂ} (hu : u ∈ Metric.ball c R) :
    ‖deriv f u‖ ≤ M / R := by
  have hsub : Metric.closedBall u R ⊆ Metric.ball c (2 * R) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    calc ‖w - c‖ = ‖(w - u) + (u - c)‖ := by ring_nf
      _ ≤ ‖w - u‖ + ‖u - c‖ := norm_add_le _ _
      _ < R + R := by linarith
      _ = 2 * R := by ring
  have h_eq : deriv f u = (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(u, R), ((w - u) ^ 2)⁻¹ • f w := by
    have h_cauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball hsub hf (Metric.mem_ball_self hR)
    exact h_cauchy.symm
  rw [h_eq, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h_ci : ‖∮ w in C(u, R), ((w - u) ^ 2)⁻¹ • f w‖ ≤ 2 * Real.pi * R * (M / R ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun w hw => ?_
    have hw_dist : ‖w - u‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    rw [smul_eq_mul, norm_mul, norm_inv, norm_pow, hw_dist, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hbdd w (hsub (Metric.sphere_subset_closedBall hw)))
      (sq_nonneg R)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(u, R), ((w - u) ^ 2)⁻¹ • f w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (M / R ^ 2)) :=
        mul_le_mul_of_nonneg_left h_ci (inv_nonneg.mpr h2pi_pos.le)
    _ = M / R := by field_simp [h2pi_pos.ne', hR.ne']

lemma mzParam_slice_holo_and_bdd {D : ℕ} {U U_A U_B : Set (Fin D → ℝ)}
    {yA yB : Fin D → ℝ} {r M : ℝ}
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (hFB_bdd : ∀ w ∈ TubeDomain U_B, ‖F_B w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    (h_shift_B : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamMap yA yB z ζ ∈ TubeDomain U_B)
    (h_agree : ∀ z ∈ TubeDomain U, ∀ x : Fin 2 → ℝ,
      F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
        F_B (mzParamMap yA yB z (fun k => (x k : ℂ))))
    (hr : 0 < r) {z : Fin D → ℂ} (hz : z ∈ TubeDomain U) :
    Continuous (mzParamF0 F_A yA yB z) ∧
    (∀ x : Fin 2 → ℝ, ‖mzParamF0 F_A yA yB z x‖ ≤ M) ∧
    (∀ (m : Fin 2) (x : Fin 2 → ℝ),
      mzParamBr F_A F_B yA yB z m (fun k => (x k : ℂ)) = mzParamF0 F_A yA yB z x) ∧
    (∀ m : Fin 2, ContinuousOn (mzParamBr F_A F_B yA yB z m) (FlatStrip 2 r m)) ∧
    (∀ (m : Fin 2), ∀ ζ ∈ FlatStrip 2 r m, ‖mzParamBr F_A F_B yA yB z m ζ‖ ≤ M) ∧
    (∀ (m : Fin 2) (x : Fin 2 → ℝ),
      DifferentiableOn ℂ
        (fun w => mzParamBr F_A F_B yA yB z m (Function.update (fun k => (x k : ℂ)) m w))
        { w : ℂ | |w.im| < r }) := by
  have hreal_mem0 : ∀ x : Fin 2 → ℝ, (fun k => (x k : ℂ)) ∈ FlatStrip 2 r 0 :=
    fun x => ⟨by simp [hr], fun j _ => by simp⟩
  have h_f0_cont : Continuous (mzParamF0 F_A yA yB z) := by
    refine hFA_holo.continuousOn.comp_continuous ?_ fun x => h_shift_A z hz _ (hreal_mem0 x)
    exact (differentiable_mzParamMap_right yA yB z).continuous.comp
      (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k))
  have h_f0_bdd : ∀ x : Fin 2 → ℝ, ‖mzParamF0 F_A yA yB z x‖ ≤ M :=
    fun x => hFA_bdd _ (h_shift_A z hz _ (hreal_mem0 x))
  have h_real : ∀ (m : Fin 2) (x : Fin 2 → ℝ),
      mzParamBr F_A F_B yA yB z m (fun k => (x k : ℂ)) = mzParamF0 F_A yA yB z x := by
    intro m x
    fin_cases m
    · rfl
    · dsimp [mzParamBr, mzParamF0]
      exact (h_agree z hz x).symm
  have h_cont_br : ∀ m : Fin 2, ContinuousOn (mzParamBr F_A F_B yA yB z m) (FlatStrip 2 r m) := by
    intro m
    fin_cases m
    · exact hFA_holo.continuousOn.comp
        (differentiable_mzParamMap_right yA yB z).continuous.continuousOn
        fun ζ hζ => h_shift_A z hz ζ hζ
    · exact hFB_holo.continuousOn.comp
        (differentiable_mzParamMap_right yA yB z).continuous.continuousOn
        fun ζ hζ => h_shift_B z hz ζ hζ
  have h_bdd_br : ∀ (m : Fin 2), ∀ ζ ∈ FlatStrip 2 r m, ‖mzParamBr F_A F_B yA yB z m ζ‖ ≤ M := by
    intro m ζ hζ
    fin_cases m
    · exact hFA_bdd _ (h_shift_A z hz ζ hζ)
    · exact hFB_bdd _ (h_shift_B z hz ζ hζ)
  have h_holo_br : ∀ (m : Fin 2) (x : Fin 2 → ℝ),
      DifferentiableOn ℂ
        (fun w => mzParamBr F_A F_B yA yB z m (Function.update (fun k => (x k : ℂ)) m w))
        { w : ℂ | |w.im| < r } := by
    intro m x
    have h_upd_diff : Differentiable ℂ (fun w : ℂ => Function.update (fun k => (x k : ℂ)) m w) := by
      refine differentiable_pi.mpr fun j => ?_
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hjm]; exact differentiable_const _
    have h_upd_maps : ∀ w : ℂ, |w.im| < r →
        Function.update (fun k => (x k : ℂ)) m w ∈ FlatStrip 2 r m := by
      intro w hw
      refine ⟨by simpa using hw, fun j hjm => by simp [Function.update_of_ne hjm]⟩
    fin_cases m
    · exact hFA_holo.comp
        ((differentiable_mzParamMap_right yA yB z).comp h_upd_diff).differentiableOn
        fun w hw => h_shift_A z hz _ (h_upd_maps w hw)
    · exact hFB_holo.comp
        ((differentiable_mzParamMap_right yA yB z).comp h_upd_diff).differentiableOn
        fun w hw => h_shift_B z hz _ (h_upd_maps w hw)
  exact ⟨h_f0_cont, h_f0_bdd, h_real, h_cont_br, h_bdd_br, h_holo_br⟩

lemma measurable_deriv_of_continuous_on_ball {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → Ω → ℂ}
    (hf_cont : ∀ u ∈ Metric.ball c (2 * R), Continuous (f u))
    (hf_diff : ∀ x : Ω, DifferentiableAt ℂ (fun v => f v x) c) :
    Measurable (fun x : Ω => deriv (fun v => f v x) c) := by
  let seq : ℕ → Ω → ℂ := fun n x =>
    ((((n : ℝ) + 1) / R : ℝ) : ℂ) * (f (c + ((R / ((n : ℝ) + 1) : ℝ) : ℂ)) x - f c x)
  have h_meas : ∀ n : ℕ, Measurable (seq n) := by
    intro n
    have h_step_pos : 0 < R / ((n : ℝ) + 1) := by positivity
    have h_step_lt : R / ((n : ℝ) + 1) < 2 * R := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : R / ((n : ℝ) + 1) ≤ R := div_le_self hR.le h1
      linarith
    have hu_mem : c + ((R / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ Metric.ball c (2 * R) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg h_step_pos.le]
      exact h_step_lt
    have hc_mem : c ∈ Metric.ball c (2 * R) := Metric.mem_ball_self (by positivity)
    exact (continuous_const.mul ((hf_cont _ hu_mem).sub (hf_cont c hc_mem))).measurable
  refine measurable_of_tendsto_metrizable h_meas (tendsto_pi_nhds.mpr fun x => ?_)
  have hsl := (hf_diff x).hasDerivAt.tendsto_slope_zero
  have h_inv : Tendsto (fun n : ℕ => ((R / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => R * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (R * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul R
      have h2 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using h1
      exact (Complex.continuous_ofReal.tendsto 0).comp h2
    · exact Complex.ofReal_ne_zero.mpr (div_pos hR (by positivity)).ne'
  refine (hsl.comp h_inv).congr fun n => ?_
  dsimp only [Function.comp_apply, seq]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hn_ne : ((n : ℝ) + 1 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  simp only [smul_eq_mul]
  push_cast
  field_simp [hR_ne, hn_ne]

lemma mzParam_gHat_differentiableAt {D : ℕ} {U U_A : Set (Fin D → ℝ)}
    {yA yB : Fin D → ℝ} {r M ε : ℝ}
    (hU_open : IsOpen U) (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε)
    {F_A : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    {z₀ : Fin D → ℂ} (hz₀ : z₀ ∈ TubeDomain U) (m : Fin D) (ξ : Fin 2 → ℝ) :
    DifferentiableAt ℂ
      (fun u : ℂ => fourierTransformND
        (mzGaussianDamped (mzParamF0 F_A yA yB (Function.update z₀ m u)) ε) ξ)
      (z₀ m) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  rcases Metric.isOpen_iff.mp hTU_open z₀ hz₀ with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let R : ℝ := R₀ / 4
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have h_upd_in : ∀ u ∈ Metric.ball (z₀ m) (2 * R), Function.update z₀ m u ∈ TubeDomain U := by
    intro u hu
    refine hR₀_sub ?_
    rw [Metric.mem_ball] at hu ⊢
    refine (dist_pi_lt_iff hR₀_pos).mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm
      simp only [Function.update_self]
      have : 2 * R < R₀ := by dsimp [R]; linarith
      exact hu.trans this
    · simp [Function.update_of_ne hjm, hR₀_pos]
  let F_int : ℂ → (Fin 2 → ℝ) → ℂ := fun u x =>
    mzGaussianDamped (mzParamF0 F_A yA yB (Function.update z₀ m u)) ε x *
      Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))
  have h_inner_holo : ∀ x : Fin 2 → ℝ,
      DifferentiableOn ℂ (fun u : ℂ => mzParamF0 F_A yA yB (Function.update z₀ m u) x)
        (Metric.ball (z₀ m) (2 * R)) := by
    intro x
    have h_upd_diff : Differentiable ℂ (fun u : ℂ => Function.update z₀ m u) := by
      refine differentiable_pi.mpr fun j => ?_
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hjm]; exact differentiable_const _
    refine hFA_holo.comp
      ((differentiable_mzParamMap_left yA yB (fun k => (x k : ℂ))).comp h_upd_diff).differentiableOn
      fun u hu => h_shift_A _ (h_upd_in u hu) _ ⟨by simp [hr], fun j _ => by simp⟩
  have h_inner_bdd : ∀ (x : Fin 2 → ℝ), ∀ u ∈ Metric.ball (z₀ m) (2 * R),
      ‖mzParamF0 F_A yA yB (Function.update z₀ m u) x‖ ≤ M :=
    fun x u hu => hFA_bdd _ (h_shift_A _ (h_upd_in u hu) _ ⟨by simp [hr], fun j _ => by simp⟩)
  let F'_int : ℂ → (Fin 2 → ℝ) → ℂ := fun u x =>
    deriv (fun v : ℂ => mzParamF0 F_A yA yB (Function.update z₀ m v) x) u *
      Complex.exp (-(ε : ℂ) * ∑ j : Fin 2, ((x j : ℂ) ^ 2)) *
      Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))
  let bound : (Fin 2 → ℝ) → ℝ := fun x =>
    (M / R) * ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2)
  have h_bound_int : Integrable bound volume :=
    (integrable_mzGaussian_real 2 hε).const_mul (M / R)
  have h_phase_norm : ∀ x : Fin 2 → ℝ,
      ‖Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    have h_re : (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ)).re = 0 := by
      rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_eq_zero fun j _ => by simp
    rw [h_re, Real.exp_zero]
  have h_gauss_norm : ∀ x : Fin 2 → ℝ,
      ‖Complex.exp (-(ε : ℂ) * ∑ j : Fin 2, ((x j : ℂ) ^ 2))‖ =
        ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2) := by
    intro x
    rw [Complex.norm_exp, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  have hf0_cont_on : ∀ u ∈ Metric.ball (z₀ m) (2 * R),
      Continuous (mzParamF0 F_A yA yB (Function.update z₀ m u)) := fun u hu =>
    hFA_holo.continuousOn.comp_continuous
      ((differentiable_mzParamMap_right yA yB _).continuous.comp
        (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k)))
      fun x => h_shift_A _ (h_upd_in u hu) _ ⟨by simp [hr], fun j _ => by simp⟩
  have h_meas_F : ∀ᶠ u in 𝓝 (z₀ m), AEStronglyMeasurable (F_int u) volume := by
    filter_upwards [Metric.ball_mem_nhds (z₀ m) hR_pos] with u hu
    have hu2 : u ∈ Metric.ball (z₀ m) (2 * R) := Metric.ball_subset_ball (by linarith) hu
    have h_g_cont :
        Continuous (mzGaussianDamped (mzParamF0 F_A yA yB (Function.update z₀ m u)) ε) := by
      unfold mzGaussianDamped
      refine (hf0_cont_on u hu2).mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
      exact continuous_finsetSum Finset.univ fun j _ =>
        (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2
    refine (h_g_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul ?_))).aestronglyMeasurable
    exact continuous_finsetSum Finset.univ fun j _ =>
      (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
  have h_int_F0 : Integrable (F_int (z₀ m)) volume := by
    have h_base : Integrable
        (mzGaussianDamped (mzParamF0 F_A yA yB (Function.update z₀ m (z₀ m))) ε) volume :=
      integrable_mzGaussianDamped hM
        (hf0_cont_on (z₀ m) (Metric.mem_ball_self (by positivity)))
        (fun x => h_inner_bdd x (z₀ m) (Metric.mem_ball_self (by positivity))) hε
    refine h_base.norm.mono' (h_meas_F.self_of_nhds) (Filter.Eventually.of_forall fun x => ?_)
    dsimp [F_int]
    rw [norm_mul, h_phase_norm x, mul_one]
  have h_meas_F' : AEStronglyMeasurable (F'_int (z₀ m)) volume := by
    have hm1 : Measurable (fun x : Fin 2 → ℝ =>
        deriv (fun v => mzParamF0 F_A yA yB (Function.update z₀ m v) x) (z₀ m)) :=
      measurable_deriv_of_continuous_on_ball hR_pos hf0_cont_on fun x =>
        (h_inner_holo x).differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by positivity)))
    have hc2 : Continuous (fun x : Fin 2 → ℝ =>
        Complex.exp (-(ε : ℂ) * ∑ j : Fin 2, ((x j : ℂ) ^ 2))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun j _ =>
          (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2))
    have hc3 : Continuous (fun x : Fin 2 → ℝ =>
        Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun j _ =>
          (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
    exact ((hm1.mul hc2.measurable).mul hc3.measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball (z₀ m) R, ‖F'_int u x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    dsimp [F'_int, bound]
    rw [norm_mul, norm_mul, h_phase_norm x, mul_one, h_gauss_norm x]
    exact mul_le_mul_of_nonneg_right
      (norm_deriv_le_of_ball_bound hR_pos (h_inner_holo x) (h_inner_bdd x) hu)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h_deriv : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball (z₀ m) R,
      HasDerivAt (fun v => F_int v x) (F'_int u x) u := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    have hda : DifferentiableAt ℂ
        (fun v => mzParamF0 F_A yA yB (Function.update z₀ m v) x) u :=
      (h_inner_holo x).differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hu))
    dsimp [F_int, F'_int, mzGaussianDamped]
    exact (hda.hasDerivAt.mul_const _).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (z₀ m) hR_pos) h_meas_F h_int_F0 h_meas_F' h_bound h_bound_int
    h_deriv).2.differentiableAt

lemma mzParam_mzFEps_differentiableAt_left {D : ℕ} {U U_A U_B : Set (Fin D → ℝ)}
    {yA yB : Fin D → ℝ} {r M ε : ℝ}
    (hU_open : IsOpen U) (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε)
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (hFB_bdd : ∀ w ∈ TubeDomain U_B, ‖F_B w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    (h_shift_B : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamMap yA yB z ζ ∈ TubeDomain U_B)
    (h_agree : ∀ z ∈ TubeDomain U, ∀ x : Fin 2 → ℝ,
      F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
        F_B (mzParamMap yA yB z (fun k => (x k : ℂ))))
    {z₀ : Fin D → ℂ} (hz₀ : z₀ ∈ TubeDomain U) (m : Fin D)
    {ζ₀ : Fin 2 → ℂ} (hζ₀ : ζ₀ ∈ TubeDomain (Octahedron 2 r)) :
    DifferentiableAt ℂ
      (fun u : ℂ => mzFEps (mzParamF0 F_A yA yB (Function.update z₀ m u)) ε ζ₀)
      (z₀ m) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  rcases Metric.isOpen_iff.mp hTU_open z₀ hz₀ with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let R : ℝ := R₀ / 4
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have h_upd_in : ∀ u ∈ Metric.ball (z₀ m) (2 * R), Function.update z₀ m u ∈ TubeDomain U := by
    intro u hu
    refine hR₀_sub ?_
    rw [Metric.mem_ball] at hu ⊢
    refine (dist_pi_lt_iff hR₀_pos).mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm
      simp only [Function.update_self]
      have : 2 * R < R₀ := by dsimp [R]; linarith
      exact hu.trans this
    · simp [Function.update_of_ne hjm, hR₀_pos]
  let S_y : ℝ := ∑ j : Fin 2, |(ζ₀ j).im|
  have hSy_lt : S_y < r := hζ₀
  have hSy_nn : 0 ≤ S_y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let β : ℝ := (S_y + r) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < r := by dsimp [β]; linarith
  let δ : ℝ := (β - S_y) / 4
  have hδ_pos : 0 < δ := by dsimp [δ, β]; linarith
  let C_β : ℝ := M * Real.exp (ε * β ^ 2) *
    ∫ x : Fin 2 → ℝ, ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2)
  have hC_nn : 0 ≤ C_β :=
    mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
      (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  let gHat : ℂ → (Fin 2 → ℝ) → ℂ := fun u ξ =>
    fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB (Function.update z₀ m u)) ε) ξ
  have hgHat_holo : ∀ ξ : Fin 2 → ℝ,
      DifferentiableOn ℂ (fun u : ℂ => gHat u ξ) (Metric.ball (z₀ m) (2 * R)) := by
    intro ξ u hu
    have hz_u : Function.update z₀ m u ∈ TubeDomain U := h_upd_in u hu
    have hda := mzParam_gHat_differentiableAt hU_open hr hM hε hFA_holo hFA_bdd h_shift_A hz_u m ξ
    have h_eq : (fun v : ℂ => fourierTransformND
        (mzGaussianDamped
          (mzParamF0 F_A yA yB (Function.update (Function.update z₀ m u) m v)) ε) ξ) =
        fun v => gHat v ξ := by
      ext v; simp [gHat]
    rw [h_eq, Function.update_self] at hda
    exact hda.differentiableWithinAt
  have hgHat_bdd : ∀ u ∈ Metric.ball (z₀ m) (2 * R), ∀ (j : Fin 2) (ξ : Fin 2 → ℝ),
      ‖gHat u ξ‖ ≤ C_β * Real.exp (-β * |ξ j|) := by
    intro u hu j ξ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hr
        (h_upd_in u hu)
    exact mz_fourier_bound_coord hr hM h1 h2 h3 h4 h5 h6 hε hβ_pos hβ_lt j ξ
  have hgHat_cont : ∀ u ∈ Metric.ball (z₀ m) (2 * R), Continuous (gHat u) := by
    intro u hu
    obtain ⟨h1, h2, _, _, _, _⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hr
        (h_upd_in u hu)
    exact continuous_fourierTransformND_of_integrable (integrable_mzGaussianDamped hM h1 h2 hε)
  have hζ_sum_le : ∑ j : Fin 2, |(ζ₀ j).im| ≤ β - ((2 : ℕ) : ℝ) * δ := by
    dsimp [δ, β, S_y]
    linarith
  let F_int : ℂ → (Fin 2 → ℝ) → ℂ := fun u ξ =>
    gHat u ξ * Complex.exp (I * ∑ j : Fin 2, ζ₀ j * (ξ j : ℂ))
  let F'_int : ℂ → (Fin 2 → ℝ) → ℂ := fun u ξ =>
    deriv (fun v => gHat v ξ) u * Complex.exp (I * ∑ j : Fin 2, ζ₀ j * (ξ j : ℂ))
  let bound : (Fin 2 → ℝ) → ℝ := fun ξ =>
    (C_β / R) * Real.exp (-δ * ∑ j : Fin 2, |ξ j|)
  have h_exp_int : Integrable (fun ξ : Fin 2 → ℝ => Real.exp (-δ * ∑ j : Fin 2, |ξ j|)) volume :=
    integrable_exp_neg_abs_sum 2 hδ_pos
  have h_bound_int : Integrable bound volume := h_exp_int.const_mul (C_β / R)
  have h_phase_cont : Continuous (fun ξ : Fin 2 → ℝ =>
      Complex.exp (I * ∑ j : Fin 2, ζ₀ j * (ξ j : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have h_meas_F : ∀ᶠ u in 𝓝 (z₀ m), AEStronglyMeasurable (F_int u) volume := by
    filter_upwards [Metric.ball_mem_nhds (z₀ m) hR_pos] with u hu
    exact ((hgHat_cont u (Metric.ball_subset_ball (by linarith) hu)).mul
      h_phase_cont).aestronglyMeasurable
  have h_int_F0 : Integrable (F_int (z₀ m)) volume := by
    refine (h_exp_int.const_mul C_β).mono' h_meas_F.self_of_nhds
      (Filter.Eventually.of_forall fun ξ => ?_)
    exact mz_fourier_phase_domination (n := 1) (α := r) hC_nn hδ_pos
      (hgHat_bdd (z₀ m) (Metric.mem_ball_self (by positivity))) hζ_sum_le hr ξ
  have h_meas_F' : AEStronglyMeasurable (F'_int (z₀ m)) volume := by
    have hm1 : Measurable (fun ξ : Fin 2 → ℝ => deriv (fun v => gHat v ξ) (z₀ m)) :=
      measurable_deriv_of_continuous_on_ball hR_pos hgHat_cont fun ξ =>
        (hgHat_holo ξ).differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by positivity)))
    exact (hm1.mul h_phase_cont.measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂volume, ∀ u ∈ Metric.ball (z₀ m) R, ‖F'_int u ξ‖ ≤ bound ξ := by
    refine Filter.Eventually.of_forall fun ξ u hu => ?_
    have h_deriv_coord : ∀ (j : Fin 2) (ξ' : Fin 2 → ℝ),
        ‖deriv (fun v => gHat v ξ') u‖ ≤ (C_β / R) * Real.exp (-β * |ξ' j|) := by
      intro j ξ'
      have h1 := norm_deriv_le_of_ball_bound hR_pos (hgHat_holo ξ')
        (fun v hv => hgHat_bdd v hv j ξ') hu
      rwa [mul_div_right_comm] at h1
    exact mz_fourier_phase_domination (n := 1) (α := r) (div_nonneg hC_nn hR_pos.le) hδ_pos
      h_deriv_coord hζ_sum_le hr ξ
  have h_deriv : ∀ᵐ ξ ∂volume, ∀ u ∈ Metric.ball (z₀ m) R,
      HasDerivAt (fun v => F_int v ξ) (F'_int u ξ) u := by
    refine Filter.Eventually.of_forall fun ξ u hu => ?_
    have hda : DifferentiableAt ℂ (fun v => gHat v ξ) u :=
      (hgHat_holo ξ).differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hu))
    exact hda.hasDerivAt.mul_const _
  have h_int_da := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (z₀ m) hR_pos) h_meas_F h_int_F0 h_meas_F' h_bound h_bound_int
    h_deriv).2.differentiableAt
  exact h_int_da.const_mul (((2 * Real.pi)⁻¹ : ℂ) ^ 2)

noncomputable def mzParamLim {D : ℕ} (F_A : (Fin D → ℂ) → ℂ) (yA yB : Fin D → ℝ)
    (z : Fin D → ℂ) (ζ : Fin 2 → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ)

lemma mzParam_mzFEps_continuousOn {D : ℕ} {U U_A U_B : Set (Fin D → ℝ)}
    {yA yB : Fin D → ℝ} {r M ε : ℝ}
    (hU_open : IsOpen U) (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε)
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (hFB_bdd : ∀ w ∈ TubeDomain U_B, ‖F_B w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    (h_shift_B : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamMap yA yB z ζ ∈ TubeDomain U_B)
    (h_agree : ∀ z ∈ TubeDomain U, ∀ x : Fin 2 → ℝ,
      F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
        F_B (mzParamMap yA yB z (fun k => (x k : ℂ)))) :
    ContinuousOn (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzFEps (mzParamF0 F_A yA yB p.1) ε p.2)
      (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  have hTO_open : IsOpen (TubeDomain (Octahedron 2 r)) := isOpen_TubeDomain (isOpen_Octahedron 2 r)
  have h_gHat_cont : ∀ ξ : Fin 2 → ℝ,
      ContinuousOn (fun z : Fin D → ℂ =>
        fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB z) ε) ξ) (TubeDomain U) := by
    intro ξ
    have h_gauss_int : Integrable (fun x : Fin 2 → ℝ =>
        M * ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2)) volume :=
      (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hε).const_mul M
    refine MeasureTheory.continuousOn_of_dominated ?_ ?_ h_gauss_int ?_
    · intro z hz
      have h_cont_f0 : Continuous (mzParamF0 F_A yA yB z) :=
        (mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
          hr hz).1
      have h_cont_gd : Continuous (mzGaussianDamped (mzParamF0 F_A yA yB z) ε) :=
        h_cont_f0.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
            (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2)))
      have h_cont_ph : Continuous (fun x : Fin 2 → ℝ =>
          Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun j _ =>
          (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
      exact (h_cont_gd.mul h_cont_ph).aestronglyMeasurable
    · intro z hz
      refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Complex.norm_exp]
      have h_re0 : (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ)).re = 0 := by
        simp only [neg_mul, Complex.neg_re, Complex.I_mul]
        have h_im0 : (∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ)).im = 0 := by
          rw [Complex.im_sum]
          exact Finset.sum_eq_zero fun j _ => by simp
        simp
      rw [h_re0, Real.exp_zero, mul_one]
      have hf0_le : ‖mzParamF0 F_A yA yB z x‖ ≤ M :=
        (mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
          hr hz).2.1 x
      dsimp only [mzGaussianDamped]
      rw [norm_mul, Complex.norm_exp]
      have h_exp_eq : (-↑ε * ∑ j : Fin 2, (x j : ℂ) ^ 2).re = ∑ j : Fin 2, (-ε * (x j) ^ 2) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [sq]
      rw [h_exp_eq, Real.exp_sum]
      exact mul_le_mul_of_nonneg_right hf0_le
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · refine Filter.Eventually.of_forall fun x => ?_
      have h_map_cont : Continuous (fun z : Fin D → ℂ =>
          mzParamMap yA yB z (fun k => (x k : ℂ))) :=
        continuous_pi fun i => by
          dsimp only [mzParamMap]
          exact ((continuous_apply i).add continuous_const).add continuous_const
      have h_FA_comp : ContinuousOn (fun z : Fin D → ℂ =>
          F_A (mzParamMap yA yB z (fun k => (x k : ℂ)))) (TubeDomain U) :=
        hFA_holo.continuousOn.comp h_map_cont.continuousOn fun z hz =>
          h_shift_A z hz (fun k => (x k : ℂ)) ⟨by simp [hr], fun _ _ => by simp⟩
      exact (h_FA_comp.mul continuousOn_const).mul continuousOn_const
  intro p₀ hp₀
  rcases p₀ with ⟨z₀, ζ₀⟩
  rcases hp₀ with ⟨hz₀, hζ₀⟩
  have hζ₀_sum : ∑ j : Fin 2, |(ζ₀ j).im| < r := hζ₀
  let S₀ : ℝ := (∑ j : Fin 2, |(ζ₀ j).im| + r) / 2
  have hS₀_gt : ∑ j : Fin 2, |(ζ₀ j).im| < S₀ := by dsimp [S₀]; linarith
  have hS₀_lt : S₀ < r := by dsimp [S₀]; linarith
  let ρ : ℝ := (S₀ - ∑ j : Fin 2, |(ζ₀ j).im|) / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let V : Set ((Fin D → ℂ) × (Fin 2 → ℂ)) :=
    TubeDomain U ×ˢ (TubeDomain (Octahedron 2 r) ∩ Metric.ball ζ₀ ρ)
  have hV_open : IsOpen V := hTU_open.prod (hTO_open.inter Metric.isOpen_ball)
  have hp₀_V : (z₀, ζ₀) ∈ V := ⟨hz₀, hζ₀, Metric.mem_ball_self hρ_pos⟩
  let β : ℝ := (S₀ + r) / 2
  have hβ_pos : 0 < β := by
    have hsum_nn : 0 ≤ ∑ j : Fin 2, |(ζ₀ j).im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [β, S₀]; linarith
  have hβ_lt : β < r := by dsimp [β]; linarith
  let δ : ℝ := (β - S₀) / 2
  have hδ_pos : 0 < δ := by dsimp [δ, β]; linarith
  let C_β : ℝ := M * Real.exp (ε * β ^ 2) *
    ∫ x : Fin 2 → ℝ, ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2)
  have hC_nn : 0 ≤ C_β :=
    mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
      (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h_bound_int : Integrable (fun ξ : Fin 2 → ℝ =>
      C_β * Real.exp (-δ * ∑ j : Fin 2, |ξ j|)) volume :=
    (integrable_exp_neg_abs_sum 2 hδ_pos).const_mul C_β
  have h_int_cont : ContinuousOn (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) =>
      ∫ ξ : Fin 2 → ℝ, fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB p.1) ε) ξ *
        Complex.exp (I * ∑ j : Fin 2, p.2 j * (ξ j : ℂ))) V := by
    refine MeasureTheory.continuousOn_of_dominated ?_ ?_ h_bound_int ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
          hr hp.1
      have h_g_cont :
          Continuous (fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB p.1) ε)) := by
        have h_int_b : Integrable (fun x : Fin 2 → ℝ =>
            M * ∏ j : Fin 2, Real.exp (-ε * (x j) ^ 2)) volume :=
          (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hε).const_mul M
        refine MeasureTheory.continuous_of_dominated ?_ ?_ h_int_b ?_
        · intro ξ
          have h_gd_cont : Continuous (mzGaussianDamped (mzParamF0 F_A yA yB p.1) ε) :=
            h1.mul (Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum Finset.univ fun j _ =>
                (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2)))
          have h_ph : Continuous (fun x : Fin 2 → ℝ =>
              Complex.exp (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum Finset.univ fun j _ =>
                (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
          exact (h_gd_cont.mul h_ph).aestronglyMeasurable
        · intro ξ
          refine Filter.Eventually.of_forall fun x => ?_
          rw [norm_mul, Complex.norm_exp]
          have h_re0 : (-I * ∑ j : Fin 2, (x j : ℂ) * (ξ j : ℂ)).re = 0 := by
            simp only [neg_mul, Complex.neg_re, Complex.I_mul]
            simp
          rw [h_re0, Real.exp_zero, mul_one]
          dsimp only [mzGaussianDamped]
          rw [norm_mul, Complex.norm_exp]
          have h_exp_eq :
              (-↑ε * ∑ j : Fin 2, (x j : ℂ) ^ 2).re = ∑ j : Fin 2, (-ε * (x j) ^ 2) := by
            rw [Finset.mul_sum, Complex.re_sum]
            exact Finset.sum_congr rfl fun j _ => by simp [sq]
          rw [h_exp_eq, Real.exp_sum]
          exact mul_le_mul_of_nonneg_right (h2 x)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        · refine Filter.Eventually.of_forall fun x => ?_
          exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun j _ =>
              continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))))
      have h_ph_cont : Continuous (fun ξ : Fin 2 → ℝ =>
          Complex.exp (I * ∑ j : Fin 2, p.2 j * (ξ j : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
      exact (h_g_cont.mul h_ph_cont).aestronglyMeasurable
    · intro p hp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
          hr hp.1
      have h_coord : ∀ m ξ,
          ‖fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB p.1) ε) ξ‖ ≤
            C_β * Real.exp (-β * |ξ m|) :=
        fun m ξ => mz_fourier_bound_coord hr hM h1 h2 h3 h4 h5 h6 hε hβ_pos hβ_lt m ξ
      have hp2_sum : ∑ j : Fin 2, |(p.2 j).im| ≤ β - ((1 + 1 : ℕ) : ℝ) * δ := by
        have h_eq : β - ((1 + 1 : ℕ) : ℝ) * δ = S₀ := by dsimp [δ]; ring
        rw [h_eq]
        have h_dist : ‖p.2 - ζ₀‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hp.2.2
        have h_term : ∀ j : Fin 2, |(p.2 j).im| ≤ |(ζ₀ j).im| + ρ := fun j => by
          have hj : |(p.2 j).im - (ζ₀ j).im| < ρ :=
            (Complex.abs_im_le_norm (p.2 j - ζ₀ j)).trans_lt
              ((norm_le_pi_norm (p.2 - ζ₀) j).trans_lt h_dist)
          linarith [abs_sub_abs_le_abs_sub (p.2 j).im (ζ₀ j).im]
        calc ∑ j : Fin 2, |(p.2 j).im| ≤ ∑ j : Fin 2, (|(ζ₀ j).im| + ρ) :=
              Finset.sum_le_sum fun j _ => h_term j
          _ = (∑ j : Fin 2, |(ζ₀ j).im|) + 2 * ρ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp [nsmul_eq_mul]
          _ ≤ S₀ := by dsimp [ρ]; linarith
      exact Filter.Eventually.of_forall fun ξ =>
        mz_fourier_phase_domination (n := 1) hC_nn hδ_pos h_coord hp2_sum hr ξ
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have h1 : ContinuousOn (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) =>
          fourierTransformND (mzGaussianDamped (mzParamF0 F_A yA yB p.1) ε) ξ) V :=
        (h_gHat_cont ξ).comp continuous_fst.continuousOn (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) =>
          Complex.exp (I * ∑ j : Fin 2, p.2 j * (ξ j : ℂ))) V :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun j _ =>
            ((continuous_apply j).comp continuous_snd).mul continuous_const))).continuousOn
      exact h1.mul h2
  have h_cont_at : ContinuousAt
      (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzFEps (mzParamF0 F_A yA yB p.1) ε p.2) (z₀, ζ₀) :=
    ((continuousOn_const.mul h_int_cont).continuousAt (hV_open.mem_nhds hp₀_V))
  exact h_cont_at.continuousWithinAt

lemma osgood_prod_fin_two {D : ℕ} {S : Set ((Fin D → ℂ) × (Fin 2 → ℂ))}
    (hS_open : IsOpen S) (G : (Fin D → ℂ) × (Fin 2 → ℂ) → ℂ)
    (hG_cont : ContinuousOn G S)
    (h_left : ∀ z₀ ζ₀, (z₀, ζ₀) ∈ S → ∀ m : Fin D,
      DifferentiableAt ℂ (fun w => G (Function.update z₀ m w, ζ₀)) (z₀ m))
    (h_right : ∀ z₀ ζ₀, (z₀, ζ₀) ∈ S → ∀ k : Fin 2,
      DifferentiableAt ℂ (fun w => G (z₀, Function.update ζ₀ k w)) (ζ₀ k)) :
    DifferentiableOn ℂ G S := by
  let split : (Fin (D + 2) → ℂ) →L[ℂ] (Fin D → ℂ) × (Fin 2 → ℂ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun i : Fin D => ContinuousLinearMap.proj (Fin.castAdd 2 i))
      (ContinuousLinearMap.pi fun j : Fin 2 => ContinuousLinearMap.proj (Fin.natAdd D j))
  let merge : (Fin D → ℂ) × (Fin 2 → ℂ) →L[ℂ] (Fin (D + 2) → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin (D + 2) =>
      if h : i.val < D then
        (ContinuousLinearMap.proj ⟨i.val, h⟩).comp (ContinuousLinearMap.fst ℂ _ _)
      else
        (ContinuousLinearMap.proj ⟨i.val - D, by omega⟩).comp (ContinuousLinearMap.snd ℂ _ _)
  have h_split_merge : ∀ p : (Fin D → ℂ) × (Fin 2 → ℂ), split (merge p) = p := by
    intro p
    ext i
    · simp [split, merge]
    · simp only [split, merge, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right D _),
        ↓reduceDIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
      have h_idx : (⟨D + ↑i - D, by omega⟩ : Fin 2) = i := Fin.ext (by simp)
      rw [h_idx]
  let W : Set (Fin (D + 2) → ℂ) := split ⁻¹' S
  have hW_open : IsOpen W := hS_open.preimage split.continuous
  let Gflat : (Fin (D + 2) → ℂ) → ℂ := fun v => G (split v)
  have hGflat_cont : ContinuousOn Gflat W :=
    hG_cont.comp split.continuous.continuousOn (fun _ hv => hv)
  have hGflat_holo : DifferentiableOn ℂ Gflat W := by
    refine osgood_nd (D + 2) hW_open Gflat hGflat_cont ?_
    intro v hv i
    by_cases hi : i.val < D
    · let m : Fin D := ⟨i.val, hi⟩
      have h_upd : ∀ w : ℂ, split (Function.update v i w) =
          (Function.update (split v).1 m w, (split v).2) := by
        intro w
        ext j
        · simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply]
          by_cases hjm : j = m
          · subst hjm
            have h_eq : Fin.castAdd 2 m = i := Fin.ext rfl
            rw [h_eq, Function.update_self, Function.update_self]
          · have h_ne : Fin.castAdd 2 j ≠ i := fun h => hjm (Fin.ext (by
              have := congrArg Fin.val h; simpa [m] using this))
            rw [Function.update_of_ne h_ne, Function.update_of_ne hjm]; simp
        · simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply]
          have h_ne : Fin.natAdd D j ≠ i := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne h_ne]
      have h_fun : (fun w => Gflat (Function.update v i w)) =
          (fun w => G (Function.update (split v).1 m w, (split v).2)) := by
        ext w; simp only [Gflat, h_upd]
      rw [h_fun]
      have h_val : v i = (split v).1 m := by
        simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply]
        congr 1
      rw [h_val]
      exact h_left (split v).1 (split v).2 hv m
    · let k : Fin 2 := ⟨i.val - D, by omega⟩
      have h_upd : ∀ w : ℂ, split (Function.update v i w) =
          ((split v).1, Function.update (split v).2 k w) := by
        intro w
        ext j
        · simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply]
          have h_ne : Fin.castAdd 2 j ≠ i := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne h_ne]
        · simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply]
          by_cases hjk : j = k
          · subst hjk
            have h_eq : Fin.natAdd D k = i := Fin.ext (by simp [k]; omega)
            rw [h_eq, Function.update_self, Function.update_self]
          · have h_ne : Fin.natAdd D j ≠ i := fun h => hjk (Fin.ext (by
              have := congrArg Fin.val h; simp at this; dsimp [k]; omega))
            rw [Function.update_of_ne h_ne, Function.update_of_ne hjk]; simp
      have h_fun : (fun w => Gflat (Function.update v i w)) =
          (fun w => G ((split v).1, Function.update (split v).2 k w)) := by
        ext w; simp only [Gflat, h_upd]
      rw [h_fun]
      have h_val : v i = (split v).2 k := by
        simp only [split, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply]
        congr 1; apply Fin.ext; simp [k]; omega
      rw [h_val]
      exact h_right (split v).1 (split v).2 hv k
  have h_comp := hGflat_holo.comp merge.differentiable.differentiableOn
    (fun p hp => by change split (merge p) ∈ S; rwa [h_split_merge])
  refine h_comp.congr fun p _ => ?_
  simp only [Function.comp_apply, Gflat, h_split_merge]

lemma mzParam_limit_props {D : ℕ} {U U_A U_B : Set (Fin D → ℝ)}
    {yA yB : Fin D → ℝ} {r M : ℝ}
    (hU_open : IsOpen U) (hr : 0 < r) (hM : 0 ≤ M)
    {F_A F_B : (Fin D → ℂ) → ℂ}
    (hFA_holo : DifferentiableOn ℂ F_A (TubeDomain U_A))
    (hFB_holo : DifferentiableOn ℂ F_B (TubeDomain U_B))
    (hFA_bdd : ∀ w ∈ TubeDomain U_A, ‖F_A w‖ ≤ M)
    (hFB_bdd : ∀ w ∈ TubeDomain U_B, ‖F_B w‖ ≤ M)
    (h_shift_A : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamMap yA yB z ζ ∈ TubeDomain U_A)
    (h_shift_B : ∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamMap yA yB z ζ ∈ TubeDomain U_B)
    (h_agree : ∀ z ∈ TubeDomain U, ∀ x : Fin 2 → ℝ,
      F_A (mzParamMap yA yB z (fun k => (x k : ℂ))) =
        F_B (mzParamMap yA yB z (fun k => (x k : ℂ)))) :
    DifferentiableOn ℂ (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzParamLim F_A yA yB p.1 p.2)
      (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) ∧
    (∀ z ∈ TubeDomain U, ∀ ζ ∈ TubeDomain (Octahedron 2 r),
      ‖mzParamLim F_A yA yB z ζ‖ ≤ M) ∧
    (∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 0,
      mzParamLim F_A yA yB z ζ = F_A (mzParamMap yA yB z ζ)) ∧
    (∀ z ∈ TubeDomain U, ∀ ζ ∈ FlatStrip 2 r 1,
      mzParamLim F_A yA yB z ζ = F_B (mzParamMap yA yB z ζ)) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  have hTO_open : IsOpen (TubeDomain (Octahedron 2 r)) := isOpen_TubeDomain (isOpen_Octahedron 2 r)
  have hProd_open : IsOpen (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) := hTU_open.prod hTO_open
  have h_unif_ball : ∀ z₀ ∈ TubeDomain U, ∀ ζ₀ ∈ TubeDomain (Octahedron 2 r),
      ∃ η > 0, Metric.ball (z₀, ζ₀) η ⊆ TubeDomain U ×ˢ TubeDomain (Octahedron 2 r) ∧
        TendstoUniformlyOn
          (fun ε (p : (Fin D → ℂ) × (Fin 2 → ℂ)) => mzFEps (mzParamF0 F_A yA yB p.1) ε p.2)
          (fun p => mzParamLim F_A yA yB p.1 p.2)
          (𝓝[>] (0 : ℝ)) (Metric.ball (z₀, ζ₀) η) := by
    intro z₀ hz₀ ζ₀ hζ₀
    rcases Metric.isOpen_iff.mp hProd_open (z₀, ζ₀) ⟨hz₀, hζ₀⟩ with ⟨η, hη, hsub⟩
    refine ⟨η, hη, hsub, Bochner.tendstoUniformlyOn_limUnder_of_uniform_cauchy _ ?_⟩
    intro γ hγ
    let B : ℝ := ‖ζ₀‖ + η + 1
    have hB_pos : 0 < B := by dsimp [B]; positivity
    obtain ⟨ε₀, hε₀, hbd⟩ := mzFEps_bounded_cauchy_uniform (n := 1) hr hM 2 hB_pos hγ
    refine ⟨ε₀, hε₀, fun ε₁ hε₁ ε₂ hε₂ p hp => ?_⟩
    have hp_in := hsub hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
        hr hp_in.1
    have hp2_norm : ‖p.2‖ ≤ B := by
      have hd : ‖p.2 - ζ₀‖ < η := by
        have hball : dist p (z₀, ζ₀) < η := Metric.mem_ball.mp hp
        have hle : dist p.2 ζ₀ ≤ dist p (z₀, ζ₀) := le_max_right _ _
        have hlt : dist p.2 ζ₀ < η := hle.trans_lt hball
        rwa [dist_eq_norm] at hlt
      calc ‖p.2‖ = ‖(p.2 - ζ₀) + ζ₀‖ := by ring_nf
        _ ≤ ‖p.2 - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ B := by dsimp [B]; linarith
    exact hbd h1 h2 h3 h4 h5 h6 ε₁ hε₁ ε₂ hε₂ Finset.univ (by simp) p.2
      ⟨hp_in.2, fun j hj => (hj (Finset.mem_univ j)).elim⟩ hp2_norm
  have h_loc : TendstoLocallyUniformlyOn
      (fun ε (p : (Fin D → ℂ) × (Fin 2 → ℂ)) => mzFEps (mzParamF0 F_A yA yB p.1) ε p.2)
      (fun p => mzParamLim F_A yA yB p.1 p.2)
      (𝓝[>] (0 : ℝ)) (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun p₀ hp₀ => ?_
    obtain ⟨η, hη, _, hunif⟩ := h_unif_ball p₀.1 hp₀.1 p₀.2 hp₀.2
    exact ⟨Metric.ball p₀ η, nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ hη), hunif⟩
  have h_cont : ContinuousOn
      (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzParamLim F_A yA yB p.1 p.2)
      (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) := by
    intro p₀ hp₀
    obtain ⟨η, hη, hsub, hunif⟩ := h_unif_ball p₀.1 hp₀.1 p₀.2 hp₀.2
    have h_ev_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ContinuousOn (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) =>
          mzFEps (mzParamF0 F_A yA yB p.1) ε p.2) (Metric.ball p₀ η) :=
      eventually_nhdsWithin_of_forall fun ε hε =>
        (mzParam_mzFEps_continuousOn hU_open hr hM hε hFA_holo hFB_holo hFA_bdd hFB_bdd
          h_shift_A h_shift_B h_agree).mono hsub
    exact (hunif.continuousOn h_ev_cont.frequently |>.continuousAt
      (Metric.ball_mem_nhds p₀ hη)).continuousWithinAt
  have h_diff_left : ∀ z₀ ∈ TubeDomain U, ∀ ζ₀ ∈ TubeDomain (Octahedron 2 r), ∀ m : Fin D,
      DifferentiableAt ℂ (fun w => mzParamLim F_A yA yB (Function.update z₀ m w) ζ₀) (z₀ m) := by
    intro z₀ hz₀ ζ₀ hζ₀ m
    let φ : ℂ → (Fin D → ℂ) × (Fin 2 → ℂ) := fun w => (Function.update z₀ m w, ζ₀)
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_pi.mpr fun j => by
        by_cases hjm : j = m
        · subst hjm; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne hjm]; exact differentiable_const _).prodMk
        (differentiable_const ζ₀)
    let S_m : Set ℂ := φ ⁻¹' (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r))
    have hSm_open : IsOpen S_m := hProd_open.preimage hφ_diff.continuous
    have h_loc_sl : TendstoLocallyUniformlyOn
        (fun ε w => mzFEps (mzParamF0 F_A yA yB (Function.update z₀ m w)) ε ζ₀)
        (fun w => mzParamLim F_A yA yB (Function.update z₀ m w) ζ₀) (𝓝[>] (0 : ℝ)) S_m :=
      h_loc.comp φ (fun _ hw => hw) hφ_diff.continuous.continuousOn
    have h_ev_sl : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (fun w => mzFEps (mzParamF0 F_A yA yB (Function.update z₀ m w)) ε ζ₀)
          S_m := by
      refine eventually_nhdsWithin_of_forall fun ε hε w hw => ?_
      have h_da := mzParam_mzFEps_differentiableAt_left hU_open hr hM hε hFA_holo hFB_holo
        hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hw.1 m hw.2
      have h_eq : (fun v => mzFEps
          (mzParamF0 F_A yA yB (Function.update (Function.update z₀ m w) m v)) ε ζ₀) =
          (fun v => mzFEps (mzParamF0 F_A yA yB (Function.update z₀ m v)) ε ζ₀) := by
        ext v; simp [Function.update_idem]
      dsimp only [φ] at h_da
      rw [h_eq, Function.update_self] at h_da
      exact h_da.differentiableWithinAt
    have h_diffOn := h_loc_sl.differentiableOn h_ev_sl hSm_open
    have hzm : z₀ m ∈ S_m := by
      change (Function.update z₀ m (z₀ m), ζ₀) ∈ TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)
      rw [Function.update_eq_self]
      exact ⟨hz₀, hζ₀⟩
    exact (h_diffOn (z₀ m) hzm).differentiableAt (hSm_open.mem_nhds hzm)
  have h_diff_right : ∀ z₀ ∈ TubeDomain U, ∀ ζ₀ ∈ TubeDomain (Octahedron 2 r), ∀ k : Fin 2,
      DifferentiableAt ℂ (fun w => mzParamLim F_A yA yB z₀ (Function.update ζ₀ k w)) (ζ₀ k) := by
    intro z₀ hz₀ ζ₀ hζ₀ k
    let φ : ℂ → (Fin D → ℂ) × (Fin 2 → ℂ) := fun w => (z₀, Function.update ζ₀ k w)
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const z₀).prodMk (differentiable_pi.mpr fun j => by
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne hjk]; exact differentiable_const _)
    let S_k : Set ℂ := φ ⁻¹' (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r))
    have hSk_open : IsOpen S_k := hProd_open.preimage hφ_diff.continuous
    have h_loc_sl : TendstoLocallyUniformlyOn
        (fun ε w => mzFEps (mzParamF0 F_A yA yB z₀) ε (Function.update ζ₀ k w))
        (fun w => mzParamLim F_A yA yB z₀ (Function.update ζ₀ k w)) (𝓝[>] (0 : ℝ)) S_k :=
      h_loc.comp φ (fun _ hw => hw) hφ_diff.continuous.continuousOn
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree
        hr hz₀
    have h_ev_sl : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (fun w => mzFEps (mzParamF0 F_A yA yB z₀) ε (Function.update ζ₀ k w))
          S_k := by
      refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      have h_holo := mzFEps_holomorphic (n := 1) hr hM h1 h2 h3 h4 h5 h6 hε
      have h_upd_diff : Differentiable ℂ (Function.update ζ₀ k) :=
        differentiable_pi.mpr fun j => by
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self]; exact differentiable_id
          · simp only [Function.update_of_ne hjk]; exact differentiable_const _
      exact h_holo.comp h_upd_diff.differentiableOn (fun _ hw => hw.2)
    have h_diffOn := h_loc_sl.differentiableOn h_ev_sl hSk_open
    have hζk : ζ₀ k ∈ S_k := by
      change (z₀, Function.update ζ₀ k (ζ₀ k)) ∈ TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)
      rw [Function.update_eq_self]
      exact ⟨hz₀, hζ₀⟩
    exact (h_diffOn (ζ₀ k) hζk).differentiableAt (hSk_open.mem_nhds hζk)
  have h_holo : DifferentiableOn ℂ
      (fun p : (Fin D → ℂ) × (Fin 2 → ℂ) => mzParamLim F_A yA yB p.1 p.2)
      (TubeDomain U ×ˢ TubeDomain (Octahedron 2 r)) :=
    osgood_prod_fin_two hProd_open (fun p => mzParamLim F_A yA yB p.1 p.2) h_cont
      (fun z₀ ζ₀ h m => h_diff_left z₀ h.1 ζ₀ h.2 m)
      (fun z₀ ζ₀ h k => h_diff_right z₀ h.1 ζ₀ h.2 k)
  refine ⟨h_holo, ?_, ?_, ?_⟩
  · intro z hz ζ hζ
    obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z hz ζ hζ
    have h_tendsto : Tendsto (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ)
        (𝓝[>] (0 : ℝ)) (𝓝 (mzParamLim F_A yA yB z ζ)) :=
      hunif.tendsto_at (x := (z, ζ)) (Metric.mem_ball_self hη)
    have h_rhs : Tendsto (fun ε : ℝ => M * Real.exp (ε * r ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
      have hc : Continuous (fun ε : ℝ => M * Real.exp (ε * r ^ 2)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hr hz
    refine le_of_tendsto_of_tendsto h_tendsto.norm h_rhs ?_
    exact eventually_nhdsWithin_of_forall fun ε hε =>
      mzFEps_norm_le_all (n := 1) hr hM h1 h2 h3 h4 h5 h6 hε hζ
  · intro z hz ζ hζ
    have hζ_tube : ζ ∈ TubeDomain (Octahedron 2 r) := by
      change ∑ j : Fin 2, |(ζ j).im| < r
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · exact hζ.1
      · intro j _ hj; simp [hζ.2 j hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z hz ζ hζ_tube
    have h_t1 : Tendsto (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ)
        (𝓝[>] (0 : ℝ)) (𝓝 (mzParamLim F_A yA yB z ζ)) :=
      hunif.tendsto_at (x := (z, ζ)) (Metric.mem_ball_self hη)
    let s : ℂ := ∑ j : Fin 2, (ζ j) ^ 2
    have h_t2 : Tendsto (fun ε : ℝ => F_A (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s))
        (𝓝[>] (0 : ℝ)) (𝓝 (F_A (mzParamMap yA yB z ζ))) := by
      have hc : Continuous (fun ε : ℝ => F_A (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.neg).mul continuous_const))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hr hz
    have h_ev : (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => F_A (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s) :=
      eventually_nhdsWithin_of_forall fun ε hε => by
        have h := mzFEps_eq_on_flatStrip (n := 1) hr hM h1 h2 h3 h4 h5 h6 hε (0 : Fin 2) hζ
        simpa [mzParamBr, s] using h
    exact tendsto_nhds_unique h_t1 (h_t2.congr' h_ev.symm)
  · intro z hz ζ hζ
    have hζ_tube : ζ ∈ TubeDomain (Octahedron 2 r) := by
      change ∑ j : Fin 2, |(ζ j).im| < r
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · exact hζ.1
      · intro j _ hj; simp [hζ.2 j hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z hz ζ hζ_tube
    have h_t1 : Tendsto (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ)
        (𝓝[>] (0 : ℝ)) (𝓝 (mzParamLim F_A yA yB z ζ)) :=
      hunif.tendsto_at (x := (z, ζ)) (Metric.mem_ball_self hη)
    let s : ℂ := ∑ j : Fin 2, (ζ j) ^ 2
    have h_t2 : Tendsto (fun ε : ℝ => F_B (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s))
        (𝓝[>] (0 : ℝ)) (𝓝 (F_B (mzParamMap yA yB z ζ))) := by
      have hc : Continuous (fun ε : ℝ => F_B (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.neg).mul continuous_const))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mzParam_slice_holo_and_bdd hFA_holo hFB_holo hFA_bdd hFB_bdd h_shift_A h_shift_B h_agree hr hz
    have h_ev : (fun ε => mzFEps (mzParamF0 F_A yA yB z) ε ζ) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => F_B (mzParamMap yA yB z ζ) * Complex.exp (-↑ε * s) :=
      eventually_nhdsWithin_of_forall fun ε hε => by
        have h := mzFEps_eq_on_flatStrip (n := 1) hr hM h1 h2 h3 h4 h5 h6 hε (1 : Fin 2) hζ
        simpa [mzParamBr, s] using h
    exact tendsto_nhds_unique h_t1 (h_t2.congr' h_ev.symm)


end Phase1MidpointTube

end QFT
