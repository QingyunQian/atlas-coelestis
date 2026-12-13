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
import Math.SCV.Analysis.OrthantEOW

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

lemma continuousOn_orthantSliceCoeff (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {y : Fin n → ℝ}
    (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) (m : ℕ) :
    ContinuousOn (fun x => orthantSliceCoeff g x y m)
      (Metric.closedBall (0 : Fin n → ℝ) (ρ / 8)) := by
  obtain ⟨M, _hM_nn, hM_bd⟩ := orthant_eowData_fixed_y_bound n g hρ hdata hy_pos hy
  have h_eq : (fun x => orthantSliceCoeff g x y m) = fun x =>
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          deriv (circleMap 0 (5 / 4)) θ *
            ((1 / circleMap 0 (5 / 4) θ) ^ m *
              ((circleMap 0 (5 / 4) θ)⁻¹ * orthantSlice g x y (circleMap 0 (5 / 4) θ))) := by
    ext x
    dsimp [orthantSliceCoeff]
    rw [cauchyPowerSeries_apply, circleIntegral]
    simp only [sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [h_eq]
  refine continuousOn_const.mul ?_
  let F : (Fin n → ℝ) → ℝ → ℂ := fun x θ =>
    deriv (circleMap 0 (5 / 4)) θ *
      ((1 / circleMap 0 (5 / 4) θ) ^ m *
        ((circleMap 0 (5 / 4) θ)⁻¹ * orthantSlice g x y (circleMap 0 (5 / 4) θ)))
  have hF_cont_θ : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (ρ / 8), Continuous (F x) := by
    intro x hx
    have hx' : ‖x‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall] using hx
    have h_cm : Continuous (circleMap (0 : ℂ) (5 / 4)) := continuous_circleMap 0 (5 / 4)
    have h_dcm : Continuous (deriv (circleMap (0 : ℂ) (5 / 4))) := by
      have hd : deriv (circleMap (0 : ℂ) (5 / 4)) = fun θ => circleMap 0 (5 / 4) θ * Complex.I := by
        ext θ; exact deriv_circleMap 0 (5 / 4) θ
      rw [hd]
      exact h_cm.mul continuous_const
    have h_ne : ∀ θ : ℝ, circleMap (0 : ℂ) (5 / 4) θ ≠ 0 := fun θ =>
      norm_ne_zero_iff.mp (by rw [norm_circleMap_zero]; norm_num)
    have h_sl : Continuous (fun θ : ℝ => orthantSlice g x y (circleMap 0 (5 / 4) θ)) := by
      have han := orthantSlice_analyticOnNhd n g hρ hdata hx' hy_pos hy
      refine han.continuousOn.comp_continuous h_cm fun θ => ?_
      rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero]
      norm_num
    exact h_dcm.mul (((continuous_const.div h_cm h_ne).pow m).mul ((h_cm.inv₀ h_ne).mul h_sl))
  have h_fin_ioc : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ => M)
    (fun x hx => (hF_cont_θ x hx).aestronglyMeasurable)
    (fun x hx => Filter.Eventually.of_forall fun θ => ?_)
    (integrableOn_const (hs := h_fin_ioc.ne))
    (Filter.Eventually.of_forall fun θ => ?_)
  · change ‖deriv (circleMap 0 (5 / 4)) θ *
      ((1 / circleMap 0 (5 / 4) θ) ^ m *
        ((circleMap 0 (5 / 4) θ)⁻¹ * orthantSlice g x y (circleMap 0 (5 / 4) θ)))‖ ≤ M
    rw [deriv_circleMap, norm_mul, norm_mul, norm_I, mul_one, norm_circleMap_zero,
      abs_of_pos (by norm_num), norm_mul, norm_mul, one_div, norm_pow, norm_inv,
      norm_circleMap_zero, abs_of_pos (by norm_num)]
    have h_inv : (5 / 4 : ℝ)⁻¹ = 4 / 5 := by norm_num
    rw [h_inv]
    have h_pow : (4 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h_cm_mem : circleMap (0 : ℂ) (5 / 4) θ ∈ Metric.closedBall (0 : ℂ) (5 / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]
      norm_num
    have hg_le := hM_bd x hx _ h_cm_mem
    calc (5 / 4 : ℝ) * ((4 / 5 : ℝ) ^ m * ((4 / 5) * ‖orthantSlice g x y (circleMap 0 (5 / 4) θ)‖))
        ≤ (5 / 4) * (1 * ((4 / 5) * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul h_pow (mul_le_mul_of_nonneg_left hg_le (by norm_num))
            (by positivity) zero_le_one
      _ = M := by ring
  · refine continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul ?_))
    let γ : (Fin n → ℝ) → (Fin n → ℂ) := fun x i => (x i : ℂ) + circleMap 0 (5 / 4) θ * (y i : ℂ)
    have hγ_cont : Continuous γ :=
      continuous_pi fun i =>
        (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
    refine hdata.2.2.comp hγ_cont.continuousOn fun x hx => ?_
    have hx' : ‖x‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall] using hx
    have hθ : ‖circleMap (0 : ℂ) (5 / 4) θ‖ < 3 / 2 := by
      rw [norm_circleMap_zero]; norm_num
    exact orthantSlice_mem_wedge hρ hx' hy_pos hy hθ

lemma iteratedDeriv_comp_ofReal {U : Set ℂ} (hU : IsOpen U) :
    ∀ (m : ℕ) {F : ℂ → ℂ} (_hF : AnalyticOnNhd ℂ F U) {t : ℝ} (_ht : (t : ℂ) ∈ U),
      iteratedDeriv m (fun s : ℝ => F (s : ℂ)) t = iteratedDeriv m F (t : ℂ)
  | 0, _, _, _, _ => rfl
  | m + 1, F, hF, t, ht => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have h_ev : deriv (fun s : ℝ => F (s : ℂ)) =ᶠ[nhds t] fun s : ℝ => deriv F (s : ℂ) := by
      have h_pre : (fun s : ℝ => (s : ℂ)) ⁻¹' U ∈ nhds t :=
        (hU.preimage Complex.continuous_ofReal).mem_nhds ht
      filter_upwards [h_pre] with s hs
      exact ((hF (s : ℂ) hs).differentiableAt.hasDerivAt.comp_ofReal).deriv
    rw [h_ev.iteratedDeriv_eq]
    exact iteratedDeriv_comp_ofReal hU m hF.deriv ht

lemma hasDerivAt_iteratedFDeriv_shift {n : ℕ} {h : (Fin n → ℝ) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (u y : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k h (u - s • y) (fun _ => -y))
      (iteratedFDeriv ℝ (k + 1) h (u - t • y) (fun _ => -y)) t := by
  let γ : ℝ → (Fin n → ℝ) := fun s => u - s • y
  have hγ : HasDerivAt γ (-y) t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_sub u
  have hk_lt : ((k : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hM : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) (γ t) :=
    (hh.contDiffAt).differentiableAt_iteratedFDeriv hk_lt
  have h_comp : HasDerivAt (fun s => iteratedFDeriv ℝ k h (γ s))
      (fderiv ℝ (iteratedFDeriv ℝ k h) (γ t) (-y)) t :=
    hM.hasFDerivAt.comp_hasDerivAt t hγ
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin n → ℝ) ℝ (fun _ => -y)
  have h_ev := ev.hasFDerivAt.comp_hasDerivAt t h_comp
  have h_eq : ev (fderiv ℝ (iteratedFDeriv ℝ k h) (γ t) (-y)) =
      iteratedFDeriv ℝ (k + 1) h (γ t) (fun _ => -y) := by
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rwa [h_eq] at h_ev

noncomputable def gRealCut {n : ℕ} (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (u : Fin n → ℝ) : ℂ :=
  open Classical in
  if u ∈ Metric.closedBall 0 (ρ / 4) then g (fun i => (u i : ℂ)) else 0

lemma gRealCut_aestronglyMeasurable_and_bound (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) :
    AEStronglyMeasurable (gRealCut g ρ) volume ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin n → ℝ, ‖gRealCut g ρ u‖ ≤ M := by
  classical
  let emb : (Fin n → ℝ) → (Fin n → ℂ) := fun u i => (u i : ℂ)
  have hemb_cont : Continuous emb :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have h_sub : emb '' Metric.closedBall 0 (ρ / 4) ⊆ Metric.ball 0 ρ ∩
      (TubeDomain (PosOrthant n) ∪ TubeDomain (NegOrthant n) ∪
        {w : Fin n → ℂ | ∀ i, (w i).im = 0}) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, Or.inr fun i => Complex.ofReal_im (u i)⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff hρ).mpr fun i => ?_
    have hui : |u i| ≤ ρ / 4 := (norm_le_pi_norm u i).trans hu
    simpa [emb, Complex.norm_real] using lt_of_le_of_lt hui (by linarith)
  have h_cont : ContinuousOn (g ∘ emb) (Metric.closedBall 0 (ρ / 4)) :=
    hdata.2.2.comp hemb_cont.continuousOn (Set.mapsTo_image emb _ |>.mono subset_rfl h_sub)
  have h_meas_set : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)) :=
    Metric.isClosed_closedBall.measurableSet
  have h_meas : AEStronglyMeasurable (gRealCut g ρ) volume := by
    have heq : gRealCut g ρ = Set.piecewise (Metric.closedBall 0 (ρ / 4)) (g ∘ emb) 0 := by
      ext u
      by_cases hu : u ∈ Metric.closedBall 0 (ρ / 4)
      · rw [Set.piecewise_eq_of_mem _ _ _ hu]
        simp [gRealCut, hu, emb]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
        simp [gRealCut, hu]
    rw [heq]
    exact AEStronglyMeasurable.piecewise h_meas_set.nullMeasurableSet
      (h_cont.aestronglyMeasurable h_meas_set) aestronglyMeasurable_zero
  rcases orthant_eowData_bounded_on_compact n g ρ hdata _
      ((isCompact_closedBall 0 (ρ / 4)).image hemb_cont) h_sub with ⟨M₀, hM₀⟩
  refine ⟨h_meas, max M₀ 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Metric.closedBall 0 (ρ / 4)
  · simp only [gRealCut, hu, ↓reduceIte]
    exact (hM₀ (emb u) ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  · simp only [gRealCut, hu, ↓reduceIte, norm_zero]
    exact le_max_right _ _

lemma iteratedDeriv_integral_gRealCut_shift (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) (y : Fin n → ℝ) (b : ContDiffBump (0 : Fin n → ℝ)) :
    ∀ (m : ℕ) {t : ℝ} (_ht : t ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8)),
      iteratedDeriv m (fun s : ℝ => ∫ u, gRealCut g ρ u * ((b (u - s • y) : ℝ) : ℂ)) t =
        ∫ u, gRealCut g ρ u * ((iteratedFDeriv ℝ m b (u - t • y) (fun _ => -y) : ℝ) : ℂ) := by
  obtain ⟨hg_meas, M, hM_nn, hM_bd⟩ := gRealCut_aestronglyMeasurable_and_bound n g hρ hdata
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hK_meas : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)) :=
    Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume (Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)) < ⊤ := measure_closedBall_lt_top
  have h_step : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8) →
      HasDerivAt
        (fun s : ℝ =>
          ∫ u, gRealCut g ρ u * ((iteratedFDeriv ℝ k b (u - s • y) (fun _ => -y) : ℝ) : ℂ))
        (∫ u, gRealCut g ρ u *
          ((iteratedFDeriv ℝ (k + 1) b (u - t • y) (fun _ => -y) : ℝ) : ℂ)) t := by
    intro k t ht
    let F : ℝ → (Fin n → ℝ) → ℂ := fun s u =>
      gRealCut g ρ u * ((iteratedFDeriv ℝ k b (u - s • y) (fun _ => -y) : ℝ) : ℂ)
    let F' : ℝ → (Fin n → ℝ) → ℂ := fun s u =>
      gRealCut g ρ u * ((iteratedFDeriv ℝ (k + 1) b (u - s • y) (fun _ => -y) : ℝ) : ℂ)
    let K_u : Set (Fin n → ℝ) := Metric.closedBall 0 (ρ / 4)
    have hK_comp : IsCompact (Set.Icc (-1 / 8 : ℝ) (1 / 8) ×ˢ K_u) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    let d_norm : ℝ × (Fin n → ℝ) → ℝ :=
      fun p => ‖iteratedFDeriv ℝ (k + 1) b (p.2 - p.1 • y) (fun _ => -y)‖
    have hd_cont : Continuous d_norm := by
      have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) => p.2 - p.1 • y) :=
        continuous_snd.sub (continuous_fst.smul continuous_const)
      have h2 : Continuous (iteratedFDeriv ℝ (k + 1) (b : (Fin n → ℝ) → ℝ)) :=
        hb_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ (fun _ => -y)
      exact continuous_norm.comp (ev.continuous.comp (h2.comp h1))
    rcases (hK_comp.image hd_cont).isBounded.exists_norm_le with ⟨C_k, hC_k⟩
    let C : ℝ := max C_k 0
    let bound : (Fin n → ℝ) → ℝ := Set.indicator K_u (fun _ => M * C)
    have h_bound_int : Integrable bound volume :=
      (integrableOn_const (hs := hK_fin.ne) (hC := ENNReal.coe_ne_top)).integrable_indicator hK_meas
    have h_meas_all : ∀ (j : ℕ) (s : ℝ), AEStronglyMeasurable
        (fun u => gRealCut g ρ u * ((iteratedFDeriv ℝ j b (u - s • y) (fun _ => -y) : ℝ) : ℂ))
        volume := by
      intro j s
      have h_cont_j : Continuous
          (fun u : Fin n → ℝ => ((iteratedFDeriv ℝ j b (u - s • y) (fun _ => -y) : ℝ) : ℂ)) := by
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin n → ℝ) ℝ (fun _ => -y)
        exact Complex.continuous_ofReal.comp
          (ev.continuous.comp
            ((hb_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))).comp
              (continuous_id.sub continuous_const)))
      exact hg_meas.mul h_cont_j.aestronglyMeasurable
    have hF_int : Integrable (F t) volume := by
      let d0 : (Fin n → ℝ) → ℝ := fun u => ‖iteratedFDeriv ℝ k b (u - t • y) (fun _ => -y)‖
      have hd0_cont : Continuous d0 := by
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin n → ℝ) ℝ (fun _ => -y)
        exact continuous_norm.comp (ev.continuous.comp
          ((hb_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).comp
            (continuous_id.sub continuous_const)))
      rcases ((isCompact_closedBall (0 : Fin n → ℝ) (ρ / 4)).image
        hd0_cont).isBounded.exists_norm_le with ⟨C₀, hC₀⟩
      let b0 : (Fin n → ℝ) → ℝ := Set.indicator K_u (fun _ => M * max C₀ 0)
      have hb0_int : Integrable b0 volume :=
        (integrableOn_const (hs := hK_fin.ne)
          (hC := ENNReal.coe_ne_top)).integrable_indicator hK_meas
      refine Integrable.mono' hb0_int (h_meas_all k t) (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ K_u
      · simp only [F, b0, Set.indicator_of_mem hu, norm_mul, Complex.norm_real]
        exact mul_le_mul (hM_bd u)
          ((le_abs_self _).trans ((hC₀ _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)))
          (norm_nonneg _) hM_nn
      · have hgu : gRealCut g ρ u = 0 := by simp [gRealCut, K_u, hu]
        simp [F, b0, hu, hgu]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound)
      (s := Set.Ioo (-1 / 8 : ℝ) (1 / 8))
      (isOpen_Ioo.mem_nhds ht)
      (Filter.Eventually.of_forall fun s => h_meas_all k s)
      hF_int
      (h_meas_all (k + 1) t)
      (Filter.Eventually.of_forall fun u s hs => by
        by_cases hu : u ∈ K_u
        · change ‖F' s u‖ ≤ bound u
          simp only [F', bound, Set.indicator_of_mem hu, norm_mul, Complex.norm_real]
          have hs_cc : s ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := ⟨hs.1.le, hs.2.le⟩
          have hd_le : ‖iteratedFDeriv ℝ (k + 1) b (u - s • y) (fun _ => -y)‖ ≤ C :=
            (le_abs_self _).trans ((hC_k _ ⟨(s, u), ⟨hs_cc, hu⟩, rfl⟩).trans (le_max_left _ _))
          exact mul_le_mul (hM_bd u) hd_le (norm_nonneg _) hM_nn
        · change ‖F' s u‖ ≤ bound u
          have hgu : gRealCut g ρ u = 0 := by simp [gRealCut, K_u, hu]
          simp [F', bound, hu, hgu])
      h_bound_int
      (Filter.Eventually.of_forall fun u s _ => by
        have hd1 := hasDerivAt_iteratedFDeriv_shift hb_cd u y k s
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd1).const_mul (gRealCut g ρ u))).2
  intro m
  induction m with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h_ev : (iteratedDeriv m fun s : ℝ => ∫ u, gRealCut g ρ u * ((b (u - s • y) : ℝ) : ℂ))
        =ᶠ[nhds t]
        fun s : ℝ => ∫ u, gRealCut g ρ u *
          ((iteratedFDeriv ℝ m b (u - s • y) (fun _ => -y) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ih hs
    rw [Filter.EventuallyEq.deriv_eq h_ev]
    exact (h_step m ht).deriv

lemma orthantSliceCoeff_shift_identity (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {y : Fin n → ℝ}
    (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8)
    (b : ContDiffBump (0 : Fin n → ℝ)) (hb : b.rOut ≤ ρ / 16) (m : ℕ) :
    (m.factorial : ℂ) * ∫ x, orthantSliceCoeff g x y m * ((b x : ℝ) : ℂ) =
      (-1 : ℂ) ^ m * ∫ u, gRealCut g ρ u * ((iteratedFDeriv ℝ m b u (fun _ => y) : ℝ) : ℂ) := by
  classical
  obtain ⟨M_y, hMy_nn, hMy_bd⟩ := orthant_eowData_fixed_y_bound n g hρ hdata hy_pos hy
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hb_int : Integrable (fun x : Fin n → ℝ => ((b x : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hb_cd.continuous).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hb_supp : ∀ x : Fin n → ℝ, b x ≠ 0 → x ∈ Metric.closedBall 0 (ρ / 8) := by
    intro x hx
    have hx_ball : x ∈ Metric.ball 0 b.rOut := by
      have : x ∈ Function.support b := hx
      rwa [b.support_eq] at this
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hK8_meas : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) (ρ / 8)) :=
    Metric.isClosed_closedBall.measurableSet
  have h_coeff_meas : ∀ k : ℕ,
      AEStronglyMeasurable (fun x => orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)) volume := by
    intro k
    have h_eq : (fun x => orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)) =
        Set.piecewise (Metric.closedBall 0 (ρ / 8))
          (fun x => orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)) 0 := by
      ext x
      by_cases hx : x ∈ Metric.closedBall 0 (ρ / 8)
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        have hbx : b x = 0 := by
          by_contra hne
          exact hx (hb_supp x hne)
        simp [hbx]
    rw [h_eq]
    refine AEStronglyMeasurable.piecewise hK8_meas.nullMeasurableSet ?_ aestronglyMeasurable_zero
    exact ((continuousOn_orthantSliceCoeff n g hρ hdata hy_pos hy k).mul
      (Complex.continuous_ofReal.comp hb_cd.continuous).continuousOn).aestronglyMeasurable hK8_meas
  have h_coeff_bd : ∀ (k : ℕ) (x : Fin n → ℝ),
      ‖orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)‖ ≤ M_y * ‖((b x : ℝ) : ℂ)‖ := by
    intro k x
    by_cases hbx : b x = 0
    · simp [hbx]
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact norm_orthantSliceCoeff_le hMy_nn
        (fun ζ hζ => hMy_bd x (hb_supp x hbx) ζ (Metric.sphere_subset_closedBall hζ)) k
  let B : ℕ → ℂ := fun k => ∫ x, orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)
  let Q : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun k => B k • ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ
  have hQ_rad : ((1 / 2 : NNReal) : ENNReal) ≤ Q.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound Q (M_y * ∫ x, ‖((b x : ℝ) : ℂ)‖) fun k => ?_
    have hBk : ‖B k‖ ≤ M_y * ∫ x, ‖((b x : ℝ) : ℂ)‖ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      rw [← MeasureTheory.integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hb_int.norm.const_mul M_y) (Filter.Eventually.of_forall (h_coeff_bd k))
    have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
      cases k with
      | zero => rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero]; exact norm_one.le
      | succ _ => exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le
    have h_normQ : ‖Q k‖ ≤ M_y * ∫ x, ‖((b x : ℝ) : ℂ)‖ := by
      dsimp [Q]
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hmk).trans hBk
    have h_pow : ((1 / 2 : NNReal) : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (mul_le_of_le_one_right (norm_nonneg _) h_pow).trans h_normQ
  let L : ℂ → ℂ := fun w => ∫ x, orthantSlice g x y w * ((b x : ℝ) : ℂ)
  have hL_series : HasFPowerSeriesOnBall L Q 0 (1 / 2 : NNReal) := by
    refine ⟨hQ_rad, by norm_num, fun {w} hw => ?_⟩
    rw [zero_add]
    have hw_lt : ‖w‖ < 1 / 2 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hw
      change ‖w‖ < ((1 / 2 : NNReal) : ℝ) at hw
      have hc : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rwa [hc] at hw
    have hQ_eq : (fun k => Q k (fun _ => w)) =
        fun k => ∫ x, (orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ)) * w ^ k := by
      ext k
      dsimp [Q, B]
      rw [_root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← MeasureTheory.integral_mul_const]
    rw [hQ_eq]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k x => M_y * ‖((b x : ℝ) : ℂ)‖ * (1 / 2 : ℝ) ^ k)
      (fun k => (h_coeff_meas k).mul_const (w ^ k))
      (fun k => Filter.Eventually.of_forall fun x => ?_)
      ?_ ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul (h_coeff_bd k x) (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le k)
        (by positivity) (by positivity)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).hasSum.summable
    · have h_tsum : (fun x : Fin n → ℝ => ∑' k : ℕ, M_y * ‖((b x : ℝ) : ℂ)‖ * (1 / 2 : ℝ) ^ k) =
          fun x => (M_y * 2) * ‖((b x : ℝ) : ℂ)‖ := by
        ext x
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [h_tsum]
      exact hb_int.norm.const_mul (M_y * 2)
    · by_cases hbx : b x = 0
      · simp [hbx, hasSum_zero]
      · have hx_b : ‖x‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall] using hb_supp x hbx
        have hP := orthantSlice_hasFPowerSeriesOnBall n g hρ hdata hx_b hy_pos hy
        have hw54 : w ∈ Metric.eball (0 : ℂ) (5 / 4 : NNReal) := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
          change ‖w‖ < ((5 / 4 : NNReal) : ℝ)
          have hc : ((5 / 4 : NNReal) : ℝ) = 5 / 4 := by norm_num
          rw [hc]
          exact lt_trans hw_lt (by norm_num)
        have h_sum_x := hP.hasSum hw54
        rw [zero_add] at h_sum_x
        have h_term : (fun k => (cauchyPowerSeries (orthantSlice g x y) 0 (5 / 4) k) (fun _ => w)) =
            fun k => orthantSliceCoeff g x y k * w ^ k := by
          ext k
          have hw' : (fun _ : Fin k => w) = fun _ => w • (1 : ℂ) := by ext; simp
          rw [hw', ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_comm]
          rfl
        rw [h_term] at h_sum_x
        have h_mul := h_sum_x.mul_right ((b x : ℝ) : ℂ)
        simpa [mul_right_comm] using h_mul
  have h_fact := hL_series.factorial_smul (1 : ℂ) m
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    ← Nat.cast_smul_eq_nsmul ℂ] at h_fact
  have hQ1 : Q m (fun _ => 1) = B m := by
    dsimp [Q]
    rw [_root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.prod_ofFn, Finset.prod_const_one, smul_eq_mul, mul_one]
  rw [hQ1, smul_eq_mul] at h_fact
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 0 (1 / 2)) := by
    intro z hz
    have hz_eb : z ∈ Metric.eball (0 : ℂ) (1 / 2 : NNReal) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖z‖ < ((1 / 2 : NNReal) : ℝ)
      have hc : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [hc]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact hL_series.analyticAt_of_mem hz_eb
  have h_real_der := iteratedDeriv_comp_ofReal (U := Metric.ball (0 : ℂ) (1 / 2))
    Metric.isOpen_ball m hL_an (t := 0) (by simp)
  simp only [Complex.ofReal_zero] at h_real_der
  have h_ev_shift : (fun s : ℝ => L (s : ℂ)) =ᶠ[nhds 0]
      fun s : ℝ => ∫ u, gRealCut g ρ u * ((b (u - s • y) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 8) (1 / 8) by norm_num)]
      with s hs
    dsimp [L]
    have h_congr : (fun x : Fin n → ℝ => orthantSlice g x y (s : ℂ) * ((b x : ℝ) : ℂ)) =
        fun x => gRealCut g ρ (x + s • y) * ((b ((x + s • y) - s • y) : ℝ) : ℂ) := by
      ext x
      rw [add_sub_cancel_right]
      by_cases hbx : b x = 0
      · simp [hbx]
      · have hx_b : x ∈ Metric.ball 0 b.rOut := by
          have : x ∈ Function.support b := hbx
          rwa [b.support_eq] at this
        rw [Metric.mem_ball, dist_zero_right] at hx_b
        have h_in : x + s • y ∈ Metric.closedBall 0 (ρ / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hs_abs : |s| < 1 / 8 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
          calc ‖x + s • y‖ ≤ ‖x‖ + |s| * ‖y‖ := by
                rw [← Real.norm_eq_abs, ← norm_smul]
                exact norm_add_le _ _
            _ ≤ ρ / 16 + (1 / 8) * (3 * ρ / 8) := by
                nlinarith [norm_nonneg y]
            _ ≤ ρ / 4 := by linarith
        simp only [gRealCut, h_in, ↓reduceIte, orthantSlice]
        congr 2
        ext i
        simp [Pi.add_apply, Pi.smul_apply]
    rw [h_congr]
    exact MeasureTheory.integral_add_right_eq_self
      (fun u => gRealCut g ρ u * ((b (u - s • y) : ℝ) : ℂ)) (s • y)
  have h_der_eq : iteratedDeriv m L 0 =
      iteratedDeriv m (fun s : ℝ => ∫ u, gRealCut g ρ u * ((b (u - s • y) : ℝ) : ℂ)) 0 := by
    rw [← h_real_der, h_ev_shift.iteratedDeriv_eq]
  rw [h_fact, h_der_eq, iteratedDeriv_integral_gRealCut_shift n g hρ hdata y b m (by norm_num)]
  simp only [zero_smul, sub_zero]
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have h_neg : (fun _ : Fin m => -y) = fun _ : Fin m => (-1 : ℝ) • y := by ext; simp
  rw [h_neg, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

lemma continuousAt_zero_eq_zero_of_bump_integral_zero {n : ℕ} {H : (Fin n → ℝ) → ℂ}
    {r_max : ℝ} (hr_max : 0 < r_max) (hH_cont : ContinuousOn H (Metric.closedBall 0 r_max))
    (h_int : ∀ (b : ContDiffBump (0 : Fin n → ℝ)), b.rOut ≤ r_max →
      ∫ x, H x * ((b x : ℝ) : ℂ) = 0) :
    H 0 = 0 := by
  classical
  by_contra hne
  have h_pos : 0 < ‖H 0‖ := norm_pos_iff.mpr hne
  have h_c0 : ContinuousWithinAt H (Metric.closedBall 0 r_max) 0 :=
    hH_cont 0 (Metric.mem_closedBall_self hr_max.le)
  rcases Metric.continuousWithinAt_iff.mp h_c0 (‖H 0‖ / 2) (half_pos h_pos) with ⟨δ₁, hδ₁, h_close⟩
  let δ : ℝ := min (r_max / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_max) (half_pos hδ₁)
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hb_le : b.rOut ≤ r_max := (min_le_left _ _).trans (half_le_self hr_max.le)
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hb_int_real : Integrable (b : (Fin n → ℝ) → ℝ) volume :=
    hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hK_meas : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) r_max) :=
    Metric.isClosed_closedBall.measurableSet
  have hH_b_int : Integrable (fun x => H x * ((b x : ℝ) : ℂ)) volume := by
    have heq : (fun x => H x * ((b x : ℝ) : ℂ)) =
        Set.piecewise (Metric.closedBall 0 r_max) (fun x => H x * ((b x : ℝ) : ℂ)) 0 := by
      ext x
      by_cases hx : x ∈ Metric.closedBall 0 r_max
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        have hbx : b x = 0 := by
          by_contra hbn
          have hxb : x ∈ Metric.ball 0 b.rOut := by
            have : x ∈ Function.support b := hbn
            rwa [b.support_eq] at this
          exact hx (Metric.ball_subset_closedBall (Metric.ball_subset_ball hb_le hxb))
        simp [hbx]
    rw [heq]
    have hcomp : IsCompact (Metric.closedBall (0 : Fin n → ℝ) r_max) := isCompact_closedBall _ _
    rcases (hcomp.image_of_continuousOn hH_cont).isBounded.exists_norm_le with ⟨M, hM⟩
    refine Integrable.mono' (hb_int_real.const_mul (max M 0))
      (AEStronglyMeasurable.piecewise hK_meas.nullMeasurableSet
        ((hH_cont.mul
          (Complex.continuous_ofReal.comp hb_cd.continuous).continuousOn).aestronglyMeasurable
          hK_meas) aestronglyMeasurable_zero)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall 0 r_max
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg b.nonneg]
      exact mul_le_mul_of_nonneg_right ((hM _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)) b.nonneg
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (le_max_right _ _) b.nonneg
  have hI_pos : 0 < ∫ x, (b x : ℝ) := by
    have h_ball_sub : Metric.ball (0 : Fin n → ℝ) (δ / 2) ⊆ Metric.closedBall 0 b.rIn :=
      Metric.ball_subset_closedBall
    have h_set_le : ∫ x in Metric.ball (0 : Fin n → ℝ) (δ / 2), (b x : ℝ) ≤ ∫ x, (b x : ℝ) :=
      setIntegral_le_integral hb_int_real (Filter.Eventually.of_forall fun _ => b.nonneg)
    have h_one : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) (δ / 2), (b x : ℝ) = 1 :=
      fun x hx => b.one_of_mem_closedBall (h_ball_sub hx)
    have h_eq_vol : ∫ x in Metric.ball (0 : Fin n → ℝ) (δ / 2), (b x : ℝ) =
        (volume (Metric.ball (0 : Fin n → ℝ) (δ / 2))).toReal := by
      rw [setIntegral_congr_fun measurableSet_ball h_one, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have h_vol_pos : 0 < (volume (Metric.ball (0 : Fin n → ℝ) (δ / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (half_pos hδ_pos)).ne'
        measure_ball_lt_top.ne
    linarith
  have h_zero := h_int b hb_le
  have h_split : H 0 * Complex.ofReal (∫ x, (b x : ℝ)) =
      - ∫ x, (H x - H 0) * ((b x : ℝ) : ℂ) := by
    have h1 : (fun x => (H x - H 0) * ((b x : ℝ) : ℂ)) =
        fun x => H x * ((b x : ℝ) : ℂ) - H 0 * ((b x : ℝ) : ℂ) := by ext x; ring
    have hb_int_c : Integrable (fun x : Fin n → ℝ => ((b x : ℝ) : ℂ)) volume :=
      hb_int_real.ofReal
    have h2 : ∫ x, (H x * ((b x : ℝ) : ℂ) - H 0 * ((b x : ℝ) : ℂ)) =
        (∫ x, H x * ((b x : ℝ) : ℂ)) - ∫ x, H 0 * ((b x : ℝ) : ℂ) :=
      MeasureTheory.integral_sub hH_b_int (hb_int_c.const_mul (H 0))
    have h3 : (∫ x : Fin n → ℝ, ((b x : ℝ) : ℂ)) = Complex.ofReal (∫ x, (b x : ℝ)) :=
      integral_ofReal
    calc H 0 * Complex.ofReal (∫ x, (b x : ℝ))
        = H 0 * ∫ x : Fin n → ℝ, ((b x : ℝ) : ℂ) := by rw [← h3]
      _ = ∫ x, H 0 * ((b x : ℝ) : ℂ) := (MeasureTheory.integral_const_mul _ _).symm
      _ = -((∫ x, H x * ((b x : ℝ) : ℂ)) - ∫ x, H 0 * ((b x : ℝ) : ℂ)) := by
            rw [h_zero, zero_sub, neg_neg]
      _ = - ∫ x, (H x - H 0) * ((b x : ℝ) : ℂ) := by rw [← h2, ← h1]
  have h_lhs_norm : ‖H 0 * Complex.ofReal (∫ x, (b x : ℝ))‖ = ‖H 0‖ * ∫ x, (b x : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hI_pos.le]
  have h_rhs_le : ‖- ∫ x, (H x - H 0) * ((b x : ℝ) : ℂ)‖ ≤ (‖H 0‖ / 2) * ∫ x, (b x : ℝ) := by
    rw [norm_neg]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hb_int_real.const_mul (‖H 0‖ / 2)) (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hbx : b x = 0
    · simp [hbx]
    · have hxb : x ∈ Metric.ball 0 δ := by
        have : x ∈ Function.support b := hbx
        rwa [b.support_eq] at this
      have hx_rmax : x ∈ Metric.closedBall 0 r_max :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hb_le hxb)
      have hx_δ₁ : dist x 0 < δ₁ :=
        (Metric.mem_ball.mp hxb).trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))
      have h_le := (h_close hx_rmax hx_δ₁).le
      rw [dist_eq_norm] at h_le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
      exact mul_le_mul_of_nonneg_right h_le b.nonneg
  rw [h_split] at h_lhs_norm
  nlinarith

noncomputable def orthantMonomial (n k : ℕ) (α : Fin k → Fin n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => (Fin n → ℂ)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    (fun m => ContinuousLinearMap.proj (R := ℂ) (α m))

lemma orthantMonomial_diag (n k : ℕ) (α : Fin k → Fin n) (w : Fin n → ℂ) :
    orthantMonomial n k α (fun _ => w) = ∏ m : Fin k, w (α m) := by
  dsimp [orthantMonomial]
  rw [List.prod_ofFn]

lemma orthantMonomial_norm_le (n k : ℕ) (α : Fin k → Fin n) :
    ‖orthantMonomial n k α‖ ≤ 1 := by
  dsimp [orthantMonomial]
  have h_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ)
    (fun m => ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => ℂ) (α m))
  have h_mk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
    cases k with
    | zero => rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero]; exact norm_one.le
    | succ _ => exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le
  have h_prod : ∏ m : Fin k,
      ‖ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => ℂ) (α m)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      simpa using norm_le_pi_norm w (α m)
  calc ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap _‖
      ≤ ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ * ∏ m : Fin k, ‖_‖ := h_le
    _ ≤ 1 * 1 := mul_le_mul h_mk h_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

noncomputable def orthantYStep (n : ℕ) (ρ : ℝ) (m : ℕ) (α : Fin m → Fin n)
    (S : Finset (Fin m)) : Fin n → ℝ :=
  (fun _ => ρ / 4) + ∑ k ∈ S, (ρ / (8 * (m : ℝ))) • Pi.single (α k) (1 : ℝ)

lemma orthantYStep_mem_box {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    (α : Fin m → Fin n) (S : Finset (Fin m)) :
    orthantYStep n ρ m α S ∈ orthantBox n ρ := by
  intro i
  change ρ / 8 ≤ ρ / 4 + (∑ k ∈ S, (ρ / (8 * (m : ℝ))) •
    (Pi.single (α k) (1 : ℝ) : Fin n → ℝ)) i ∧
    ρ / 4 + (∑ k ∈ S, (ρ / (8 * (m : ℝ))) •
      (Pi.single (α k) (1 : ℝ) : Fin n → ℝ)) i ≤ 3 * ρ / 8
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_single_01 : ∀ k : Fin m,
      0 ≤ (Pi.single (α k) (1 : ℝ) : Fin n → ℝ) i ∧
        (Pi.single (α k) (1 : ℝ) : Fin n → ℝ) i ≤ 1 := by
    intro k
    by_cases h : i = α k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have h_nonneg : 0 ≤ ∑ k ∈ S, (ρ / (8 * (m : ℝ))) *
      (Pi.single (α k) (1 : ℝ) : Fin n → ℝ) i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (h_single_01 k).1
  have h_upper : (∑ k ∈ S, (ρ / (8 * (m : ℝ))) *
      (Pi.single (α k) (1 : ℝ) : Fin n → ℝ) i) ≤ ρ / 8 := by
    calc (∑ k ∈ S, (ρ / (8 * (m : ℝ))) * (Pi.single (α k) (1 : ℝ) : Fin n → ℝ) i)
        ≤ ∑ _k : Fin m, (ρ / (8 * (m : ℝ))) := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun k =>
            mul_nonneg (by positivity) (h_single_01 k).1).trans ?_
          refine Finset.sum_le_sum fun k _ =>
            mul_le_of_le_one_right (by positivity) (h_single_01 k).2
      _ = (m : ℝ) * (ρ / (8 * (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ρ / 8 := by field_simp [hm_pos.ne']
  exact ⟨by linarith, by linarith⟩

noncomputable def orthantBasisCoeff (n : ℕ) (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) (x : Fin n → ℝ) :
    ∀ m : ℕ, (Fin m → Fin n) → ℂ
  | 0, _ => orthantSliceCoeff g x (fun _ => ρ / 4) 0
  | m + 1, α =>
    (((m + 1).factorial : ℂ) * ((ρ / (8 * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (m + 1))⁻¹ *
      ∑ S : Finset (Fin (m + 1)),
        (-1 : ℂ) ^ ((m + 1) - S.card) *
          orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1)

lemma orthantSliceCoeff_zero_eq {n : ℕ} (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) {x y : Fin n → ℝ}
    (hx : ‖x‖ ≤ ρ / 8) (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) :
    orthantSliceCoeff g x y 0 = g (fun i => (x i : ℂ)) := by
  have hP := orthantSlice_hasFPowerSeriesOnBall n g hρ hdata hx hy_pos hy
  have h_fact := hP.factorial_smul (1 : ℂ) 0
  simp only [Nat.factorial_zero, one_smul, iteratedFDeriv_zero_apply] at h_fact
  exact h_fact.trans (by simp [orthantSlice])

lemma gRealCut_ifd_integrable (n k : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) (b : ContDiffBump (0 : Fin n → ℝ))
    (v : Fin k → (Fin n → ℝ)) :
    Integrable (fun u => gRealCut g ρ u * ((iteratedFDeriv ℝ k b u v : ℝ) : ℂ)) volume := by
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hK4_meas : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)) :=
    Metric.isClosed_closedBall.measurableSet
  have hK4_fin : volume (Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)) < ⊤ :=
    measure_closedBall_lt_top
  obtain ⟨hg_meas, M_cut, hMc_nn, hM_cut⟩ := gRealCut_aestronglyMeasurable_and_bound n g hρ hdata
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin n → ℝ) ℝ v
  have hc : Continuous (fun u : Fin n → ℝ => iteratedFDeriv ℝ k b u v) :=
    ev.continuous.comp
      (hb_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)))
  rcases ((isCompact_closedBall (0 : Fin n → ℝ) (ρ / 4)).image
    (continuous_norm.comp hc)).isBounded.exists_norm_le with ⟨C_v, hC_v⟩
  let bv : (Fin n → ℝ) → ℝ :=
    Set.indicator (Metric.closedBall 0 (ρ / 4)) (fun _ => M_cut * max C_v 0)
  have hbv_int : Integrable bv volume :=
    (integrableOn_const (hs := hK4_fin.ne) (hC := ENNReal.coe_ne_top)).integrable_indicator hK4_meas
  refine Integrable.mono' hbv_int
    (hg_meas.mul (Complex.continuous_ofReal.comp hc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Metric.closedBall (0 : Fin n → ℝ) (ρ / 4)
  · simp only [bv, Set.indicator_of_mem hu, norm_mul, Complex.norm_real]
    exact mul_le_mul (hM_cut u)
      ((le_abs_self _).trans ((hC_v _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)))
      (norm_nonneg _) hMc_nn
  · have hgu : gRealCut g ρ u = 0 := by simp [gRealCut, hu]
    simp [bv, hu, hgu]

lemma orthantSliceCoeff_bump_integrable (n k : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) (b : ContDiffBump (0 : Fin n → ℝ)) (hb : b.rOut ≤ ρ / 16)
    {z : Fin n → ℝ} (hz_pos : z ∈ PosOrthant n) (hz_n : ‖z‖ ≤ 3 * ρ / 8) :
    Integrable (fun x => orthantSliceCoeff g x z k * ((b x : ℝ) : ℂ)) volume := by
  classical
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hK8_meas : MeasurableSet (Metric.closedBall (0 : Fin n → ℝ) (ρ / 8)) :=
    Metric.isClosed_closedBall.measurableSet
  obtain ⟨M_z, hMz_nn, hMz⟩ := orthant_eowData_fixed_y_bound n g hρ hdata hz_pos hz_n
  have hb_i : Integrable (fun x : Fin n → ℝ => ((b x : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hb_cd.continuous).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  have h_meas :
      AEStronglyMeasurable (fun x => orthantSliceCoeff g x z k * ((b x : ℝ) : ℂ)) volume := by
    have heq : (fun x => orthantSliceCoeff g x z k * ((b x : ℝ) : ℂ)) =
        Set.piecewise (Metric.closedBall 0 (ρ / 8))
          (fun x => orthantSliceCoeff g x z k * ((b x : ℝ) : ℂ)) 0 := by
      ext x
      by_cases hx : x ∈ Metric.closedBall 0 (ρ / 8)
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        have hbx : b x = 0 := by
          by_contra hbn
          have hxb : x ∈ Metric.ball 0 b.rOut := by
            have : x ∈ Function.support b := hbn
            rwa [b.support_eq] at this
          exact hx (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (hb.trans (by linarith)) hxb))
        simp [hbx]
    rw [heq]
    exact AEStronglyMeasurable.piecewise hK8_meas.nullMeasurableSet
      (((continuousOn_orthantSliceCoeff n g hρ hdata hz_pos hz_n k).mul
        (Complex.continuous_ofReal.comp hb_cd.continuous).continuousOn).aestronglyMeasurable
        hK8_meas) aestronglyMeasurable_zero
  refine Integrable.mono' (hb_i.norm.const_mul M_z) h_meas (Filter.Eventually.of_forall fun x => ?_)
  by_cases hbx : b x = 0
  · simp [hbx]
  · have hxb : x ∈ Metric.closedBall 0 (ρ / 8) := by
      have : x ∈ Function.support b := hbx
      rw [b.support_eq] at this
      exact Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (hb.trans (by linarith)) this)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_orthantSliceCoeff_le hMz_nn
        (fun ζ hζ => hMz x hxb ζ (Metric.sphere_subset_closedBall hζ)) k) (norm_nonneg _)

lemma orthantBasisCoeff_bump_integrable (n m : ℕ)
    (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) (b : ContDiffBump (0 : Fin n → ℝ)) (hb : b.rOut ≤ ρ / 16)
    (α : Fin (m + 1) → Fin n) :
    Integrable (fun x => orthantBasisCoeff n g ρ x (m + 1) α * ((b x : ℝ) : ℂ)) volume := by
  have hk : 0 < m + 1 := Nat.succ_pos m
  simp only [orthantBasisCoeff, mul_assoc, Finset.sum_mul]
  apply Integrable.const_mul
  refine MeasureTheory.integrable_finsetSum Finset.univ fun S _ => ?_
  have hbox := orthantYStep_mem_box hρ hk α S
  exact (orthantSliceCoeff_bump_integrable n (m + 1) g hρ hdata b hb
    (orthantBox_subset_posOrthant n hρ hbox) (orthantBox_norm_le hρ hbox)).const_mul _

lemma integral_orthantBasisCoeff_mul_bump (n m : ℕ)
    (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) (b : ContDiffBump (0 : Fin n → ℝ)) (hb : b.rOut ≤ ρ / 16)
    (α : Fin (m + 1) → Fin n) :
    (((m + 1).factorial : ℂ) ^ 2) *
        ∫ x, orthantBasisCoeff n g ρ x (m + 1) α * ((b x : ℝ) : ℂ) =
      (-1 : ℂ) ^ (m + 1) *
        ∫ u, gRealCut g ρ u *
          ((∑ σ : Equiv.Perm (Fin (m + 1)),
            iteratedFDeriv ℝ (m + 1) b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ) := by
  have hk : 0 < m + 1 := Nat.succ_pos m
  let η : ℝ := ρ / (8 * ((m + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h_fac_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hη_ne : ((η : ℂ) ^ (m + 1)) ≠ 0 :=
    pow_ne_zero (m + 1) (Complex.ofReal_ne_zero.mpr hη_pos.ne')
  have h_expand : ∀ x : Fin n → ℝ,
      orthantBasisCoeff n g ρ x (m + 1) α * ((b x : ℝ) : ℂ) =
        (((m + 1).factorial : ℂ) * (η : ℂ) ^ (m + 1))⁻¹ *
          ∑ S : Finset (Fin (m + 1)), (-1 : ℂ) ^ ((m + 1) - S.card) *
            (orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1) *
              ((b x : ℝ) : ℂ)) := by
    intro x
    change ((((m + 1).factorial : ℂ) * (η : ℂ) ^ (m + 1))⁻¹ *
        ∑ S : Finset (Fin (m + 1)), (-1 : ℂ) ^ ((m + 1) - S.card) *
          orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1)) * ((b x : ℝ) : ℂ) = _
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((((m + 1).factorial : ℂ) * (η : ℂ) ^ (m + 1))⁻¹ * ·) ?_
    exact Finset.sum_congr rfl fun S _ => mul_assoc _ _ _
  have h_int_congr :
      (∫ x, orthantBasisCoeff n g ρ x (m + 1) α * ((b x : ℝ) : ℂ)) =
        ∫ x, (((m + 1).factorial : ℂ) * (η : ℂ) ^ (m + 1))⁻¹ *
          ∑ S : Finset (Fin (m + 1)), (-1 : ℂ) ^ ((m + 1) - S.card) *
            (orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1) *
              ((b x : ℝ) : ℂ)) :=
    integral_congr_ae (Filter.Eventually.of_forall h_expand)
  rw [h_int_congr, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun S _ => ?_]
  · have h_each : ∀ S : Finset (Fin (m + 1)),
        ∫ x, (-1 : ℂ) ^ ((m + 1) - S.card) *
            (orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1) *
              ((b x : ℝ) : ℂ)) =
        (((m + 1).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (m + 1)) *
          ∫ u, (-1 : ℂ) ^ ((m + 1) - S.card) *
            (gRealCut g ρ u *
              ((iteratedFDeriv ℝ (m + 1) b u
                (fun _ => orthantYStep n ρ (m + 1) α S) : ℝ) : ℂ)) := by
      intro S
      have hbox := orthantYStep_mem_box hρ hk α S
      have hs := orthantSliceCoeff_shift_identity n g hρ hdata
        (orthantBox_subset_posOrthant n hρ hbox) (orthantBox_norm_le hρ hbox) b hb (m + 1)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      apply mul_left_cancel₀ h_fac_ne
      calc ((m + 1).factorial : ℂ) *
            ((-1 : ℂ) ^ ((m + 1) - S.card) * ∫ x, orthantSliceCoeff g x _ (m + 1) * _)
          = (-1 : ℂ) ^ ((m + 1) - S.card) *
              (((m + 1).factorial : ℂ) * ∫ x, orthantSliceCoeff g x _ (m + 1) * _) := by ring
        _ = (-1 : ℂ) ^ ((m + 1) - S.card) *
              ((-1 : ℂ) ^ (m + 1) * ∫ u, gRealCut g ρ u * _) := by rw [hs]
        _ = ((m + 1).factorial : ℂ) * ((((m + 1).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (m + 1)) *
              ((-1 : ℂ) ^ ((m + 1) - S.card) * ∫ u, gRealCut g ρ u * _)) := by
              field_simp [h_fac_ne]
    have h_sum_shift :
        (∑ S : Finset (Fin (m + 1)), ∫ x, (-1 : ℂ) ^ ((m + 1) - S.card) *
            (orthantSliceCoeff g x (orthantYStep n ρ (m + 1) α S) (m + 1) *
              ((b x : ℝ) : ℂ))) =
        (((m + 1).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (m + 1)) *
          ∫ u, gRealCut g ρ u *
            ((∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ ((m + 1) - S.card) *
              iteratedFDeriv ℝ (m + 1) b u
                (fun _ => orthantYStep n ρ (m + 1) α S) : ℝ) : ℂ) := by
      simp_rw [h_each, ← Finset.mul_sum]
      congr 1
      rw [← MeasureTheory.integral_finsetSum _ fun S _ =>
        (gRealCut_ifd_integrable n (m + 1) g hρ hdata b _).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h_sum_shift]
    have h_pol : ∀ u : Fin n → ℝ,
        (∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ ((m + 1) - S.card) *
            iteratedFDeriv ℝ (m + 1) b u (fun _ => orthantYStep n ρ (m + 1) α S)) =
        η ^ (m + 1) * ∑ σ : Equiv.Perm (Fin (m + 1)),
          iteratedFDeriv ℝ (m + 1) b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) := by
      intro u
      have hp := multilinear_polarization (m + 1) (iteratedFDeriv ℝ (m + 1) b u)
        (fun _ => ρ / 4) (fun j => η • Pi.single (α j) (1 : ℝ))
      have h_smul : ∀ σ : Equiv.Perm (Fin (m + 1)),
          iteratedFDeriv ℝ (m + 1) b u (fun j => η • Pi.single (α (σ j)) (1 : ℝ)) =
            η ^ (m + 1) *
              iteratedFDeriv ℝ (m + 1) b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) := by
        intro σ
        rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have h_step_eq : ∀ S : Finset (Fin (m + 1)),
          orthantYStep n ρ (m + 1) α S =
            (fun _ => ρ / 4) + ∑ j ∈ S, η • Pi.single (α j) (1 : ℝ) :=
        fun _ => rfl
      simp_rw [h_step_eq]
      rw [hp]
      simp_rw [h_smul, ← Finset.mul_sum]
    have h_congr_u :
        (∫ u, gRealCut g ρ u *
            ((∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ ((m + 1) - S.card) *
              iteratedFDeriv ℝ (m + 1) b u
                (fun _ => orthantYStep n ρ (m + 1) α S) : ℝ) : ℂ)) =
        ((η : ℂ) ^ (m + 1)) *
          ∫ u, gRealCut g ρ u *
            ((∑ σ : Equiv.Perm (Fin (m + 1)),
              iteratedFDeriv ℝ (m + 1) b u
                (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ) := by
      simp_rw [h_pol]
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      push_cast
      ring
    rw [h_congr_u]
    field_simp [h_fac_ne, hη_ne]
  · have hbox := orthantYStep_mem_box hρ hk α S
    exact (orthantSliceCoeff_bump_integrable n (m + 1) g hρ hdata b hb
      (orthantBox_subset_posOrthant n hρ hbox) (orthantBox_norm_le hρ hbox)).const_mul _

lemma orthantSliceCoeff_eq_sum_orthantBasisCoeff {n : ℕ} (_hn : 0 < n) (g : (Fin n → ℂ) → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hdata : OrthantEOWData n g ρ) {y : Fin n → ℝ}
    (hy_pos : y ∈ PosOrthant n) (hy : ‖y‖ ≤ 3 * ρ / 8) (m : ℕ) :
    orthantSliceCoeff g 0 y m =
      ∑ α : Fin m → Fin n, orthantBasisCoeff n g ρ 0 m α * ∏ k : Fin m, (y (α k) : ℂ) := by
  classical
  cases m with
  | zero =>
    have hy0_pos : (fun _ : Fin n => ρ / 4) ∈ PosOrthant n := fun _ => by positivity
    have hy0_norm : ‖(fun _ : Fin n => ρ / 4)‖ ≤ 3 * ρ / 8 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h0_le : ‖(0 : Fin n → ℝ)‖ ≤ ρ / 8 := by rw [norm_zero]; positivity
    rw [orthantSliceCoeff_zero_eq g hρ hdata h0_le hy_pos hy]
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, orthantBasisCoeff]
    exact (orthantSliceCoeff_zero_eq g hρ hdata h0_le hy0_pos hy0_norm).symm
  | succ m =>
    let k := m + 1
    have hk : 0 < k := Nat.succ_pos m
    have h_fac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h_fac2_ne : ((k.factorial : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 h_fac_ne
    let H : (Fin n → ℝ) → ℂ := fun x =>
      orthantSliceCoeff g x y k -
        ∑ α : Fin k → Fin n, orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)
    have hH_cont : ContinuousOn H (Metric.closedBall 0 (ρ / 8)) := by
      refine (continuousOn_orthantSliceCoeff n g hρ hdata hy_pos hy k).sub ?_
      refine continuousOn_finsetSum _ fun α _ => ContinuousOn.mul ?_ continuousOn_const
      dsimp [orthantBasisCoeff]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun S _ => continuousOn_const.mul ?_)
      have hbox := orthantYStep_mem_box hρ hk α S
      exact continuousOn_orthantSliceCoeff n g hρ hdata
        (orthantBox_subset_posOrthant n hρ hbox) (orthantBox_norm_le hρ hbox) k
    have hH_zero := continuousAt_zero_eq_zero_of_bump_integral_zero
      (r_max := ρ / 16) (by positivity)
      (hH_cont.mono (Metric.closedBall_subset_closedBall (by linarith)))
      fun b hb => by
        have h_sum_int : Integrable
            (fun x => (∑ α : Fin k → Fin n,
              orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)) *
                ((b x : ℝ) : ℂ)) volume := by
          have heq : (fun x => (∑ α : Fin k → Fin n,
              orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)) *
                ((b x : ℝ) : ℂ)) =
              fun x => ∑ α : Fin k → Fin n, (∏ j : Fin k, (y (α j) : ℂ)) *
                (orthantBasisCoeff n g ρ x k α * ((b x : ℝ) : ℂ)) := by
            ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
          rw [heq]
          exact MeasureTheory.integrable_finsetSum _ fun α _ =>
            (orthantBasisCoeff_bump_integrable n m g hρ hdata b hb α).const_mul _
        apply mul_left_cancel₀ h_fac2_ne
        rw [mul_zero]
        have h_sub_eq : (fun x => H x * ((b x : ℝ) : ℂ)) =
            fun x => orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ) -
              (∑ α : Fin k → Fin n, orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)) *
                ((b x : ℝ) : ℂ) := by ext x; dsimp [H]; ring
        rw [h_sub_eq, MeasureTheory.integral_sub
          (orthantSliceCoeff_bump_integrable n k g hρ hdata b hb hy_pos hy) h_sum_int,
          mul_sub, sub_eq_zero]
        have h_lhs : ((k.factorial : ℂ) ^ 2) * ∫ x, orthantSliceCoeff g x y k * ((b x : ℝ) : ℂ) =
            (k.factorial : ℂ) * ((-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
              ((iteratedFDeriv ℝ k b u (fun _ => y) : ℝ) : ℂ)) := by
          rw [sq, mul_assoc, orthantSliceCoeff_shift_identity n g hρ hdata hy_pos hy b hb k]
        rw [h_lhs]
        have h_rhs_sum :
            ((k.factorial : ℂ) ^ 2) * ∫ x, (∑ α : Fin k → Fin n,
                orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)) * ((b x : ℝ) : ℂ) =
            ∑ α : Fin k → Fin n, (∏ j : Fin k, (y (α j) : ℂ)) *
              (((k.factorial : ℂ) ^ 2) * ∫ x, orthantBasisCoeff n g ρ x k α * ((b x : ℝ) : ℂ)) := by
          have heq : (fun x => (∑ α : Fin k → Fin n,
              orthantBasisCoeff n g ρ x k α * ∏ j : Fin k, (y (α j) : ℂ)) *
                ((b x : ℝ) : ℂ)) =
              fun x => ∑ α : Fin k → Fin n, (∏ j : Fin k, (y (α j) : ℂ)) *
                (orthantBasisCoeff n g ρ x k α * ((b x : ℝ) : ℂ)) := by
            ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
          rw [heq, MeasureTheory.integral_finsetSum _ fun α _ =>
            (orthantBasisCoeff_bump_integrable n m g hρ hdata b hb α).const_mul _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MeasureTheory.integral_const_mul]
          ring
        rw [h_rhs_sum]
        have h_ib : ∀ α : Fin k → Fin n,
            ((k.factorial : ℂ) ^ 2) * ∫ x, orthantBasisCoeff n g ρ x k α * ((b x : ℝ) : ℂ) =
              (-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
                ((∑ σ : Equiv.Perm (Fin k),
                  iteratedFDeriv ℝ k b u
                    (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ) :=
          integral_orthantBasisCoeff_mul_bump n m g hρ hdata b hb
        simp_rw [h_ib]
        have h_ifd_perm_int : ∀ α : Fin k → Fin n,
            Integrable (fun u => gRealCut g ρ u *
              ((∑ σ : Equiv.Perm (Fin k),
                iteratedFDeriv ℝ k b u
                  (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ)) volume := by
          intro α
          have heq : (fun u => gRealCut g ρ u *
              ((∑ σ : Equiv.Perm (Fin k),
                iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ)) =
              fun u => ∑ σ : Equiv.Perm (Fin k),
                gRealCut g ρ u *
                  ((iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ) := by
            ext u; push_cast; rw [Finset.mul_sum]
          rw [heq]
          exact MeasureTheory.integrable_finsetSum _ fun σ _ =>
            gRealCut_ifd_integrable n k g hρ hdata b _
        have h_comb :
            (∑ α : Fin k → Fin n, (∏ j : Fin k, (y (α j) : ℂ)) *
              ((-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
                ((∑ σ : Equiv.Perm (Fin k),
                  iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ))) =
            (-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
              ((∑ α : Fin k → Fin n, (∏ j : Fin k, y (α j)) *
                ∑ σ : Equiv.Perm (Fin k),
                  iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ) := by
          have h1 : ∀ α : Fin k → Fin n,
              (∏ j : Fin k, (y (α j) : ℂ)) * ((-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
                ((∑ σ : Equiv.Perm (Fin k),
                  iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ)) =
              (-1 : ℂ) ^ k * ∫ u, (∏ j : Fin k, (y (α j) : ℂ)) *
                (gRealCut g ρ u * ((∑ σ : Equiv.Perm (Fin k),
                  iteratedFDeriv ℝ k b u (fun j => Pi.single (α (σ j)) (1 : ℝ)) : ℝ) : ℂ)) := by
            intro α; rw [MeasureTheory.integral_const_mul]; ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [← MeasureTheory.integral_finsetSum _ fun α _ => (h_ifd_perm_int α).const_mul _]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [h_comb]
        simp_rw [sum_perm_multilinear_basis n k _ y]
        rw [show (k.factorial : ℂ) * ((-1 : ℂ) ^ k * ∫ u, gRealCut g ρ u *
            ((iteratedFDeriv ℝ k b u (fun _ => y) : ℝ) : ℂ)) =
          (-1 : ℂ) ^ k * ((k.factorial : ℂ) * ∫ u, gRealCut g ρ u *
            ((iteratedFDeriv ℝ k b u (fun _ => y) : ℝ) : ℂ)) by ring]
        congr 1
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        push_cast
        ring
    exact sub_eq_zero.mp hH_zero


end QFT
