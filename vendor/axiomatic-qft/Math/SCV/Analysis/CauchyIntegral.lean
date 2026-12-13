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
import Math.SCV.Analysis.BochnerExtension

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}

lemma real_point_in_ball_inter {n : ℕ} {x y : Fin n → ℝ} {rx ry : ℝ}
    {z : Fin n → ℂ} (hzx : z ∈ Metric.ball (fun i => (x i : ℂ)) rx)
    (hzy : z ∈ Metric.ball (fun i => (y i : ℂ)) ry) :
    (fun i => (((z i).re : ℝ) : ℂ)) ∈ Metric.ball (fun i => (x i : ℂ)) rx ∧
    (fun i => (((z i).re : ℝ) : ℂ)) ∈ Metric.ball (fun i => (y i : ℂ)) ry := by
  constructor
  · have h := Metric.mem_ball.mp hzx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_real_le_dist z x) h)
  · have h := Metric.mem_ball.mp hzy
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_real_le_dist z y) h)

noncomputable def ofRealPi (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

lemma ofRealPi_apply {n : ℕ} (x : Fin n → ℝ) : ofRealPi n x = (fun i => (x i : ℂ)) := by
  ext i
  simp [ofRealPi]

lemma dist_ofReal_eq_dist {n : ℕ} (x y : Fin n → ℝ) :
    dist (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) = dist x y := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    have heq : dist (x i : ℂ) (y i : ℂ) = dist (x i) (y i) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (x i : ℂ) - (y i : ℂ) = ((x i - y i : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real]
    rw [heq]
    exact dist_le_pi_dist x y i
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    have heq : dist (x i : ℂ) (y i : ℂ) = dist (x i) (y i) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (x i : ℂ) - (y i : ℂ) = ((x i - y i : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real]
    rw [← heq]
    exact dist_le_pi_dist (fun j => (x j : ℂ)) (fun j => (y j : ℂ)) i

lemma mem_wedgeDomain_of_real {n : ℕ} {V_plus V_minus U : Set (Fin n → ℝ)}
    {t : Fin n → ℝ} (ht_U : t ∈ U) :
    (fun i => (t i : ℂ)) ∈ WedgeDomain V_plus V_minus U := by
  right
  simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · have heq : (fun i => ((t i : ℂ).re)) = t := by
      ext i; simp
    rw [heq]
    exact ht_U
  · ext i
    simp

def HasLocalExtensionAt (V_plus U : Set (Fin n → ℝ))
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) (r_x : ℝ) (F_x : (Fin n → ℂ) → ℂ) : Prop :=
  0 < r_x ∧
  Metric.ball x r_x ⊆ U ∧
  AnalyticOnNhd ℂ F_x (Metric.ball (fun i => (x i : ℂ)) r_x) ∧
  EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r_x ∩
    WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U)

lemma isConnected_ball_inter {n : ℕ} (c1 c2 : Fin n → ℂ) (r1 r2 : ℝ)
    (h_ne : (Metric.ball c1 r1 ∩ Metric.ball c2 r2).Nonempty) :
    IsConnected (Metric.ball c1 r1 ∩ Metric.ball c2 r2) := by
  have h_conv : Convex ℝ (Metric.ball c1 r1 ∩ Metric.ball c2 r2) :=
    (convex_ball c1 r1).inter (convex_ball c2 r2)
  exact h_conv.isConnected h_ne

lemma eow_local_compat (V_plus U : Set (Fin n → ℝ))
    (f : (Fin n → ℂ) → ℂ)
    (x y : U) (rx ry : ℝ) (Fx Fy : (Fin n → ℂ) → ℂ)
    (hx_ext : HasLocalExtensionAt V_plus U f x.1 rx Fx)
    (hy_ext : HasLocalExtensionAt V_plus U f y.1 ry Fy) :
    EqOn Fx Fy (Metric.ball (fun i => (x.1 i : ℂ)) rx ∩ Metric.ball (fun i => (y.1 i : ℂ)) ry) := by
  let cx : Fin n → ℂ := fun i => (x.1 i : ℂ)
  let cy : Fin n → ℂ := fun i => (y.1 i : ℂ)
  let W : Set (Fin n → ℂ) := Metric.ball cx rx ∩ Metric.ball cy ry
  by_cases h_inter : W.Nonempty
  · rcases h_inter with ⟨z, hzx, hzy⟩
    have ⟨hzx_re, hzy_re⟩ := real_point_in_ball_inter hzx hzy
    let a : Fin n → ℝ := fun i => (z i).re
    have ha_cx : (fun i => (a i : ℂ)) ∈ Metric.ball cx rx := hzx_re
    have ha_cy : (fun i => (a i : ℂ)) ∈ Metric.ball cy ry := hzy_re
    have ha_W : ofRealPi n a ∈ W := by
      rw [ofRealPi_apply]
      exact ⟨ha_cx, ha_cy⟩
    have ha_ball_x : a ∈ Metric.ball x.1 rx := by
      rw [Metric.mem_ball] at ha_cx ⊢
      rw [← dist_ofReal_eq_dist]
      exact ha_cx
    have ha_ball_y : a ∈ Metric.ball y.1 ry := by
      rw [Metric.mem_ball] at ha_cy ⊢
      rw [← dist_ofReal_eq_dist]
      exact ha_cy
    have hW_open : IsOpen W := (Metric.isOpen_ball).inter Metric.isOpen_ball
    have hW_conn : IsConnected W := isConnected_ball_inter cx cy rx ry ⟨z, hzx, hzy⟩
    have hf_ana : AnalyticOnNhd ℂ Fx W := hx_ext.2.2.1.mono inter_subset_left
    have hg_ana : AnalyticOnNhd ℂ Fy W := hy_ext.2.2.1.mono inter_subset_right
    have h_real_nhds : ∀ᶠ t : Fin n → ℝ in 𝓝 a, Fx (ofRealPi n t) = Fy (ofRealPi n t) := by
      have h_open_ball_inter : IsOpen (Metric.ball x.1 rx ∩ Metric.ball y.1 ry) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have ha_in_inter : a ∈ Metric.ball x.1 rx ∩ Metric.ball y.1 ry := ⟨ha_ball_x, ha_ball_y⟩
      have h_mem_nhds : Metric.ball x.1 rx ∩ Metric.ball y.1 ry ∈ 𝓝 a :=
        h_open_ball_inter.mem_nhds ha_in_inter
      filter_upwards [h_mem_nhds] with t ht
      rw [ofRealPi_apply]
      have ht_ball_x : (fun i => (t i : ℂ)) ∈ Metric.ball cx rx := by
        rw [Metric.mem_ball]
        rw [dist_ofReal_eq_dist]
        exact ht.1
      have ht_ball_y : (fun i => (t i : ℂ)) ∈ Metric.ball cy ry := by
        rw [Metric.mem_ball]
        rw [dist_ofReal_eq_dist]
        exact ht.2
      have ht_U : t ∈ U := hx_ext.2.1 ht.1
      have ht_wedge : (fun i => (t i : ℂ)) ∈
          WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U :=
        mem_wedgeDomain_of_real ht_U
      have h_eq_x := hx_ext.2.2.2 ⟨ht_ball_x, ht_wedge⟩
      have h_eq_y := hy_ext.2.2.2 ⟨ht_ball_y, ht_wedge⟩
      rw [h_eq_x, h_eq_y]
    exact Analysis.analytic_eq_of_real_eq_R_N hW_open hW_conn Fx Fy hf_ana hg_ana
      a (ofRealPi n) ofRealPi_apply ha_W h_real_nhds
  · intro w hw
    exfalso
    exact h_inter ⟨w, hw⟩

lemma local_extension_assembly (V_plus U : Set (Fin n → ℝ))
    (f : (Fin n → ℂ) → ℂ)
    (h_exists : ∀ x ∈ U, ∃ r_x > 0, Metric.ball x r_x ⊆ U ∧ ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F_x (Metric.ball (fun i => (x i : ℂ)) r_x) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r_x ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_compat : ∀ (x y : U) (rx ry : ℝ) (Fx Fy : (Fin n → ℂ) → ℂ),
      HasLocalExtensionAt V_plus U f x.1 rx Fx →
      HasLocalExtensionAt V_plus U f y.1 ry Fy →
      EqOn Fx Fy (Metric.ball (fun i => (x.1 i : ℂ)) rx ∩ Metric.ball (fun i => (y.1 i : ℂ)) ry)) :
    ∃ (r : (Fin n → ℝ) → ℝ) (_hr : ∀ x ∈ U, 0 < r x) (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x))) ∧
      (∀ x ∈ U, EqOn (F_loc x) f (Metric.ball (fun i => (x i : ℂ)) (r x) ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U)) ∧
      (∀ (x y : U), EqOn (F_loc x.1) (F_loc y.1)
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
          Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) := by
  choose! r_x hr_x h_sub F_x hF_x using h_exists
  refine ⟨r_x, hr_x, F_x, ?_, ?_, ?_⟩
  · intro x hx
    exact (hF_x x hx).1.differentiableOn
  · intro x hx
    exact (hF_x x hx).2
  · intro x y
    have hx_ext : HasLocalExtensionAt V_plus U f x.1 (r_x x.1) (F_x x.1) :=
      ⟨hr_x x.1 x.2, h_sub x.1 x.2, (hF_x x.1 x.2).1, (hF_x x.1 x.2).2⟩
    have hy_ext : HasLocalExtensionAt V_plus U f y.1 (r_x y.1) (F_x y.1) :=
      ⟨hr_x y.1 y.2, h_sub y.1 y.2, (hF_x y.1 y.2).1, (hF_x y.1 y.2).2⟩
    exact h_compat x y (r_x x.1) (r_x y.1) (F_x x.1) (F_x y.1) hx_ext hy_ext

lemma analyticOnNhd_ball_of_analyticAt {n : ℕ} {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : AnalyticAt ℂ f x) :
    ∃ r > 0, AnalyticOnNhd ℂ f (Metric.ball x r) := by
  have h_open : IsOpen {y | AnalyticAt ℂ f y} := isOpen_analyticAt ℂ f
  have h_in : x ∈ {y | AnalyticAt ℂ f y} := h
  rcases Metric.isOpen_iff.mp h_open x h_in with ⟨r, hr_pos, hr_sub⟩
  exact ⟨r, hr_pos, fun y hy => hr_sub hy⟩

lemma exists_ball_subset_and_analyticOnNhd {n : ℕ} {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hx_U : x ∈ U)
    (h_ana : AnalyticAt ℂ f (fun i => (x i : ℂ))) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧
      AnalyticOnNhd ℂ f (Metric.ball (fun i => (x i : ℂ)) r) := by
  rcases Metric.isOpen_iff.mp hU x hx_U with ⟨r1, hr1_pos, hr1_sub⟩
  rcases analyticOnNhd_ball_of_analyticAt h_ana with ⟨r2, hr2_pos, hr2_ana⟩
  let r := min r1 r2
  have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
  refine ⟨r, hr_pos, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left r1 r2)).trans hr1_sub
  · exact hr2_ana.mono (Metric.ball_subset_ball (min_le_right r1 r2))

lemma analyticAt_cauchy_integral {f : ℂ → ℂ} {c : ℂ} {R : NNReal} (hR : 0 < R)
    (hf : CircleIntegrable f c R) :
    AnalyticAt ℂ (fun w => (2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) c := by
  have h_series := hasFPowerSeriesOn_cauchy_integral hf hR
  have hc_mem : c ∈ Metric.eball c R := by
    rw [Metric.eball_coe]
    exact Metric.mem_ball_self hR
  exact h_series.analyticAt_of_mem hc_mem

lemma analyticAt_comp_clm {n : ℕ} (g : ℂ → ℂ) (L : (Fin n → ℂ) →L[ℂ] ℂ) (x : Fin n → ℂ)
    (hg : AnalyticAt ℂ g (L x)) :
    AnalyticAt ℂ (g ∘ L) x :=
  hg.comp (L.analyticAt x)

lemma exists_ne_zero_of_open_cone_1d (V : Set (Fin 1 → ℝ)) (hV : IsOpen V)
    (_hV_cone : ∀ v ∈ V, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V)
    (hV_ne : V.Nonempty) : ∃ v ∈ V, v 0 ≠ 0 := by
  rcases hV_ne with ⟨v, hv⟩
  by_cases h0 : v 0 = 0
  · have hveq : v = 0 := by ext i; fin_cases i; exact h0
    rw [hveq] at hv
    rcases Metric.isOpen_iff.mp hV 0 hv with ⟨ε, hε_pos, hε_sub⟩
    let v' : Fin 1 → ℝ := fun _ => ε / 2
    have hv'_mem : v' ∈ Metric.ball (0 : Fin 1 → ℝ) ε := by
      rw [Metric.mem_ball]
      apply (dist_pi_lt_iff hε_pos).mpr
      intro i
      fin_cases i
      dsimp [v']
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    have hv' : v' ∈ V := hε_sub hv'_mem
    have hv'0 : v' 0 ≠ 0 := (half_pos hε_pos).ne'
    exact ⟨v', hv', hv'0⟩
  · exact ⟨v, hv, h0⟩

lemma slice_fun_eq_f_1d (f : (Fin 1 → ℂ) → ℂ) (x : Fin 1 → ℝ) (v : Fin 1 → ℝ)
    (hv0 : v 0 ≠ 0) (z : Fin 1 → ℂ) :
    slice_fun f (fun i => (x i : ℂ)) v ((z 0 - (x 0 : ℂ)) / (v 0 : ℂ)) = f z := by
  dsimp [slice_fun]
  have heq : (fun i : Fin 1 => (x i : ℂ) + ((z 0 - (x 0 : ℂ)) / (v 0 : ℂ)) * (v i : ℂ)) = z := by
    ext i
    fin_cases i
    dsimp
    have hv : (v 0 : ℂ) ≠ 0 := by exact_mod_cast hv0
    calc (x 0 : ℂ) + ((z 0 - (x 0 : ℂ)) / (v 0 : ℂ)) * (v 0 : ℂ)
      _ = (x 0 : ℂ) + (z 0 - (x 0 : ℂ)) := by rw [div_mul_cancel₀ _ hv]
      _ = z 0 := by ring
  rw [heq]

lemma exists_local_analytic_extension_cauchy_1d (V_plus U : Set (Fin 1 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin 1 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 1 → ℝ => -v) '' V_plus)))
    (x : Fin 1 → ℝ) (hx_U : x ∈ U) (r : ℝ) (_hr : 0 < r)
    (_h_ball_U : Metric.ball x r ⊆ U) :
    ∃ F_x : (Fin 1 → ℂ) → ℂ,
      AnalyticAt ℂ F_x (fun i => (x i : ℂ)) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r ∩
        WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U) := by
  rcases exists_ne_zero_of_open_cone_1d V_plus hV_plus_open hV_plus_cone hV_plus_ne with
    ⟨v, hv, hv0⟩
  have h_slice := slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U v hv
  let g : ℂ → ℂ := slice_fun f (fun i => (x i : ℂ)) v
  let L : (Fin 1 → ℂ) → ℂ := fun z => (z 0 - (x 0 : ℂ)) / (v 0 : ℂ)
  have hL_ana : AnalyticAt ℂ L (fun i => (x i : ℂ)) := by
    dsimp [L]
    apply AnalyticAt.div_const
    apply AnalyticAt.sub
    · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).analyticAt (fun i => (x i : ℂ))
    · exact analyticAt_const
  have hL_x : L (fun i => (x i : ℂ)) = 0 := by
    dsimp [L]
    simp
  let F_x : (Fin 1 → ℂ) → ℂ := g ∘ L
  have hF_ana : AnalyticAt ℂ F_x (fun i => (x i : ℂ)) := by
    rw [← hL_x] at h_slice
    exact h_slice.comp hL_ana
  use F_x
  refine ⟨hF_ana, ?_⟩
  intro z _hz
  dsimp [F_x, g, L]
  exact slice_fun_eq_f_1d f x v hv0 z

def LocalEOWCore {n : ℕ} (V_plus : Set (Fin n → ℝ)) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ F : (Fin n → ℂ) → ℂ,
    AnalyticOnNhd ℂ F (Metric.ball (fun i => (x i : ℂ)) ρ) ∧
    (∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧
      W ⊆ Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus ∧ EqOn F f W) ∧
    (∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧
      W ⊆ Metric.ball (fun i => (x i : ℂ)) ρ ∩
        TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∧ EqOn F f W)

lemma eqOn_zero_of_convex_differentiableOn {n : ℕ} {S W : Set (Fin n → ℂ)}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    {g : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g S)
    (hW_open : IsOpen W) (hWS : W ⊆ S) (hW_ne : W.Nonempty)
    (hgW : EqOn g 0 W) : EqOn g 0 S := by
  obtain ⟨w, hw⟩ := hW_ne
  intro p hp
  let φ : ℂ → (Fin n → ℂ) := fun t => w + t • (p - w)
  have hφ_diff : Differentiable ℂ φ := by
    unfold φ
    fun_prop
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ0 : φ 0 = w := by simp [φ]
  have hφ1 : φ 1 = p := by simp [φ]
  let T : Set ℂ := φ ⁻¹' S
  have hT_open : IsOpen T := hS_open.preimage hφ_cont
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have h : φ (a • t₁ + b • t₂) = a • φ t₁ + b • φ t₂ := by
      ext i
      simp only [φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-(w i)) * hab'
    change φ (a • t₁ + b • t₂) ∈ S
    rw [h]
    exact hS_conv ht₁ ht₂ ha hb hab
  have h_an : AnalyticOnNhd ℂ (g ∘ φ) T :=
    (hg.comp hφ_diff.differentiableOn (fun t ht => ht)).analyticOnNhd hT_open
  have h0T : (0 : ℂ) ∈ T := by
    change φ 0 ∈ S
    rw [hφ0]
    exact hWS hw
  have h1T : (1 : ℂ) ∈ T := by
    change φ 1 ∈ S
    rw [hφ1]
    exact hp
  have h_ev : (g ∘ φ) =ᶠ[nhds (0 : ℂ)] 0 := by
    have hWn : W ∈ nhds (φ 0) := by
      rw [hφ0]
      exact hW_open.mem_nhds hw
    filter_upwards [hφ_cont.continuousAt.preimage_mem_nhds hWn] with t ht
    exact hgW ht
  have h_zero := h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hT_conv.isPreconnected h0T h_ev
  simpa [Function.comp, hφ1] using h_zero h1T

lemma exists_local_analytic_extension_of_core {n : ℕ} (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (h_core : LocalEOWCore V_plus f x) :
    ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ F_x (fun i => (x i : ℂ)) ∧
      EqOn F_x f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  classical
  obtain ⟨ρ, hρ, F, hF_an, ⟨W₁, hW₁o, hW₁n, hW₁s, hW₁e⟩, ⟨W₂, hW₂o, hW₂n, hW₂s, hW₂e⟩⟩ := h_core
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (fun i => (x i : ℂ)) ρ) :=
    hF_an.differentiableOn
  have hB_open : IsOpen (Metric.ball (fun i => (x i : ℂ)) ρ) := Metric.isOpen_ball
  have hB_conv : Convex ℝ (Metric.ball (fun i => (x i : ℂ)) ρ) := convex_ball _ _
  have hVm_conv : Convex ℝ ((fun v : Fin n → ℝ => -v) '' V_plus) := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
    exact ⟨a • v₁ + b • v₂, hV_plus_convex hv₁ hv₂ ha hb hab, by simp [add_comm]⟩
  have h_eq₁ : EqOn F f (Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus) := by
    have hS_open : IsOpen (Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus) :=
      hB_open.inter (isOpen_TubeDomain hV_plus_open)
    have hS_conv : Convex ℝ (Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus) :=
      hB_conv.inter (convex_TubeDomain hV_plus_convex)
    have hd : DifferentiableOn ℂ (F - f)
        (Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus) :=
      (hF_diff.mono Set.inter_subset_left).sub (h_holo_plus.mono Set.inter_subset_right)
    have h0 := eqOn_zero_of_convex_differentiableOn hS_open hS_conv hd hW₁o hW₁s hW₁n
      (fun z hz => by simp [hW₁e hz])
    intro z hz
    simpa [sub_eq_zero] using h0 hz
  have h_eq₂ : EqOn F f (Metric.ball (fun i => (x i : ℂ)) ρ ∩
      TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) := by
    have hS_open : IsOpen (Metric.ball (fun i => (x i : ℂ)) ρ ∩
        TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) :=
      hB_open.inter (isOpen_TubeDomain_minus V_plus hV_plus_open)
    have hS_conv : Convex ℝ (Metric.ball (fun i => (x i : ℂ)) ρ ∩
        TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) :=
      hB_conv.inter (convex_TubeDomain hVm_conv)
    have hd : DifferentiableOn ℂ (F - f) (Metric.ball (fun i => (x i : ℂ)) ρ ∩
        TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) :=
      (hF_diff.mono Set.inter_subset_left).sub (h_holo_minus.mono Set.inter_subset_right)
    have h0 := eqOn_zero_of_convex_differentiableOn hS_open hS_conv hd hW₂o hW₂s hW₂n
      (fun z hz => by simp [hW₂e hz])
    intro z hz
    simpa [sub_eq_zero] using h0 hz
  obtain ⟨w₀, hw₀⟩ := hW₁n
  let v₀ : Fin n → ℝ := fun i => (w₀ i).im
  have hv₀ : v₀ ∈ V_plus := (hW₁s hw₀).2
  have h_real : ∀ z ∈ Metric.ball (fun i => (x i : ℂ)) ρ,
      z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U → F z = f z := by
    intro z hzB hzW
    rcases hzW with (hzT | hzT) | ⟨hz_re, hz_im⟩
    · exact h_eq₁ ⟨hzB, hzT⟩
    · exact h_eq₂ ⟨hzB, hzT⟩
    · let zt : ℝ → (Fin n → ℂ) := fun t i => z i + (t : ℂ) * Complex.I * (v₀ i : ℂ)
      have hzt_cont : Continuous zt := by
        unfold zt
        fun_prop
      have hzt0 : zt 0 = z := by
        ext i
        simp [zt]
      have hzt_tend : Filter.Tendsto zt (nhdsWithin 0 (Set.Ioi 0)) (nhds z) :=
        (hzt_cont.tendsto' 0 z hzt0).mono_left nhdsWithin_le_nhds
      have h_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
        self_mem_nhdsWithin
      have h_inB : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          zt t ∈ Metric.ball (fun i => (x i : ℂ)) ρ :=
        hzt_tend.eventually (hB_open.mem_nhds hzB)
      have h_inT : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), zt t ∈ TubeDomain V_plus := by
        filter_upwards [h_pos] with t ht
        have hzi : ∀ i, (z i).im = 0 := fun i => congr_fun hz_im i
        have him : (fun i => (zt t i).im) = fun i => t * v₀ i := by
          ext i
          simp [zt, Complex.mul_im, hzi i]
        change (fun i => (zt t i).im) ∈ V_plus
        rw [him]
        exact hV_plus_cone v₀ hv₀ t ht
      have h_ev : (fun t => F (zt t)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun t => f (zt t)) := by
        filter_upwards [h_inB, h_inT] with t htB htT
        exact h_eq₁ ⟨htB, htT⟩
      have hF_t : Filter.Tendsto (fun t => F (zt t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F z)) :=
        (hF_an z hzB).continuousAt.tendsto.comp hzt_tend
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U :=
        Or.inr ⟨hz_re, hz_im⟩
      have hf_t : Filter.Tendsto (fun t => f (zt t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f z)) := by
        refine (h_cont z hz_wedge).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.mpr ⟨hzt_tend, ?_⟩
        filter_upwards [h_inT] with t htT
        exact Or.inl (Or.inl htT)
      exact tendsto_nhds_unique_of_eventuallyEq hF_t hf_t h_ev
  refine ⟨fun z => if z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U
    then f z else F z, ?_, ?_⟩
  · have h_ev_eq : F =ᶠ[nhds (fun i => (x i : ℂ))] (fun z =>
        if z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U then f z else F z) := by
      filter_upwards [hB_open.mem_nhds (Metric.mem_ball_self hρ)] with z hzB
      by_cases hzW : z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U
      · simp only [hzW, ↓reduceIte]
        exact h_real z hzB hzW
      · simp only [hzW, ↓reduceIte]
    exact (hF_an _ (Metric.mem_ball_self hρ)).congr h_ev_eq
  · intro z hz
    dsimp
    simp only [hz, ↓reduceIte]

lemma exists_linearIndependent_mem_open {n : ℕ} {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    (hne : V.Nonempty) :
    ∃ v : Fin n → (Fin n → ℝ), LinearIndependent ℝ v ∧ ∀ i, v i ∈ V := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  have h_basis : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Submodule.span ℝ V := by
    intro i
    have h1 : v₀ + Pi.single i (ε / 2) ∈ V := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have e : (Pi.single i (1 : ℝ) : Fin n → ℝ) =
        (ε / 2)⁻¹ • ((v₀ + Pi.single i (ε / 2)) - v₀) := by
      ext j
      by_cases h : j = i
      · subst h
        simp [hε.ne']
      · simp [h]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span hv₀))
  have h_span : Submodule.span ℝ V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa using h_basis i
  obtain ⟨b, hbV, hbspan, hbli⟩ := exists_linearIndependent ℝ V
  have hb_top : Submodule.span ℝ b = ⊤ := hbspan.trans h_span
  let B : Module.Basis b ℝ (Fin n → ℝ) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hb_top])
  have : Finite b := Module.Finite.finite_basis B
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have h := Module.finrank_eq_card_basis B
    simpa using h.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun i => (e i : Fin n → ℝ), hbli.comp e e.injective, fun i => hbV (e i).2⟩

noncomputable def cAffine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (w : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (x i : ℂ) + Matrix.mulVec (M.map (algebraMap ℝ ℂ)) w i

lemma cAffine_im {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin n → ℂ) :
    (fun i => (cAffine M x w i).im) = Matrix.mulVec M (fun j => (w j).im) := by
  ext i
  simp [cAffine, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

lemma cAffine_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin n → ℂ) :
    (fun i => (cAffine M x w i).re) = x + Matrix.mulVec M (fun j => (w j).re) := by
  ext i
  simp [cAffine, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]

lemma differentiable_cAffine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Differentiable ℂ (cAffine M x) := by
  unfold cAffine
  apply differentiable_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

noncomputable def matrixMulVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ∑ j, (A i j) • (ContinuousLinearMap.proj (R := ℂ) j)

lemma matrixMulVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    matrixMulVecCLM A z = Matrix.mulVec A z := by
  ext i
  simp [matrixMulVecCLM, Matrix.mulVec, dotProduct]

lemma exists_inverse_cAffine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M)
    (x : Fin n → ℝ) :
    ∃ Ψ : (Fin n → ℂ) → (Fin n → ℂ), Differentiable ℂ Ψ ∧ (∀ z, AnalyticAt ℂ Ψ z) ∧
      (∀ z, cAffine M x (Ψ z) = z) ∧ (∀ w, Ψ (cAffine M x w) = w) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 : M.map (algebraMap ℝ ℂ) * (M⁻¹).map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hdet,
      Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  have h2 : (M⁻¹).map (algebraMap ℝ ℂ) * M.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hdet,
      Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  let A := (M⁻¹).map (algebraMap ℝ ℂ)
  let xc : Fin n → ℂ := fun i => (x i : ℂ)
  refine ⟨fun z => Matrix.mulVec A (z - xc), ?_, ?_, ?_, ?_⟩
  · apply differentiable_pi.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  · intro z
    have heq : (fun w => Matrix.mulVec A (w - xc)) = fun w => (matrixMulVecCLM A) (w - xc) := by
      ext w
      simp [matrixMulVecCLM_apply]
    rw [heq]
    have h := ((matrixMulVecCLM A).analyticAt (z - xc)).comp_sub xc
    rwa [sub_add_cancel] at h
  · intro z
    ext i
    have heq : cAffine M x (Matrix.mulVec A (z - xc)) i =
        (xc i) + Matrix.mulVec ((M.map (algebraMap ℝ ℂ)) * A) (z - xc) i := by
      simp [cAffine, Matrix.mulVec_mulVec, xc]
    rw [heq, h1, Matrix.one_mulVec]
    simp [xc]
  · intro w
    ext i
    have heq : (cAffine M x w - xc) = Matrix.mulVec (M.map (algebraMap ℝ ℂ)) w := by
      ext j
      simp [cAffine, xc]
    change (A.mulVec (cAffine M x w - xc)) i = w i
    rw [heq]
    have hmul : A.mulVec ((M.map (algebraMap ℝ ℂ)).mulVec w) =
        (A * M.map (algebraMap ℝ ℂ)).mulVec w := by
      simp [Matrix.mulVec_mulVec]
    rw [hmul, h2, Matrix.one_mulVec]

lemma isUnit_of_linearIndependent_cols {n : ℕ} (v : Fin n → (Fin n → ℝ))
    (hv : LinearIndependent ℝ v) : IsUnit (Matrix.of fun i j => v j i) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  exact hv

lemma sum_pos_smul_mem_of_convex_cone {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)}
    (hconv : Convex ℝ V)
    (hcone : ∀ v ∈ V, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V)
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ j, v j ∈ V) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ∑ j, y j • v j ∈ V := by
  have hs : 0 < ∑ j, y j :=
    Finset.sum_pos (fun j _ => hy j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmem : ∑ j, (y j / ∑ k, y k) • v j ∈ V :=
    hconv.sum_mem (fun j _ => (div_pos (hy j) hs).le)
      (by rw [← Finset.sum_div, div_self hs.ne']) (fun j _ => hv j)
  have h := hcone _ hmem (∑ k, y k) hs
  convert h using 1
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  field_simp

lemma cAffine_mem_tube_plus {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)}
    (hconv : Convex ℝ V)
    (hcone : ∀ v ∈ V, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V)
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ j, v j ∈ V) (x : Fin n → ℝ) (w : Fin n → ℂ)
    (hw : ∀ j, 0 < (w j).im) :
    cAffine (Matrix.of fun i j => v j i) x w ∈ TubeDomain V := by
  change (fun i => (cAffine (Matrix.of fun i j => v j i) x w i).im) ∈ V
  rw [cAffine_im]
  have h : Matrix.mulVec (Matrix.of fun i j => v j i) (fun j => (w j).im) =
      ∑ j, (w j).im • v j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [h]
  exact sum_pos_smul_mem_of_convex_cone hn hconv hcone v hv _ hw

lemma cAffine_mem_tube_minus {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)}
    (hconv : Convex ℝ V)
    (hcone : ∀ v ∈ V, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V)
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ j, v j ∈ V) (x : Fin n → ℝ) (w : Fin n → ℂ)
    (hw : ∀ j, (w j).im < 0) :
    cAffine (Matrix.of fun i j => v j i) x w ∈
      TubeDomain ((fun u : Fin n → ℝ => -u) '' V) := by
  change (fun i => (cAffine (Matrix.of fun i j => v j i) x w i).im) ∈
    ((fun u : Fin n → ℝ => -u) '' V)
  rw [cAffine_im]
  have h : Matrix.mulVec (Matrix.of fun i j => v j i) (fun j => (w j).im) =
      -∑ j, (-(w j).im) • v j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Finset.sum_neg_distrib]
  rw [h]
  exact ⟨_, sum_pos_smul_mem_of_convex_cone hn hconv hcone v hv _ (fun j => neg_pos.mpr (hw j)),
    rfl⟩

def PosOrthant (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ j, 0 < y j}

def NegOrthant (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ j, y j < 0}

lemma isOpen_PosOrthant (n : ℕ) : IsOpen (PosOrthant n) := by
  have : PosOrthant n = ⋂ j, (fun y : Fin n → ℝ => y j) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext y; simp [PosOrthant]
  rw [this]
  exact isOpen_iInter_of_finite (fun j => isOpen_Ioi.preimage (continuous_apply j))

lemma isOpen_NegOrthant (n : ℕ) : IsOpen (NegOrthant n) := by
  have : NegOrthant n = ⋂ j, (fun y : Fin n → ℝ => y j) ⁻¹' Set.Iio (0 : ℝ) := by
    ext y; simp [NegOrthant]
  rw [this]
  exact isOpen_iInter_of_finite (fun j => isOpen_Iio.preimage (continuous_apply j))

def OrthantEOWCore (n : ℕ) (g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : (Fin n → ℂ) → ℂ,
    AnalyticOnNhd ℂ G (Metric.ball 0 ρ) ∧
    (∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧
      W ⊆ Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n) ∧ EqOn G g W) ∧
    (∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧
      W ⊆ Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n) ∧ EqOn G g W)

lemma convex_PosOrthant (n : ℕ) : Convex ℝ (PosOrthant n) := by
  intro x hx y hy a b ha hb _hab j
  dsimp [PosOrthant] at hx hy ⊢
  change 0 < a * x j + b * y j
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    nlinarith [hy j]
  · have : 0 ≤ b * y j := mul_nonneg hb (hy j).le
    have : 0 < a * x j := mul_pos ha_pos (hx j)
    linarith

lemma convex_NegOrthant (n : ℕ) : Convex ℝ (NegOrthant n) := by
  intro x hx y hy a b ha hb _hab j
  dsimp [NegOrthant] at hx hy ⊢
  change a * x j + b * y j < 0
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    nlinarith [hy j]
  · have : b * y j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy j).le
    have : a * x j < 0 := mul_neg_of_pos_of_neg ha_pos (hx j)
    linarith

lemma orthantEOWCore_eqOn_plus {n : ℕ} (g : (Fin n → ℂ) → ℂ)
    (hg_diff : DifferentiableOn ℂ g (TubeDomain (PosOrthant n)))
    {ρ : ℝ} (_hρ : 0 < ρ) {G : (Fin n → ℂ) → ℂ}
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 ρ))
    {W : Set (Fin n → ℂ)} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n))
    (hW_eq : EqOn G g W) :
    EqOn G g (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) := by
  have hS_open : IsOpen (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) :=
    Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant n))
  have hS_conv : Convex ℝ (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) :=
    (convex_ball 0 ρ).inter (convex_TubeDomain (convex_PosOrthant n))
  have hd : DifferentiableOn ℂ (G - g) (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) :=
    (hG_an.differentiableOn.mono Set.inter_subset_left).sub
      (hg_diff.mono Set.inter_subset_right)
  have h0 := eqOn_zero_of_convex_differentiableOn hS_open hS_conv hd hW_open hW_sub hW_ne
    (fun z hz => by simp [hW_eq hz])
  intro z hz
  simpa [sub_eq_zero] using h0 hz

lemma orthantEOWCore_eqOn_minus {n : ℕ} (g : (Fin n → ℂ) → ℂ)
    (hg_diff : DifferentiableOn ℂ g (TubeDomain (NegOrthant n)))
    {ρ : ℝ} (_hρ : 0 < ρ) {G : (Fin n → ℂ) → ℂ}
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 ρ))
    {W : Set (Fin n → ℂ)} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n))
    (hW_eq : EqOn G g W) :
    EqOn G g (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) := by
  have hS_open : IsOpen (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) :=
    Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_NegOrthant n))
  have hS_conv : Convex ℝ (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) :=
    (convex_ball 0 ρ).inter (convex_TubeDomain (convex_NegOrthant n))
  have hd : DifferentiableOn ℂ (G - g) (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) :=
    (hG_an.differentiableOn.mono Set.inter_subset_left).sub
      (hg_diff.mono Set.inter_subset_right)
  have h0 := eqOn_zero_of_convex_differentiableOn hS_open hS_conv hd hW_open hW_sub hW_ne
    (fun z hz => by simp [hW_eq hz])
  intro z hz
  simpa [sub_eq_zero] using h0 hz

lemma eow_local_core_of_orthant {n : ℕ} (hn : 0 < n) (V_plus : Set (Fin n → ℝ))
    (_hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (f : (Fin n → ℂ) → ℂ)
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ)
    (v : Fin n → (Fin n → ℝ)) (hli : LinearIndependent ℝ v) (hv : ∀ j, v j ∈ V_plus)
    (h_core : OrthantEOWCore n (f ∘ cAffine (Matrix.of fun i j => v j i) x)) :
    LocalEOWCore V_plus f x := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  have hM_unit : IsUnit M := isUnit_of_linearIndependent_cols v hli
  obtain ⟨Ψ, hΨ_diff, hΨ_an, hcAffine_inv, hΨ_inv⟩ := exists_inverse_cAffine M hM_unit x
  rcases h_core with ⟨ρ, hρ_pos, G, hG_an,
    ⟨W₁, hW₁o, hW₁n, hW₁s, hW₁e⟩, ⟨W₂, hW₂o, hW₂n, hW₂s, hW₂e⟩⟩
  have hΨ_cont : Continuous Ψ := hΨ_diff.continuous
  have hcAffine_0 : cAffine M x 0 = fun i => (x i : ℂ) := by
    ext i; simp [cAffine]
  have hΨ_xc : Ψ (fun i => (x i : ℂ)) = 0 := by
    rw [← hcAffine_0, hΨ_inv 0]
  have h_open_pre : IsOpen (Ψ ⁻¹' (Metric.ball 0 ρ)) := Metric.isOpen_ball.preimage hΨ_cont
  have h_xc_in : (fun i => (x i : ℂ)) ∈ Ψ ⁻¹' (Metric.ball 0 ρ) := by
    simp [hΨ_xc, Metric.mem_ball_self hρ_pos]
  rcases Metric.isOpen_iff.mp h_open_pre _ h_xc_in with ⟨r, hr_pos, hr_sub⟩
  let F : (Fin n → ℂ) → ℂ := G ∘ Ψ
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (fun i => (x i : ℂ)) r) := by
    intro z hz
    have hz_in : Ψ z ∈ Metric.ball 0 ρ := hr_sub hz
    exact (hG_an (Ψ z) hz_in).comp (hΨ_an z)
  have hg_diff_plus : DifferentiableOn ℂ (f ∘ cAffine M x) (TubeDomain (PosOrthant n)) :=
    h_holo_plus.comp (differentiable_cAffine M x).differentiableOn
      (fun w hw => cAffine_mem_tube_plus hn hV_plus_convex hV_plus_cone v hv x w hw)
  have h_eq₁ := orthantEOWCore_eqOn_plus (f ∘ cAffine M x)
    hg_diff_plus hρ_pos hG_an hW₁o hW₁n hW₁s hW₁e
  have hg_diff_minus : DifferentiableOn ℂ (f ∘ cAffine M x) (TubeDomain (NegOrthant n)) :=
    h_holo_minus.comp (differentiable_cAffine M x).differentiableOn
      (fun w hw => cAffine_mem_tube_minus hn hV_plus_convex hV_plus_cone v hv x w hw)
  have h_eq₂ := orthantEOWCore_eqOn_minus (f ∘ cAffine M x)
    hg_diff_minus hρ_pos hG_an hW₂o hW₂n hW₂s hW₂e
  refine ⟨r, hr_pos, F, hF_an, ?_, ?_⟩
  · let W₁' : Set (Fin n → ℂ) :=
      Ψ ⁻¹' (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) ∩ Metric.ball (fun i => (x i : ℂ)) r
    have hW₁'_open : IsOpen W₁' :=
      (Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant n))).preimage
        hΨ_cont |>.inter Metric.isOpen_ball
    have hW₁'_sub : W₁' ⊆ Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain V_plus := by
      rintro z ⟨⟨_hz_ball_ρ, hz_tube_orth⟩, hz_ball_r⟩
      refine ⟨hz_ball_r, ?_⟩
      have h := cAffine_mem_tube_plus hn hV_plus_convex hV_plus_cone v hv x (Ψ z) hz_tube_orth
      rwa [hcAffine_inv z] at h
    have hW₁'_eq : EqOn F f W₁' := by
      rintro z ⟨hz_orth, _⟩
      dsimp [F]
      have h1 := h_eq₁ hz_orth
      dsimp [Function.comp] at h1
      rw [h1, hcAffine_inv z]
    have h_cAff_cont : Continuous (cAffine M x) := (differentiable_cAffine M x).continuous
    have h_tend : Filter.Tendsto (cAffine M x) (nhds 0) (nhds (fun i => (x i : ℂ))) := by
      rw [← hcAffine_0]
      exact h_cAff_cont.continuousAt
    have h_ball_nhd : Metric.ball (fun i => (x i : ℂ)) r ∈ nhds (fun i => (x i : ℂ)) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)
    have h_pre_nhd : Metric.ball 0 ρ ∈ nhds (0 : Fin n → ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)
    let curve : ℝ → (Fin n → ℂ) := fun t => fun _ => (t : ℂ) * Complex.I
    have hcurve_cont : Continuous curve := by
      unfold curve; fun_prop
    have hcurve_0 : curve 0 = 0 := by ext i; simp [curve]
    have h_ev_ball_ρ : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), curve t ∈ Metric.ball 0 ρ := by
      have htend : Filter.Tendsto curve (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        rw [← hcurve_0]
        exact hcurve_cont.continuousAt.mono_left nhdsWithin_le_nhds
      exact htend h_pre_nhd
    have h_ev_ball_r : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        cAffine M x (curve t) ∈ Metric.ball (fun i => (x i : ℂ)) r := by
      have htend : Filter.Tendsto (cAffine M x ∘ curve) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (fun i => (x i : ℂ))) := by
        refine h_tend.comp ?_
        rw [← hcurve_0]
        exact hcurve_cont.continuousAt.mono_left nhdsWithin_le_nhds
      exact htend h_ball_nhd
    have h_ev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ⟨ht_bρ, ht_br⟩, ht_pos⟩ := (h_ev_ball_ρ.and h_ev_ball_r).and h_ev_pos |>.exists
    have hw₀_pos : ∀ j, 0 < (curve t j).im := by
      intro j
      dsimp [curve]
      simp [Complex.mul_im, ht_pos]
    have hz₀_in : cAffine M x (curve t) ∈ W₁' := by
      refine ⟨?_, ht_br⟩
      rw [Set.mem_preimage, hΨ_inv (curve t)]
      exact ⟨ht_bρ, hw₀_pos⟩
    exact ⟨W₁', hW₁'_open, ⟨cAffine M x (curve t), hz₀_in⟩, hW₁'_sub, hW₁'_eq⟩
  · let W₂' : Set (Fin n → ℂ) :=
      Ψ ⁻¹' (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) ∩ Metric.ball (fun i => (x i : ℂ)) r
    have hW₂'_open : IsOpen W₂' :=
      (Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_NegOrthant n))).preimage
        hΨ_cont |>.inter Metric.isOpen_ball
    have hW₂'_sub : W₂' ⊆
        Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain ((fun v => -v) '' V_plus) := by
      rintro z ⟨⟨_hz_ball_ρ, hz_tube_orth⟩, hz_ball_r⟩
      refine ⟨hz_ball_r, ?_⟩
      have h := cAffine_mem_tube_minus hn hV_plus_convex hV_plus_cone v hv x (Ψ z) hz_tube_orth
      rwa [hcAffine_inv z] at h
    have hW₂'_eq : EqOn F f W₂' := by
      rintro z ⟨hz_orth, _⟩
      dsimp [F]
      have h1 := h_eq₂ hz_orth
      dsimp [Function.comp] at h1
      rw [h1, hcAffine_inv z]
    have h_cAff_cont : Continuous (cAffine M x) := (differentiable_cAffine M x).continuous
    have h_tend : Filter.Tendsto (cAffine M x) (nhds 0) (nhds (fun i => (x i : ℂ))) := by
      rw [← hcAffine_0]
      exact h_cAff_cont.continuousAt
    have h_ball_nhd : Metric.ball (fun i => (x i : ℂ)) r ∈ nhds (fun i => (x i : ℂ)) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)
    have h_pre_nhd : Metric.ball 0 ρ ∈ nhds (0 : Fin n → ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)
    let curve : ℝ → (Fin n → ℂ) := fun t => fun _ => - ((t : ℂ) * Complex.I)
    have hcurve_cont : Continuous curve := by
      unfold curve; fun_prop
    have hcurve_0 : curve 0 = 0 := by ext i; simp [curve]
    have h_ev_ball_ρ : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), curve t ∈ Metric.ball 0 ρ := by
      have htend : Filter.Tendsto curve (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        rw [← hcurve_0]
        exact hcurve_cont.continuousAt.mono_left nhdsWithin_le_nhds
      exact htend h_pre_nhd
    have h_ev_ball_r : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        cAffine M x (curve t) ∈ Metric.ball (fun i => (x i : ℂ)) r := by
      have htend : Filter.Tendsto (cAffine M x ∘ curve) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (fun i => (x i : ℂ))) := by
        refine h_tend.comp ?_
        rw [← hcurve_0]
        exact hcurve_cont.continuousAt.mono_left nhdsWithin_le_nhds
      exact htend h_ball_nhd
    have h_ev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ⟨ht_bρ, ht_br⟩, ht_pos⟩ := (h_ev_ball_ρ.and h_ev_ball_r).and h_ev_pos |>.exists
    have hw₀_neg : ∀ j, (curve t j).im < 0 := by
      intro j
      dsimp [curve]
      simp [Complex.mul_im, ht_pos]
    have hz₀_in : cAffine M x (curve t) ∈ W₂' := by
      refine ⟨?_, ht_br⟩
      rw [Set.mem_preimage, hΨ_inv (curve t)]
      exact ⟨ht_bρ, hw₀_neg⟩
    exact ⟨W₂', hW₂'_open, ⟨cAffine M x (curve t), hz₀_in⟩, hW₂'_sub, hW₂'_eq⟩

lemma div_add_one_mul_lt {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) :
    ((r / 2) / (v + 1)) * v < r := by
  have hv1 : 0 < v + 1 := by linarith
  have h1 : v / (v + 1) < 1 := (div_lt_one hv1).mpr (lt_add_one v)
  have h2 : ((r / 2) / (v + 1)) * v = (r / 2) * (v / (v + 1)) := by ring
  rw [h2]
  calc (r / 2) * (v / (v + 1))
    _ < (r / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hr)
    _ = r / 2 := mul_one _
    _ < r := half_lt_self hr

lemma eow_local_core_0d (V_plus _U : Set (Fin 0 → ℝ))
    (hV_plus_ne : V_plus.Nonempty)
    (f : (Fin 0 → ℂ) → ℂ)
    (x : Fin 0 → ℝ) :
    LocalEOWCore V_plus f x := by
  refine ⟨1, by positivity, f, ?_, ?_, ?_⟩
  · have heq : f = fun _ => f (fun _ => 0) := by
      ext y; congr; ext i; exact Fin.elim0 i
    rw [heq]
    intro z _hz
    exact analyticAt_const
  · refine ⟨Metric.ball (fun i => (x i : ℂ)) 1, Metric.isOpen_ball,
      Metric.nonempty_ball.mpr (by positivity), ?_, fun z _ => rfl⟩
    intro z hz
    refine ⟨hz, ?_⟩
    change (fun i => (z i).im) ∈ V_plus
    obtain ⟨v0, hv0⟩ := hV_plus_ne
    have hv0_eq : v0 = (fun i => (z i).im) := by ext i; exact Fin.elim0 i
    rw [← hv0_eq]
    exact hv0
  · refine ⟨Metric.ball (fun i => (x i : ℂ)) 1, Metric.isOpen_ball,
      Metric.nonempty_ball.mpr (by positivity), ?_, fun z _ => rfl⟩
    intro z hz
    refine ⟨hz, ?_⟩
    obtain ⟨v0, hv0⟩ := hV_plus_ne
    refine ⟨v0, hv0, ?_⟩
    ext i
    exact Fin.elim0 i

lemma eow_local_core_1d (V_plus U : Set (Fin 1 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin 1 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 1 → ℝ => -v) '' V_plus)))
    (x : Fin 1 → ℝ) (hx_U : x ∈ U) :
    LocalEOWCore V_plus f x := by
  rcases Metric.isOpen_iff.mp hU_open x hx_U with ⟨r_U, hr_U_pos, hr_U_sub⟩
  rcases exists_local_analytic_extension_cauchy_1d V_plus U hV_plus_open hV_plus_cone
    hV_plus_ne hU_open f h_cont h_holo_plus h_holo_minus x hx_U r_U hr_U_pos hr_U_sub with
    ⟨F_1, hF_ana, hF_eq⟩
  rcases analyticOnNhd_ball_of_analyticAt hF_ana with ⟨ρ, hρ_pos, hF_nhd⟩
  let r := min ρ r_U
  have hr_pos : 0 < r := lt_min hρ_pos hr_U_pos
  refine ⟨r, hr_pos, F_1, hF_nhd.mono (Metric.ball_subset_ball (min_le_left _ _)), ?_, ?_⟩
  · let W₁ := Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain V_plus
    have hW₁_open : IsOpen W₁ := Metric.isOpen_ball.inter (isOpen_TubeDomain hV_plus_open)
    obtain ⟨v, hv, _⟩ := exists_ne_zero_of_open_cone_1d V_plus hV_plus_open hV_plus_cone hV_plus_ne
    have h_norm_v : 0 < ‖v 0‖ + 1 := by positivity
    let t := (r / 2) / (‖v 0‖ + 1)
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) h_norm_v
    let z : Fin 1 → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Complex.I * (v i : ℂ)
    have hz_im : (fun i => (z i).im) = fun i => t * v i := by
      ext i; simp [z, Complex.mul_im]
    have hz_tube : z ∈ TubeDomain V_plus := by
      change (fun i => (z i).im) ∈ V_plus
      rw [hz_im]
      exact hV_plus_cone v hv t ht_pos
    have hz_ball : z ∈ Metric.ball (fun i => (x i : ℂ)) r := by
      rw [Metric.mem_ball]
      apply (dist_pi_lt_iff hr_pos).mpr
      intro i
      fin_cases i
      dsimp [z]
      rw [dist_eq_norm]
      have heq : (x 0 : ℂ) + (t : ℂ) * Complex.I * (v 0 : ℂ) - (x 0 : ℂ) =
          (t : ℂ) * Complex.I * (v 0 : ℂ) := by ring
      rw [heq, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Complex.norm_real]
      exact div_add_one_mul_lt hr_pos (norm_nonneg _)
    have hW₁_ne : W₁.Nonempty := ⟨z, hz_ball, hz_tube⟩
    refine ⟨W₁, hW₁_open, hW₁_ne, subset_rfl, ?_⟩
    intro w hw
    have hw_ball_rU : w ∈ Metric.ball (fun i => (x i : ℂ)) r_U :=
      (Metric.ball_subset_ball (min_le_right ρ r_U)) hw.1
    have hw_wedge : w ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U :=
      Or.inl (Or.inl hw.2)
    exact hF_eq ⟨hw_ball_rU, hw_wedge⟩
  · let W₂ := Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain ((fun v => -v) '' V_plus)
    have hW₂_open : IsOpen W₂ :=
      Metric.isOpen_ball.inter (isOpen_TubeDomain_minus V_plus hV_plus_open)
    obtain ⟨v, hv, _⟩ := exists_ne_zero_of_open_cone_1d V_plus hV_plus_open hV_plus_cone hV_plus_ne
    have h_norm_v : 0 < ‖v 0‖ + 1 := by positivity
    let t := (r / 2) / (‖v 0‖ + 1)
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) h_norm_v
    let z : Fin 1 → ℂ := fun i => (x i : ℂ) - (t : ℂ) * Complex.I * (v i : ℂ)
    have hz_im : (fun i => (z i).im) = fun i => - (t * v i) := by
      ext i; simp [z, Complex.sub_im, Complex.mul_im]
    have hz_tube : z ∈ TubeDomain ((fun v => -v) '' V_plus) := by
      change (fun i => (z i).im) ∈ ((fun v => -v) '' V_plus)
      rw [hz_im]
      refine ⟨fun i => t * v i, hV_plus_cone v hv t ht_pos, ?_⟩
      ext i; simp
    have hz_ball : z ∈ Metric.ball (fun i => (x i : ℂ)) r := by
      rw [Metric.mem_ball]
      apply (dist_pi_lt_iff hr_pos).mpr
      intro i
      fin_cases i
      dsimp [z]
      rw [dist_eq_norm]
      have heq : (x 0 : ℂ) - (t : ℂ) * Complex.I * (v 0 : ℂ) - (x 0 : ℂ) =
          - ((t : ℂ) * Complex.I * (v 0 : ℂ)) := by ring
      rw [heq, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Complex.norm_real]
      exact div_add_one_mul_lt hr_pos (norm_nonneg _)
    have hW₂_ne : W₂.Nonempty := ⟨z, hz_ball, hz_tube⟩
    refine ⟨W₂, hW₂_open, hW₂_ne, subset_rfl, ?_⟩
    intro w hw
    have hw_ball_rU : w ∈ Metric.ball (fun i => (x i : ℂ)) r_U :=
      (Metric.ball_subset_ball (min_le_right ρ r_U)) hw.1
    have hw_wedge : w ∈ WedgeDomain V_plus ((fun v => -v) '' V_plus) U :=
      Or.inl (Or.inr hw.2)
    exact hF_eq ⟨hw_ball_rU, hw_wedge⟩

lemma orthant_eow_core_1d
    (V_plus U : Set (Fin 1 → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin 1 → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin 1 → ℝ => -v) '' V_plus)))
    (x : Fin 1 → ℝ) (hx_U : x ∈ U)
    (v : Fin 1 → (Fin 1 → ℝ)) (_hli : LinearIndependent ℝ v) (hv : ∀ j, v j ∈ V_plus) :
    OrthantEOWCore 1 (f ∘ cAffine (Matrix.of fun i j => v j i) x) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j => v j i
  have h_slice := slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U (v 0) (hv 0)
  rcases Metric.mem_nhds_iff.mp h_slice.eventually_analyticAt with ⟨ρ, hρ_pos, hg_an⟩
  let G : (Fin 1 → ℂ) → ℂ := fun w => slice_fun f (fun i => (x i : ℂ)) (v 0) (w 0)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 ρ) := by
    intro w hw
    have hw0 : w 0 ∈ Metric.ball 0 ρ := by
      rw [Metric.mem_ball] at hw ⊢
      have hle := dist_le_pi_dist w 0 0
      exact lt_of_le_of_lt hle hw
    let P : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
    have hP : AnalyticAt ℂ P w := P.analyticAt w
    exact AnalyticAt.comp (f := P) (hg_an hw0) hP
  refine ⟨ρ, hρ_pos, G, hG_an, ?_, ?_⟩
  · let W₁ := Metric.ball (0 : Fin 1 → ℂ) ρ ∩ TubeDomain (PosOrthant 1)
    have hW₁_open : IsOpen W₁ := Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant 1))
    have hW₁_ne : W₁.Nonempty := by
      let z : Fin 1 → ℂ := fun _ => ((ρ / 2 : ℝ) : ℂ) * Complex.I
      refine ⟨z, ?_⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball]
        apply (dist_pi_lt_iff hρ_pos).mpr
        intro i; fin_cases i
        dsimp [z]
        rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hρ_pos).le]
        exact half_lt_self hρ_pos
      · intro i; fin_cases i
        dsimp [z]
        simp [Complex.mul_im, half_pos hρ_pos]
    refine ⟨W₁, hW₁_open, hW₁_ne, subset_rfl, ?_⟩
    intro w _hw
    dsimp [G, Function.comp, slice_fun]
    congr 1
    ext i; fin_cases i
    simp [cAffine, Matrix.mulVec, dotProduct]
    ring
  · let W₂ := Metric.ball (0 : Fin 1 → ℂ) ρ ∩ TubeDomain (NegOrthant 1)
    have hW₂_open : IsOpen W₂ := Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_NegOrthant 1))
    have hW₂_ne : W₂.Nonempty := by
      let z : Fin 1 → ℂ := fun _ => - (((ρ / 2 : ℝ) : ℂ) * Complex.I)
      refine ⟨z, ?_⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball]
        apply (dist_pi_lt_iff hρ_pos).mpr
        intro i; fin_cases i
        dsimp [z]
        rw [dist_zero_right, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hρ_pos).le]
        exact half_lt_self hρ_pos
      · intro i; fin_cases i
        dsimp [z]
        simp [Complex.mul_im, half_pos hρ_pos]
    refine ⟨W₂, hW₂_open, hW₂_ne, subset_rfl, ?_⟩
    intro w _hw
    dsimp [G, Function.comp, slice_fun]
    congr 1
    ext i; fin_cases i
    simp [cAffine, Matrix.mulVec, dotProduct]
    ring

lemma eow_orthant_core {n : ℕ} (hn : n = 1)
    (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U)
    (v : Fin n → (Fin n → ℝ)) (hli : LinearIndependent ℝ v) (hv : ∀ j, v j ∈ V_plus) :
    OrthantEOWCore n (f ∘ cAffine (Matrix.of fun i j => v j i) x) := by
  subst hn
  exact orthant_eow_core_1d V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x hx_U v hli hv

lemma eow_local_core {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (_hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U) :
    LocalEOWCore V_plus f x := by
  by_cases h0 : n = 0
  · subst h0
    exact eow_local_core_0d V_plus U hV_plus_ne f x
  · have h1 : n = 1 := by omega
    subst h1
    exact eow_local_core_1d V_plus U hV_plus_open hV_plus_cone hV_plus_ne hU_open f
      h_cont h_holo_plus h_holo_minus x hx_U

lemma exists_local_analytic_extension_cauchy {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (_hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U) (r : ℝ) (hr : 0 < r)
    (h_ball_U : Metric.ball x r ⊆ U) :
    ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ F_x (fun i => (x i : ℂ)) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  by_cases h_dim0 : n = 0
  · subst h_dim0
    use f
    refine ⟨?_, fun z _ => rfl⟩
    have heq : f = fun _ => f (fun _ => 0) := by
      ext y; congr; ext i; exact Fin.elim0 i
    rw [heq]
    exact analyticAt_const
  · have h_dim1 : n = 1 := by omega
    subst h_dim1
    exact exists_local_analytic_extension_cauchy_1d V_plus U hV_plus_open hV_plus_cone
      hV_plus_ne hU_open f h_cont h_holo_plus h_holo_minus x hx_U r hr h_ball_U

lemma eow_local_analytic_at {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U) :
    ∃ (F_x : (Fin n → ℂ) → ℂ) (r : ℝ), 0 < r ∧
      AnalyticAt ℂ F_x (fun i => (x i : ℂ)) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  rcases Metric.isOpen_iff.mp hU_open x hx_U with ⟨r_U, hr_U_pos, hr_U_sub⟩
  have ⟨v, hv⟩ := hV_plus_ne
  by_cases h_dim : n = 0
  · subst h_dim
    use f, 1
    refine ⟨by positivity, ?_, ?_⟩
    · have heq : f = fun _ => f (fun _ => 0) := by
        ext y
        congr
        ext i
        exact Fin.elim0 i
      rw [heq]
      exact analyticAt_const
    · intro z _
      rfl
  · have h_slice := slice_analytic_at_zero V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
      h_holo_plus h_holo_minus x hx_U v hv
    have h_open : IsOpen {w | AnalyticAt ℂ (slice_fun f (fun i => (x i : ℂ)) v) w} :=
      isOpen_analyticAt ℂ (slice_fun f (fun i => (x i : ℂ)) v)
    rcases Metric.isOpen_iff.mp h_open 0 h_slice with ⟨ρ, hρ_pos, hρ_sub⟩
    let r := min (r_U / 2) (ρ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr_U_pos) (half_pos hρ_pos)
    have h_ball_U : Metric.ball x r ⊆ U := by
      intro y hy
      have h1 : dist y x < r_U := lt_of_lt_of_le (Metric.mem_ball.mp hy)
        ((min_le_left (r_U / 2) (ρ / 2)).trans (half_le_self hr_U_pos.le))
      exact hr_U_sub (Metric.mem_ball.mpr h1)
    have h_exists_loc := exists_local_analytic_extension_cauchy hn_le V_plus U hV_plus_open
      hV_plus_convex hV_plus_cone hV_plus_ne hU_open f h_cont h_holo_plus h_holo_minus x hx_U r
      hr_pos h_ball_U
    rcases h_exists_loc with ⟨F_x, hF_ana, hF_eq⟩
    exact ⟨F_x, r, hr_pos, hF_ana, hF_eq⟩

lemma eow_local_exists {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U) :
    ∃ r_x > 0, Metric.ball x r_x ⊆ U ∧ ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F_x (Metric.ball (fun i => (x i : ℂ)) r_x) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r_x ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  rcases eow_local_analytic_at hn_le V_plus U hV_plus_open hV_plus_convex hV_plus_cone hV_plus_ne
    hU_open f h_cont h_holo_plus h_holo_minus x hx_U with ⟨F_x, r_eq, hr_eq_pos, hF_ana, hF_eq⟩
  rcases exists_ball_subset_and_analyticOnNhd hU_open hx_U hF_ana with
    ⟨r_ball, hr_ball_pos, h_sub, h_ana_nhd⟩
  let r_x := min r_eq r_ball
  have hr_x_pos : 0 < r_x := lt_min hr_eq_pos hr_ball_pos
  refine ⟨r_x, hr_x_pos, (Metric.ball_subset_ball (min_le_right r_eq r_ball)).trans h_sub,
    F_x, ?_, ?_⟩
  · exact h_ana_nhd.mono (Metric.ball_subset_ball (min_le_right r_eq r_ball))
  · have h_ball_sub : Metric.ball (fun i => (x i : ℂ)) r_x ⊆
        Metric.ball (fun i => (x i : ℂ)) r_eq :=
      Metric.ball_subset_ball (min_le_left r_eq r_ball)
    exact hF_eq.mono (inter_subset_inter_left _ h_ball_sub)

lemma eow_nd_local_extension {n : ℕ} (hn_le : n ≤ 1) (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus))) :
    ∃ (r : (Fin n → ℝ) → ℝ) (_hr : ∀ x ∈ U, 0 < r x) (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x))) ∧
      (∀ x ∈ U, EqOn (F_loc x) f (Metric.ball (fun i => (x i : ℂ)) (r x) ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U)) ∧
      (∀ (x y : U), EqOn (F_loc x.1) (F_loc y.1)
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
          Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) := by
  have h_exists : ∀ x ∈ U, ∃ r_x > 0, Metric.ball x r_x ⊆ U ∧ ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F_x (Metric.ball (fun i => (x i : ℂ)) r_x) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r_x ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
    intro x hx
    exact eow_local_exists hn_le V_plus U hV_plus_open hV_plus_convex hV_plus_cone hV_plus_ne
      hU_open f h_cont h_holo_plus h_holo_minus x hx
  exact local_extension_assembly V_plus U f h_exists (eow_local_compat V_plus U f)

lemma differentiableOn_iUnion_of_locally_differentiable {ι : Type*} (s : ι → Set (Fin n → ℂ))
    (hs : ∀ i, IsOpen (s i)) (F_i : ι → (Fin n → ℂ) → ℂ)
    (h_diff : ∀ i, DifferentiableOn ℂ (F_i i) (s i))
    (h_compat : ∀ i j, EqOn (F_i i) (F_i j) (s i ∩ s j)) :
    ∃ F : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ F (⋃ i, s i) ∧
      ∀ i, EqOn F (F_i i) (s i) := by
  classical
  let F : (Fin n → ℂ) → ℂ := fun z =>
    if h : ∃ i, z ∈ s i then F_i (Classical.choose h) z else 0
  have hF_eq : ∀ i, EqOn F (F_i i) (s i) := by
    intro i z hz
    have h : ∃ j, z ∈ s j := ⟨i, hz⟩
    simp only [F, h, ↓reduceDIte]
    let j := Classical.choose h
    have hj : z ∈ s j := Classical.choose_spec h
    have hz_inter : z ∈ s j ∩ s i := ⟨hj, hz⟩
    exact h_compat j i hz_inter
  refine ⟨F, ?_, hF_eq⟩
  intro z hz
  simp only [mem_iUnion] at hz
  rcases hz with ⟨i, hi⟩
  have h_nhds : s i ∈ nhds z := (hs i).mem_nhds hi
  rw [← differentiableWithinAt_inter h_nhds]
  have h_sub : (⋃ j, s j) ∩ s i = s i := inter_eq_right.mpr (subset_iUnion s i)
  rw [h_sub]
  have h_diff_i : DifferentiableWithinAt ℂ (F_i i) (s i) z := h_diff i z hi
  exact DifferentiableWithinAt.congr h_diff_i (fun w hw => hF_eq i hw) (hF_eq i hi)

inductive WedgeCoverIdx (U : Set (Fin n → ℝ))
  | plus : WedgeCoverIdx U
  | minus : WedgeCoverIdx U
  | loc (x : U) : WedgeCoverIdx U

noncomputable def coverSet (V_plus : Set (Fin n → ℝ)) (U : Set (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) : WedgeCoverIdx U → Set (Fin n → ℂ)
  | .plus => TubeDomain V_plus
  | .minus => TubeDomain ((fun v => -v) '' V_plus)
  | .loc ⟨x, _hx⟩ => Metric.ball (fun i => (x i : ℂ)) (r x)

def coverFun (U : Set (Fin n → ℝ)) (f : (Fin n → ℂ) → ℂ)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ) :
    WedgeCoverIdx U → (Fin n → ℂ) → ℂ
  | .plus => f
  | .minus => f
  | .loc ⟨x, _hx⟩ => F_loc x

lemma iUnion_coverSet (V_plus : Set (Fin n → ℝ)) (U : Set (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) :
    (⋃ i, coverSet V_plus U r i) =
    TubeDomain V_plus ∪ TubeDomain ((fun v => -v) '' V_plus) ∪
      ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x) := by
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | plus => left; left; exact hi
    | minus => left; right; exact hi
    | loc x => right; exact ⟨x.1, x.2, hi⟩
  · rintro ((h | h) | ⟨x, hx, h⟩)
    · exact ⟨.plus, h⟩
    · exact ⟨.minus, h⟩
    · exact ⟨.loc ⟨x, hx⟩, h⟩


end QFT
