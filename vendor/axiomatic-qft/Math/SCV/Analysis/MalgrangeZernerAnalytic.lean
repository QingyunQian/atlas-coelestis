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
import Math.SCV.Analysis.MalgrangeZernerParam

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

lemma mzFEps_bounded_cauchy {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
      (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α}) :
    ∀ (k : ℕ) {B γ : ℝ}, 0 < B → 0 < γ →
      ∃ ε₀ > 0, ∀ ε₁ ∈ Set.Ioo 0 ε₀, ∀ ε₂ ∈ Set.Ioo 0 ε₀,
        ∀ (A : Finset (Fin (n + 1))), A.card ≤ k →
          ∀ z ∈ OctaSubTube (n + 1) α A, ‖z‖ ≤ B →
            ‖mzFEps f₀ ε₁ z - mzFEps f₀ ε₂ z‖ ≤ γ := by
  intro k B γ hB hγ
  obtain ⟨ε₀, hε₀, hbd⟩ := mzFEps_bounded_cauchy_uniform hα hM k hB hγ
  exact ⟨ε₀, hε₀, hbd hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br⟩

theorem malgrange_zerner_flat_tube (N : ℕ) {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (f₀ : (Fin N → ℝ) → ℂ) (f_br : Fin N → (Fin N → ℂ) → ℂ)
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x : Fin N → ℝ, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin N) (x : Fin N → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin N, ContinuousOn (f_br m) (FlatStrip N α m))
    (h_bdd_br : ∀ (m : Fin N), ∀ z ∈ FlatStrip N α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin N) (x : Fin N → ℝ),
      DifferentiableOn ℂ (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w))
        { w : ℂ | |w.im| < α }) :
    ∃ F : (Fin N → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain (Octahedron N α)) ∧
      (∀ z ∈ TubeDomain (Octahedron N α), ‖F z‖ ≤ M) ∧
      (∀ x : Fin N → ℝ, F (fun j => (x j : ℂ)) = f₀ x) ∧
      (∀ (m : Fin N), ∀ z ∈ FlatStrip N α m, F z = f_br m z) := by
  cases N with
  | zero =>
    refine ⟨fun _ => f₀ 0, differentiableOn_const _, fun _ _ => hf₀_bdd 0, fun x => ?_,
      fun m => Fin.elim0 m⟩
    dsimp only
    congr 1
    ext i
    exact Fin.elim0 i
  | succ n =>
    let F : (Fin (n + 1) → ℂ) → ℂ :=
      fun z => limUnder (𝓝[>] (0 : ℝ)) (fun ε => mzFEps f₀ ε z)
    have hU_open : IsOpen (TubeDomain (Octahedron (n + 1) α)) :=
      isOpen_TubeDomain (isOpen_Octahedron (n + 1) α)
    have h_ev_holo : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        DifferentiableOn ℂ (mzFEps f₀ ε) (TubeDomain (Octahedron (n + 1) α)) :=
      eventually_nhdsWithin_of_forall fun ε hε =>
        mzFEps_holomorphic hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br hε
    have h_unif_ball : ∀ z₀ ∈ TubeDomain (Octahedron (n + 1) α),
        ∃ η > 0, Metric.ball z₀ η ⊆ TubeDomain (Octahedron (n + 1) α) ∧
          TendstoUniformlyOn (fun ε z => mzFEps f₀ ε z) F (𝓝[>] (0 : ℝ))
            (Metric.ball z₀ η) := by
      intro z₀ hz₀
      rcases Metric.isOpen_iff.mp hU_open z₀ hz₀ with ⟨η, hη, h_sub⟩
      refine ⟨η, hη, h_sub, Bochner.tendstoUniformlyOn_limUnder_of_uniform_cauchy _ ?_⟩
      intro γ hγ
      let B : ℝ := ‖z₀‖ + η + 1
      have hB_pos : 0 < B := by dsimp [B]; positivity
      obtain ⟨ε₀, hε₀, hbd⟩ := mzFEps_bounded_cauchy hα hM hf₀_cont hf₀_bdd h_real h_cont_br
        h_bdd_br h_holo_br (n + 1) hB_pos hγ
      refine ⟨ε₀, hε₀, fun ε₁ hε₁ ε₂ hε₂ z hz => ?_⟩
      have hz_norm : ‖z‖ ≤ B := by
        have hd : ‖z - z₀‖ < η := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ B := by dsimp [B]; linarith
      exact hbd ε₁ hε₁ ε₂ hε₂ Finset.univ (by simp) z
        ⟨h_sub hz, fun j hj => (hj (Finset.mem_univ j)).elim⟩ hz_norm
    have h_loc : TendstoLocallyUniformlyOn (fun ε z => mzFEps f₀ ε z) F (𝓝[>] (0 : ℝ))
        (TubeDomain (Octahedron (n + 1) α)) := by
      refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z₀ hz₀ => ?_
      obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z₀ hz₀
      exact ⟨Metric.ball z₀ η, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hη), hunif⟩
    have hF_cont : ContinuousOn F (TubeDomain (Octahedron (n + 1) α)) := by
      intro z₀ hz₀
      obtain ⟨η, hη, h_sub, hunif⟩ := h_unif_ball z₀ hz₀
      have h_ev_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ContinuousOn (mzFEps f₀ ε) (Metric.ball z₀ η) :=
        h_ev_holo.mono fun ε hε => hε.continuousOn.mono h_sub
      exact (hunif.continuousOn h_ev_cont.frequently |>.continuousAt
        (Metric.ball_mem_nhds z₀ hη)).continuousWithinAt
    have hF_holo : DifferentiableOn ℂ F (TubeDomain (Octahedron (n + 1) α)) := by
      refine osgood_nd (n + 1) hU_open F hF_cont ?_
      intro z₀ hz₀ m
      let φ : ℂ → (Fin (n + 1) → ℂ) := fun w => Function.update z₀ m w
      have hφ_diff : Differentiable ℂ φ := by
        refine differentiable_pi.mpr fun j => ?_
        by_cases hjm : j = m
        · subst hjm; simp only [φ, Function.update_self]; exact differentiable_id
        · simp only [φ, Function.update_of_ne hjm]; exact differentiable_const _
      let S_m : Set ℂ := φ ⁻¹' TubeDomain (Octahedron (n + 1) α)
      have hSm_open : IsOpen S_m := hU_open.preimage hφ_diff.continuous
      have h_loc_sl : TendstoLocallyUniformlyOn (fun ε w => mzFEps f₀ ε (φ w))
          (fun w => F (φ w)) (𝓝[>] (0 : ℝ)) S_m :=
        h_loc.comp φ (fun _ hw => hw) hφ_diff.continuous.continuousOn
      have h_ev_sl : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          DifferentiableOn ℂ (fun w => mzFEps f₀ ε (φ w)) S_m :=
        h_ev_holo.mono fun ε hε => hε.comp hφ_diff.differentiableOn (fun _ hw => hw)
      have h_diffOn := h_loc_sl.differentiableOn h_ev_sl hSm_open
      have hzm_Sm : z₀ m ∈ S_m := by
        change Function.update z₀ m (z₀ m) ∈ TubeDomain (Octahedron (n + 1) α)
        rwa [Function.update_eq_self]
      exact (h_diffOn (z₀ m) hzm_Sm).differentiableAt (hSm_open.mem_nhds hzm_Sm)
    have hF_bdd : ∀ z ∈ TubeDomain (Octahedron (n + 1) α), ‖F z‖ ≤ M := by
      intro z hz
      obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z hz
      have h_tendsto : Tendsto (fun ε => mzFEps f₀ ε z) (𝓝[>] (0 : ℝ)) (𝓝 (F z)) :=
        hunif.tendsto_at (Metric.mem_ball_self hη)
      have h_rhs : Tendsto (fun ε : ℝ => M * Real.exp (ε * α ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
        have hc : Continuous (fun ε : ℝ => M * Real.exp (ε * α ^ 2)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
        have h_lim := tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
        simpa using h_lim
      refine le_of_tendsto_of_tendsto h_tendsto.norm h_rhs ?_
      exact eventually_nhdsWithin_of_forall fun ε hε =>
        mzFEps_norm_le_all hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br hε hz
    have hF_strip : ∀ (m : Fin (n + 1)), ∀ z ∈ FlatStrip (n + 1) α m, F z = f_br m z := by
      intro m z hz
      have hz_tube : z ∈ TubeDomain (Octahedron (n + 1) α) := by
        change ∑ j : Fin (n + 1), |(z j).im| < α
        rw [Finset.sum_eq_single m]
        · exact hz.1
        · intro j _ hjm; simp [hz.2 j hjm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      obtain ⟨η, hη, _, hunif⟩ := h_unif_ball z hz_tube
      have h_t1 : Tendsto (fun ε => mzFEps f₀ ε z) (𝓝[>] (0 : ℝ)) (𝓝 (F z)) :=
        hunif.tendsto_at (Metric.mem_ball_self hη)
      let s : ℂ := ∑ j : Fin (n + 1), (z j) ^ 2
      have h_t2 : Tendsto (fun ε : ℝ => f_br m z * Complex.exp (-↑ε * s))
          (𝓝[>] (0 : ℝ)) (𝓝 (f_br m z)) := by
        have hc : Continuous (fun ε : ℝ => f_br m z * Complex.exp (-↑ε * s)) :=
          continuous_const.mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.neg).mul continuous_const))
        have h_lim := tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
        simpa using h_lim
      have h_ev_eq : (fun ε => mzFEps f₀ ε z) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => f_br m z * Complex.exp (-↑ε * s) :=
        eventually_nhdsWithin_of_forall fun ε hε =>
          mzFEps_eq_on_flatStrip hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br hε m hz
      exact tendsto_nhds_unique h_t1 (h_t2.congr' h_ev_eq.symm)
    refine ⟨F, hF_holo, hF_bdd, fun x => ?_, hF_strip⟩
    have hx_strip : (fun j : Fin (n + 1) => (x j : ℂ)) ∈ FlatStrip (n + 1) α 0 :=
      ⟨by simp [hα], fun j _ => by simp⟩
    rw [hF_strip 0 _ hx_strip, h_real 0 x]

def RealCube (N : ℕ) (x₀ : Fin N → ℝ) (r : ℝ) : Set (Fin N → ℝ) :=
  { x | ∀ m : Fin N, |x m - x₀ m| < r }

def LocalCrossBranch (N : ℕ) (x₀ : Fin N → ℝ) (r R : ℝ) (m : Fin N) : Set (Fin N → ℂ) :=
  { z | |(z m).re - x₀ m| < r ∧ |(z m).im| < R ∧
    ∀ j : Fin N, j ≠ m → (z j).im = 0 ∧ |(z j).re - x₀ j| < r }

noncomputable def mzCrossRadius (N : ℕ) (r R : ℝ) : ℝ :=
  r * min (1 / 4) (min (Real.pi / 8) (R / (2 * r)) / (2 * ((N : ℝ) + 1)))

lemma mzCrossRadius_pos (N : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    0 < mzCrossRadius N r R := by
  dsimp [mzCrossRadius]
  refine mul_pos hr (lt_min (by norm_num) (div_pos (lt_min ?_ ?_) (by positivity)))
  · positivity
  · positivity

noncomputable def mzTanhC (w : ℂ) : ℂ :=
  (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1)

noncomputable def mzArtanhC (ζ : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * Complex.log ((1 + ζ) * (1 - ζ)⁻¹)

lemma mzTanhC_strip_props {w : ℂ} (hw : |w.im| ≤ Real.pi / 8) :
    Complex.exp (2 * w) + 1 ≠ 0 ∧ |(mzTanhC w).re| < 1 ∧ |(mzTanhC w).im| ≤ 2 * |w.im| := by
  let u : ℝ := w.re
  let v : ℝ := w.im
  let E : ℝ := Real.exp (2 * u)
  have hE_pos : 0 < E := Real.exp_pos _
  have hv_le := abs_le.mp hw
  have hcos_pos : 0 < Real.cos (2 * v) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp_re_im : Complex.exp (2 * w) =
      (E * Real.cos (2 * v) : ℝ) + (E * Real.sin (2 * v) : ℝ) * I := by
    have h2w : 2 * w = ↑(2 * u) + ↑(2 * v) * I := by
      conv_lhs => rw [← Complex.re_add_im w]
      dsimp [u, v]
      push_cast
      ring
    rw [h2w, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [E]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hexp_re : (Complex.exp (2 * w)).re = E * Real.cos (2 * v) := by
    rw [hexp_re_im]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hexp_im : (Complex.exp (2 * w)).im = E * Real.sin (2 * v) := by
    rw [hexp_re_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  let z_den : ℂ := Complex.exp (2 * w) + 1
  have hden_re : z_den.re = E * Real.cos (2 * v) + 1 := by simp [z_den, hexp_re]
  have hden_im : z_den.im = E * Real.sin (2 * v) := by simp [z_den, hexp_im]
  have hden_normSq : Complex.normSq z_den = E ^ 2 + 2 * E * Real.cos (2 * v) + 1 := by
    rw [Complex.normSq_apply, hden_re, hden_im]
    have hcs := Real.cos_sq_add_sin_sq (2 * v)
    calc (E * Real.cos (2 * v) + 1) * (E * Real.cos (2 * v) + 1) +
          (E * Real.sin (2 * v)) * (E * Real.sin (2 * v))
        = E ^ 2 * (Real.cos (2 * v) ^ 2 + Real.sin (2 * v) ^ 2) +
            2 * E * Real.cos (2 * v) + 1 := by ring
      _ = E ^ 2 + 2 * E * Real.cos (2 * v) + 1 := by rw [hcs]; ring
  have hden_gt_sq : E ^ 2 + 1 < Complex.normSq z_den := by
    rw [hden_normSq]
    nlinarith [mul_pos hE_pos hcos_pos]
  have hden_ge_2E : 2 * E ≤ Complex.normSq z_den := by
    have hsq : 2 * E ≤ E ^ 2 + 1 := by nlinarith [sq_nonneg (E - 1)]
    exact hsq.trans hden_gt_sq.le
  have hden_pos : 0 < Complex.normSq z_den := by linarith [sq_nonneg E]
  have hden_ne : z_den ≠ 0 := Complex.normSq_pos.mp hden_pos
  have hnum_re : (Complex.exp (2 * w) - 1).re = E * Real.cos (2 * v) - 1 := by
    simp [hexp_re]
  have hnum_im : (Complex.exp (2 * w) - 1).im = E * Real.sin (2 * v) := by
    simp [hexp_im]
  have htanh_re : (mzTanhC w).re = (E ^ 2 - 1) / Complex.normSq z_den := by
    dsimp [mzTanhC]
    rw [Complex.div_re, ← add_div]
    change ((Complex.exp (2 * w) - 1).re * z_den.re +
        (Complex.exp (2 * w) - 1).im * z_den.im) / Complex.normSq z_den = _
    rw [hnum_re, hnum_im, hden_re, hden_im]
    congr 1
    have hcs := Real.cos_sq_add_sin_sq (2 * v)
    calc (E * Real.cos (2 * v) - 1) * (E * Real.cos (2 * v) + 1) +
          E * Real.sin (2 * v) * (E * Real.sin (2 * v))
        = E ^ 2 * (Real.cos (2 * v) ^ 2 + Real.sin (2 * v) ^ 2) - 1 := by ring
      _ = E ^ 2 - 1 := by rw [hcs]; ring
  have htanh_im : (mzTanhC w).im = (2 * E * Real.sin (2 * v)) / Complex.normSq z_den := by
    dsimp [mzTanhC]
    rw [Complex.div_im, ← sub_div]
    change ((Complex.exp (2 * w) - 1).im * z_den.re -
        (Complex.exp (2 * w) - 1).re * z_den.im) / Complex.normSq z_den = _
    rw [hnum_re, hnum_im, hden_re, hden_im]
    congr 1
    ring
  refine ⟨hden_ne, ?_, ?_⟩
  · rw [htanh_re, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
    have habs : |E ^ 2 - 1| ≤ E ^ 2 + 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg E], by linarith⟩
    exact habs.trans_lt hden_gt_sq
  · rw [htanh_im, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (mul_pos two_pos hE_pos)]
    have hsin_le : |Real.sin (2 * v)| ≤ 2 * |v| := by
      calc |Real.sin (2 * v)| ≤ |2 * v| := Real.abs_sin_le_abs
        _ = 2 * |v| := by rw [abs_mul, abs_of_pos two_pos]
    have h_div_le : (2 * E * |Real.sin (2 * v)|) / Complex.normSq z_den ≤
        (2 * E * (2 * |v|)) / (2 * E) := by
      refine div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsin_le (by positivity))
        (mul_pos two_pos hE_pos) hden_ge_2E
    have h2E_ne : (2 * E : ℝ) ≠ 0 := (mul_pos two_pos hE_pos).ne'
    have h_simp : (2 * E * (2 * |v|)) / (2 * E) = 2 * |v| := by
      field_simp [h2E_ne]
    exact h_div_le.trans_eq h_simp

lemma mzTanhC_ofReal_im (t : ℝ) : (mzTanhC (t : ℂ)).im = 0 := by
  have hp := (mzTanhC_strip_props (w := (t : ℂ))
    (by simp only [Complex.ofReal_im, abs_zero]; positivity)).2.2
  have h0 : |(mzTanhC (t : ℂ)).im| ≤ 0 := by simpa using hp
  exact abs_nonpos_iff.mp h0

lemma differentiableOn_mzTanhC :
    DifferentiableOn ℂ mzTanhC {w : ℂ | |w.im| < Real.pi / 8} := by
  have h_exp : Differentiable ℂ (fun w : ℂ => Complex.exp (2 * w)) :=
    Complex.differentiable_exp.comp ((differentiable_const 2).mul differentiable_id)
  exact ((h_exp.sub (differentiable_const 1)).differentiableOn).div
    ((h_exp.add (differentiable_const 1)).differentiableOn)
    (fun w hw => (mzTanhC_strip_props (le_of_lt hw)).1)

lemma mzArtanhC_slit_and_deriv {ζ : ℂ} (hζ : ‖ζ‖ < 1 / 2) :
    1 - ζ ≠ 0 ∧ (1 + ζ) * (1 - ζ)⁻¹ ∈ Complex.slitPlane ∧
      HasDerivAt mzArtanhC ((1 - ζ ^ 2)⁻¹) ζ ∧ mzTanhC (mzArtanhC ζ) = ζ := by
  have h1_norm : 1 / 2 < ‖1 - ζ‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - ζ‖ + ‖ζ‖ := by
      simpa using norm_add_le (1 - ζ) ζ
    rw [norm_one] at htri
    linarith
  have h1_ne : 1 - ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hden_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr h1_ne
  have hq_re : ((1 + ζ) * (1 - ζ)⁻¹).re =
      (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
    rw [← div_eq_mul_inv, Complex.div_re, ← add_div]
    congr 1
    rw [Complex.normSq_apply]
    simp [Complex.add_re, Complex.sub_re]
    ring
  have hζ_nsq : Complex.normSq ζ < 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    have := mul_lt_mul' hζ.le hζ (norm_nonneg ζ) (by norm_num)
    nlinarith
  have hq_pos : 0 < ((1 + ζ) * (1 - ζ)⁻¹).re := by
    rw [hq_re]
    exact div_pos (by linarith) hden_pos
  have hq_slit : (1 + ζ) * (1 - ζ)⁻¹ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hq_pos)
  have hq_ne : (1 + ζ) * (1 - ζ)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hq_slit
  have h1_plus_ne : 1 + ζ ≠ 0 := left_ne_zero_of_mul hq_ne
  have h_sub_der : HasDerivAt (fun u : ℂ => 1 - u) (-1) ζ :=
    (hasDerivAt_id ζ).const_sub (1 : ℂ)
  have h_inv_der : HasDerivAt (fun u : ℂ => (1 - u)⁻¹) (-(-1) / (1 - ζ) ^ 2) ζ :=
    h_sub_der.inv h1_ne
  have h_q_der : HasDerivAt (fun u : ℂ => (1 + u) * (1 - u)⁻¹)
      (1 * (1 - ζ)⁻¹ + (1 + ζ) * (-(-1) / (1 - ζ) ^ 2)) ζ :=
    ((hasDerivAt_id ζ).const_add (1 : ℂ)).mul h_inv_der
  have h_log_der := h_q_der.clog hq_slit
  have h_art_der0 := h_log_der.const_mul (2 : ℂ)⁻¹
  have h_der_simp : (2 : ℂ)⁻¹ *
      ((1 * (1 - ζ)⁻¹ + (1 + ζ) * (-(-1) / (1 - ζ) ^ 2)) / ((1 + ζ) * (1 - ζ)⁻¹)) =
      (1 - ζ ^ 2)⁻¹ := by
    have hsq_ne : 1 - ζ ^ 2 ≠ 0 := by
      have hf : 1 - ζ ^ 2 = (1 + ζ) * (1 - ζ) := by ring
      rw [hf]
      exact mul_ne_zero h1_plus_ne h1_ne
    field_simp [h1_ne, h1_plus_ne, hsq_ne]
    ring
  rw [h_der_simp] at h_art_der0
  have h_inv_eq : mzTanhC (mzArtanhC ζ) = ζ := by
    dsimp [mzTanhC, mzArtanhC]
    have h2 : 2 * ((2 : ℂ)⁻¹ * Complex.log ((1 + ζ) * (1 - ζ)⁻¹)) =
        Complex.log ((1 + ζ) * (1 - ζ)⁻¹) := by ring
    rw [h2, Complex.exp_log hq_ne]
    have hq_plus1 : (1 + ζ) * (1 - ζ)⁻¹ + 1 ≠ 0 := by
      have hf : (1 + ζ) * (1 - ζ)⁻¹ + 1 = 2 * (1 - ζ)⁻¹ := by
        field_simp [h1_ne]; ring
      rw [hf]
      exact mul_ne_zero two_ne_zero (inv_ne_zero h1_ne)
    field_simp [h1_ne, hq_plus1]
    ring
  exact ⟨h1_ne, hq_slit, h_art_der0, h_inv_eq⟩

lemma norm_mzArtanhC_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 3) :
    ‖mzArtanhC ζ‖ ≤ 2 * ‖ζ‖ := by
  have h0 : mzArtanhC 0 = 0 := by simp [mzArtanhC]
  let g : ℝ → ℂ := fun t => mzArtanhC ((t : ℂ) * ζ)
  have hg_dw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (ζ * (1 - ((t : ℂ) * ζ) ^ 2)⁻¹) (Set.Icc 0 1) t := by
    intro t ht
    have ht_lt : ‖(t : ℂ) * ζ‖ < 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖ζ‖ ≤ 1 * (1 / 3) := mul_le_mul ht.2 hζ (norm_nonneg _) zero_le_one
        _ < 1 / 2 := by norm_num
    have hd_art := (mzArtanhC_slit_and_deriv ht_lt).2.2.1
    have hd_lin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const ζ
    have hd_comp := hd_art.comp t hd_lin
    rw [mul_comm] at hd_comp
    exact hd_comp.hasDerivWithinAt
  have hg_nb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖ζ * (1 - ((t : ℂ) * ζ) ^ 2)⁻¹‖ ≤ 2 * ‖ζ‖ := by
    intro t ht
    rw [norm_mul, norm_inv, mul_comm]
    have ht_sq : ‖((t : ℂ) * ζ) ^ 2‖ ≤ 1 / 9 := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * ‖ζ‖ ≤ 1 / 3 := by
        calc t * ‖ζ‖ ≤ 1 * (1 / 3) := mul_le_mul ht.2 hζ (norm_nonneg _) zero_le_one
          _ = 1 / 3 := one_mul _
      nlinarith [mul_nonneg ht.1 (norm_nonneg ζ)]
    have h_den_ge : 1 / 2 ≤ ‖1 - ((t : ℂ) * ζ) ^ 2‖ := by
      have htri := norm_add_le (1 - ((t : ℂ) * ζ) ^ 2) (((t : ℂ) * ζ) ^ 2)
      have hsum1 : (1 - ((t : ℂ) * ζ) ^ 2) + ((t : ℂ) * ζ) ^ 2 = 1 := by ring
      rw [hsum1, norm_one] at htri
      linarith
    have h_inv_le : ‖1 - ((t : ℂ) * ζ) ^ 2‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h_den_ge
      norm_num at this
      exact this
    exact mul_le_mul_of_nonneg_right h_inv_le (norm_nonneg ζ)
  have h_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_dw hg_nb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [g, h0] using h_mvt

lemma mzArtanhC_ofReal_im {u : ℝ} (hu : |u| < 1 / 2) :
    (mzArtanhC (u : ℂ)).im = 0 := by
  have hu' := abs_lt.mp hu
  have h_pos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have hq : (1 + (u : ℂ)) * (1 - (u : ℂ))⁻¹ = (((1 + u) / (1 - u) : ℝ) : ℂ) := by
    rw [← div_eq_mul_inv]
    push_cast
    rfl
  dsimp [mzArtanhC]
  rw [hq, ← Complex.ofReal_log h_pos.le]
  have h2 : (2 : ℂ)⁻¹ * ↑(Real.log ((1 + u) / (1 - u))) =
      (((2 : ℝ)⁻¹ * Real.log ((1 + u) / (1 - u)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2, Complex.ofReal_im]

theorem malgrange_zerner_local_cross (N : ℕ) {r R M : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hM : 0 ≤ M) (x₀ : Fin N → ℝ)
    (f₀ : (Fin N → ℝ) → ℂ) (f_br : Fin N → (Fin N → ℂ) → ℂ)
    (hf₀_cont : ContinuousOn f₀ (RealCube N x₀ r))
    (hf₀_bdd : ∀ x ∈ RealCube N x₀ r, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin N), ∀ x ∈ RealCube N x₀ r, f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin N, ContinuousOn (f_br m) (LocalCrossBranch N x₀ r R m))
    (h_bdd_br : ∀ (m : Fin N), ∀ z ∈ LocalCrossBranch N x₀ r R m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin N), ∀ x ∈ RealCube N x₀ r,
      DifferentiableOn ℂ (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w))
        { w : ℂ | |w.re - x₀ m| < r ∧ |w.im| < R }) :
    let ρ := mzCrossRadius N r R
    ∃ H : (Fin N → ℂ) → ℂ,
      DifferentiableOn ℂ H (Metric.ball (fun m => (x₀ m : ℂ)) ρ) ∧
      (∀ z ∈ Metric.ball (fun m => (x₀ m : ℂ)) ρ, ‖H z‖ ≤ M) ∧
      (∀ x : Fin N → ℝ, (fun m => (x m : ℂ)) ∈ Metric.ball (fun m => (x₀ m : ℂ)) ρ →
        H (fun m => (x m : ℂ)) = f₀ x) ∧
      (∀ (m : Fin N), ∀ z ∈ Metric.ball (fun m => (x₀ m : ℂ)) ρ ∩ LocalCrossBranch N x₀ r R m,
        H z = f_br m z) ∧
      (∀ m : Fin N,
        ‖deriv (fun ζ => H (Function.update (fun j => (x₀ j : ℂ)) m ζ)) (x₀ m)‖ ≤
          2 * M / ρ) := by
  intro ρ
  have hρ_pos : 0 < ρ := mzCrossRadius_pos N hr hR
  let α : ℝ := min (Real.pi / 8) (R / (2 * r))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_pi : α ≤ Real.pi / 8 := min_le_left _ _
  have hα_R : 2 * r * α ≤ R := by
    have h1 : α ≤ R / (2 * r) := min_le_right _ _
    have h2r : 0 < 2 * r := by positivity
    have := (le_div_iff₀ h2r).mp h1
    linarith
  let ψC : Fin N → ℂ → ℂ := fun m w => (x₀ m : ℂ) + (r : ℂ) * mzTanhC w
  let ψR : (Fin N → ℝ) → (Fin N → ℝ) := fun u m => x₀ m + r * (mzTanhC (u m : ℂ)).re
  have hψC_real : ∀ (u : Fin N → ℝ) (m : Fin N), ψC m (u m : ℂ) = (ψR u m : ℂ) := by
    intro u m
    dsimp [ψC, ψR]
    have him := mzTanhC_ofReal_im (u m)
    have h_eq := (Complex.re_add_im (mzTanhC (u m : ℂ))).symm
    rw [him] at h_eq
    have h_re : mzTanhC (u m : ℂ) = ((mzTanhC (u m : ℂ)).re : ℂ) := by simpa using h_eq
    rw [h_re]
    push_cast
    rfl
  have hψC_strip : ∀ (m : Fin N) {w : ℂ}, |w.im| < α →
      |(ψC m w).re - x₀ m| < r ∧ |(ψC m w).im| < R := by
    intro m w hw
    have hw_pi : |w.im| ≤ Real.pi / 8 := hw.le.trans hα_pi
    obtain ⟨_, hre_lt, him_le⟩ := mzTanhC_strip_props hw_pi
    have h_re : (ψC m w).re - x₀ m = r * (mzTanhC w).re := by
      dsimp [ψC]
      simp
    have h_im : (ψC m w).im = r * (mzTanhC w).im := by
      dsimp [ψC]
      simp
    refine ⟨?_, ?_⟩
    · rw [h_re, abs_mul, abs_of_pos hr]
      calc r * |(mzTanhC w).re| < r * 1 := mul_lt_mul_of_pos_left hre_lt hr
        _ = r := mul_one r
    · rw [h_im, abs_mul, abs_of_pos hr]
      calc r * |(mzTanhC w).im| ≤ r * (2 * |w.im|) :=
            mul_le_mul_of_nonneg_left him_le hr.le
        _ < r * (2 * α) := mul_lt_mul_of_pos_left (by linarith) hr
        _ = 2 * r * α := by ring
        _ ≤ R := hα_R
  have hψR_cube : ∀ u : Fin N → ℝ, ψR u ∈ RealCube N x₀ r := by
    intro u m
    have h := (hψC_strip m (w := (u m : ℂ)) (by simp [hα_pos])).1
    rwa [hψC_real u m, Complex.ofReal_re] at h
  have hψC_diff : ∀ m : Fin N, DifferentiableOn ℂ (ψC m) {w : ℂ | |w.im| < α} := by
    intro m
    have h_sub : {w : ℂ | |w.im| < α} ⊆ {w : ℂ | |w.im| < Real.pi / 8} :=
      fun w hw => lt_of_lt_of_le hw hα_pi
    exact (differentiableOn_const (x₀ m : ℂ)).add
      ((differentiableOn_const (r : ℂ)).mul (differentiableOn_mzTanhC.mono h_sub))
  have hψR_cont : Continuous ψR := by
    refine continuous_pi fun m => continuous_const.add (continuous_const.mul ?_)
    have h_emb : Continuous (fun u : Fin N → ℝ => (u m : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_apply m)
    exact Complex.continuous_re.comp
      (differentiableOn_mzTanhC.continuousOn.comp_continuous h_emb
        (fun u => by simp [Real.pi_pos]))
  let g₀ : (Fin N → ℝ) → ℂ := fun u => f₀ (ψR u)
  let g_br : Fin N → (Fin N → ℂ) → ℂ := fun m w => f_br m (fun j => ψC j (w j))
  have h_maps_br : ∀ m : Fin N,
      Set.MapsTo (fun w : Fin N → ℂ => fun j => ψC j (w j))
        (FlatStrip N α m) (LocalCrossBranch N x₀ r R m) := by
    intro m w hw
    obtain ⟨h1, h2⟩ := hψC_strip m hw.1
    refine ⟨h1, h2, fun j hj => ?_⟩
    have hj_im : (w j).im = 0 := hw.2 j hj
    have hj_real : w j = ((w j).re : ℂ) :=
      (Complex.re_add_im (w j)).symm.trans (by simp [hj_im])
    dsimp only
    rw [hj_real, hψC_real (fun k => (w k).re) j]
    exact ⟨Complex.ofReal_im _, hψR_cube (fun k => (w k).re) j⟩
  have hg₀_cont : Continuous g₀ :=
    hf₀_cont.comp_continuous hψR_cont hψR_cube
  have hg₀_bdd : ∀ u : Fin N → ℝ, ‖g₀ u‖ ≤ M := fun u => hf₀_bdd _ (hψR_cube u)
  have hg_real : ∀ (m : Fin N) (u : Fin N → ℝ), g_br m (fun j => (u j : ℂ)) = g₀ u := by
    intro m u
    dsimp [g_br, g₀]
    have h_eq : (fun j : Fin N => ψC j (u j : ℂ)) = fun j => (ψR u j : ℂ) :=
      funext (hψC_real u)
    rw [h_eq, h_real m (ψR u) (hψR_cube u)]
  have hg_cont_br : ∀ m : Fin N, ContinuousOn (g_br m) (FlatStrip N α m) := by
    intro m
    have h_map_cont : ContinuousOn (fun w : Fin N → ℂ => fun j => ψC j (w j))
        (FlatStrip N α m) := by
      refine continuousOn_pi.mpr fun j => ?_
      refine (hψC_diff j).continuousOn.comp (continuous_apply j).continuousOn ?_
      intro w hw
      by_cases hjm : j = m
      · subst hjm; exact hw.1
      · change |(w j).im| < α; rw [hw.2 j hjm, abs_zero]; exact hα_pos
    exact (h_cont_br m).comp h_map_cont (h_maps_br m)
  have hg_bdd_br : ∀ (m : Fin N), ∀ w ∈ FlatStrip N α m, ‖g_br m w‖ ≤ M :=
    fun m w hw => h_bdd_br m _ (h_maps_br m hw)
  have hg_holo_br : ∀ (m : Fin N) (u : Fin N → ℝ),
      DifferentiableOn ℂ (fun ζ => g_br m (Function.update (fun j => (u j : ℂ)) m ζ))
        {ζ : ℂ | |ζ.im| < α} := by
    intro m u
    have h_fn : (fun ζ : ℂ => g_br m (Function.update (fun j => (u j : ℂ)) m ζ)) =
        (fun ω => f_br m (Function.update (fun j => (ψR u j : ℂ)) m ω)) ∘ (ψC m) := by
      ext ζ
      dsimp [g_br]
      congr 1
      ext j
      by_cases hjm : j = m
      · subst hjm; simp
      · simp [hjm, hψC_real u j]
    rw [h_fn]
    exact (h_holo_br m (ψR u) (hψR_cube u)).comp (hψC_diff m)
      (fun ζ hζ => hψC_strip m hζ)
  obtain ⟨F, hF_holo, hF_bdd, hF_real, hF_strip⟩ :=
    malgrange_zerner_flat_tube N hα_pos hM g₀ g_br hg₀_cont hg₀_bdd hg_real
      hg_cont_br hg_bdd_br hg_holo_br
  let x₀_c : Fin N → ℂ := fun m => (x₀ m : ℂ)
  let φInv : (Fin N → ℂ) → (Fin N → ℂ) :=
    fun z m => mzArtanhC ((z m - x₀ m) * (r : ℂ)⁻¹)
  have hρ_div_le_quarter : ρ / r ≤ 1 / 4 := by
    dsimp [ρ, mzCrossRadius]
    rw [mul_div_cancel_left₀ _ hr.ne']
    exact min_le_left _ _
  have hρ_div_le_α : ρ / r ≤ α / (2 * ((N : ℝ) + 1)) := by
    dsimp [ρ, mzCrossRadius, α]
    rw [mul_div_cancel_left₀ _ hr.ne']
    exact min_le_right _ _
  have h_arg_lt : ∀ {z : Fin N → ℂ}, z ∈ Metric.ball x₀_c ρ →
      ∀ m : Fin N, ‖(z m - x₀ m) * (r : ℂ)⁻¹‖ < ρ / r := by
    intro z hz m
    have hzm : ‖z m - x₀ m‖ < ρ := by
      have hd := (dist_le_pi_dist z x₀_c m).trans_lt (Metric.mem_ball.mp hz)
      simpa [dist_eq_norm, x₀_c] using hd
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_right hzm hr
  have hφInv_maps : Set.MapsTo φInv (Metric.ball x₀_c ρ) (TubeDomain (Octahedron N α)) := by
    intro z hz
    change ∑ m : Fin N, |(φInv z m).im| < α
    have h_each : ∀ m : Fin N, |(φInv z m).im| ≤ α / ((N : ℝ) + 1) := by
      intro m
      have hlt := h_arg_lt hz m
      have hle_third : ‖(z m - x₀ m) * (r : ℂ)⁻¹‖ ≤ 1 / 3 :=
        hlt.le.trans (hρ_div_le_quarter.trans (by norm_num))
      calc |(φInv z m).im| ≤ ‖φInv z m‖ := Complex.abs_im_le_norm _
        _ ≤ 2 * ‖(z m - x₀ m) * (r : ℂ)⁻¹‖ := norm_mzArtanhC_le hle_third
        _ ≤ 2 * (ρ / r) := mul_le_mul_of_nonneg_left hlt.le two_pos.le
        _ ≤ 2 * (α / (2 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hρ_div_le_α two_pos.le
        _ = α / ((N : ℝ) + 1) := by
            have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hN1]
    calc ∑ m : Fin N, |(φInv z m).im|
        ≤ ∑ _m : Fin N, α / ((N : ℝ) + 1) := Finset.sum_le_sum fun m _ => h_each m
      _ = (N : ℝ) * (α / ((N : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < α := by
          have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hN1_pos]
          linarith
  have hφInv_diff : DifferentiableOn ℂ φInv (Metric.ball x₀_c ρ) := by
    refine differentiableOn_pi.mpr fun m z hz => ?_
    have hlt : ‖(z m - x₀ m) * (r : ℂ)⁻¹‖ < 1 / 2 :=
      (h_arg_lt hz m).trans_le (hρ_div_le_quarter.trans (by norm_num))
    have hd_art := (mzArtanhC_slit_and_deriv hlt).2.2.1
    have hd_aff : DifferentiableAt ℂ
        (fun w : Fin N → ℂ => (w m - x₀ m) * (r : ℂ)⁻¹) z :=
      (((differentiable_apply m).differentiableAt.sub
        (differentiableAt_const _)).mul (differentiableAt_const _))
    exact (hd_art.differentiableAt.comp z hd_aff).differentiableWithinAt
  have hψ_φInv : ∀ {z : Fin N → ℂ}, z ∈ Metric.ball x₀_c ρ →
      ∀ m : Fin N, ψC m (φInv z m) = z m := by
    intro z hz m
    have hlt : ‖(z m - x₀ m) * (r : ℂ)⁻¹‖ < 1 / 2 :=
      (h_arg_lt hz m).trans_le (hρ_div_le_quarter.trans (by norm_num))
    dsimp [ψC, φInv]
    rw [(mzArtanhC_slit_and_deriv hlt).2.2.2]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hr_c]
    ring
  let H : (Fin N → ℂ) → ℂ := fun z => F (φInv z)
  have hH_holo : DifferentiableOn ℂ H (Metric.ball x₀_c ρ) :=
    hF_holo.comp hφInv_diff hφInv_maps
  have hH_bdd : ∀ z ∈ Metric.ball x₀_c ρ, ‖H z‖ ≤ M :=
    fun z hz => hF_bdd (φInv z) (hφInv_maps hz)
  have hH_real : ∀ x : Fin N → ℝ, (fun m => (x m : ℂ)) ∈ Metric.ball x₀_c ρ →
      H (fun m => (x m : ℂ)) = f₀ x := by
    intro x hx
    let u : Fin N → ℝ := fun m => (φInv (fun k => (x k : ℂ)) m).re
    have hφ_real : φInv (fun k => (x k : ℂ)) = fun m => (u m : ℂ) := by
      ext m
      have hlt := h_arg_lt hx m
      have hu_abs : |(x m - x₀ m) * r⁻¹| < 1 / 2 := by
        have h_eq : (((x m - x₀ m) * r⁻¹ : ℝ) : ℂ) = ((x m : ℂ) - x₀ m) * (r : ℂ)⁻¹ := by
          push_cast; rfl
        have hn : ‖(((x m - x₀ m) * r⁻¹ : ℝ) : ℂ)‖ < 1 / 2 := by
          rw [h_eq]
          exact hlt.trans_le (hρ_div_le_quarter.trans (by norm_num))
        rwa [Complex.norm_real, Real.norm_eq_abs] at hn
      have him : (φInv (fun k => (x k : ℂ)) m).im = 0 := by
        dsimp [φInv]
        have h_eq : ((x m : ℂ) - x₀ m) * (r : ℂ)⁻¹ = (((x m - x₀ m) * r⁻¹ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h_eq]
        exact mzArtanhC_ofReal_im hu_abs
      exact (Complex.re_add_im _).symm.trans (by simp [u, him])
    dsimp [H]
    rw [hφ_real, hF_real u]
    dsimp [g₀]
    congr 1
    ext m
    have h_inv_m := hψ_φInv hx m
    rw [hφ_real, hψC_real u m] at h_inv_m
    exact Complex.ofReal_inj.mp h_inv_m
  have hH_branch : ∀ (m : Fin N),
      ∀ z ∈ Metric.ball x₀_c ρ ∩ LocalCrossBranch N x₀ r R m, H z = f_br m z := by
    intro m z ⟨hz_ball, hz_br⟩
    have hφ_strip : φInv z ∈ FlatStrip N α m := by
      refine ⟨?_, fun j hj => ?_⟩
      · have hsum : ∑ k : Fin N, |(φInv z k).im| < α := hφInv_maps hz_ball
        exact (Finset.single_le_sum (f := fun k : Fin N => |(φInv z k).im|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ m)).trans_lt hsum
      · have hj_im : (z j).im = 0 := (hz_br.2.2 j hj).1
        have hj_eq : z j = ((z j).re : ℂ) :=
          (Complex.re_add_im (z j)).symm.trans (by simp [hj_im])
        have hlt := h_arg_lt hz_ball j
        rw [hj_eq] at hlt
        have hu_abs : |((z j).re - x₀ j) * r⁻¹| < 1 / 2 := by
          have h_eq : ((((z j).re - x₀ j) * r⁻¹ : ℝ) : ℂ) =
              (((z j).re : ℂ) - x₀ j) * (r : ℂ)⁻¹ := by push_cast; rfl
          have hn : ‖((((z j).re - x₀ j) * r⁻¹ : ℝ) : ℂ)‖ < 1 / 2 := by
            rw [h_eq]
            exact hlt.trans_le (hρ_div_le_quarter.trans (by norm_num))
          rwa [Complex.norm_real, Real.norm_eq_abs] at hn
        dsimp [φInv]
        rw [hj_eq]
        have h_eq : (((z j).re : ℂ) - x₀ j) * (r : ℂ)⁻¹ =
            ((((z j).re - x₀ j) * r⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h_eq]
        exact mzArtanhC_ofReal_im hu_abs
    dsimp [H]
    rw [hF_strip m (φInv z) hφ_strip]
    dsimp [g_br]
    congr 1
    ext j
    exact hψ_φInv hz_ball j
  refine ⟨H, hH_holo, hH_bdd, hH_real, hH_branch, fun m => ?_⟩
  let sl : ℂ → (Fin N → ℂ) := fun ζ => Function.update x₀_c m ζ
  have hsl_diff : Differentiable ℂ sl := by
    refine differentiable_pi.mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm; simp only [sl, Function.update_self]; exact differentiable_id
    · simp only [sl, Function.update_of_ne hjm]; exact differentiable_const _
  have hsl_maps : Set.MapsTo sl (Metric.ball (x₀ m : ℂ) ρ) (Metric.ball x₀_c ρ) := by
    intro ζ hζ
    rw [Metric.mem_ball] at hζ ⊢
    refine (dist_pi_lt_iff hρ_pos).mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm; simpa [sl, x₀_c] using hζ
    · simp [sl, hjm, hρ_pos]
  have hsl_holo : DifferentiableOn ℂ (fun ζ => H (Function.update x₀_c m ζ))
      (Metric.ball (x₀ m : ℂ) ρ) :=
    hH_holo.comp hsl_diff.differentiableOn hsl_maps
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ_pos
  have hsl_cb : DifferentiableOn ℂ (fun ζ => H (Function.update x₀_c m ζ))
      (Metric.closedBall (x₀_c m) (ρ / 2)) :=
    hsl_holo.mono (Metric.closedBall_subset_ball (half_lt_self hρ_pos))
  rw [partial_deriv_pi_eq_intervalIntegral H x₀_c m (ρ / 2) hρ2_pos hsl_cb,
    norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h_int_bd :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (I / (↑(ρ / 2) * exp (↑θ * I))) *
          H (Function.update x₀_c m (x₀_c m + ↑(ρ / 2) * exp (↑θ * I)))‖ ≤
        ((ρ / 2)⁻¹ * M) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ2_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ2_pos.le)
    refine hH_bdd _ (hsl_maps ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ2_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact half_lt_self hρ_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (I / (↑(ρ / 2) * exp (↑θ * I))) *
            H (Function.update x₀_c m (x₀_c m + ↑(ρ / 2) * exp (↑θ * I)))‖
      ≤ (2 * Real.pi)⁻¹ * (((ρ / 2)⁻¹ * M) * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr h2pi_pos.le)
    _ = 2 * M / ρ := by
        rw [sub_zero, abs_of_pos h2pi_pos]
        field_simp [h2pi_pos.ne', hρ_pos.ne']

section Phase1LogTime

def SectorCone (θ : ℝ) : Set ℂ :=
  { τ : ℂ | τ ≠ 0 ∧ |τ.arg| < θ }

lemma mem_sectorCone_iff_exists_exp {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) (τ : ℂ) :
    τ ∈ SectorCone θ ↔ ∃ w : ℂ, |w.im| < θ ∧ Complex.exp w = τ := by
  constructor
  · rintro ⟨hτ_ne, him⟩
    exact ⟨Complex.log τ, by rwa [Complex.log_im], Complex.exp_log hτ_ne⟩
  · rintro ⟨w, hw, rfl⟩
    have hcos : 0 < Real.cos w.im :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hw], by linarith [abs_lt.mp hw]⟩
    have hre : 0 < (Complex.exp w).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) hcos
    refine ⟨Complex.exp_ne_zero w, ?_⟩
    have him : |(Complex.exp w).im| < (Complex.exp w).re * Real.tan θ := by
      rw [Complex.exp_im, Complex.exp_re, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      have h_tan : |Real.sin w.im| / Real.cos w.im < Real.tan θ := by
        have h_eq : |Real.sin w.im| / Real.cos w.im = Real.tan |w.im| := by
          rw [← abs_of_pos hcos, ← abs_div, ← Real.tan_eq_sin_div_cos]
          rcases le_or_gt 0 w.im with ha | ha
          · rw [abs_of_nonneg ha, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ha
              (by linarith [abs_lt.mp hw]))]
          · rw [abs_of_neg ha, Real.tan_neg, abs_of_nonpos]
            have hpos := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr ha.le)
              (by linarith [(abs_lt.mp hw).1])
            rw [Real.tan_neg] at hpos
            linarith
        rw [h_eq]
        exact Real.strictMonoOn_tan
          ⟨by linarith [abs_nonneg w.im], by linarith⟩
          ⟨by linarith [hθ0], hθpi⟩ hw
      rwa [div_lt_iff₀ hcos, mul_comm] at h_tan
    have harg_lt : |(Complex.exp w).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have htan_arg : Real.tan (Complex.exp w).arg = (Complex.exp w).im / (Complex.exp w).re :=
      Complex.tan_arg (Complex.exp w)
    have htan_abs : Real.tan |(Complex.exp w).arg| < Real.tan θ := by
      have h1 : |Real.tan (Complex.exp w).arg| < Real.tan θ := by
        rw [htan_arg, abs_div, abs_of_pos hre, div_lt_iff₀ hre, mul_comm]
        exact him
      have h_eq : Real.tan |(Complex.exp w).arg| = |Real.tan (Complex.exp w).arg| := by
        rcases le_or_gt 0 (Complex.exp w).arg with ha | ha
        · rw [abs_of_nonneg ha, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ha
            (abs_lt.mp harg_lt).2.le)]
        · rw [abs_of_neg ha, Real.tan_neg, abs_of_nonpos]
          have hpos := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr ha.le)
            (by linarith [(abs_lt.mp harg_lt).1])
          rw [Real.tan_neg] at hpos
          linarith
      rwa [h_eq]
    by_contra hge
    have hle : θ ≤ |(Complex.exp w).arg| := not_lt.mp hge
    have hmono := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ0], hθpi⟩ ⟨by linarith [abs_nonneg (Complex.exp w).arg], harg_lt⟩ hle
    linarith

lemma re_pos_iff_exists_exp (τ : ℂ) :
    0 < τ.re ↔ ∃ w : ℂ, |w.im| < Real.pi / 2 ∧ Complex.exp w = τ := by
  constructor
  · intro hre
    have hτ_ne : τ ≠ 0 := fun h => by simp [h] at hre
    refine ⟨Complex.log τ, ?_, Complex.exp_log hτ_ne⟩
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  · rintro ⟨w, hw, rfl⟩
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hw).1, (abs_lt.mp hw).2⟩)

noncomputable def logTimeDamp (w : ℂ) : ℂ :=
  Complex.exp w / (1 + Complex.exp w) ^ 2

lemma re_one_add_exp_pos_of_abs_im_lt_pi_div_two {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    1 < (1 + Complex.exp w).re := by
  have hre : 0 < (Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hw).1, (abs_lt.mp hw).2⟩)
  simp [hre]

lemma one_add_exp_ne_zero_of_abs_im_lt_pi_div_two {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    1 + Complex.exp w ≠ 0 := by
  intro h
  have hre := re_one_add_exp_pos_of_abs_im_lt_pi_div_two hw
  rw [h, Complex.zero_re] at hre
  linarith

lemma differentiableOn_logTimeDamp :
    DifferentiableOn ℂ logTimeDamp { w : ℂ | |w.im| < Real.pi / 2 } := by
  intro w hw
  have hne : (1 + Complex.exp w) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (one_add_exp_ne_zero_of_abs_im_lt_pi_div_two hw)
  exact ((Complex.differentiable_exp.differentiableAt).div
    (((differentiableAt_const (1 : ℂ)).add Complex.differentiable_exp.differentiableAt).pow 2)
    hne).differentiableWithinAt

lemma norm_sq_one_add_of_re_pos {τ : ℂ} (hτ : 0 < τ.re) :
    1 + ‖τ‖ ^ 2 < ‖1 + τ‖ ^ 2 := by
  have h1 : ‖1 + τ‖ ^ 2 = (1 + τ.re) ^ 2 + τ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have h2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  nlinarith

lemma norm_logTimeDamp_mul_le {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    ‖logTimeDamp w‖ * (1 + ‖Complex.exp w‖ + ‖Complex.exp w‖⁻¹) ≤ 3 / 2 := by
  have hre : 0 < (Complex.exp w).re := (re_pos_iff_exists_exp _).mpr ⟨w, hw, rfl⟩
  have hnorm_pos : 0 < ‖Complex.exp w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero w)
  have hsq : 1 + ‖Complex.exp w‖ ^ 2 < ‖1 + Complex.exp w‖ ^ 2 :=
    norm_sq_one_add_of_re_pos hre
  have h_amgm : 2 * ‖Complex.exp w‖ ≤ 1 + ‖Complex.exp w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Complex.exp w‖ - 1)]
  have h_num : ‖Complex.exp w‖ * (1 + ‖Complex.exp w‖ + ‖Complex.exp w‖⁻¹) =
      1 + ‖Complex.exp w‖ + ‖Complex.exp w‖ ^ 2 := by
    field_simp [hnorm_pos.ne']
    ring
  have h_le : 1 + ‖Complex.exp w‖ + ‖Complex.exp w‖ ^ 2 ≤
      (3 / 2 : ℝ) * (1 + ‖Complex.exp w‖ ^ 2) := by
    linarith
  have h_den_pos : 0 < ‖1 + Complex.exp w‖ ^ 2 := by nlinarith [sq_nonneg ‖Complex.exp w‖]
  unfold logTimeDamp
  rw [norm_div, norm_pow, div_mul_eq_mul_div, h_num, div_le_iff₀ h_den_pos]
  nlinarith

lemma norm_logTimeDamp_le_half {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    ‖logTimeDamp w‖ ≤ 1 / 2 := by
  have hre : 0 < (Complex.exp w).re := (re_pos_iff_exists_exp _).mpr ⟨w, hw, rfl⟩
  have hsq : 1 + ‖Complex.exp w‖ ^ 2 < ‖1 + Complex.exp w‖ ^ 2 :=
    norm_sq_one_add_of_re_pos hre
  have h_amgm : 2 * ‖Complex.exp w‖ ≤ 1 + ‖Complex.exp w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Complex.exp w‖ - 1)]
  have h_den_pos : 0 < ‖1 + Complex.exp w‖ ^ 2 := by nlinarith [sq_nonneg ‖Complex.exp w‖]
  unfold logTimeDamp
  rw [norm_div, norm_pow, div_le_iff₀ h_den_pos]
  linarith

lemma one_add_exp_re_inv_mul_logTimeDamp_le {w : ℂ} {α : ℝ}
    (hα_lt : α < Real.pi / 2) (hw : |w.im| ≤ α) :
    ‖logTimeDamp w‖ * (1 + ((Complex.exp w).re)⁻¹) ≤ 2 / Real.cos α := by
  have hw_lt : |w.im| < Real.pi / 2 := lt_of_le_of_lt hw hα_lt
  have hcos_α_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg w.im], hα_lt⟩
  have hcos_le : Real.cos α ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hw_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [abs_nonneg w.im], hα_lt.le.trans (by linarith [Real.pi_pos])⟩ hw
  have hre_ge : ‖Complex.exp w‖ * Real.cos α ≤ (Complex.exp w).re := by
    rw [Complex.norm_exp, Complex.exp_re]
    exact mul_le_mul_of_nonneg_left hcos_le (Real.exp_pos _).le
  have hnorm_pos : 0 < ‖Complex.exp w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero w)
  have hre_inv : ((Complex.exp w).re)⁻¹ ≤ (Real.cos α)⁻¹ * ‖Complex.exp w‖⁻¹ := by
    rw [← mul_inv, mul_comm]
    exact inv_anti₀ (mul_pos hnorm_pos hcos_α_pos) hre_ge
  have hcos_le_one : Real.cos α ≤ 1 := Real.cos_le_one α
  have h1_le : (1 : ℝ) ≤ (Real.cos α)⁻¹ := (one_le_inv₀ hcos_α_pos).mpr hcos_le_one
  have h_sum : 1 + ((Complex.exp w).re)⁻¹ ≤
      (Real.cos α)⁻¹ * (1 + ‖Complex.exp w‖ + ‖Complex.exp w‖⁻¹) := by
    nlinarith [norm_nonneg (Complex.exp w), inv_nonneg.mpr hcos_α_pos.le]
  have h_base := norm_logTimeDamp_mul_le hw_lt
  calc ‖logTimeDamp w‖ * (1 + ((Complex.exp w).re)⁻¹)
      ≤ ‖logTimeDamp w‖ * ((Real.cos α)⁻¹ * (1 + ‖Complex.exp w‖ + ‖Complex.exp w‖⁻¹)) :=
        mul_le_mul_of_nonneg_left h_sum (norm_nonneg _)
    _ = (Real.cos α)⁻¹ * (‖logTimeDamp w‖ * (1 + ‖Complex.exp w‖ + ‖Complex.exp w‖⁻¹)) := by ring
    _ ≤ (Real.cos α)⁻¹ * (3 / 2) :=
        mul_le_mul_of_nonneg_left h_base (inv_nonneg.mpr hcos_α_pos.le)
    _ ≤ (Real.cos α)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hcos_α_pos.le)
    _ = 2 / Real.cos α := by rw [div_eq_mul_inv, mul_comm]

end Phase1LogTime


end QFT
