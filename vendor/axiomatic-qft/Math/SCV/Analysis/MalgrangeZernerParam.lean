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
import Math.SCV.Analysis.MalgrangeZernerBounds

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

open Real FiniteDimensional VectorFourier in
lemma fourier_inversion_nd {N : ℕ} (φ : (Fin N → ℝ) → ℂ) (x₀ : Fin N → ℝ)
    (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    (hφ_hat_int : Integrable (fourierTransformND φ) volume) :
    ((2 * Real.pi)⁻¹ : ℂ) ^ N *
      (∫ ξ : Fin N → ℝ, fourierTransformND φ ξ *
        Complex.exp (I * ∑ j : Fin N, (x₀ j : ℂ) * (ξ j : ℂ))) = φ x₀ := by
  let f : EuclideanSpace ℝ (Fin N) → ℂ := fun v => φ v
  have h_euc_int_iff : ∀ g : (Fin N → ℝ) → ℂ,
      Integrable (fun v : EuclideanSpace ℝ (Fin N) => g v) volume ↔ Integrable g volume :=
    fun g =>
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)
  have h_euc_int_eq : ∀ g : (Fin N → ℝ) → ℂ,
      ∫ v : EuclideanSpace ℝ (Fin N), g v = ∫ x : Fin N → ℝ, g x :=
    fun g => (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integral_comp' g
  have h_F_eq : ∀ w : EuclideanSpace ℝ (Fin N),
      𝓕 f w = fourierTransformND φ (((2 * Real.pi) • w : EuclideanSpace ℝ (Fin N))) := by
    intro w
    rw [fourier_eq']
    dsimp [fourierTransformND, f]
    rw [← h_euc_int_eq]
    congr 1
    ext v
    rw [mul_comm]
    congr 1
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have h_arg : (↑(-2 * Real.pi * ∑ x : Fin N, w.ofLp x * v.ofLp x) : ℂ) * I =
        -I * ∑ j : Fin N, (v.ofLp j : ℂ) *
          (((2 * Real.pi) • w : EuclideanSpace ℝ (Fin N)).ofLp j : ℂ) := by
      change (↑(-2 * Real.pi * ∑ x : Fin N, w.ofLp x * v.ofLp x) : ℂ) * I =
        -I * ∑ j : Fin N, (v.ofLp j : ℂ) * (((2 * Real.pi) * w.ofLp j : ℝ) : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact h_arg
  have hf_cont : Continuous f := hφ_cont.comp (PiLp.continuous_ofLp (p := 2) (β := fun _ => ℝ))
  have hf_int : Integrable f volume := (h_euc_int_iff φ).2 hφ_int
  have h_2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h_F_int : Integrable (𝓕 f) volume := by
    have h1 : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin N) => fourierTransformND φ ξ) volume :=
      (h_euc_int_iff (fourierTransformND φ)).2 hφ_hat_int
    have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin N) =>
        fourierTransformND φ (((2 * Real.pi) • w : EuclideanSpace ℝ (Fin N)))) volume :=
      h1.comp_smul h_2pi_ne
    have h_fn : 𝓕 f = fun w : EuclideanSpace ℝ (Fin N) =>
        fourierTransformND φ (((2 * Real.pi) • w : EuclideanSpace ℝ (Fin N))) :=
      funext h_F_eq
    rwa [h_fn]
  have h_inv_at := congr_fun (Continuous.fourierInv_fourier_eq hf_cont hf_int h_F_int)
    (WithLp.toLp 2 x₀)
  change _ = f (WithLp.toLp 2 x₀)
  rw [← h_inv_at, fourierInv_eq]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  let H_fin : (Fin N → ℝ) → ℂ := fun ξ =>
    fourierTransformND φ ξ * Complex.exp (I * ∑ j : Fin N, (x₀ j : ℂ) * (ξ j : ℂ))
  let H : EuclideanSpace ℝ (Fin N) → ℂ := fun ξ => H_fin ξ
  have h_int_H : (∫ w : EuclideanSpace ℝ (Fin N),
      Complex.exp (↑(2 * Real.pi * ⟪w, WithLp.toLp 2 x₀⟫) * I) * 𝓕 f w) =
      ∫ w : EuclideanSpace ℝ (Fin N), H ((2 * Real.pi) • w) := by
    congr 1
    ext w
    rw [h_F_eq w]
    dsimp [H, H_fin]
    rw [mul_comm]
    congr 1
    congr 1
    change (↑(2 * Real.pi * ⟪w, WithLp.toLp 2 x₀⟫) : ℂ) * I =
      I * ∑ j : Fin N, (x₀ j : ℂ) * (((2 * Real.pi) * w.ofLp j : ℝ) : ℂ)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_int_H]
  have hR : 0 ≤ 2 * Real.pi := by positivity
  have h_smul := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) H (2 * Real.pi) (hR := hR)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  rw [hdim] at h_smul
  rw [h_smul, h_euc_int_eq H_fin]
  simp only [Complex.real_smul, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

noncomputable def mzGaussianDamped {N : ℕ} (f₀ : (Fin N → ℝ) → ℂ) (ε : ℝ)
    (x : Fin N → ℝ) : ℂ :=
  f₀ x * Complex.exp (-↑ε * ∑ j : Fin N, (x j : ℂ) ^ 2)

lemma norm_mzGaussianKernel {N : ℕ} (ε : ℝ) (z : Fin N → ℂ) :
    ‖Complex.exp (-↑ε * ∑ j : Fin N, (z j) ^ 2)‖ =
      Real.exp (-ε * ∑ j : Fin N, (z j).re ^ 2) *
        Real.exp (ε * ∑ j : Fin N, (z j).im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  have h_re : (-↑ε * ∑ j : Fin N, (z j) ^ 2).re =
      -ε * ∑ j : Fin N, ((z j) ^ 2).re := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_mul, Complex.re_sum]
  rw [h_re]
  have h_sq : ∀ j : Fin N, ((z j) ^ 2).re = (z j).re ^ 2 - (z j).im ^ 2 := by
    intro j
    rw [sq, Complex.mul_re, sq, sq]
  simp_rw [h_sq, Finset.sum_sub_distrib]
  ring

lemma integrable_mzGaussian_real (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Fin N → ℝ => ∏ j : Fin N, Real.exp (-ε * (x j) ^ 2)) volume :=
  Integrable.fintype_prod (f := fun _ : Fin N => fun t : ℝ => Real.exp (-ε * t ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hε)

lemma integrable_exp_neg_abs_sum (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Fin N → ℝ => Real.exp (-c * ∑ j : Fin N, |ξ j|)) volume := by
  have h_eq : (fun ξ : Fin N → ℝ => Real.exp (-c * ∑ j : Fin N, |ξ j|)) =
      fun ξ => ∏ j : Fin N, Real.exp (-c * |ξ j|) := by
    ext ξ
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [h_eq]
  exact Integrable.fintype_prod (f := fun _ : Fin N => fun t : ℝ => Real.exp (-c * |t|))
    (fun _ => Bochner.integrable_exp_neg_abs hc)

lemma integrable_exp_neg_abs_sum_mul_abs (N : ℕ) (m : Fin N) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Fin N → ℝ => Real.exp (-c * ∑ j : Fin N, |ξ j|) * |ξ m|) volume := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h_dom : Integrable
      (fun ξ : Fin N → ℝ => (2 / c + 1) * Real.exp (-(c / 2) * ∑ j : Fin N, |ξ j|)) volume :=
    (integrable_exp_neg_abs_sum N hc2).const_mul (2 / c + 1)
  have h_cont : Continuous
      (fun ξ : Fin N → ℝ => Real.exp (-c * ∑ j : Fin N, |ξ j|) * |ξ m|) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).abs))).mul (continuous_apply m).abs
  refine h_dom.mono' h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have h_nn : 0 ≤ Real.exp (-c * ∑ j : Fin N, |ξ j|) * |ξ m| := by positivity
  rw [Real.norm_of_nonneg h_nn]
  have h_poly : |ξ m| ≤ (2 / c + 1) * Real.exp (c / 2 * |ξ m|) := by
    have hp := Bochner.poly_le_exp_half c hc (ξ m)
    linarith
  have h_le_sum : |ξ m| ≤ ∑ j : Fin N, |ξ j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ m)
  have h_exp_le : Real.exp (c / 2 * |ξ m|) ≤ Real.exp (c / 2 * ∑ j : Fin N, |ξ j|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_le_sum hc2.le)
  calc Real.exp (-c * ∑ j : Fin N, |ξ j|) * |ξ m|
      ≤ Real.exp (-c * ∑ j : Fin N, |ξ j|) *
          ((2 / c + 1) * Real.exp (c / 2 * ∑ j : Fin N, |ξ j|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact h_poly.trans (mul_le_mul_of_nonneg_left h_exp_le (by positivity))
    _ = (2 / c + 1) *
          (Real.exp (-c * ∑ j : Fin N, |ξ j|) * Real.exp (c / 2 * ∑ j : Fin N, |ξ j|)) := by ring
    _ = (2 / c + 1) * Real.exp (-(c / 2) * ∑ j : Fin N, |ξ j|) := by
        rw [← Real.exp_add]
        congr 2
        ring

lemma integrable_mzGaussianDamped {N : ℕ} {f₀ : (Fin N → ℝ) → ℂ} {M ε : ℝ}
    (_hM : 0 ≤ M) (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M) (hε : 0 < ε) :
    Integrable (mzGaussianDamped f₀ ε) volume := by
  have h_dom : Integrable
      (fun x : Fin N → ℝ => M * ∏ j : Fin N, Real.exp (-ε * (x j) ^ 2)) volume :=
    (integrable_mzGaussian_real N hε).const_mul M
  have h_cont : Continuous (mzGaussianDamped f₀ ε) := by
    refine hf₀_cont.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    exact continuous_finsetSum Finset.univ fun j _ =>
      (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2
  refine h_dom.mono' h_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  dsimp [mzGaussianDamped]
  rw [norm_mul, norm_mzGaussianKernel]
  have h_im0 : (∑ j : Fin N, ((x j : ℂ)).im ^ 2) = 0 := by simp
  have h_re_eq : (∑ j : Fin N, ((x j : ℂ)).re ^ 2) = ∑ j : Fin N, (x j) ^ 2 := by simp
  rw [h_im0, mul_zero, Real.exp_zero, mul_one, h_re_eq]
  have h_prod : Real.exp (-ε * ∑ j : Fin N, (x j) ^ 2) =
      ∏ j : Fin N, Real.exp (-ε * (x j) ^ 2) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [h_prod]
  exact mul_le_mul_of_nonneg_right (hf₀_bdd x)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

lemma mz_fourier_bound_coord {n : ℕ} {α M : ℝ} (_hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (_hf₀_cont : Continuous f₀) (_hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ),
      f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ (m : Fin (n + 1)), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ),
      DifferentiableOn ℂ (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w))
        { w : ℂ | |w.im| < α })
    {ε β : ℝ} (hε : 0 < ε) (hβ_pos : 0 < β) (hβ_lt : β < α)
    (m : Fin (n + 1)) (ξ : Fin (n + 1) → ℝ) :
    ‖fourierTransformND (mzGaussianDamped f₀ ε) ξ‖ ≤
      (M * Real.exp (ε * β ^ 2) *
        ∫ x : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2)) *
        Real.exp (-β * |ξ m|) := by
  classical
  let b : ℝ := if 0 ≤ ξ m then -β else β
  have hb_abs : |b| = β := by
    dsimp [b]
    split_ifs <;> simp [abs_of_pos hβ_pos]
  have hb_lt : |b| < α := by rwa [hb_abs]
  have hb_xi : b * ξ m = -β * |ξ m| := by
    dsimp [b]
    split_ifs with hxi
    · rw [abs_of_nonneg hxi]
    · push Not at hxi
      rw [abs_of_neg hxi]; ring
  let z_sh : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℂ) := fun x y =>
    Function.update (fun j => (x j : ℂ)) m ((x m : ℂ) + I * (y : ℂ))
  let G_y : ℝ → (Fin (n + 1) → ℝ) → ℂ := fun y x =>
    f_br m (z_sh x y) *
      Complex.exp (-↑ε * ∑ j : Fin (n + 1), (z_sh x y j) ^ 2) *
      Complex.exp (-I * ∑ j : Fin (n + 1), (z_sh x y j) * (ξ j : ℂ))
  have hz_sh_mem : ∀ (x : Fin (n + 1) → ℝ) {y : ℝ}, |y| < α →
      z_sh x y ∈ FlatStrip (n + 1) α m := by
    intro x y hy
    refine ⟨?_, fun j hj => ?_⟩
    · simp [z_sh, hy]
    · simp [z_sh, hj]
  have hG_norm_le : ∀ {y : ℝ}, |y| ≤ β → ∀ x : Fin (n + 1) → ℝ,
      ‖G_y y x‖ ≤ (M * Real.exp (ε * β ^ 2) * Real.exp (y * ξ m)) *
        ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2) := by
    intro y hy x
    have hy_lt : |y| < α := lt_of_le_of_lt hy hβ_lt
    dsimp [G_y]
    rw [norm_mul, norm_mul, norm_mzGaussianKernel, Complex.norm_exp]
    have hf_le : ‖f_br m (z_sh x y)‖ ≤ M := h_bdd_br m _ (hz_sh_mem x hy_lt)
    have h_re_sum : (∑ j : Fin (n + 1), (z_sh x y j).re ^ 2) = ∑ j : Fin (n + 1), (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjm : j = m
      · subst hjm; simp [z_sh]
      · simp [z_sh, hjm]
    have h_im_sum : (∑ j : Fin (n + 1), (z_sh x y j).im ^ 2) = y ^ 2 := by
      rw [Finset.sum_eq_single m]
      · simp [z_sh]
      · intro j _ hjm; simp [z_sh, hjm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have h_phase_re : (-I * ∑ j : Fin (n + 1), z_sh x y j * (ξ j : ℂ)).re = y * ξ m := by
      rw [Finset.mul_sum, Complex.re_sum, Finset.sum_eq_single m]
      · simp [z_sh]
      · intro j _ hjm
        simp [z_sh, hjm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    rw [h_re_sum, h_im_sum, h_phase_re]
    have h_prod : Real.exp (-ε * ∑ j : Fin (n + 1), (x j) ^ 2) =
        ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [h_prod]
    have hy_sq : y ^ 2 ≤ β ^ 2 := by
      have := mul_le_mul hy hy (abs_nonneg y) hβ_pos.le
      rwa [← sq, ← sq, sq_abs] at this
    have hexp_im : Real.exp (ε * y ^ 2) ≤ Real.exp (ε * β ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_sq hε.le)
    calc ‖f_br m (z_sh x y)‖ *
          ((∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2)) * Real.exp (ε * y ^ 2)) *
          Real.exp (y * ξ m)
        = (‖f_br m (z_sh x y)‖ * Real.exp (ε * y ^ 2) * Real.exp (y * ξ m)) *
            ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2) := by ring
      _ ≤ (M * Real.exp (ε * β ^ 2) * Real.exp (y * ξ m)) *
            ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hf_le hexp_im (Real.exp_pos _).le hM
  have hG_int : ∀ {y : ℝ}, |y| ≤ β → Integrable (G_y y) volume := by
    intro y hy
    have hy_lt : |y| < α := lt_of_le_of_lt hy hβ_lt
    have hz_cont : Continuous (fun x : Fin (n + 1) → ℝ => z_sh x y) := by
      refine continuous_pi fun j => ?_
      by_cases hjm : j = m
      · subst hjm
        simp only [z_sh, Function.update_self]
        exact (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const
      · simp only [z_sh, Function.update_of_ne hjm]
        exact Complex.continuous_ofReal.comp (continuous_apply j)
    have h_cont : Continuous (G_y y) := by
      refine Continuous.mul
        (Continuous.mul ((h_cont_br m).comp_continuous hz_cont (fun x => hz_sh_mem x hy_lt)) ?_) ?_
      · refine Complex.continuous_exp.comp (continuous_const.mul ?_)
        exact continuous_finsetSum Finset.univ fun j _ =>
          ((continuous_apply j).comp hz_cont).pow 2
      · refine Complex.continuous_exp.comp (continuous_const.mul ?_)
        exact continuous_finsetSum Finset.univ fun j _ =>
          ((continuous_apply j).comp hz_cont).mul continuous_const
    refine ((integrable_mzGaussian_real (n + 1) hε).const_mul
      (M * Real.exp (ε * β ^ 2) * Real.exp (y * ξ m))).mono'
      h_cont.aestronglyMeasurable (Filter.Eventually.of_forall (hG_norm_le hy))
  have hG0_eq : fourierTransformND (mzGaussianDamped f₀ ε) ξ = ∫ x, G_y 0 x := by
    dsimp [fourierTransformND, mzGaussianDamped, G_y]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x => ?_)
    dsimp only
    have hz0 : z_sh x 0 = fun j => (x j : ℂ) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [z_sh]
      · simp [z_sh, hjm]
    rw [hz0, h_real m x, mul_assoc]
  let mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) m).symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) m).symm
  have he_upd : ∀ (s : ℝ) (x' : Fin n → ℝ), e (s, x') = Function.update (e (0, x')) m s := by
    intro s x'
    ext j
    by_cases hjm : j = m
    · subst hjm
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjm
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
  have h_shift_eq : ∫ x, G_y 0 x = ∫ x, G_y b x := by
    have h0_int : Integrable (fun p : ℝ × (Fin n → ℝ) => G_y 0 (e p)) (volume.prod volume) :=
      (mp.integrable_comp_emb e.measurableEmbedding).mpr (hG_int (by simp [hβ_pos.le]))
    have hb_int : Integrable (fun p : ℝ × (Fin n → ℝ) => G_y b (e p)) (volume.prod volume) :=
      (mp.integrable_comp_emb e.measurableEmbedding).mpr (hG_int (by rw [hb_abs]))
    rw [← mp.integral_comp' (G_y 0), ← mp.integral_comp' (G_y b)]
    change (∫ p : ℝ × (Fin n → ℝ), G_y 0 (e p) ∂(volume.prod volume)) =
      ∫ p : ℝ × (Fin n → ℝ), G_y b (e p) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ h0_int, MeasureTheory.integral_prod _ hb_int,
      MeasureTheory.integral_integral_swap (f := fun s x' => G_y 0 (e (s, x'))) h0_int,
      MeasureTheory.integral_integral_swap (f := fun s x' => G_y b (e (s, x'))) hb_int]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x' => ?_)
    dsimp only
    let x₀ : Fin (n + 1) → ℝ := e (0, x')
    let g_sl : ℂ → ℂ := fun w =>
      f_br m (Function.update (fun j => (x₀ j : ℂ)) m w) *
        Complex.exp (-↑ε * ∑ j : Fin (n + 1),
          (Function.update (fun j => (x₀ j : ℂ)) m w j) ^ 2) *
        Complex.exp (-I * ∑ j : Fin (n + 1),
          (Function.update (fun j => (x₀ j : ℂ)) m w j) * (ξ j : ℂ))
    have h_sl_eq : ∀ y : ℝ, ∀ s : ℝ, G_y y (e (s, x')) = g_sl (↑s + I * ↑y) := by
      intro y s
      dsimp [G_y, g_sl, z_sh]
      have h_u : Function.update (fun j => (e (s, x') j : ℂ)) m (↑(e (s, x') m) + I * ↑y) =
          Function.update (fun j => (x₀ j : ℂ)) m (↑s + I * ↑y) := by
        rw [he_upd s x']
        ext j
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm, x₀]
      rw [h_u]
    simp_rw [h_sl_eq 0, h_sl_eq b]
    have huIcc_sub : ∀ w : ℂ, w.im ∈ uIcc 0 b → |w.im| ≤ β := by
      intro w hw
      rw [uIcc] at hw
      rw [abs_le]
      have hb_le : -β ≤ b ∧ b ≤ β := abs_le.mp (le_of_eq hb_abs)
      exact ⟨(le_min (by linarith) hb_le.1).trans hw.1, hw.2.trans (max_le hβ_pos.le hb_le.2)⟩
    have hg_holo : DifferentiableOn ℂ g_sl {w : ℂ | w.im ∈ uIcc 0 b} := by
      have h_sub : {w : ℂ | w.im ∈ uIcc 0 b} ⊆ {w : ℂ | |w.im| < α} :=
        fun w hw => lt_of_le_of_lt (huIcc_sub w hw) hβ_lt
      have h_upd_diff : Differentiable ℂ
          (fun w : ℂ => Function.update (fun j => (x₀ j : ℂ)) m w) := by
        refine differentiable_pi.mpr fun j => ?_
        by_cases hjm : j = m
        · subst hjm; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne hjm]; exact differentiable_const _
      refine (((h_holo_br m x₀).mono h_sub).mul ?_).mul ?_
      · refine (Complex.differentiable_exp.comp (differentiable_const _ |>.mul ?_)).differentiableOn
        exact Differentiable.fun_sum fun j _ => (differentiable_pi.mp h_upd_diff j).fun_pow 2
      · refine (Complex.differentiable_exp.comp (differentiable_const _ |>.mul ?_)).differentiableOn
        exact Differentiable.fun_sum fun j _ =>
          (differentiable_pi.mp h_upd_diff j).mul (differentiable_const _)
    have hg_bd : ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc 0 b → ‖g_sl w‖ ≤ C * Real.exp (-ε * w.re ^ 2) := by
      let K_xi := Real.exp (β * |ξ m|)
      refine ⟨M * Real.exp (ε * β ^ 2) * K_xi, fun w hw => ?_⟩
      have hw_le : |w.im| ≤ β := huIcc_sub w hw
      have hw_eq : w = ↑w.re + I * ↑w.im := by rw [mul_comm I, Complex.re_add_im]
      have hg_eq : g_sl w = G_y w.im (Function.update x₀ m w.re) := by
        dsimp [G_y, g_sl, z_sh]
        have h_u : Function.update (fun j => (Function.update x₀ m w.re j : ℂ)) m
            (↑(Function.update x₀ m w.re m) + I * ↑w.im) =
            Function.update (fun j => (x₀ j : ℂ)) m w := by
          ext j
          by_cases hjm : j = m
          · subst hjm; simp [← hw_eq]
          · simp [hjm]
        rw [h_u]
      rw [hg_eq]
      have h1 := hG_norm_le hw_le (Function.update x₀ m w.re)
      have h_prod_le : (∏ j : Fin (n + 1), Real.exp (-ε * (Function.update x₀ m w.re j) ^ 2)) ≤
          Real.exp (-ε * w.re ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [Function.update_self]
        refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        refine Finset.prod_le_one₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (Function.update x₀ m w.re j) ^ 2 := sq_nonneg _
        nlinarith
      have h_xi_le : Real.exp (w.im * ξ m) ≤ K_xi := by
        apply Real.exp_le_exp.mpr
        calc w.im * ξ m ≤ |w.im * ξ m| := le_abs_self _
          _ = |w.im| * |ξ m| := abs_mul _ _
          _ ≤ β * |ξ m| := mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
      calc ‖G_y w.im (Function.update x₀ m w.re)‖
          ≤ (M * Real.exp (ε * β ^ 2) * Real.exp (w.im * ξ m)) *
              ∏ j : Fin (n + 1), Real.exp (-ε * (Function.update x₀ m w.re j) ^ 2) := h1
        _ ≤ (M * Real.exp (ε * β ^ 2) * K_xi) * Real.exp (-ε * w.re ^ 2) := by
            refine mul_le_mul ?_ h_prod_le
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
            exact mul_le_mul_of_nonneg_left h_xi_le (by positivity)
    exact Bochner.fourier_shift_1d_eps_uIcc 0 b ε hε g_sl hg_holo hg_bd
  rw [hG0_eq, h_shift_eq]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have h_int_bd : ∫ x, ‖G_y b x‖ ≤
      ∫ x : Fin (n + 1) → ℝ,
        (M * Real.exp (ε * β ^ 2) * Real.exp (b * ξ m)) *
          ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_mzGaussian_real (n + 1) hε).const_mul _)
      (Filter.Eventually.of_forall (hG_norm_le (le_of_eq hb_abs)))
  refine h_int_bd.trans ?_
  rw [MeasureTheory.integral_const_mul, hb_xi]
  exact le_of_eq (by ring)

lemma mz_fourier_phase_domination {n : ℕ} {α : ℝ}
    {C_β β δ : ℝ} (hC_nn : 0 ≤ C_β) (hδ_pos : 0 < δ)
    {g_hat : (Fin (n + 1) → ℝ) → ℂ}
    (h_coord : ∀ (m : Fin (n + 1)) (ξ : Fin (n + 1) → ℝ),
      ‖g_hat ξ‖ ≤ C_β * Real.exp (-β * |ξ m|))
    {w : Fin (n + 1) → ℂ}
    (hw_sum : ∑ m : Fin (n + 1), |(w m).im| ≤ β - ((n + 1 : ℕ) : ℝ) * δ)
    (_hα : 0 < α) (ξ : Fin (n + 1) → ℝ) :
    ‖g_hat ξ * Complex.exp (I * ∑ m : Fin (n + 1), w m * (ξ m : ℂ))‖ ≤
      C_β * Real.exp (-δ * ∑ m : Fin (n + 1), |ξ m|) := by
  obtain ⟨m₀, _, hm₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun m : Fin (n + 1) => |ξ m|) Finset.univ_nonempty
  rw [norm_mul, Complex.norm_exp]
  have h_re : (I * ∑ m : Fin (n + 1), w m * (ξ m : ℂ)).re =
      -∑ m : Fin (n + 1), (w m).im * ξ m := by
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Complex.mul_re]
  rw [h_re]
  have h_phase_le : -∑ m : Fin (n + 1), (w m).im * ξ m ≤
      (β - ((n + 1 : ℕ) : ℝ) * δ) * |ξ m₀| := by
    calc -∑ m : Fin (n + 1), (w m).im * ξ m
        = ∑ m : Fin (n + 1), (-(w m).im * ξ m) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m : Fin (n + 1), |(w m).im| * |ξ m| := by
          refine Finset.sum_le_sum fun m _ => ?_
          calc -(w m).im * ξ m ≤ |-(w m).im * ξ m| := le_abs_self _
            _ = |(w m).im| * |ξ m| := by rw [abs_mul, abs_neg]
      _ ≤ ∑ m : Fin (n + 1), |(w m).im| * |ξ m₀| :=
          Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (hm₀_max m (Finset.mem_univ m)) (abs_nonneg _)
      _ = (∑ m : Fin (n + 1), |(w m).im|) * |ξ m₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ (β - ((n + 1 : ℕ) : ℝ) * δ) * |ξ m₀| :=
          mul_le_mul_of_nonneg_right hw_sum (abs_nonneg _)
  have h_sum_xi : ∑ m : Fin (n + 1), |ξ m| ≤ ((n + 1 : ℕ) : ℝ) * |ξ m₀| := by
    calc ∑ m : Fin (n + 1), |ξ m|
        ≤ ∑ _m : Fin (n + 1), |ξ m₀| :=
          Finset.sum_le_sum fun m _ => hm₀_max m (Finset.mem_univ m)
      _ = ((n + 1 : ℕ) : ℝ) * |ξ m₀| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_exp_le : Real.exp (-β * |ξ m₀|) * Real.exp (-∑ m : Fin (n + 1), (w m).im * ξ m) ≤
      Real.exp (-δ * ∑ m : Fin (n + 1), |ξ m|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -β * |ξ m₀| + (-∑ m : Fin (n + 1), (w m).im * ξ m) ≤
        -(((n + 1 : ℕ) : ℝ) * δ * |ξ m₀|) := by linarith
    have h2 : δ * ∑ m : Fin (n + 1), |ξ m| ≤ δ * (((n + 1 : ℕ) : ℝ) * |ξ m₀|) :=
      mul_le_mul_of_nonneg_left h_sum_xi hδ_pos.le
    linarith
  calc ‖g_hat ξ‖ * Real.exp (-∑ m : Fin (n + 1), (w m).im * ξ m)
      ≤ (C_β * Real.exp (-β * |ξ m₀|)) * Real.exp (-∑ m : Fin (n + 1), (w m).im * ξ m) :=
        mul_le_mul_of_nonneg_right (h_coord m₀ ξ) (Real.exp_pos _).le
    _ = C_β * (Real.exp (-β * |ξ m₀|) * Real.exp (-∑ m : Fin (n + 1), (w m).im * ξ m)) := by ring
    _ ≤ C_β * Real.exp (-δ * ∑ m : Fin (n + 1), |ξ m|) :=
        mul_le_mul_of_nonneg_left h_exp_le hC_nn

noncomputable def mzFEps {N : ℕ} (f₀ : (Fin N → ℝ) → ℂ) (ε : ℝ) (z : Fin N → ℂ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) ^ N *
    ∫ ξ : Fin N → ℝ, fourierTransformND (mzGaussianDamped f₀ ε) ξ *
      Complex.exp (I * ∑ j : Fin N, z j * (ξ j : ℂ))

lemma continuous_fourierTransformND_of_integrable {N : ℕ} {φ : (Fin N → ℝ) → ℂ}
    (hφ : Integrable φ volume) :
    Continuous (fourierTransformND φ) := by
  unfold fourierTransformND
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x => ‖φ x‖)
    (fun ξ => ?_) (fun ξ => Filter.Eventually.of_forall fun x => ?_) hφ.norm
    (Filter.Eventually.of_forall fun x => ?_)
  · refine hφ.aestronglyMeasurable.mul ?_
    refine (Complex.continuous_exp.comp (continuous_const.mul ?_)).aestronglyMeasurable
    exact continuous_finsetSum Finset.univ fun j _ =>
      (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
  · rw [norm_mul, Complex.norm_exp]
    have h_re : (-I * ∑ j : Fin N, (x j : ℂ) * (ξ j : ℂ)).re = 0 := by
      rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_eq_zero fun j _ => by simp
    rw [h_re, Real.exp_zero, mul_one]
  · refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))

lemma mzFEps_holomorphic {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
      (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α})
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiableOn ℂ (mzFEps f₀ ε) (TubeDomain (Octahedron (n + 1) α)) := by
  let g_hat := fourierTransformND (mzGaussianDamped f₀ ε)
  have hg_cont : Continuous g_hat :=
    continuous_fourierTransformND_of_integrable
      (integrable_mzGaussianDamped hM hf₀_cont hf₀_bdd hε)
  have hU_open : IsOpen (TubeDomain (Octahedron (n + 1) α)) :=
    isOpen_TubeDomain (isOpen_Octahedron (n + 1) α)
  have h_loc_setup : ∀ z₀ ∈ TubeDomain (Octahedron (n + 1) α),
      ∃ (C_β δ η : ℝ), 0 ≤ C_β ∧ 0 < δ ∧ 0 < η ∧
        Metric.ball z₀ η ⊆ TubeDomain (Octahedron (n + 1) α) ∧
        ∀ w ∈ Metric.ball z₀ η, ∀ ξ : Fin (n + 1) → ℝ,
          ‖g_hat ξ * Complex.exp (I * ∑ j : Fin (n + 1), w j * (ξ j : ℂ))‖ ≤
            C_β * Real.exp (-δ * ∑ j : Fin (n + 1), |ξ j|) := by
    intro z₀ hz₀
    let S_y : ℝ := ∑ m : Fin (n + 1), |(z₀ m).im|
    have hSy_lt : S_y < α := hz₀
    have hSy_nn : 0 ≤ S_y := Finset.sum_nonneg fun m _ => abs_nonneg _
    let β : ℝ := (S_y + α) / 2
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hβ_lt : β < α := by dsimp [β]; linarith
    have hSy_lt_β : S_y < β := by dsimp [β]; linarith
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let δ : ℝ := (β - S_y) / (2 * ((n + 1 : ℕ) : ℝ))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hSy_lt_β) (mul_pos two_pos hN_pos)
    let C_β : ℝ := M * Real.exp (ε * β ^ 2) *
      ∫ x : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2)
    have hC_nn : 0 ≤ C_β :=
      mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
        (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have h_coord : ∀ m ξ, ‖g_hat ξ‖ ≤ C_β * Real.exp (-β * |ξ m|) :=
      fun m ξ => mz_fourier_bound_coord hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
        h_holo_br hε hβ_pos hβ_lt m ξ
    have hw_sum_of_ball : ∀ w ∈ Metric.ball z₀ δ,
        ∑ m : Fin (n + 1), |(w m).im| ≤ β - ((n + 1 : ℕ) : ℝ) * δ := by
      intro w hw
      have hw_dist : ‖w - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have h_each : ∀ m : Fin (n + 1), |(w m).im| ≤ |(z₀ m).im| + δ := by
        intro m
        have hdm : |(w m).im - (z₀ m).im| ≤ δ := by
          calc |(w m).im - (z₀ m).im| = |(w m - z₀ m).im| := by simp
            _ ≤ ‖w m - z₀ m‖ := Complex.abs_im_le_norm _
            _ ≤ ‖w - z₀‖ := norm_le_pi_norm (w - z₀) m
            _ ≤ δ := hw_dist.le
        linarith [abs_sub_abs_le_abs_sub (w m).im (z₀ m).im]
      calc ∑ m : Fin (n + 1), |(w m).im|
          ≤ ∑ m : Fin (n + 1), (|(z₀ m).im| + δ) := Finset.sum_le_sum fun m _ => h_each m
        _ = S_y + ((n + 1 : ℕ) : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = β - ((n + 1 : ℕ) : ℝ) * δ := by
            dsimp [δ]
            field_simp [hN_pos.ne']
            ring
    have h_sub_tube : Metric.ball z₀ δ ⊆ TubeDomain (Octahedron (n + 1) α) := by
      intro w hw
      change ∑ m : Fin (n + 1), |(w m).im| < α
      have h1 := hw_sum_of_ball w hw
      have h2 : 0 < ((n + 1 : ℕ) : ℝ) * δ := mul_pos hN_pos hδ_pos
      linarith
    refine ⟨C_β, δ, δ, hC_nn, hδ_pos, hδ_pos, h_sub_tube, fun w hw ξ => ?_⟩
    exact mz_fourier_phase_domination hC_nn hδ_pos h_coord (hw_sum_of_ball w hw) hα ξ
  have h_meas_integrand : ∀ w : Fin (n + 1) → ℂ,
      AEStronglyMeasurable
        (fun ξ : Fin (n + 1) → ℝ =>
          g_hat ξ * Complex.exp (I * ∑ j : Fin (n + 1), w j * (ξ j : ℂ))) volume := by
    intro w
    refine (hg_cont.mul
      (Complex.continuous_exp.comp (continuous_const.mul ?_))).aestronglyMeasurable
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))
  have h_cont : ContinuousOn (mzFEps f₀ ε) (TubeDomain (Octahedron (n + 1) α)) := by
    intro z₀ hz₀
    rcases h_loc_setup z₀ hz₀ with ⟨C_β, δ, η, _hC_nn, hδ_pos, hη_pos, _h_sub, h_bd⟩
    have h_cont_ball : ContinuousOn (mzFEps f₀ ε) (Metric.ball z₀ η) := by
      refine continuousOn_const.mul ?_
      let bd : (Fin (n + 1) → ℝ) → ℝ := fun ξ => C_β * Real.exp (-δ * ∑ j : Fin (n + 1), |ξ j|)
      have hbd_int : Integrable bd volume :=
        (integrable_exp_neg_abs_sum (n + 1) hδ_pos).const_mul C_β
      refine MeasureTheory.continuousOn_of_dominated (bound := bd)
        (fun w _ => h_meas_integrand w)
        (fun w hw => Filter.Eventually.of_forall (h_bd w hw)) hbd_int
        (Filter.Eventually.of_forall fun ξ => ?_)
      refine continuousOn_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul ?_)).continuousOn)
      exact continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).mul continuous_const
    exact (h_cont_ball.continuousAt (Metric.ball_mem_nhds z₀ hη_pos)).continuousWithinAt
  refine osgood_nd (n + 1) hU_open (mzFEps f₀ ε) h_cont ?_
  intro z₀ hz₀ m
  rcases h_loc_setup z₀ hz₀ with ⟨C_β, δ, η, _hC_nn, hδ_pos, hη_pos, _h_sub, h_bd⟩
  let F_sl : ℂ → (Fin (n + 1) → ℝ) → ℂ := fun u ξ =>
    g_hat ξ * Complex.exp (I * ∑ j : Fin (n + 1), Function.update z₀ m u j * (ξ j : ℂ))
  let F_sl' : ℂ → (Fin (n + 1) → ℝ) → ℂ := fun u ξ =>
    g_hat ξ * (Complex.exp (I * ∑ j : Fin (n + 1), Function.update z₀ m u j * (ξ j : ℂ)) *
      (I * (ξ m : ℂ)))
  have h_upd_ball : ∀ u ∈ Metric.ball (z₀ m) η, Function.update z₀ m u ∈ Metric.ball z₀ η := by
    intro u hu
    rw [Metric.mem_ball] at hu ⊢
    refine (dist_pi_lt_iff hη_pos).mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm; simpa using hu
    · simp [hjm, hη_pos]
  have h_hasDeriv : ∀ (ξ : Fin (n + 1) → ℝ) (u : ℂ),
      HasDerivAt (fun u' => F_sl u' ξ) (F_sl' u ξ) u := by
    intro ξ u
    dsimp [F_sl, F_sl']
    have h_sum_der : HasDerivAt
        (fun u' : ℂ => I * ∑ j : Fin (n + 1), Function.update z₀ m u' j * (ξ j : ℂ))
        (I * (ξ m : ℂ)) u := by
      have h_s : (fun u' : ℂ => ∑ j : Fin (n + 1), Function.update z₀ m u' j * (ξ j : ℂ)) =
          fun u' => u' * (ξ m : ℂ) +
            ∑ j ∈ Finset.univ.erase m, z₀ j * (ξ j : ℂ) := by
        ext u'
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h_s2 :
          (fun u' : ℂ => I * ∑ j : Fin (n + 1), Function.update z₀ m u' j * (ξ j : ℂ)) =
          fun u' => I * (u' * (ξ m : ℂ) + ∑ j ∈ Finset.univ.erase m, z₀ j * (ξ j : ℂ)) := by
        ext u'
        rw [congr_fun h_s u']
      rw [h_s2]
      have h1 : HasDerivAt
          (fun u' : ℂ => u' * (ξ m : ℂ) + ∑ j ∈ Finset.univ.erase m, z₀ j * (ξ j : ℂ))
          (1 * (ξ m : ℂ) + 0) u :=
        ((hasDerivAt_id u).mul_const (ξ m : ℂ)).add (hasDerivAt_const u _)
      simpa using h1.const_mul I
    exact h_sum_der.cexp.const_mul (g_hat ξ)
  have hF_int0 : Integrable (F_sl (z₀ m)) volume := by
    have hz_self : Function.update z₀ m (z₀ m) = z₀ := Function.update_eq_self m z₀
    refine ((integrable_exp_neg_abs_sum (n + 1) hδ_pos).const_mul C_β).mono'
      (by simpa [F_sl, hz_self] using h_meas_integrand z₀)
      (Filter.Eventually.of_forall fun ξ => ?_)
    simpa [F_sl, hz_self] using h_bd z₀ (Metric.mem_ball_self hη_pos) ξ
  have hF'_meas0 : AEStronglyMeasurable (F_sl' (z₀ m)) volume := by
    have hc_F' : Continuous (F_sl' (z₀ m)) := by
      refine hg_cont.mul ((Complex.continuous_exp.comp (continuous_const.mul ?_)).mul ?_)
      · exact continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply m))
    exact hc_F'.aestronglyMeasurable
  have h_int_der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F_sl) (F' := F_sl')
    (bound := fun ξ => C_β * (Real.exp (-δ * ∑ j : Fin (n + 1), |ξ j|) * |ξ m|))
    (s := Metric.ball (z₀ m) η)
    (Metric.ball_mem_nhds (z₀ m) hη_pos)
    (Filter.Eventually.of_forall fun u => h_meas_integrand (Function.update z₀ m u))
    hF_int0 hF'_meas0
    (Filter.Eventually.of_forall fun ξ u hu => by
      dsimp [F_sl']
      rw [← mul_assoc, norm_mul, norm_mul (I : ℂ), Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h_bd _ (h_upd_ball u hu) ξ) (abs_nonneg _))
    ((integrable_exp_neg_abs_sum_mul_abs (n + 1) m hδ_pos).const_mul C_β)
    (Filter.Eventually.of_forall fun ξ u _ => h_hasDeriv ξ u)).2
  exact (h_int_der.const_mul (((2 * Real.pi)⁻¹ : ℂ) ^ (n + 1))).differentiableAt

lemma mzFEps_eq_on_flatStrip {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
      (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α})
    {ε : ℝ} (hε : 0 < ε) (m : Fin (n + 1)) {z : Fin (n + 1) → ℂ}
    (hz : z ∈ FlatStrip (n + 1) α m) :
    mzFEps f₀ ε z = f_br m z * Complex.exp (-↑ε * ∑ j : Fin (n + 1), (z j) ^ 2) := by
  have hg_cont : Continuous (mzGaussianDamped f₀ ε) := by
    refine hf₀_cont.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    exact continuous_finsetSum Finset.univ fun j _ =>
      (Complex.continuous_ofReal.comp (continuous_apply j)).pow 2
  have hg_int : Integrable (mzGaussianDamped f₀ ε) volume :=
    integrable_mzGaussianDamped hM hf₀_cont hf₀_bdd hε
  have hg_hat_int : Integrable (fourierTransformND (mzGaussianDamped f₀ ε)) volume := by
    let β := α / 2
    have hβ_pos : 0 < β := half_pos hα
    have hβ_lt : β < α := half_lt_self hα
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let δ := β / ((n + 1 : ℕ) : ℝ)
    have hδ_pos : 0 < δ := div_pos hβ_pos hN_pos
    let C_β : ℝ := M * Real.exp (ε * β ^ 2) *
      ∫ x : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2)
    have hC_nn : 0 ≤ C_β :=
      mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
        (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have h_coord : ∀ k ξ,
        ‖fourierTransformND (mzGaussianDamped f₀ ε) ξ‖ ≤ C_β * Real.exp (-β * |ξ k|) :=
      fun k ξ => mz_fourier_bound_coord hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
        h_holo_br hε hβ_pos hβ_lt k ξ
    refine ((integrable_exp_neg_abs_sum (n + 1) hδ_pos).const_mul C_β).mono'
      (continuous_fourierTransformND_of_integrable hg_int).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have h_rhs0 : β - ((n + 1 : ℕ) : ℝ) * δ = 0 := by
      dsimp [δ]
      field_simp [hN_pos.ne']
      ring
    have h_zero := mz_fourier_phase_domination (w := 0) hC_nn hδ_pos h_coord
      (by rw [h_rhs0]; simp) hα ξ
    simpa using h_zero
  have h_real_eq : ∀ x : Fin (n + 1) → ℝ,
      mzFEps f₀ ε (fun j => (x j : ℂ)) = mzGaussianDamped f₀ ε x :=
    fun x => fourier_inversion_nd (mzGaussianDamped f₀ ε) x hg_cont hg_int hg_hat_int
  let x_re : Fin (n + 1) → ℝ := fun j => (z j).re
  let S_strip : Set ℂ := {w : ℂ | |w.im| < α}
  have hS_open : IsOpen S_strip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S_strip := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [S_strip, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hw₂
    · calc |a * w₁.im + b * w₂.im|
          ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
        _ < a * α + b * α := by
            have h1 := mul_lt_mul_of_pos_left hw₁ ha_pos
            have h2 := mul_le_mul_of_nonneg_left hw₂.le hb
            linarith
        _ = α := by linear_combination α * hab
  let γ : ℂ → (Fin (n + 1) → ℂ) := fun w => Function.update (fun j => (x_re j : ℂ)) m w
  have hγ_diff : Differentiable ℂ γ := by
    refine differentiable_pi.mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm; simp only [γ, Function.update_self]; exact differentiable_id
    · simp only [γ, Function.update_of_ne hjm]; exact differentiable_const _
  have hγ_maps : Set.MapsTo γ S_strip (TubeDomain (Octahedron (n + 1) α)) := by
    intro w hw
    change |w.im| < α at hw
    change ∑ j : Fin (n + 1), |(γ w j).im| < α
    rw [Finset.sum_eq_single m]
    · simpa [γ] using hw
    · intro j _ hjm; simp [γ, hjm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  let L₁ : ℂ → ℂ := fun w => mzFEps f₀ ε (γ w)
  let L₂ : ℂ → ℂ := fun w =>
    f_br m (γ w) * Complex.exp (-↑ε * ∑ j : Fin (n + 1), (γ w j) ^ 2)
  have hL₁_diff : DifferentiableOn ℂ L₁ S_strip :=
    (mzFEps_holomorphic hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
      h_holo_br hε).comp hγ_diff.differentiableOn hγ_maps
  have hL₂_diff : DifferentiableOn ℂ L₂ S_strip := by
    refine (h_holo_br m x_re).mul ?_
    refine (Complex.differentiable_exp.comp (differentiable_const _ |>.mul ?_)).differentiableOn
    exact Differentiable.fun_sum fun j _ => (differentiable_pi.mp hγ_diff j).fun_pow 2
  have hL₁_an : AnalyticOnNhd ℂ L₁ S_strip :=
    hS_open.analyticOn_iff_analyticOnNhd.mp (hL₁_diff.analyticOn hS_open)
  have hL₂_an : AnalyticOnNhd ℂ L₂ S_strip :=
    hS_open.analyticOn_iff_analyticOnNhd.mp (hL₂_diff.analyticOn hS_open)
  have h0_S : (0 : ℂ) ∈ S_strip := by simp [S_strip, hα]
  have h_real_1d : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), L₁ (t : ℂ) = L₂ (t : ℂ) := by
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp [L₁, L₂]
    have hγ_real : γ (t : ℂ) = fun j => (Function.update x_re m t j : ℂ) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [γ]
      · simp [γ, hjm]
    rw [hγ_real, h_real_eq (Function.update x_re m t), h_real m (Function.update x_re m t)]
    rfl
  have h_nhds := Analysis.analytic_nhds_eq_of_real_eq_1D L₁ L₂ 0
    (hL₁_an 0 h0_S) (hL₂_an 0 h0_S) h_real_1d
  have h_ne_bot : (𝓝[≠] (0 : ℂ)).NeBot := PerfectSpace.not_isolated 0
  have h_ev_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), L₁ w = L₂ w := nhdsWithin_le_nhds h_nhds
  have h_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), L₁ w = L₂ w := h_ev_ne.frequently
  have h_eqOn := hL₁_an.eqOn_of_preconnected_of_frequently_eq hL₂_an
    hS_conv.isPreconnected h0_S h_freq
  have hzm_S : z m ∈ S_strip := hz.1
  have hγ_zm : γ (z m) = z := by
    ext j
    by_cases hjm : j = m
    · subst hjm; simp [γ]
    · simp only [γ, Function.update_of_ne hjm, x_re]
      have hj_eq := Complex.re_add_im (z j)
      rw [hz.2 j hjm] at hj_eq
      simpa using hj_eq
  have h_at := h_eqOn hzm_S
  dsimp [L₁, L₂] at h_at
  rwa [hγ_zm] at h_at

def OctaSubTube (N : ℕ) (α : ℝ) (A : Finset (Fin N)) : Set (Fin N → ℂ) :=
  { z | (∑ m : Fin N, |(z m).im| < α) ∧ ∀ j : Fin N, j ∉ A → (z j).im = 0 }

noncomputable def mzSweepLine {N : ℕ} (z : Fin N → ℂ) (m₁ m₂ : Fin N)
    (s₁ s₂ : ℝ) (w : ℂ) : Fin N → ℂ :=
  fun j =>
    if j = m₁ then z m₁ + (s₁ : ℂ) * w
    else if j = m₂ then z m₂ - (s₂ : ℂ) * w
    else z j

lemma differentiable_mzSweepLine {N : ℕ} (z : Fin N → ℂ) (m₁ m₂ : Fin N) (s₁ s₂ : ℝ) :
    Differentiable ℂ (mzSweepLine z m₁ m₂ s₁ s₂) := by
  refine differentiable_pi.mpr fun j => ?_
  dsimp [mzSweepLine]
  split_ifs
  · exact (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  · exact (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  · exact differentiable_const _

lemma mzSweepLine_zero {N : ℕ} (z : Fin N → ℂ) (m₁ m₂ : Fin N) (s₁ s₂ : ℝ) :
    mzSweepLine z m₁ m₂ s₁ s₂ 0 = z := by
  ext j
  dsimp [mzSweepLine]
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2; simp
  · rfl

lemma mzSweepLine_im_sum {N : ℕ} {z : Fin N → ℂ} {m₁ m₂ : Fin N} (hne : m₁ ≠ m₂)
    (hy₁ : (z m₁).im ≠ 0) (hy₂ : (z m₂).im ≠ 0) :
    let s₁ : ℝ := if 0 < (z m₁).im then 1 else -1
    let s₂ : ℝ := if 0 < (z m₂).im then 1 else -1
    let t₁ : ℝ := -|(z m₁).im|
    let t₂ : ℝ := |(z m₂).im|
    (∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ →
      ∑ j : Fin N, |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im| = ∑ j : Fin N, |(z j).im|) ∧
    (∀ (σ : ℝ), 0 < σ → ∀ w : ℂ, w.im ∈ Set.Ioo (t₁ - σ) (t₂ + σ) →
      ∑ j : Fin N, |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im| <
        (∑ j : Fin N, |(z j).im|) + 2 * σ) ∧
    (∀ w : ℂ, w.im = t₁ → (mzSweepLine z m₁ m₂ s₁ s₂ w m₁).im = 0) ∧
    (∀ w : ℂ, w.im = t₂ → (mzSweepLine z m₁ m₂ s₁ s₂ w m₂).im = 0) := by
  intro s₁ s₂ t₁ t₂
  have hs₁_sq : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> ring
  have hs₂_sq : s₂ * s₂ = 1 := by dsimp [s₂]; split_ifs <;> ring
  have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
  have hs₁_val : (z m₁).im = s₁ * |(z m₁).im| := by
    dsimp [s₁]
    split_ifs with h1
    · rw [abs_of_pos h1, one_mul]
    · have h1' : (z m₁).im < 0 := lt_of_le_of_ne (le_of_not_gt h1) hy₁
      rw [abs_of_neg h1']; ring
  have hs₂_val : (z m₂).im = s₂ * |(z m₂).im| := by
    dsimp [s₂]
    split_ifs with h2
    · rw [abs_of_pos h2, one_mul]
    · have h2' : (z m₂).im < 0 := lt_of_le_of_ne (le_of_not_gt h2) hy₂
      rw [abs_of_neg h2']; ring
  have h_im_m1 : ∀ w : ℂ, (mzSweepLine z m₁ m₂ s₁ s₂ w m₁).im = (z m₁).im + s₁ * w.im := by
    intro w; simp [mzSweepLine]
  have h_im_m2 : ∀ w : ℂ, (mzSweepLine z m₁ m₂ s₁ s₂ w m₂).im = (z m₂).im - s₂ * w.im := by
    intro w; simp [mzSweepLine, hne.symm]
  have h_im_other : ∀ (j : Fin N), j ≠ m₁ → j ≠ m₂ →
      ∀ w : ℂ, (mzSweepLine z m₁ m₂ s₁ s₂ w j).im = (z j).im := by
    intro j hj1 hj2 w; simp [mzSweepLine, hj1, hj2]
  have h_pair_icc : ∀ t ∈ Set.Icc t₁ t₂,
      |(z m₁).im + s₁ * t| + |(z m₂).im - s₂ * t| = |(z m₁).im| + |(z m₂).im| := by
    intro t ht
    have h1_eq : (z m₁).im + s₁ * t = s₁ * (|(z m₁).im| + t) := by
      conv_lhs => rw [hs₁_val]
      ring
    have h2_eq : (z m₂).im - s₂ * t = s₂ * (|(z m₂).im| - t) := by
      conv_lhs => rw [hs₂_val]
      ring
    rw [h1_eq, h2_eq, abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul]
    have ht1 : 0 ≤ |(z m₁).im| + t := by dsimp [t₁] at ht; linarith [ht.1]
    have ht2 : 0 ≤ |(z m₂).im| - t := by dsimp [t₂] at ht; linarith [ht.2]
    rw [abs_of_nonneg ht1, abs_of_nonneg ht2]
    ring
  have h_split_sum : ∀ f : Fin N → ℝ,
      ∑ j : Fin N, f j = f m₁ + f m₂ + ∑ j ∈ (Finset.univ.erase m₁).erase m₂, f j := by
    intro f
    have hm1 : m₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ m₁
    have hm2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩
    rw [← Finset.add_sum_erase Finset.univ f hm1,
      ← Finset.add_sum_erase (Finset.univ.erase m₁) f hm2, add_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [h_split_sum (fun j => |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im|),
      h_split_sum (fun j => |(z j).im|), h_im_m1, h_im_m2, h_pair_icc w.im hw]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : j ≠ m₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [h_im_other j hj1 hj2]
  · intro σ hσ w hw
    let t' : ℝ := max t₁ (min w.im t₂)
    have ht₁_le_t₂ : t₁ ≤ t₂ := by
      dsimp [t₁, t₂]
      linarith [abs_nonneg (z m₁).im, abs_nonneg (z m₂).im]
    have ht'_mem : t' ∈ Set.Icc t₁ t₂ :=
      ⟨le_max_left _ _, max_le ht₁_le_t₂ (min_le_right _ _)⟩
    have h_diff_lt : |w.im - t'| < σ := by
      dsimp [t']
      rcases lt_or_ge w.im t₁ with hlt1 | hge1
      · have hmin : min w.im t₂ = w.im := min_eq_left (hlt1.le.trans ht₁_le_t₂)
        rw [hmin, max_eq_left hlt1.le, abs_of_neg (by linarith)]
        linarith [hw.1]
      · rcases le_or_gt w.im t₂ with hle2 | hgt2
        · rw [min_eq_left hle2, max_eq_right hge1, sub_self, abs_zero]
          exact hσ
        · rw [min_eq_right hgt2.le, max_eq_right ht₁_le_t₂, abs_of_pos (by linarith)]
          linarith [hw.2]
    have hp1 : |(z m₁).im + s₁ * w.im| ≤ |(z m₁).im + s₁ * t'| + |w.im - t'| := by
      have heq : (z m₁).im + s₁ * w.im = ((z m₁).im + s₁ * t') + s₁ * (w.im - t') := by ring
      rw [heq]
      calc |((z m₁).im + s₁ * t') + s₁ * (w.im - t')|
          ≤ |(z m₁).im + s₁ * t'| + |s₁ * (w.im - t')| := abs_add_le _ _
        _ = |(z m₁).im + s₁ * t'| + |w.im - t'| := by rw [abs_mul, hs₁_abs, one_mul]
    have hp2 : |(z m₂).im - s₂ * w.im| ≤ |(z m₂).im - s₂ * t'| + |w.im - t'| := by
      have heq : (z m₂).im - s₂ * w.im = ((z m₂).im - s₂ * t') + (-s₂) * (w.im - t') := by ring
      rw [heq]
      calc |((z m₂).im - s₂ * t') + (-s₂) * (w.im - t')|
          ≤ |(z m₂).im - s₂ * t'| + |(-s₂) * (w.im - t')| := abs_add_le _ _
        _ = |(z m₂).im - s₂ * t'| + |w.im - t'| := by rw [abs_mul, abs_neg, hs₂_abs, one_mul]
    rw [h_split_sum (fun j => |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im|),
      h_split_sum (fun j => |(z j).im|), h_im_m1, h_im_m2]
    have h_rest : (∑ j ∈ (Finset.univ.erase m₁).erase m₂,
        |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im|) =
        ∑ j ∈ (Finset.univ.erase m₁).erase m₂, |(z j).im| := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : j ≠ m₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [h_im_other j hj1 hj2]
    rw [h_rest]
    linarith [h_pair_icc t' ht'_mem]
  · intro w hw
    rw [h_im_m1, hw, hs₁_val]
    dsimp [t₁]
    ring
  · intro w hw
    rw [h_im_m2, hw, hs₂_val]
    dsimp [t₂]
    ring

lemma mzFEps_strip_uniform_bdd_fixed_eps {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
      (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α})
    {ε S₀ : ℝ} (hε : 0 < ε) (hS₀ : S₀ < α) (hS₀_nn : 0 ≤ S₀) :
    ∃ K : ℝ, ∀ z : Fin (n + 1) → ℂ, (∑ m : Fin (n + 1), |(z m).im| ≤ S₀) →
      ‖mzFEps f₀ ε z‖ ≤ K := by
  let β : ℝ := (S₀ + α) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < α := by dsimp [β]; linarith
  have hS₀_lt_β : S₀ < β := by dsimp [β]; linarith
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let δ : ℝ := (β - S₀) / ((n + 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hS₀_lt_β) hN_pos
  let C_β : ℝ := M * Real.exp (ε * β ^ 2) *
    ∫ x : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), Real.exp (-ε * (x j) ^ 2)
  have hC_nn : 0 ≤ C_β :=
    mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
      (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h_coord : ∀ m ξ,
      ‖fourierTransformND (mzGaussianDamped f₀ ε) ξ‖ ≤ C_β * Real.exp (-β * |ξ m|) :=
    fun m ξ => mz_fourier_bound_coord hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
      h_holo_br hε hβ_pos hβ_lt m ξ
  refine ⟨((2 * Real.pi)⁻¹) ^ (n + 1) *
    ∫ ξ : Fin (n + 1) → ℝ, C_β * Real.exp (-δ * ∑ j : Fin (n + 1), |ξ j|), ?_⟩
  intro z hz
  dsimp [mzFEps]
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_exp_neg_abs_sum (n + 1) hδ_pos).const_mul C_β)
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hw_sum : ∑ m : Fin (n + 1), |(z m).im| ≤ β - ((n + 1 : ℕ) : ℝ) * δ := by
    have h_eq : β - ((n + 1 : ℕ) : ℝ) * δ = S₀ := by
      dsimp [δ]; field_simp [hN_pos.ne']; ring
    rwa [h_eq]
  exact mz_fourier_phase_domination hC_nn hδ_pos h_coord hw_sum hα ξ

lemma octaSubTube_subset_flatStrip_of_card_le_one {n : ℕ} {α : ℝ}
    {A : Finset (Fin (n + 1))} (hA : A.card ≤ 1) {z : Fin (n + 1) → ℂ}
    (hz : z ∈ OctaSubTube (n + 1) α A) :
    ∃ m₀ : Fin (n + 1), z ∈ FlatStrip (n + 1) α m₀ := by
  rcases Finset.card_le_one_iff_subset_singleton.mp hA with ⟨m₀, hm₀⟩
  refine ⟨m₀, ?_, fun j hj => hz.2 j (fun hjA => hj (Finset.mem_singleton.mp (hm₀ hjA)))⟩
  calc |(z m₀).im| ≤ ∑ m : Fin (n + 1), |(z m).im| :=
        Finset.single_le_sum (f := fun m : Fin (n + 1) => |(z m).im|)
          (fun m _ => abs_nonneg _) (Finset.mem_univ m₀)
    _ < α := hz.1

lemma mzFEps_norm_le_all {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ}
    (hf₀_cont : Continuous f₀) (hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ M)
    (h_real : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x)
    (h_cont_br : ∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m))
    (h_bdd_br : ∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M)
    (h_holo_br : ∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
      (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {z : Fin (n + 1) → ℂ}, z ∈ TubeDomain (Octahedron (n + 1) α) →
      ‖mzFEps f₀ ε z‖ ≤ M * Real.exp (ε * α ^ 2) := by
  have h_holo := mzFEps_holomorphic hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
    h_holo_br hε
  have h_base : ∀ (A : Finset (Fin (n + 1))), A.card ≤ 1 →
      ∀ z ∈ OctaSubTube (n + 1) α A, ‖mzFEps f₀ ε z‖ ≤ M * Real.exp (ε * α ^ 2) := by
    intro A hA z hz
    obtain ⟨m₀, hm₀⟩ := octaSubTube_subset_flatStrip_of_card_le_one hA hz
    rw [mzFEps_eq_on_flatStrip hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
      h_holo_br hε m₀ hm₀, norm_mul, norm_mzGaussianKernel]
    have h_re_le : Real.exp (-ε * ∑ j : Fin (n + 1), (z j).re ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ∑ j : Fin (n + 1), (z j).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have h_im_sq : ∑ j : Fin (n + 1), (z j).im ^ 2 ≤ α ^ 2 := by
      rw [Finset.sum_eq_single m₀]
      · have hm0_le : |(z m₀).im| ≤ α := hm₀.1.le
        have := mul_le_mul hm0_le hm0_le (abs_nonneg _) hα.le
        rwa [← sq, ← sq, sq_abs] at this
      · intro j _ hj; simp [hm₀.2 j hj]
      · intro hm; exact (hm (Finset.mem_univ m₀)).elim
    have h_im_le : Real.exp (ε * ∑ j : Fin (n + 1), (z j).im ^ 2) ≤ Real.exp (ε * α ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_im_sq hε.le)
    calc ‖f_br m₀ z‖ * (Real.exp (-ε * ∑ j : Fin (n + 1), (z j).re ^ 2) *
          Real.exp (ε * ∑ j : Fin (n + 1), (z j).im ^ 2))
        ≤ M * (1 * Real.exp (ε * α ^ 2)) :=
          mul_le_mul (h_bdd_br m₀ z hm₀)
            (mul_le_mul h_re_le h_im_le (Real.exp_pos _).le zero_le_one)
            (by positivity) hM
      _ = M * Real.exp (ε * α ^ 2) := by ring
  have h_ind : ∀ (k : ℕ) (A : Finset (Fin (n + 1))), A.card ≤ k →
      ∀ z ∈ OctaSubTube (n + 1) α A, ‖mzFEps f₀ ε z‖ ≤ M * Real.exp (ε * α ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro A hA z hz
      exact h_base A (hA.trans zero_le_one) z hz
    | succ k ih =>
      intro A hA z hz
      by_cases hA1 : A.card ≤ 1
      · exact h_base A hA1 z hz
      · push Not at hA1
        obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hA1
        by_cases hy₁ : (z m₁).im = 0
        · refine ih (A.erase m₁) (by rw [Finset.card_erase_of_mem hm₁]; omega) z ⟨hz.1, ?_⟩
          intro j hj
          by_cases hjm : j = m₁
          · subst hjm; exact hy₁
          · exact hz.2 j (fun hjA => hj (Finset.mem_erase.mpr ⟨hjm, hjA⟩))
        · by_cases hy₂ : (z m₂).im = 0
          · refine ih (A.erase m₂) (by rw [Finset.card_erase_of_mem hm₂]; omega) z ⟨hz.1, ?_⟩
            intro j hj
            by_cases hjm : j = m₂
            · subst hjm; exact hy₂
            · exact hz.2 j (fun hjA => hj (Finset.mem_erase.mpr ⟨hjm, hjA⟩))
          · let s₁ : ℝ := if 0 < (z m₁).im then 1 else -1
            let s₂ : ℝ := if 0 < (z m₂).im then 1 else -1
            let t₁ : ℝ := -|(z m₁).im|
            let t₂ : ℝ := |(z m₂).im|
            have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (abs_pos.mpr hy₁)
            have ht₂_pos : 0 < t₂ := abs_pos.mpr hy₂
            have ht₁_lt_t₂ : t₁ < t₂ := ht₁_neg.trans ht₂_pos
            obtain ⟨h_icc, h_ioo, h_end1, h_end2⟩ := mzSweepLine_im_sum hne hy₁ hy₂
            let S₀ : ℝ := ∑ j : Fin (n + 1), |(z j).im|
            have hS₀_lt : S₀ < α := hz.1
            have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
            let σ : ℝ := (α - S₀) / 4
            have hσ_pos : 0 < σ := by dsimp [σ]; linarith
            let g_w : ℂ → ℂ := fun w => mzFEps f₀ ε (mzSweepLine z m₁ m₂ s₁ s₂ w)
            have hg_wide : DifferentiableOn ℂ g_w (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ)) := by
              refine h_holo.comp (differentiable_mzSweepLine z m₁ m₂ s₁ s₂).differentiableOn ?_
              intro w hw
              change ∑ j : Fin (n + 1), |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im| < α
              have hlt := h_ioo σ hσ_pos w hw
              dsimp [S₀, σ] at hlt ⊢
              linarith
            obtain ⟨K, hK⟩ := mzFEps_strip_uniform_bdd_fixed_eps hα hM hf₀_cont hf₀_bdd
              h_real h_cont_br h_bdd_br h_holo_br hε hS₀_lt hS₀_nn
            have h_sub_ioo : Complex.im ⁻¹' Set.Ioo t₁ t₂ ⊆
                Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
              fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h_sub_icc : Complex.im ⁻¹' Set.Icc t₁ t₂ ⊆
                Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
              fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have h0 : ‖g_w 0‖ ≤ M * Real.exp (ε * α ^ 2) := by
              refine Bochner.norm_le_on_horizontal_strip_of_bdd ht₁_lt_t₂
                (hg_wide.mono h_sub_ioo) (hg_wide.continuousOn.mono h_sub_icc)
                (fun u hu => hK _ (le_of_eq (h_icc u ⟨hu.1.le, hu.2.le⟩)))
                (fun u hu => ?_) (fun u hu => ?_)
                (z := 0) (by simpa using ht₁_neg.le) (by simpa using ht₂_pos.le)
              · have hu_icc : u.im ∈ Set.Icc (-|(z m₁).im|) |(z m₂).im| :=
                  ⟨by dsimp [t₁] at hu; linarith, by dsimp [t₁, t₂] at hu ht₁_lt_t₂; linarith⟩
                refine ih (A.erase m₁) (by rw [Finset.card_erase_of_mem hm₁]; omega) _ ⟨?_, ?_⟩
                · rw [h_icc u hu_icc]; exact hz.1
                · intro j hj
                  by_cases hjm1 : j = m₁
                  · subst hjm1; exact h_end1 u hu
                  · have hj_notA : j ∉ A := fun hjA => hj (Finset.mem_erase.mpr ⟨hjm1, hjA⟩)
                    have hjm2 : j ≠ m₂ := fun h => hj_notA (h ▸ hm₂)
                    simp only [mzSweepLine, hjm1, hjm2, ↓reduceIte, hz.2 j hj_notA]
              · have hu_icc : u.im ∈ Set.Icc (-|(z m₁).im|) |(z m₂).im| :=
                  ⟨by dsimp [t₁, t₂] at hu ht₁_lt_t₂; linarith, by dsimp [t₂] at hu; linarith⟩
                refine ih (A.erase m₂) (by rw [Finset.card_erase_of_mem hm₂]; omega) _ ⟨?_, ?_⟩
                · rw [h_icc u hu_icc]; exact hz.1
                · intro j hj
                  by_cases hjm2 : j = m₂
                  · subst hjm2; exact h_end2 u hu
                  · have hj_notA : j ∉ A := fun hjA => hj (Finset.mem_erase.mpr ⟨hjm2, hjA⟩)
                    have hjm1 : j ≠ m₁ := fun h => hj_notA (h ▸ hm₁)
                    simp only [mzSweepLine, hjm1, hjm2, ↓reduceIte, hz.2 j hj_notA]
            simpa [g_w, mzSweepLine_zero] using h0
  intro z hz
  exact h_ind (n + 1) Finset.univ (by simp) z ⟨hz, fun j hj => (hj (Finset.mem_univ j)).elim⟩

lemma mzFEps_bounded_cauchy_uniform {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    ∀ (k : ℕ) {B γ : ℝ}, 0 < B → 0 < γ →
      ∃ ε₀ > 0, ∀ {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ},
        Continuous f₀ → (∀ x, ‖f₀ x‖ ≤ M) →
        (∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x) →
        (∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m)) →
        (∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M) →
        (∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
          (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α}) →
        ∀ ε₁ ∈ Set.Ioo 0 ε₀, ∀ ε₂ ∈ Set.Ioo 0 ε₀,
          ∀ (A : Finset (Fin (n + 1))), A.card ≤ k →
            ∀ z ∈ OctaSubTube (n + 1) α A, ‖z‖ ≤ B →
              ‖mzFEps f₀ ε₁ z - mzFEps f₀ ε₂ z‖ ≤ γ := by
  have h_base : ∀ {B γ : ℝ}, 0 < B → 0 < γ →
      ∃ ε₀ > 0, ∀ {f₀ : (Fin (n + 1) → ℝ) → ℂ} {f_br : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ},
        Continuous f₀ → (∀ x, ‖f₀ x‖ ≤ M) →
        (∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), f_br m (fun j => (x j : ℂ)) = f₀ x) →
        (∀ m : Fin (n + 1), ContinuousOn (f_br m) (FlatStrip (n + 1) α m)) →
        (∀ m : Fin (n + 1), ∀ z ∈ FlatStrip (n + 1) α m, ‖f_br m z‖ ≤ M) →
        (∀ (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ), DifferentiableOn ℂ
          (fun w => f_br m (Function.update (fun j => (x j : ℂ)) m w)) {w : ℂ | |w.im| < α}) →
        ∀ ε₁ ∈ Set.Ioo 0 ε₀, ∀ ε₂ ∈ Set.Ioo 0 ε₀,
          ∀ (A : Finset (Fin (n + 1))), A.card ≤ 1 →
            ∀ z ∈ OctaSubTube (n + 1) α A, ‖z‖ ≤ B →
              ‖mzFEps f₀ ε₁ z - mzFEps f₀ ε₂ z‖ ≤ γ := by
    intro B γ hB hγ
    let S : ℝ := ((n + 1 : ℕ) : ℝ) * B ^ 2 + 1
    have hS_pos : 0 < S := by dsimp [S]; positivity
    let ε₀ : ℝ := min 1 (min (1 / S) (γ / (4 * (M + 1) * S)))
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    refine ⟨ε₀, hε₀_pos, fun {f₀ f_br} hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
      ε₁ hε₁ ε₂ hε₂ A hA z hz hzB => ?_⟩
    obtain ⟨m₀, hm₀⟩ := octaSubTube_subset_flatStrip_of_card_le_one hA hz
    rw [mzFEps_eq_on_flatStrip hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
      h_holo_br hε₁.1 m₀ hm₀,
      mzFEps_eq_on_flatStrip hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
      h_holo_br hε₂.1 m₀ hm₀]
    let s : ℂ := ∑ j : Fin (n + 1), (z j) ^ 2
    have hs_norm : ‖s‖ ≤ S := by
      calc ‖s‖ ≤ ∑ j : Fin (n + 1), ‖(z j) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (n + 1), B ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z j).trans hzB) 2
        _ = ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ S := by dsimp [S]; linarith
    have hε₁_S : ε₁ * S ≤ 1 := by
      have hle : ε₁ ≤ 1 / S := hε₁.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
        (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
    have hε₂_S : ε₂ * S ≤ 1 := by
      have hle : ε₂ ≤ 1 / S := hε₂.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_right hle hS_pos.le).trans
        (by rw [one_div, inv_mul_cancel₀ hS_pos.ne'])
    have hn1 : ‖-↑ε₁ * s‖ ≤ ε₁ * S := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε₁.1.le]
      exact mul_le_mul_of_nonneg_left hs_norm hε₁.1.le
    have hn2 : ‖-↑ε₂ * s‖ ≤ ε₂ * S := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε₂.1.le]
      exact mul_le_mul_of_nonneg_left hs_norm hε₂.1.le
    have he1 : ‖Complex.exp (-↑ε₁ * s) - 1‖ ≤ 2 * (ε₁ * S) :=
      (Complex.norm_exp_sub_one_le (hn1.trans hε₁_S)).trans (by linarith)
    have he2 : ‖Complex.exp (-↑ε₂ * s) - 1‖ ≤ 2 * (ε₂ * S) :=
      (Complex.norm_exp_sub_one_le (hn2.trans hε₂_S)).trans (by linarith)
    have h_alg : f_br m₀ z * Complex.exp (-↑ε₁ * s) - f_br m₀ z * Complex.exp (-↑ε₂ * s) =
        f_br m₀ z * ((Complex.exp (-↑ε₁ * s) - 1) - (Complex.exp (-↑ε₂ * s) - 1)) := by ring
    change ‖f_br m₀ z * Complex.exp (-↑ε₁ * s) - f_br m₀ z * Complex.exp (-↑ε₂ * s)‖ ≤ γ
    rw [h_alg, norm_mul]
    have h_sub : ‖(Complex.exp (-↑ε₁ * s) - 1) - (Complex.exp (-↑ε₂ * s) - 1)‖ ≤
        4 * (ε₀ * S) := by
      have h1 : ε₁ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₁.2.le hS_pos.le
      have h2 : ε₂ * S ≤ ε₀ * S := mul_le_mul_of_nonneg_right hε₂.2.le hS_pos.le
      exact (norm_sub_le _ _).trans (by linarith)
    have h_cap_div : ε₀ ≤ γ / (4 * (M + 1) * S) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h_denom_pos : 0 < 4 * (M + 1) * S := by positivity
    have h_cap : 4 * (M + 1) * S * ε₀ ≤ γ := by
      have := (le_div_iff₀ h_denom_pos).mp h_cap_div
      linarith
    calc ‖f_br m₀ z‖ * ‖(Complex.exp (-↑ε₁ * s) - 1) - (Complex.exp (-↑ε₂ * s) - 1)‖
        ≤ (M + 1) * (4 * (ε₀ * S)) :=
          mul_le_mul ((h_bdd_br m₀ z hm₀).trans (by linarith)) h_sub (norm_nonneg _) (by positivity)
      _ = 4 * (M + 1) * S * ε₀ := by ring
      _ ≤ γ := h_cap
  intro k
  induction k with
  | zero =>
    intro B γ hB hγ
    obtain ⟨ε₀, hε₀, hbd⟩ := h_base hB hγ
    exact ⟨ε₀, hε₀, fun hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
      ε₁ hε₁ ε₂ hε₂ A hA z hz hzB =>
      hbd hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
        ε₁ hε₁ ε₂ hε₂ A (hA.trans zero_le_one) z hz hzB⟩
  | succ k ih =>
    intro B γ hB hγ
    let M₀ : ℝ := M * Real.exp (α ^ 2)
    have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
    let E_α : ℝ := Real.exp (α ^ 2)
    have hE_pos : 0 < E_α := Real.exp_pos _
    have hE_ge1 : 1 ≤ E_α := Real.one_le_exp (sq_nonneg α)
    let L : ℝ := max 1 ((2 * M₀ * E_α + 1) / γ)
    have hL_ge1 : 1 ≤ L := le_max_left _ _
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    let B' : ℝ := B + L + α
    have hB'_pos : 0 < B' := by dsimp [B']; positivity
    let γ' : ℝ := γ / E_α
    have hγ'_pos : 0 < γ' := div_pos hγ hE_pos
    obtain ⟨ε_ih, hε_ih, hbd_ih⟩ := ih hB'_pos hγ'_pos
    obtain ⟨ε_b, hε_b, hbd_b⟩ := h_base hB hγ
    let ε₀ : ℝ := min 1 (min ε_ih ε_b)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min hε_ih hε_b)
    refine ⟨ε₀, hε₀_pos, fun {f₀ f_br} hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
      ε₁ hε₁ ε₂ hε₂ A hA z hz hzB => ?_⟩
    have hε₁_le1 : ε₁ ≤ 1 := hε₁.2.le.trans (min_le_left _ _)
    have hε₂_le1 : ε₂ ≤ 1 := hε₂.2.le.trans (min_le_left _ _)
    have hε₁_ih : ε₁ ∈ Set.Ioo 0 ε_ih :=
      ⟨hε₁.1, hε₁.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε₂_ih : ε₂ ∈ Set.Ioo 0 ε_ih :=
      ⟨hε₂.1, hε₂.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε₁_b : ε₁ ∈ Set.Ioo 0 ε_b :=
      ⟨hε₁.1, hε₁.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hε₂_b : ε₂ ∈ Set.Ioo 0 ε_b :=
      ⟨hε₂.1, hε₂.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hγ'_le : γ' ≤ γ := div_le_self hγ.le hE_ge1
    have hB_le : B ≤ B' := by dsimp [B']; linarith
    by_cases hA1 : A.card ≤ 1
    · exact hbd_b hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
        ε₁ hε₁_b ε₂ hε₂_b A hA1 z hz hzB
    · push Not at hA1
      obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hA1
      by_cases hy₁ : (z m₁).im = 0
      · refine (hbd_ih hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
          ε₁ hε₁_ih ε₂ hε₂_ih (A.erase m₁)
          (by rw [Finset.card_erase_of_mem hm₁]; omega) z ⟨hz.1, ?_⟩ (hzB.trans hB_le)).trans hγ'_le
        intro j hj
        by_cases hjm : j = m₁
        · subst hjm; exact hy₁
        · exact hz.2 j (fun hjA => hj (Finset.mem_erase.mpr ⟨hjm, hjA⟩))
      · by_cases hy₂ : (z m₂).im = 0
        · refine (hbd_ih hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
            ε₁ hε₁_ih ε₂ hε₂_ih (A.erase m₂)
            (by rw [Finset.card_erase_of_mem hm₂]; omega) z ⟨hz.1, ?_⟩
              (hzB.trans hB_le)).trans hγ'_le
          intro j hj
          by_cases hjm : j = m₂
          · subst hjm; exact hy₂
          · exact hz.2 j (fun hjA => hj (Finset.mem_erase.mpr ⟨hjm, hjA⟩))
        · let s₁ : ℝ := if 0 < (z m₁).im then 1 else -1
          let s₂ : ℝ := if 0 < (z m₂).im then 1 else -1
          let t₁ : ℝ := -|(z m₁).im|
          let t₂ : ℝ := |(z m₂).im|
          have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (abs_pos.mpr hy₁)
          have ht₂_pos : 0 < t₂ := abs_pos.mpr hy₂
          have ht₁_lt_t₂ : t₁ < t₂ := ht₁_neg.trans ht₂_pos
          have ht₁_gt : -α < t₁ := by
            have h1 : |(z m₁).im| < α :=
              (Finset.single_le_sum (f := fun m : Fin (n + 1) => |(z m).im|)
                (fun m _ => abs_nonneg _) (Finset.mem_univ m₁)).trans_lt hz.1
            dsimp [t₁]
            linarith
          have ht₂_lt : t₂ < α :=
            (Finset.single_le_sum (f := fun m : Fin (n + 1) => |(z m).im|)
              (fun m _ => abs_nonneg _) (Finset.mem_univ m₂)).trans_lt hz.1
          obtain ⟨h_icc, h_ioo, h_end1, h_end2⟩ := mzSweepLine_im_sum hne hy₁ hy₂
          let S₀ : ℝ := ∑ j : Fin (n + 1), |(z j).im|
          let σ : ℝ := (α - S₀) / 4
          have hσ_pos : 0 < σ := by dsimp [σ, S₀]; linarith [hz.1]
          let d : ℂ → ℂ := fun w =>
            (mzFEps f₀ ε₁ (mzSweepLine z m₁ m₂ s₁ s₂ w) -
              mzFEps f₀ ε₂ (mzSweepLine z m₁ m₂ s₁ s₂ w)) * Complex.exp (-w ^ 2)
          have hd_wide : DifferentiableOn ℂ d (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ)) := by
            have h_maps : Set.MapsTo (mzSweepLine z m₁ m₂ s₁ s₂)
                (Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ))
                (TubeDomain (Octahedron (n + 1) α)) := by
              intro w hw
              change ∑ j : Fin (n + 1), |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im| < α
              have hlt := h_ioo σ hσ_pos w hw
              dsimp [S₀, σ] at hlt ⊢; linarith [hz.1]
            have hd1 := (mzFEps_holomorphic hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
              h_holo_br hε₁.1).comp (differentiable_mzSweepLine z m₁ m₂ s₁ s₂).differentiableOn
                h_maps
            have hd2 := (mzFEps_holomorphic hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
              h_holo_br hε₂.1).comp (differentiable_mzSweepLine z m₁ m₂ s₁ s₂).differentiableOn
                h_maps
            exact (hd1.sub hd2).mul
              (Complex.differentiable_exp.comp ((differentiable_id.pow 2).neg)).differentiableOn
          have hexp_norm : ∀ w : ℂ,
              ‖Complex.exp (-w ^ 2)‖ = Real.exp (-w.re ^ 2 + w.im ^ 2) := by
            intro w
            rw [Complex.norm_exp]
            congr 1
            rw [neg_re, sq, Complex.mul_re]
            ring
          have h_im_sq_le : ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ → w.im ^ 2 ≤ α ^ 2 := by
            intro w hw
            have habs : |w.im| ≤ α :=
              abs_le.mpr ⟨by linarith [ht₁_gt, hw.1], by linarith [ht₂_lt, hw.2]⟩
            have := mul_le_mul habs habs (abs_nonneg _) hα.le
            rwa [← sq, ← sq, sq_abs] at this
          have h_diff_M0 : ∀ w : ℂ, w.im ∈ Set.Icc t₁ t₂ →
              ‖mzFEps f₀ ε₁ (mzSweepLine z m₁ m₂ s₁ s₂ w) -
                mzFEps f₀ ε₂ (mzSweepLine z m₁ m₂ s₁ s₂ w)‖ ≤ 2 * M₀ := by
            intro w hw
            have hw_tube : mzSweepLine z m₁ m₂ s₁ s₂ w ∈ TubeDomain (Octahedron (n + 1) α) := by
              change ∑ j : Fin (n + 1), |(mzSweepLine z m₁ m₂ s₁ s₂ w j).im| < α
              rw [h_icc w hw]; exact hz.1
            have hb1 := (mzFEps_norm_le_all hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
              h_holo_br hε₁.1 hw_tube).trans
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_of_le_one_left (sq_nonneg α) hε₁_le1)) hM)
            have hb2 := (mzFEps_norm_le_all hα hM hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br
              h_holo_br hε₂.1 hw_tube).trans
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_of_le_one_left (sq_nonneg α) hε₂_le1)) hM)
            exact (norm_sub_le _ _).trans (by dsimp [M₀]; linarith)
          have hd_edge : ∀ (u : ℂ) (A' : Finset (Fin (n + 1))),
              u.im ∈ Set.Icc t₁ t₂ → A'.card ≤ k →
              mzSweepLine z m₁ m₂ s₁ s₂ u ∈ OctaSubTube (n + 1) α A' →
              ‖d u‖ ≤ γ := by
            intro u A' hu_icc hA'_card hu_sub
            by_cases hu_re : L ≤ |u.re|
            · have hre_sq : L ^ 2 ≤ u.re ^ 2 := by
                have := mul_le_mul hu_re hu_re hL_pos.le (abs_nonneg _)
                rwa [← sq, ← sq, sq_abs] at this
              have hexp_le : ‖Complex.exp (-u ^ 2)‖ ≤ E_α * Real.exp (-L ^ 2) := by
                rw [hexp_norm, ← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [h_im_sq_le u hu_icc])
              have hL_exp : L ≤ Real.exp (L ^ 2) := by
                have h1 : L ≤ L ^ 2 := by nlinarith
                linarith [Real.add_one_le_exp (L ^ 2)]
              have hL_cap : 2 * M₀ * E_α ≤ γ * L := by
                have hdiv : (2 * M₀ * E_α + 1) / γ ≤ L := le_max_right _ _
                have := (div_le_iff₀ hγ).mp hdiv
                linarith
              dsimp [d]
              rw [norm_mul]
              calc ‖mzFEps f₀ ε₁ (mzSweepLine z m₁ m₂ s₁ s₂ u) -
                    mzFEps f₀ ε₂ (mzSweepLine z m₁ m₂ s₁ s₂ u)‖ * ‖Complex.exp (-u ^ 2)‖
                  ≤ (2 * M₀) * (E_α * Real.exp (-L ^ 2)) :=
                    mul_le_mul (h_diff_M0 u hu_icc) hexp_le (norm_nonneg _) (by positivity)
                _ = (2 * M₀ * E_α) * Real.exp (-L ^ 2) := by ring
                _ ≤ (γ * Real.exp (L ^ 2)) * Real.exp (-L ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (hL_cap.trans (mul_le_mul_of_nonneg_left hL_exp hγ.le)) (Real.exp_pos _).le
                _ = γ := by rw [mul_assoc, ← Real.exp_add]; simp
            · push Not at hu_re
              have hu_im_abs : |u.im| ≤ α :=
                abs_le.mpr ⟨by linarith [ht₁_gt, hu_icc.1], by linarith [ht₂_lt, hu_icc.2]⟩
              have hu_norm : ‖u‖ ≤ L + α := by
                have hu_eq : u = ↑u.re + I * ↑u.im := by rw [mul_comm I, Complex.re_add_im]
                calc ‖u‖ = ‖(u.re : ℂ) + I * (u.im : ℂ)‖ := by conv_lhs => rw [hu_eq]
                  _ ≤ ‖(u.re : ℂ)‖ + ‖I * (u.im : ℂ)‖ := norm_add_le _ _
                  _ = |u.re| + |u.im| := by simp [Complex.norm_real]
                  _ ≤ L + α := by linarith
              have hs1_norm : ‖(s₁ : ℂ)‖ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
              have hs2_norm : ‖(s₂ : ℂ)‖ = 1 := by dsimp [s₂]; split_ifs <;> norm_num
              have h_sw_norm : ‖mzSweepLine z m₁ m₂ s₁ s₂ u‖ ≤ B' := by
                refine (pi_norm_le_iff_of_nonneg hB'_pos.le).mpr fun j => ?_
                dsimp [mzSweepLine]
                split_ifs with hj1 hj2
                · calc ‖z m₁ + (s₁ : ℂ) * u‖ ≤ ‖z m₁‖ + ‖(s₁ : ℂ) * u‖ := norm_add_le _ _
                    _ = ‖z m₁‖ + ‖u‖ := by rw [norm_mul, hs1_norm, one_mul]
                    _ ≤ B + (L + α) := add_le_add ((norm_le_pi_norm z m₁).trans hzB) hu_norm
                    _ = B' := by dsimp [B']; ring
                · calc ‖z m₂ - (s₂ : ℂ) * u‖ ≤ ‖z m₂‖ + ‖(s₂ : ℂ) * u‖ := norm_sub_le _ _
                    _ = ‖z m₂‖ + ‖u‖ := by rw [norm_mul, hs2_norm, one_mul]
                    _ ≤ B + (L + α) := add_le_add ((norm_le_pi_norm z m₂).trans hzB) hu_norm
                    _ = B' := by dsimp [B']; ring
                · exact ((norm_le_pi_norm z j).trans hzB).trans hB_le
              have h_ih_u := hbd_ih hf₀_cont hf₀_bdd h_real h_cont_br h_bdd_br h_holo_br
                ε₁ hε₁_ih ε₂ hε₂_ih A' hA'_card _ hu_sub h_sw_norm
              have hexp_le : ‖Complex.exp (-u ^ 2)‖ ≤ E_α := by
                rw [hexp_norm]
                exact Real.exp_le_exp.mpr
                  (by linarith [sq_nonneg u.re, h_im_sq_le u hu_icc])
              dsimp [d]
              rw [norm_mul]
              calc ‖mzFEps f₀ ε₁ (mzSweepLine z m₁ m₂ s₁ s₂ u) -
                    mzFEps f₀ ε₂ (mzSweepLine z m₁ m₂ s₁ s₂ u)‖ * ‖Complex.exp (-u ^ 2)‖
                  ≤ γ' * E_α := mul_le_mul h_ih_u hexp_le (norm_nonneg _) hγ'_pos.le
                _ = γ := div_mul_cancel₀ γ hE_pos.ne'
          have h_sub_ioo : Complex.im ⁻¹' Set.Ioo t₁ t₂ ⊆
              Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
            fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have h_sub_icc : Complex.im ⁻¹' Set.Icc t₁ t₂ ⊆
              Complex.im ⁻¹' Set.Ioo (t₁ - σ) (t₂ + σ) :=
            fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hd0 := Bochner.norm_le_on_horizontal_strip_of_bdd ht₁_lt_t₂
            (hd_wide.mono h_sub_ioo) (hd_wide.continuousOn.mono h_sub_icc)
            (fun u hu => by
              dsimp [d]; rw [norm_mul]
              have hexp : ‖Complex.exp (-u ^ 2)‖ ≤ E_α := by
                rw [hexp_norm]
                exact Real.exp_le_exp.mpr
                  (by linarith [sq_nonneg u.re, h_im_sq_le u ⟨hu.1.le, hu.2.le⟩])
              calc ‖mzFEps f₀ ε₁ (mzSweepLine z m₁ m₂ s₁ s₂ u) -
                    mzFEps f₀ ε₂ (mzSweepLine z m₁ m₂ s₁ s₂ u)‖ * ‖Complex.exp (-u ^ 2)‖
                  ≤ (2 * M₀) * E_α :=
                    mul_le_mul (h_diff_M0 u ⟨hu.1.le, hu.2.le⟩) hexp (norm_nonneg _)
                      (by positivity)
                _ = 2 * M₀ * E_α := by ring)
            (fun u hu => hd_edge u (A.erase m₁) ⟨by rw [hu], by rw [hu]; exact ht₁_lt_t₂.le⟩
              (by rw [Finset.card_erase_of_mem hm₁]; omega) ⟨by
                rw [h_icc u ⟨by rw [hu], by rw [hu]; exact ht₁_lt_t₂.le⟩]; exact hz.1,
                fun j hj => by
                  by_cases hjm1 : j = m₁
                  · subst hjm1; exact h_end1 u hu
                  · have hj_notA : j ∉ A := fun hjA => hj (Finset.mem_erase.mpr ⟨hjm1, hjA⟩)
                    have hjm2 : j ≠ m₂ := fun h => hj_notA (h ▸ hm₂)
                    simp [mzSweepLine, hjm1, hjm2, hz.2 j hj_notA]⟩)
            (fun u hu => hd_edge u (A.erase m₂) ⟨by rw [hu]; exact ht₁_lt_t₂.le, by rw [hu]⟩
              (by rw [Finset.card_erase_of_mem hm₂]; omega) ⟨by
                rw [h_icc u ⟨by rw [hu]; exact ht₁_lt_t₂.le, by rw [hu]⟩]; exact hz.1,
                fun j hj => by
                  by_cases hjm2 : j = m₂
                  · subst hjm2; exact h_end2 u hu
                  · have hj_notA : j ∉ A := fun hjA => hj (Finset.mem_erase.mpr ⟨hjm2, hjA⟩)
                    have hjm1 : j ≠ m₁ := fun h => hj_notA (h ▸ hm₁)
                    simp [mzSweepLine, hjm1, hjm2, hz.2 j hj_notA]⟩)
            (z := 0) (by simpa using ht₁_neg.le) (by simpa using ht₂_pos.le)
          simpa [d, mzSweepLine_zero] using hd0


end QFT
