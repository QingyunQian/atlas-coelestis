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
import Math.SCV.Analysis.Basic

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}

namespace Bochner
open Complex.HadamardThreeLines

def LShape (r R : ℝ) : Set (Fin 2 → ℝ) :=
  {x | (0 < x 0 ∧ x 0 < r ∧ 0 < x 1 ∧ x 1 < R) ∨ (0 < x 0 ∧ x 0 < R ∧ 0 < x 1 ∧ x 1 < r)}

def LShapeConvexHull (r R : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (LShape r R)

noncomputable def gaussianCutoff (ε : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  Complex.exp (- (ε : ℂ) * (z 0 ^ 2 + z 1 ^ 2))

lemma gaussianCutoff_diff (ε : ℝ) :
    Differentiable ℂ (gaussianCutoff ε) := by
  apply Differentiable.comp
  · exact Complex.differentiable_exp
  · apply Differentiable.mul
    · exact differentiable_const _
    · apply Differentiable.add
      · apply Differentiable.pow
        exact differentiable_apply 0
      · apply Differentiable.pow
        exact differentiable_apply 1

noncomputable def f_eps (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  f z * gaussianCutoff ε z

noncomputable def fuks_cauchy_integral_joint
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y₂_star : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ t : ℝ,
    (f_eps f ε (fun i => if i = 0 then z 0 else (t : ℂ) + I * (y₂_star : ℂ))) /
      ((t : ℂ) + I * (y₂_star : ℂ) - z 1)

lemma fuks_cauchy_integral_diff_joint (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y₂_star : ℝ)
    (U : Set (Fin 2 → ℂ)) (hU_open : IsOpen U)
    (_hU_z2 : ∀ z ∈ U, (z 1).im ≠ y₂_star)
    (f_eps_deriv : (Fin 2 → ℂ) → ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (bound : ℝ → ℝ)
    (h_bound_integrable : Integrable bound volume)
    (h_f_meas : ∀ z ∈ U, AEStronglyMeasurable (fun t : ℝ =>
      (f_eps f ε (fun i => if i = 0 then z 0 else (t : ℂ) + I * (y₂_star : ℂ))) /
        ((t : ℂ) + I * (y₂_star : ℂ) - z 1)) volume)
    (h_f_int : ∀ z ∈ U, Integrable (fun t : ℝ =>
      (f_eps f ε (fun i => if i = 0 then z 0 else (t : ℂ) + I * (y₂_star : ℂ))) /
        ((t : ℂ) + I * (y₂_star : ℂ) - z 1)) volume)
    (h_f'_meas : ∀ z ∈ U, AEStronglyMeasurable (f_eps_deriv z) volume)
    (h_bound : ∀ᵐ t : ℝ ∂volume, ∀ z ∈ U, ‖f_eps_deriv z t‖ ≤ bound t)
    (h_diff : ∀ᵐ t : ℝ ∂volume, ∀ z ∈ U, HasFDerivAt (fun w =>
      (f_eps f ε (fun i => if i = 0 then w 0 else (t : ℂ) + I * (y₂_star : ℂ))) /
        ((t : ℂ) + I * (y₂_star : ℂ) - w 1)) (f_eps_deriv z t) z) :
    DifferentiableOn ℂ (fun z => fuks_cauchy_integral_joint f ε y₂_star z) U := by
  have h_diff_int : DifferentiableOn ℂ (fun z => ∫ t : ℝ,
      (f_eps f ε (fun i => if i = 0 then z 0 else (t : ℂ) + I * (y₂_star : ℂ))) /
        ((t : ℂ) + I * (y₂_star : ℂ) - z 1)) U := by
    apply differentiableOn_integral_of_dominated_measure_2d U hU_open _ f_eps_deriv bound
      h_bound_integrable h_f_meas h_f_int h_f'_meas h_bound h_diff
  exact DifferentiableOn.const_smul h_diff_int (2 * Real.pi * I)⁻¹

lemma isOpen_LShape (r R : ℝ) : IsOpen (LShape r R) := by
  have h1 : IsOpen {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < r ∧ 0 < x 1 ∧ x 1 < R} := by
    have h_0_pos : IsOpen {x : Fin 2 → ℝ | 0 < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have h_0_lt_r : IsOpen {x : Fin 2 → ℝ | x 0 < r} :=
      isOpen_lt (continuous_apply 0) continuous_const
    have h_1_pos : IsOpen {x : Fin 2 → ℝ | 0 < x 1} :=
      isOpen_lt continuous_const (continuous_apply 1)
    have h_1_lt_R : IsOpen {x : Fin 2 → ℝ | x 1 < R} :=
      isOpen_lt (continuous_apply 1) continuous_const
    exact h_0_pos.inter (h_0_lt_r.inter (h_1_pos.inter h_1_lt_R))
  have h2 : IsOpen {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < R ∧ 0 < x 1 ∧ x 1 < r} := by
    have h_0_pos : IsOpen {x : Fin 2 → ℝ | 0 < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have h_0_lt_R : IsOpen {x : Fin 2 → ℝ | x 0 < R} :=
      isOpen_lt (continuous_apply 0) continuous_const
    have h_1_pos : IsOpen {x : Fin 2 → ℝ | 0 < x 1} :=
      isOpen_lt continuous_const (continuous_apply 1)
    have h_1_lt_r : IsOpen {x : Fin 2 → ℝ | x 1 < r} :=
      isOpen_lt (continuous_apply 1) continuous_const
    exact h_0_pos.inter (h_0_lt_R.inter (h_1_pos.inter h_1_lt_r))
  have h_eq : LShape r R =
      {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < r ∧ 0 < x 1 ∧ x 1 < R} ∪
      {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < R ∧ 0 < x 1 ∧ x 1 < r} := by
    ext x
    simp only [LShape, mem_ofPred_eq, mem_union]
  rw [h_eq]
  exact h1.union h2

lemma isOpen_LShapeConvexHull (r R : ℝ) : IsOpen (LShapeConvexHull r R) :=
  (isOpen_LShape r R).convexHull

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

lemma kajiwara_slice_differentiableAt (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (z₁ z₂ : ℂ) (hz : (fun i => if i = 0 then z₁ else z₂) ∈ TubeDomain (LShape r R)) :
    DifferentiableAt ℂ (fun z => f (fun i => if i = 0 then z₁ else z)) z₂ := by
  let g : ℂ → (Fin 2 → ℂ) := fun z => (fun i => if i = 0 then z₁ else z)
  have hg_diff : Differentiable ℂ g := by
    intro z
    apply differentiableAt_pi.mpr
    intro i
    dsimp [g]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact differentiableAt_const z₁
    · simp only [hi, ↓reduceIte]
      exact differentiableAt_id
  have h_isOpen : IsOpen (TubeDomain (LShape r R)) := isOpen_TubeDomain (isOpen_LShape r R)
  apply DifferentiableAt.comp z₂ (hf_holo.differentiableAt (h_isOpen.mem_nhds hz)) (hg_diff z₂)

lemma kajiwara_circle_in_tube (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (w₁ : ℂ) (_hw₁ : 0 < w₁.im ∧ w₁.im < R)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_lt_up : ρ < R - w₁.im) (hρ_lt_down : ρ < w₁.im)
    (θ : ℝ) (z₂ : ℂ) (hz₂ : 0 < z₂.im ∧ z₂.im < r) :
    (fun i => if i = 0 then circleMap w₁ ρ θ else z₂) ∈ TubeDomain (LShape r R) := by
  simp only [TubeDomain, LShape, mem_ofPred_eq]
  right
  have h_im : (circleMap w₁ ρ θ).im = w₁.im + ρ * Real.sin θ := by
    simp [circleMap, Complex.add_im, Complex.mul_im, Complex.exp_im, Complex.exp_re]
  have h_sin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h_sin_ge : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  constructor
  · change 0 < (circleMap w₁ ρ θ).im; rw [h_im]; nlinarith
  · constructor
    · change (circleMap w₁ ρ θ).im < R; rw [h_im]; nlinarith
    · constructor
      · change 0 < z₂.im; exact hz₂.1
      · change z₂.im < r; exact hz₂.2

noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  deriv (fun (w : ℂ) => f (Function.update z j w)) (z j)

lemma partialDeriv_eq_cauchy_integral {n : ℕ} {U : Set (Fin n → ℂ)} (_hU : IsOpen U)
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U) (j : Fin n) (z₀ : Fin n → ℂ)
    (_hz₀ : z₀ ∈ U) (r : ℝ) (hr : 0 < r)
    (h_cball : Metric.closedBall (z₀ j) r ⊆ (fun w => Function.update z₀ j w) ⁻¹' U) :
    partialDeriv f j z₀ =
      (2 * Real.pi * I)⁻¹ * ∮ ζ in C(z₀ j, r), f (Function.update z₀ j ζ) / (ζ - z₀ j) ^ 2 := by
  let g : ℂ → ℂ := fun w => f (Function.update z₀ j w)
  have h_upd_diff : Differentiable ℂ (fun (w : ℂ) => Function.update z₀ j w) := by
    apply differentiable_pi.mpr
    intro i
    by_cases h : i = j
    · subst h
      have h_eq : (fun (w : ℂ) => Function.update z₀ i w i) = id := by ext w; simp
      rw [h_eq]
      exact differentiable_id
    · have h_eq : (fun (w : ℂ) => Function.update z₀ j w i) = fun w => z₀ i := by ext w; simp [h]
      rw [h_eq]
      exact differentiable_const _
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (z₀ j) r) := by
    apply DifferentiableOn.comp hf (h_upd_diff.differentiableOn) h_cball
  have hc := DifferentiableOn.deriv_eq_smul_circleIntegral (E := ℂ)
    (f := g) (c := z₀ j) (R := r) hr hg_diff
  have hc2 : ∮ z in C(z₀ j, r), (1 / (z - z₀ j) ^ 2) * g z =
      (2 * ↑Real.pi * I) * deriv g (z₀ j) := hc
  have h_eq : (fun z => (1 / (z - z₀ j) ^ 2) * g z) = (fun z => g z / (z - z₀ j) ^ 2) := by
    ext z
    ring
  rw [h_eq] at hc2
  have h_mul : (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(z₀ j, r), g ζ / (ζ - z₀ j) ^ 2 =
      (2 * Real.pi * I : ℂ)⁻¹ * ((2 * ↑Real.pi * I) * deriv g (z₀ j)) := by
    rw [hc2]
  rw [← mul_assoc] at h_mul
  have h_inv : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I : ℂ) = 1 := by
    apply inv_mul_cancel₀
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, or_false]
    intro h
    rcases h with h_false | h_pi
    · exact h_false
    · have h2 : (Real.pi : ℂ).re = 0 := by rw [h_pi]; rfl
      have h3 : (Real.pi : ℂ).re = Real.pi := rfl
      rw [h3] at h2
      exact Real.pi_pos.ne' h2
  rw [h_inv, one_mul] at h_mul
  exact h_mul.symm

noncomputable def bochner_f_eps (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  f z * Complex.exp (-↑ε * (z 0 ^ 2 + z 1 ^ 2))

noncomputable def bochner_fourier_transform_eps
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y : Fin 2 → ℝ) (ξ : Fin 2 → ℝ) : ℂ :=
  ∫ (x : Fin 2 → ℝ), bochner_f_eps f ε (fun i => ↑(x i) + I * ↑(y i)) *
    Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1)))

lemma fourier_shift_1d_eps_rect (a b ε M : ℝ) (hab : a ≤ b) (_hε : 0 < ε) (_hM : 0 < M)
    (g : ℂ → ℂ) (hg_holo : DifferentiableOn ℂ g {z | z.im ∈ Set.Icc a b}) :
    (((∫ (x : ℝ) in -M..M, g (↑x + ↑a * I)) - ∫ (x : ℝ) in -M..M, g (↑x + ↑b * I)) +
     I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) -
    I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I) = 0 := by
  let z : ℂ := -↑M + ↑a * I
  let w : ℂ := ↑M + ↑b * I
  have h_z_re : z.re = -M := by simp [z]
  have h_w_re : w.re = M := by simp [w]
  have h_z_im : z.im = a := by simp [z]
  have h_w_im : w.im = b := by simp [w]
  have H := integral_boundary_rect_eq_zero_of_differentiableOn g z w
  have hd : DifferentiableOn ℂ g (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    apply hg_holo.mono
    intro ζ hζ
    simp only [Set.mem_ofPred_eq]
    have hζ_im : ζ.im ∈ uIcc z.im w.im := hζ.2
    rw [h_z_im, h_w_im] at hζ_im
    have : uIcc a b = Icc a b := uIcc_of_le hab
    rwa [this] at hζ_im
  have H2 := H hd
  rw [h_z_re, h_w_re, h_z_im, h_w_im] at H2
  have h_cast : (↑(-M) : ℂ) = -↑M := by push_cast; rfl
  rw [h_cast] at H2
  exact H2

lemma tendsto_exp_neg_mul_sq_atTop (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M : ℝ => Real.exp (-ε * M ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h2 : Tendsto (fun M : ℝ => ε * M ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hε h1
  have h3 : Tendsto (fun M : ℝ => -ε * M ^ 2) atTop atBot := by
    have : (fun M : ℝ => -ε * M ^ 2) = (fun x => -x) ∘ (fun M : ℝ => ε * M ^ 2) := by
      ext M
      dsimp
      ring
    rw [this]
    exact tendsto_neg_atTop_atBot.comp h2
  exact Real.tendsto_exp_atBot.comp h3

lemma vertical_integral_tendsto_zero (a b ε C : ℝ) (hab : a ≤ b) (hε : 0 < ε)
    (g : ℂ → ℂ)
    (hg_bound : ∀ z : ℂ, z.im ∈ Set.Icc a b → ‖g z‖ ≤ C * Real.exp (-ε * z.re ^ 2)) :
    Tendsto (fun M : ℝ => ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) atTop (𝓝 0) := by
  have h_bound_M : ∀ M : ℝ,
      ‖∫ (y : ℝ) in a..b, g (↑M + ↑y * I)‖ ≤ (C * Real.exp (-ε * M ^ 2)) * |b - a| := by
    intro M
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hab] at hy
    have hy_Icc : y ∈ Icc a b := ⟨le_of_lt hy.1, hy.2⟩
    have hz_im : (↑M + ↑y * I : ℂ).im = y := by simp
    have hz_re : (↑M + ↑y * I : ℂ).re = M := by simp
    have hz_im_mem : (↑M + ↑y * I : ℂ).im ∈ Icc a b := by rwa [hz_im]
    have hg := hg_bound (↑M + ↑y * I) hz_im_mem
    rw [hz_re] at hg
    exact hg
  apply squeeze_zero_norm (h := h_bound_M)
  have h_lim := tendsto_exp_neg_mul_sq_atTop ε hε
  have h_mul := Tendsto.mul_const (|b - a|) (Tendsto.const_mul C h_lim)
  simp only [mul_zero, zero_mul] at h_mul
  exact h_mul

lemma vertical_integral_neg_tendsto_zero (a b ε C : ℝ) (hab : a ≤ b) (hε : 0 < ε)
    (g : ℂ → ℂ)
    (hg_bound : ∀ z : ℂ, z.im ∈ Set.Icc a b → ‖g z‖ ≤ C * Real.exp (-ε * z.re ^ 2)) :
    Tendsto (fun M : ℝ => ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) atTop (𝓝 0) := by
  have h_bound_M : ∀ M : ℝ,
      ‖∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)‖ ≤ (C * Real.exp (-ε * M ^ 2)) * |b - a| := by
    intro M
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hab] at hy
    have hy_Icc : y ∈ Icc a b := ⟨le_of_lt hy.1, hy.2⟩
    have hz_im : (-↑M + ↑y * I : ℂ).im = y := by simp
    have hz_re : (-↑M + ↑y * I : ℂ).re = -M := by simp
    have hz_im_mem : (-↑M + ↑y * I : ℂ).im ∈ Icc a b := by rwa [hz_im]
    have hg := hg_bound (-↑M + ↑y * I) hz_im_mem
    rw [hz_re] at hg
    have : (-M) ^ 2 = M ^ 2 := neg_sq M
    rw [this] at hg
    exact hg
  apply squeeze_zero_norm (h := h_bound_M)
  have h_lim := tendsto_exp_neg_mul_sq_atTop ε hε
  have h_mul := Tendsto.mul_const (|b - a|) (Tendsto.const_mul C h_lim)
  simp only [mul_zero, zero_mul] at h_mul
  exact h_mul

lemma integrable_of_gaussian_bound (ε C : ℝ) (hε : 0 < ε) (y : ℝ) (a b : ℝ) (hy : y ∈ Icc a b)
    (g : ℂ → ℂ) (hg_holo : DifferentiableOn ℂ g {z | z.im ∈ Set.Icc a b})
    (hg_bound : ∀ z : ℂ, z.im ∈ Set.Icc a b → ‖g z‖ ≤ C * Real.exp (-ε * z.re ^ 2)) :
    Integrable (fun x : ℝ => g (↑x + I * ↑y)) := by
  have h_cont_path : Continuous (fun x : ℝ => (↑x + I * ↑y : ℂ)) := by continuity
  have h_map : ∀ x : ℝ, (↑x + I * ↑y : ℂ).im ∈ Icc a b := by
    intro x
    have : (↑x + I * ↑y : ℂ).im = y := by simp
    rwa [this]
  have hg_conton : ContinuousOn g {z | z.im ∈ Icc a b} := hg_holo.continuousOn
  have hg_cont : Continuous (fun x : ℝ => g (↑x + I * ↑y)) :=
    ContinuousOn.comp_continuous hg_conton h_cont_path (fun x => h_map x)
  have h_meas : AEStronglyMeasurable (fun x : ℝ => g (↑x + I * ↑y)) volume :=
    hg_cont.aestronglyMeasurable
  have h_gauss : Integrable (fun x : ℝ => C * Real.exp (-ε * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hε).const_mul C
  apply Integrable.mono' h_gauss h_meas
  filter_upwards with x
  have h_re : (↑x + I * ↑y : ℂ).re = x := by simp
  have h_bound := hg_bound (↑x + I * ↑y) (h_map x)
  rwa [h_re] at h_bound

lemma fourier_shift_1d_eps (a b ε : ℝ) (hab : a < b) (hε : 0 < ε)
    (g : ℂ → ℂ) (hg_holo : DifferentiableOn ℂ g {z | z.im ∈ Set.Icc a b})
    (hg_bound : ∃ C : ℝ, ∀ z : ℂ, z.im ∈ Set.Icc a b → ‖g z‖ ≤ C * Real.exp (-ε * z.re ^ 2)) :
    ∫ (x : ℝ), g (↑x + I * ↑a) = ∫ (x : ℝ), g (↑x + I * ↑b) := by
  rcases hg_bound with ⟨C, hg_bound⟩
  have hab_le : a ≤ b := le_of_lt hab
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab_le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab_le, le_rfl⟩
  have hint_a := integrable_of_gaussian_bound ε C hε a a b ha_mem g hg_holo hg_bound
  have hint_b := integrable_of_gaussian_bound ε C hε b a b hb_mem g hg_holo hg_bound
  have h_comm_a : (fun x : ℝ => g (↑x + ↑a * I)) = (fun x : ℝ => g (↑x + I * ↑a)) := by
    ext x
    rw [mul_comm (a : ℂ) I]
  have h_comm_b : (fun x : ℝ => g (↑x + ↑b * I)) = (fun x : ℝ => g (↑x + I * ↑b)) := by
    ext x
    rw [mul_comm (b : ℂ) I]
  have h_tendsto_a :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have h_tendsto_b :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have h_tendsto_sub := h_tendsto_a.sub h_tendsto_b
  dsimp only [id] at h_tendsto_sub
  have h_rect_lim : Tendsto
      (fun M : ℝ => (∫ (x : ℝ) in -M..M, g (↑x + I * ↑a)) - (∫ (x : ℝ) in -M..M, g (↑x + I * ↑b)))
      atTop (𝓝 0) := by
    have h_v_pos := vertical_integral_tendsto_zero a b ε C hab_le hε g hg_bound
    have h_v_neg := vertical_integral_neg_tendsto_zero a b ε C hab_le hε g hg_bound
    have h_rhs : Tendsto (fun M : ℝ =>
        - (I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) + (I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)))
        atTop (𝓝 0) := by
      have h1 := (h_v_pos.const_smul I).neg
      have h2 := h_v_neg.const_smul I
      have h12 := h1.add h2
      simp only [smul_zero, neg_zero, zero_add] at h12
      exact h12
    apply Tendsto.congr' _ h_rhs
    filter_upwards [eventually_gt_atTop 0] with M hM
    have h_rect := fourier_shift_1d_eps_rect a b ε M hab_le hε hM g hg_holo
    rw [h_comm_a, h_comm_b] at h_rect
    have h_sub : (∫ (x : ℝ) in -M..M, g (↑x + I * ↑a)) - (∫ (x : ℝ) in -M..M, g (↑x + I * ↑b)) =
        - (I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) + (I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) := by
      calc
        (∫ (x : ℝ) in -M..M, g (↑x + I * ↑a)) - (∫ (x : ℝ) in -M..M, g (↑x + I * ↑b))
        _ = (((∫ (x : ℝ) in -M..M, g (↑x + I * ↑a)) - (∫ (x : ℝ) in -M..M, g (↑x + I * ↑b)) +
              I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) -
             I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) -
            (I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) +
            (I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) := by ring
        _ = 0 - (I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) +
            (I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) := by rw [h_rect]
        _ = - (I • ∫ (y : ℝ) in a..b, g (↑M + ↑y * I)) +
            (I • ∫ (y : ℝ) in a..b, g (-↑M + ↑y * I)) := by ring
    exact h_sub.symm
  have h_eq_zero : (∫ (x : ℝ), g (↑x + I * ↑a)) - (∫ (x : ℝ), g (↑x + I * ↑b)) = 0 :=
    tendsto_nhds_unique h_tendsto_sub h_rect_lim
  exact sub_eq_zero.mp h_eq_zero

lemma fourier_shift_1d_eps_uIcc (a b ε : ℝ) (hε : 0 < ε)
    (g : ℂ → ℂ) (hg_holo : DifferentiableOn ℂ g {z | z.im ∈ uIcc a b})
    (hg_bound : ∃ C : ℝ, ∀ z : ℂ, z.im ∈ uIcc a b → ‖g z‖ ≤ C * Real.exp (-ε * z.re ^ 2)) :
    ∫ (x : ℝ), g (↑x + I * ↑a) = ∫ (x : ℝ), g (↑x + I * ↑b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h_uIcc : uIcc a b = Icc a b := uIcc_of_le (le_of_lt hab)
    rw [h_uIcc] at hg_holo hg_bound
    exact fourier_shift_1d_eps a b ε hab hε g hg_holo hg_bound
  · rfl
  · have h_uIcc : uIcc a b = Icc b a := uIcc_of_ge (le_of_lt hba)
    rw [h_uIcc] at hg_holo hg_bound
    have h_rev := fourier_shift_1d_eps b a ε hba hε g hg_holo hg_bound
    exact h_rev.symm

lemma exp_sub_I_mul_add (x y ξ : ℝ) :
    Complex.exp (-I * (↑x * ↑ξ)) * ↑(Real.exp (y * ξ)) =
    Complex.exp (-I * ((↑x + I * ↑y) * ↑ξ)) := by
  have h_exp_real : (↑(Real.exp (y * ξ)) : ℂ) = Complex.exp (↑(y * ξ)) := by
    exact ofReal_exp (y * ξ)
  rw [h_exp_real, ← Complex.exp_add]
  congr 1
  push_cast
  have h_I2 : I ^ 2 = -1 := I_sq
  linear_combination (↑ξ * ↑y) * h_I2

lemma exp_sub_I_mul_add_2d (x y ξ : Fin 2 → ℝ) :
    Complex.exp (-I * (↑(x 0) * ↑(ξ 0) + ↑(x 1) * ↑(ξ 1))) * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) =
    Complex.exp (-I * ((↑(x 0) + I * ↑(y 0)) * ↑(ξ 0) + (↑(x 1) + I * ↑(y 1)) * ↑(ξ 1))) := by
  have h_exp_real : (↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) : ℂ) =
      Complex.exp (↑(y 0 * ξ 0 + y 1 * ξ 1)) := by
    exact ofReal_exp (y 0 * ξ 0 + y 1 * ξ 1)
  rw [h_exp_real, ← Complex.exp_add]
  congr 1
  push_cast
  have h_I2 : I ^ 2 = -1 := I_sq
  linear_combination ((↑(ξ 0) * ↑(y 0) + ↑(ξ 1) * ↑(y 1))) * h_I2

noncomputable def bochner_integrand_F
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (z : Fin 2 → ℂ) : ℂ :=
  bochner_f_eps f ε z * Complex.exp (-I * (z 0 * ↑(ξ 0) + z 1 * ↑(ξ 1)))

lemma bochner_fourier_mul_exp_eq_integral (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y ξ : Fin 2 → ℝ) :
    bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) =
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i)) := by
  unfold bochner_fourier_transform_eps bochner_integrand_F
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_assoc]
  congr 1
  exact exp_sub_I_mul_add_2d x y ξ

lemma integral_finTwo_eq_integral_prod (g : (Fin 2 → ℝ) → ℂ) (hg : Integrable g) :
    ∫ (x : Fin 2 → ℝ), g x = ∫ (x₀ : ℝ), ∫ (x₁ : ℝ), g ![x₀, x₁] := by
  have h_pres := volume_preserving_finTwoArrow ℝ
  have H := h_pres.integral_comp' (fun p : ℝ × ℝ => g ![p.1, p.2])
  have h_comp : (fun x : Fin 2 → ℝ =>
      g ![(MeasurableEquiv.finTwoArrow x).1, (MeasurableEquiv.finTwoArrow x).2]) = g := by
    ext x
    rw [MeasurableEquiv.finTwoArrow_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [h_comp] at H
  rw [H]
  have h_emb := (@MeasurableEquiv.finTwoArrow ℝ _).measurableEmbedding
  have h_int_iff := h_pres.integrable_comp_emb h_emb (g := fun p : ℝ × ℝ => g ![p.1, p.2])
  have h_comp_fun : (fun p : ℝ × ℝ => g ![p.1, p.2]) ∘ (⇑MeasurableEquiv.finTwoArrow) = g := by
    ext x
    exact congr_fun h_comp x
  rw [h_comp_fun] at h_int_iff
  have h_int_prod : Integrable (fun p : ℝ × ℝ => g ![p.1, p.2]) volume := h_int_iff.mp hg
  exact integral_prod (fun p : ℝ × ℝ => g ![p.1, p.2]) h_int_prod

lemma sq_add_I_mul_re (x y : ℝ) :
    ((↑x + I * ↑y : ℂ) ^ 2).re = x ^ 2 - y ^ 2 := by
  have : ((x : ℂ) + I * (y : ℂ)) ^ 2 = ((x : ℂ) + I * (y : ℂ)) * ((x : ℂ) + I * (y : ℂ)) :=
    sq ((x : ℂ) + I * (y : ℂ))
  rw [this]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma neg_ofReal_mul_re (ε : ℝ) (w : ℂ) :
    (- (ε : ℂ) * w).re = -ε * w.re := by
  simp

lemma norm_exp_gaussian_decay (ε : ℝ) (x y : Fin 2 → ℝ) :
    ‖Complex.exp (-↑ε * ((↑(x 0) + I * ↑(y 0)) ^ 2 + (↑(x 1) + I * ↑(y 1)) ^ 2))‖ =
    Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) := by
  rw [Complex.norm_exp]
  have h_re :
      ((- (ε : ℂ)) * (((x 0 : ℂ) + I * (y 0 : ℂ)) ^ 2 + ((x 1 : ℂ) + I * (y 1 : ℂ)) ^ 2)).re =
      -ε * (x 0 ^ 2 + x 1 ^ 2) + ε * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [neg_ofReal_mul_re, add_re, sq_add_I_mul_re, sq_add_I_mul_re]
    ring
  rw [h_re, Real.exp_add]

lemma norm_exp_fourier (ξ : Fin 2 → ℝ) (x y : Fin 2 → ℝ) :
    ‖Complex.exp
      (-I * (((x 0 : ℂ) + I * (y 0 : ℂ)) * (ξ 0 : ℂ) + ((x 1 : ℂ) + I * (y 1 : ℂ)) * (ξ 1 : ℂ)))‖ =
    Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma bochner_integrand_norm_eq (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (x y : Fin 2 → ℝ) :
    ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ =
    ‖f (fun i => ↑(x i) + I * ↑(y i))‖ * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) *
    Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  unfold bochner_integrand_F bochner_f_eps
  rw [norm_mul, norm_mul]
  have h_gauss := norm_exp_gaussian_decay ε x y
  have h_fourier := norm_exp_fourier ξ x y
  rw [h_gauss, h_fourier]
  ring

lemma integrable_gaussian_2d (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) := by
  have h_eq : (fun x : Fin 2 → ℝ => Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) =
      (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * Real.exp (-ε * p.2 ^ 2)) ∘
      (⇑MeasurableEquiv.finTwoArrow) := by
    ext x
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_eq]
  have h_pres := volume_preserving_finTwoArrow ℝ
  have h_emb := (@MeasurableEquiv.finTwoArrow ℝ _).measurableEmbedding
  rw [h_pres.integrable_comp_emb h_emb]
  have h1 : Integrable (fun x : ℝ => Real.exp (-ε * x ^ 2)) volume := integrable_exp_neg_mul_sq hε
  have h_prod : Integrable
      (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * Real.exp (-ε * p.2 ^ 2)) volume :=
    Integrable.mul_prod h1 h1
  exact h_prod

noncomputable def bochner_slice0
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (z₁ : ℂ) (w : ℂ) : ℂ :=
  bochner_integrand_F f ε ξ ![w, z₁]

lemma slice0_eq_integrand (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (x y : Fin 2 → ℝ) :
    bochner_slice0 f ε ξ (↑(x 1) + I * ↑(y 1)) (↑(x 0) + I * ↑(y 0)) =
    bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i)) := by
  unfold bochner_slice0
  congr 1
  ext i
  fin_cases i <;> rfl

noncomputable def bochner_slice1
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (z₀ : ℂ) (w : ℂ) : ℂ :=
  bochner_integrand_F f ε ξ ![z₀, w]

lemma slice1_eq_integrand (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (x y : Fin 2 → ℝ) :
    bochner_slice1 f ε ξ (↑(x 0) + I * ↑(y 0)) (↑(x 1) + I * ↑(y 1)) =
    bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i)) := by
  unfold bochner_slice1
  congr 1
  ext i
  fin_cases i <;> rfl

lemma mem_TubeDomain_pure_imag (V : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) :
    (fun i => ↑(0 : ℝ) + I * ↑(y i)) ∈ TubeDomain V ↔ y ∈ V := by
  simp [TubeDomain]

lemma diff_affine_slice1 (z₀ : ℂ) :
    Differentiable ℂ (fun w : ℂ => (![z₀, w] : Fin 2 → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_const z₀
  · exact differentiable_id

lemma bochner_slice1_diffOn (r R : ℝ)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (ε : ℝ) (ξ : Fin 2 → ℝ) (x₀ y₀ y₁ y₁' : ℝ)
    (h_path : ∀ t ∈ uIcc y₁ y₁', ![y₀, t] ∈ LShape r R) :
    DifferentiableOn ℂ (fun w => bochner_integrand_F f ε ξ ![↑x₀ + I * ↑y₀, w])
      {w : ℂ | w.im ∈ uIcc y₁ y₁'} := by
  let z₀ : ℂ := ↑x₀ + I * ↑y₀
  have hz₀_im : z₀.im = y₀ := by simp [z₀]
  let L : ℂ → (Fin 2 → ℂ) := fun w => ![z₀, w]
  have hL_diff : Differentiable ℂ L := diff_affine_slice1 z₀
  have h_maps : MapsTo L {w : ℂ | w.im ∈ uIcc y₁ y₁'} (TubeDomain (LShape r R)) := by
    intro w hw
    simp only [mem_ofPred_eq] at hw
    simp only [TubeDomain, mem_ofPred_eq]
    have h_im : (fun i => (L w i).im) = ![y₀, w.im] := by
      ext i
      fin_cases i
      · simp [L, hz₀_im]
      · simp [L]
    rw [h_im]
    exact h_path w.im hw
  have hf_comp : DifferentiableOn ℂ (f ∘ L) {w : ℂ | w.im ∈ uIcc y₁ y₁'} :=
    hf_holo.comp hL_diff.differentiableOn h_maps
  have h_f_eps :
      DifferentiableOn ℂ (fun w => bochner_f_eps f ε (L w)) {w : ℂ | w.im ∈ uIcc y₁ y₁'} := by
    unfold bochner_f_eps
    apply DifferentiableOn.mul hf_comp
    have h_exp : Differentiable ℂ (fun w => Complex.exp (-↑ε * ((L w 0) ^ 2 + (L w 1) ^ 2))) := by
      apply Differentiable.comp Complex.differentiable_exp
      apply Differentiable.mul (differentiable_const _)
      apply Differentiable.add
      · exact (differentiable_pi.mp hL_diff 0).pow 2
      · exact (differentiable_pi.mp hL_diff 1).pow 2
    exact h_exp.differentiableOn
  unfold bochner_integrand_F
  apply DifferentiableOn.mul h_f_eps
  have h_fourier :
      Differentiable ℂ (fun w => Complex.exp (-I * (L w 0 * ↑(ξ 0) + L w 1 * ↑(ξ 1)))) := by
    apply Differentiable.comp Complex.differentiable_exp
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.add
    · exact (differentiable_pi.mp hL_diff 0).mul (differentiable_const _)
    · exact (differentiable_pi.mp hL_diff 1).mul (differentiable_const _)
  exact h_fourier.differentiableOn

lemma bound_on_uIcc (y₁ y₁' : ℝ) (t : ℝ) (ht : t ∈ uIcc y₁ y₁') :
    |t| ≤ max (|y₁|) (|y₁'|) := by
  rw [uIcc, mem_Icc] at ht
  have h1 : min y₁ y₁' ≤ t := ht.1
  have h2 : t ≤ max y₁ y₁' := ht.2
  have h_min_ge : - max (|y₁|) (|y₁'|) ≤ min y₁ y₁' := by
    rcases min_cases y₁ y₁' with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      have : -|y₁| ≤ y₁ := neg_abs_le y₁
      have : - max (|y₁|) (|y₁'|) ≤ -|y₁| := neg_le_neg (le_max_left _ _)
      linarith
    · rw [hmin]
      have : -|y₁'| ≤ y₁' := neg_abs_le y₁'
      have : - max (|y₁|) (|y₁'|) ≤ -|y₁'| := neg_le_neg (le_max_right _ _)
      linarith
  have h_max_le : max y₁ y₁' ≤ max (|y₁|) (|y₁'|) := by
    rcases max_cases y₁ y₁' with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]
      exact le_trans (le_abs_self y₁) (le_max_left _ _)
    · rw [hmax]
      exact le_trans (le_abs_self y₁') (le_max_right _ _)
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma sq_le_sq_of_bound (y₁ y₁' : ℝ) (t : ℝ) (ht : t ∈ uIcc y₁ y₁') :
    t ^ 2 ≤ (max (|y₁|) (|y₁'|)) ^ 2 := by
  have hb := bound_on_uIcc y₁ y₁' t ht
  have h_nonneg : 0 ≤ max (|y₁|) (|y₁'|) := le_max_of_le_left (abs_nonneg y₁)
  nlinarith [abs_le.mp hb]

lemma mul_le_mul_of_bound (y₁ y₁' ξ₁ : ℝ) (t : ℝ) (ht : t ∈ uIcc y₁ y₁') :
    t * ξ₁ ≤ max (|y₁|) (|y₁'|) * |ξ₁| := by
  have hb := bound_on_uIcc y₁ y₁' t ht
  have h1 : t * ξ₁ ≤ |t * ξ₁| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |t| * |ξ₁| ≤ max (|y₁|) (|y₁'|) * |ξ₁| := by
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  exact le_trans h1 h2

lemma bochner_slice1_bound_const (f : (Fin 2 → ℂ) → ℂ)
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε) (ξ : Fin 2 → ℝ) (x₀ y₀ y₁ y₁' : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₁ y₁' →
      ‖bochner_integrand_F f ε ξ ![↑x₀ + I * ↑y₀, w]‖ ≤ C * Real.exp (-ε * w.re ^ 2) := by
  rcases hf_bound with ⟨M, hM⟩
  let K := max (|y₁|) (|y₁'|)
  let C := max M 0 * Real.exp (-ε * x₀ ^ 2) * Real.exp (ε * (y₀ ^ 2 + K ^ 2)) *
    Real.exp (y₀ * ξ 0 + K * |ξ 1|)
  use C
  intro w hw
  have h_rep : ![↑x₀ + I * ↑y₀, w] = fun i => ↑(![x₀, w.re] i) + I * ↑(![y₀, w.im] i) := by
    ext i
    fin_cases i
    · simp
    · simp [mul_comm I ↑w.im, Complex.re_add_im]
  rw [h_rep]
  rw [bochner_integrand_norm_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h_bound_f : ‖f (fun i => ↑(![x₀, w.re] i) + I * ↑(![y₀, w.im] i))‖ ≤ max M 0 :=
    le_trans (hM _) (le_max_left M 0)
  have h_gauss : Real.exp (-ε * (x₀ ^ 2 + w.re ^ 2)) =
      Real.exp (-ε * x₀ ^ 2) * Real.exp (-ε * w.re ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_gauss]
  have h_sq_le : w.im ^ 2 ≤ K ^ 2 := sq_le_sq_of_bound y₁ y₁' w.im hw
  have h_exp_y : Real.exp (ε * (y₀ ^ 2 + w.im ^ 2)) ≤ Real.exp (ε * (y₀ ^ 2 + K ^ 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h_mul_le : w.im * ξ 1 ≤ K * |ξ 1| := mul_le_mul_of_bound y₁ y₁' (ξ 1) w.im hw
  have h_exp_xi : Real.exp (y₀ * ξ 0 + w.im * ξ 1) ≤ Real.exp (y₀ * ξ 0 + K * |ξ 1|) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h_rew1 : ‖f (fun i => ↑(![x₀, w.re] i) + I * ↑(![y₀, w.im] i))‖ *
      (Real.exp (-ε * x₀ ^ 2) * Real.exp (-ε * w.re ^ 2)) *
      Real.exp (ε * (y₀ ^ 2 + w.im ^ 2)) * Real.exp (y₀ * ξ 0 + w.im * ξ 1) =
      (‖f (fun i => ↑(![x₀, w.re] i) + I * ↑(![y₀, w.im] i))‖ *
      Real.exp (-ε * x₀ ^ 2) *
      Real.exp (ε * (y₀ ^ 2 + w.im ^ 2)) * Real.exp (y₀ * ξ 0 + w.im * ξ 1)) *
      Real.exp (-ε * w.re ^ 2) := by ring
  rw [h_rew1]
  dsimp [C]
  have h_le_core : ‖f (fun i => ↑(![x₀, w.re] i) + I * ↑(![y₀, w.im] i))‖ *
      Real.exp (-ε * x₀ ^ 2) *
      Real.exp (ε * (y₀ ^ 2 + w.im ^ 2)) * Real.exp (y₀ * ξ 0 + w.im * ξ 1) ≤
      max M 0 * Real.exp (-ε * x₀ ^ 2) * Real.exp (ε * (y₀ ^ 2 + K ^ 2)) *
        Real.exp (y₀ * ξ 0 + K * |ξ 1|) := by
    have h1 : 0 ≤ Real.exp (-ε * x₀ ^ 2) := (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (ε * (y₀ ^ 2 + w.im ^ 2)) := (Real.exp_pos _).le
    have h3 : 0 ≤ Real.exp (y₀ * ξ 0 + w.im * ξ 1) := (Real.exp_pos _).le
    gcongr
  exact mul_le_mul_of_nonneg_right h_le_core (Real.exp_pos _).le

lemma bochner_slice1_bound (_r _R : ℝ)
    (f : (Fin 2 → ℂ) → ℂ)
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ) (x₀ y₀ y₁ y₁' : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₁ y₁' →
      ‖bochner_integrand_F f ε ξ ![↑x₀ + I * ↑y₀, w]‖ ≤ C * Real.exp (-ε * w.re ^ 2) := by
  exact bochner_slice1_bound_const f hf_bound ε hε.le ξ x₀ y₀ y₁ y₁'

lemma bochner_integrand_integrable_of_bound (f : (Fin 2 → ℂ) → ℂ)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (C : ℝ)
    (h_bound : ∀ (x : Fin 2 → ℝ), ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ ≤
      C * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)))
    (h_meas : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) volume) :
    Integrable (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) := by
  have h_int_gauss : Integrable (fun x : Fin 2 → ℝ => Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) :=
    integrable_gaussian_2d ε hε
  have h_int_g : Integrable (fun x : Fin 2 → ℝ => C * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) :=
    h_int_gauss.const_mul C
  exact Integrable.mono' h_int_g h_meas (ae_of_all _ h_bound)

lemma bochner_integrand_bound_2d (f : (Fin 2 → ℂ) → ℂ)
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    ∃ C : ℝ, ∀ (x : Fin 2 → ℝ), ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ ≤
      C * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by
  rcases hf_bound with ⟨M, hM⟩
  let C := max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)
  use C
  intro x
  rw [bochner_integrand_norm_eq]
  have hM_x : ‖f (fun i => ↑(x i) + I * ↑(y i))‖ ≤ max M 0 := le_trans (hM _) (le_max_left M 0)
  have h_exp_nonneg : 0 ≤ Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := (Real.exp_pos _).le
  have h_exp_y_nonneg :
      0 ≤ Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by positivity
  have h_rew : ‖f (fun i => ↑(x i) + I * ↑(y i))‖ * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) *
    Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) =
    (‖f (fun i => ↑(x i) + I * ↑(y i))‖ *
      (Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1))) *
      Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by ring
  rw [h_rew]
  dsimp [C]
  have h_c_rew : max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) *
        Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) =
      (max M 0 * (Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1))) *
        Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by ring
  rw [h_c_rew]
  apply mul_le_mul_of_nonneg_right _ h_exp_nonneg
  apply mul_le_mul_of_nonneg_right hM_x h_exp_y_nonneg

lemma bochner_integrand_norm_le_gaussian (f : (Fin 2 → ℂ) → ℂ)
    (M : ℝ) (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ ≤
      (max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) *
        Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [bochner_integrand_norm_eq]
  have hM_x : ‖f (fun i => ↑(x i) + I * ↑(y i))‖ ≤ max M 0 := le_trans (hM _) (le_max_left M 0)
  have h_exp_nonneg : 0 ≤ Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := (Real.exp_pos _).le
  have h_exp_y_nonneg :
      0 ≤ Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by positivity
  have h_rew : ‖f (fun i => ↑(x i) + I * ↑(y i))‖ * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) *
    Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) =
    (‖f (fun i => ↑(x i) + I * ↑(y i))‖ *
      (Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1))) *
      Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by ring
  rw [h_rew]
  have h_c_rew : max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) *
        Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) =
      (max M 0 * (Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) * Real.exp (y 0 * ξ 0 + y 1 * ξ 1))) *
        Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) := by ring
  rw [h_c_rew]
  apply mul_le_mul_of_nonneg_right _ h_exp_nonneg
  apply mul_le_mul_of_nonneg_right hM_x h_exp_y_nonneg

lemma bochner_integrand_continuous_2d (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ)
    (hf_cont : Continuous (fun x : Fin 2 → ℝ => f (fun i => ↑(x i) + I * ↑(y i)))) :
    Continuous (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) := by
  unfold bochner_integrand_F bochner_f_eps
  apply Continuous.mul
  · apply Continuous.mul hf_cont
    apply Continuous.comp Complex.continuous_exp
    apply Continuous.mul continuous_const
    apply Continuous.add
    · apply Continuous.pow
      exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add continuous_const
    · apply Continuous.pow
      exact (Complex.continuous_ofReal.comp (continuous_apply 1)).add continuous_const
  · apply Continuous.comp Complex.continuous_exp
    apply Continuous.mul continuous_const
    apply Continuous.add
    · apply Continuous.mul
      · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add continuous_const
      · exact continuous_const
    · apply Continuous.mul
      · exact (Complex.continuous_ofReal.comp (continuous_apply 1)).add continuous_const
      · exact continuous_const

lemma continuous_slice_map (y : Fin 2 → ℝ) :
    Continuous (fun (x : Fin 2 → ℝ) => (fun i : Fin 2 => (x i : ℂ) + I * (y i : ℂ))) := by
  apply continuous_pi
  intro i
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const

lemma bochner_f_cont_of_holo (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    Continuous (fun x : Fin 2 → ℝ => f (fun i => ↑(x i) + I * ↑(y i))) := by
  have h_maps : ∀ x : Fin 2 → ℝ,
      (fun i : Fin 2 => (x i : ℂ) + I * (y i : ℂ)) ∈ TubeDomain (LShape r R) := by
    intro x
    simp only [TubeDomain, mem_ofPred_eq]
    have h_im : (fun i => ((x i : ℂ) + I * (y i : ℂ)).im) = y := by
      ext i
      simp
    rw [h_im]
    exact hy
  exact ContinuousOn.comp_continuous hf_holo.continuousOn (continuous_slice_map y) h_maps

lemma bochner_integrand_aestronglyMeasurable_2d (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (ε : ℝ) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    AEStronglyMeasurable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) volume := by
  have h_cont := bochner_integrand_continuous_2d f ε ξ y (bochner_f_cont_of_holo r R f hf_holo y hy)
  exact h_cont.aestronglyMeasurable

lemma bochner_integrand_integrable_2d (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    Integrable (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) := by
  rcases bochner_integrand_bound_2d f hf_bound ε ξ y with ⟨C, h_bound⟩
  have h_meas := bochner_integrand_aestronglyMeasurable_2d r R f hf_holo ε ξ y hy
  exact bochner_integrand_integrable_of_bound f ε hε ξ y C h_bound h_meas

lemma bochner_integrand_integral_norm_le (r R : ℝ) (f : (Fin 2 → ℂ) → ℂ)
    (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (M : ℝ) (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    (∫ (x : Fin 2 → ℝ), ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖) ≤
      (max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) *
        ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) *
        Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  let C0 := max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2))
  have hint_gauss : Integrable (fun x : Fin 2 → ℝ => Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) :=
    integrable_gaussian_2d ε hε
  have h_int_bound : Integrable (fun x : Fin 2 → ℝ =>
      (C0 * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) :=
    hint_gauss.const_mul _
  have h_meas := (bochner_integrand_aestronglyMeasurable_2d r R f hf_holo ε ξ y hy).norm
  have h_le := integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) h_int_bound
    (ae_of_all _ (bochner_integrand_norm_le_gaussian f M hM ε ξ y))
  have h_eq : (∫ (x : Fin 2 → ℝ),
        (C0 * Real.exp (y 0 * ξ 0 + y 1 * ξ 1)) * Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) =
      (C0 * ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) *
        Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
    rw [MeasureTheory.integral_const_mul]
    ring
  rw [h_eq] at h_le
  exact h_le

lemma bochner_shift_axis1 (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ)
    (y₀ y₁ y₁' : ℝ)
    (h_path : ∀ t ∈ uIcc y₁ y₁', ![y₀, t] ∈ LShape r R) :
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁] =
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁'] := by
  have hy1_eq : (fun x : Fin 2 → ℝ =>
      bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁]) =
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(![y₀, y₁] i))) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hy1'_eq : (fun x : Fin 2 → ℝ =>
      bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁']) =
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(![y₀, y₁'] i))) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hint1 : Integrable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁]) := by
    rw [hy1_eq]
    exact bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε ξ ![y₀, y₁]
      (h_path y₁ left_mem_uIcc)
  have hint2 : Integrable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁']) := by
    rw [hy1'_eq]
    exact bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε ξ ![y₀, y₁']
      (h_path y₁' right_mem_uIcc)
  rw [integral_finTwo_eq_integral_prod _ hint1]
  rw [integral_finTwo_eq_integral_prod _ hint2]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  let g : ℂ → ℂ := fun w => bochner_integrand_F f ε ξ ![↑x₀ + I * ↑y₀, w]
  have hg_holo : DifferentiableOn ℂ g {w : ℂ | w.im ∈ uIcc y₁ y₁'} :=
    bochner_slice1_diffOn r R f hf_holo ε ξ x₀ y₀ y₁ y₁' h_path
  have hg_bound : ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₁ y₁' → ‖g w‖ ≤ C * Real.exp (-ε * w.re ^ 2) :=
    bochner_slice1_bound r R f hf_bound ε hε ξ x₀ y₀ y₁ y₁'
  have h_shift := fourier_shift_1d_eps_uIcc y₁ y₁' ε hε g hg_holo hg_bound
  exact h_shift

lemma diff_affine_slice0 (z₁ : ℂ) :
    Differentiable ℂ (fun w : ℂ => (![w, z₁] : Fin 2 → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const z₁

lemma bochner_slice0_diffOn (r R : ℝ)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (ε : ℝ) (ξ : Fin 2 → ℝ) (x₁ y₀ y₀' y₁ : ℝ)
    (h_path : ∀ s ∈ uIcc y₀ y₀', ![s, y₁] ∈ LShape r R) :
    DifferentiableOn ℂ (fun w => bochner_integrand_F f ε ξ ![w, ↑x₁ + I * ↑y₁])
      {w : ℂ | w.im ∈ uIcc y₀ y₀'} := by
  let z₁ : ℂ := ↑x₁ + I * ↑y₁
  have hz₁_im : z₁.im = y₁ := by simp [z₁]
  let L : ℂ → (Fin 2 → ℂ) := fun w => ![w, z₁]
  have hL_diff : Differentiable ℂ L := diff_affine_slice0 z₁
  have h_maps : MapsTo L {w : ℂ | w.im ∈ uIcc y₀ y₀'} (TubeDomain (LShape r R)) := by
    intro w hw
    simp only [mem_ofPred_eq] at hw
    simp only [TubeDomain, mem_ofPred_eq]
    have h_im : (fun i => (L w i).im) = ![w.im, y₁] := by
      ext i
      fin_cases i
      · simp [L]
      · simp [L, hz₁_im]
    rw [h_im]
    exact h_path w.im hw
  have hf_comp : DifferentiableOn ℂ (f ∘ L) {w : ℂ | w.im ∈ uIcc y₀ y₀'} :=
    hf_holo.comp hL_diff.differentiableOn h_maps
  have h_f_eps : DifferentiableOn ℂ (fun w => bochner_f_eps f ε (L w))
      {w : ℂ | w.im ∈ uIcc y₀ y₀'} := by
    unfold bochner_f_eps
    apply DifferentiableOn.mul hf_comp
    have h_exp : Differentiable ℂ (fun w => Complex.exp (-↑ε * ((L w 0) ^ 2 + (L w 1) ^ 2))) := by
      apply Differentiable.comp Complex.differentiable_exp
      apply Differentiable.mul (differentiable_const _)
      apply Differentiable.add
      · exact (differentiable_pi.mp hL_diff 0).pow 2
      · exact (differentiable_pi.mp hL_diff 1).pow 2
    exact h_exp.differentiableOn
  unfold bochner_integrand_F
  apply DifferentiableOn.mul h_f_eps
  have h_fourier : Differentiable ℂ
      (fun w => Complex.exp (-I * (L w 0 * ↑(ξ 0) + L w 1 * ↑(ξ 1)))) := by
    apply Differentiable.comp Complex.differentiable_exp
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.add
    · exact (differentiable_pi.mp hL_diff 0).mul (differentiable_const _)
    · exact (differentiable_pi.mp hL_diff 1).mul (differentiable_const _)
  exact h_fourier.differentiableOn

lemma bochner_slice0_bound_const (f : (Fin 2 → ℂ) → ℂ)
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε) (ξ : Fin 2 → ℝ) (x₁ y₀ y₀' y₁ : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₀ y₀' →
      ‖bochner_integrand_F f ε ξ ![w, ↑x₁ + I * ↑y₁]‖ ≤ C * Real.exp (-ε * w.re ^ 2) := by
  rcases hf_bound with ⟨M, hM⟩
  let K := max (|y₀|) (|y₀'|)
  let C := max M 0 * Real.exp (-ε * x₁ ^ 2) * Real.exp (ε * (K ^ 2 + y₁ ^ 2)) *
    Real.exp (K * |ξ 0| + y₁ * ξ 1)
  use C
  intro w hw
  have h_rep : ![w, ↑x₁ + I * ↑y₁] = fun i => ↑(![w.re, x₁] i) + I * ↑(![w.im, y₁] i) := by
    ext i
    fin_cases i
    · simp [mul_comm I ↑w.im, Complex.re_add_im]
    · simp
  rw [h_rep]
  rw [bochner_integrand_norm_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h_bound_f : ‖f (fun i => ↑(![w.re, x₁] i) + I * ↑(![w.im, y₁] i))‖ ≤ max M 0 :=
    le_trans (hM _) (le_max_left M 0)
  have h_gauss : Real.exp (-ε * (w.re ^ 2 + x₁ ^ 2)) =
      Real.exp (-ε * w.re ^ 2) * Real.exp (-ε * x₁ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_gauss]
  have h_sq_le : w.im ^ 2 ≤ K ^ 2 := sq_le_sq_of_bound y₀ y₀' w.im hw
  have h_exp_y : Real.exp (ε * (w.im ^ 2 + y₁ ^ 2)) ≤ Real.exp (ε * (K ^ 2 + y₁ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h_mul_le : w.im * ξ 0 ≤ K * |ξ 0| := mul_le_mul_of_bound y₀ y₀' (ξ 0) w.im hw
  have h_exp_xi : Real.exp (w.im * ξ 0 + y₁ * ξ 1) ≤ Real.exp (K * |ξ 0| + y₁ * ξ 1) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h_rew1 : ‖f (fun i => ↑(![w.re, x₁] i) + I * ↑(![w.im, y₁] i))‖ *
      (Real.exp (-ε * w.re ^ 2) * Real.exp (-ε * x₁ ^ 2)) *
      Real.exp (ε * (w.im ^ 2 + y₁ ^ 2)) * Real.exp (w.im * ξ 0 + y₁ * ξ 1) =
      (‖f (fun i => ↑(![w.re, x₁] i) + I * ↑(![w.im, y₁] i))‖ *
      Real.exp (-ε * x₁ ^ 2) *
      Real.exp (ε * (w.im ^ 2 + y₁ ^ 2)) * Real.exp (w.im * ξ 0 + y₁ * ξ 1)) *
      Real.exp (-ε * w.re ^ 2) := by ring
  rw [h_rew1]
  dsimp [C]
  have h_le_core : ‖f (fun i => ↑(![w.re, x₁] i) + I * ↑(![w.im, y₁] i))‖ *
      Real.exp (-ε * x₁ ^ 2) *
      Real.exp (ε * (w.im ^ 2 + y₁ ^ 2)) * Real.exp (w.im * ξ 0 + y₁ * ξ 1) ≤
      max M 0 * Real.exp (-ε * x₁ ^ 2) * Real.exp (ε * (K ^ 2 + y₁ ^ 2)) *
        Real.exp (K * |ξ 0| + y₁ * ξ 1) := by
    have h1 : 0 ≤ Real.exp (-ε * x₁ ^ 2) := (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (ε * (w.im ^ 2 + y₁ ^ 2)) := (Real.exp_pos _).le
    have h3 : 0 ≤ Real.exp (w.im * ξ 0 + y₁ * ξ 1) := (Real.exp_pos _).le
    gcongr
  exact mul_le_mul_of_nonneg_right h_le_core (Real.exp_pos _).le

lemma bochner_slice0_bound (_r _R : ℝ)
    (f : (Fin 2 → ℂ) → ℂ)
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ) (x₁ y₀ y₀' y₁ : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₀ y₀' →
      ‖bochner_integrand_F f ε ξ ![w, ↑x₁ + I * ↑y₁]‖ ≤ C * Real.exp (-ε * w.re ^ 2) := by
  exact bochner_slice0_bound_const f hf_bound ε hε.le ξ x₁ y₀ y₀' y₁

lemma integral_finTwo_eq_integral_prod_swap (g : (Fin 2 → ℝ) → ℂ) (hg : Integrable g) :
    ∫ (x : Fin 2 → ℝ), g x = ∫ (x₁ : ℝ), ∫ (x₀ : ℝ), g ![x₀, x₁] := by
  rw [integral_finTwo_eq_integral_prod g hg]
  have h_pres := volume_preserving_finTwoArrow ℝ
  have h_emb := (@MeasurableEquiv.finTwoArrow ℝ _).measurableEmbedding
  have h_int_iff := h_pres.integrable_comp_emb h_emb (g := fun p : ℝ × ℝ => g ![p.1, p.2])
  have h_comp : (fun p : ℝ × ℝ => g ![p.1, p.2]) ∘ (⇑MeasurableEquiv.finTwoArrow) = g := by
    ext x
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [h_comp] at h_int_iff
  have h_int_prod : Integrable (fun p : ℝ × ℝ => g ![p.1, p.2]) volume := h_int_iff.mp hg
  exact integral_integral_swap (f := fun x₀ x₁ => g ![x₀, x₁]) h_int_prod

lemma bochner_shift_axis0 (r R : ℝ) (_hr : 0 < r) (_hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ)
    (y₀ y₀' y₁ : ℝ)
    (h_path : ∀ s ∈ uIcc y₀ y₀', ![s, y₁] ∈ LShape r R) :
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁] =
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀', ↑(x 1) + I * ↑y₁] := by
  have hy0_eq : (fun x : Fin 2 → ℝ =>
      bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁]) =
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(![y₀, y₁] i))) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hy0'_eq : (fun x : Fin 2 → ℝ =>
      bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀', ↑(x 1) + I * ↑y₁]) =
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(![y₀', y₁] i))) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hint1 : Integrable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀, ↑(x 1) + I * ↑y₁]) := by
    rw [hy0_eq]
    exact bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε ξ ![y₀, y₁]
      (h_path y₀ left_mem_uIcc)
  have hint2 : Integrable
      (fun x : Fin 2 → ℝ => bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑y₀', ↑(x 1) + I * ↑y₁]) := by
    rw [hy0'_eq]
    exact bochner_integrand_integrable_2d r R f hf_holo hf_bound ε hε ξ ![y₀', y₁]
      (h_path y₀' right_mem_uIcc)
  rw [integral_finTwo_eq_integral_prod_swap _ hint1]
  rw [integral_finTwo_eq_integral_prod_swap _ hint2]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  let g : ℂ → ℂ := fun w => bochner_integrand_F f ε ξ ![w, ↑x₁ + I * ↑y₁]
  have hg_holo : DifferentiableOn ℂ g {w : ℂ | w.im ∈ uIcc y₀ y₀'} :=
    bochner_slice0_diffOn r R f hf_holo ε ξ x₁ y₀ y₀' y₁ h_path
  have hg_bound : ∃ C : ℝ, ∀ w : ℂ, w.im ∈ uIcc y₀ y₀' → ‖g w‖ ≤ C * Real.exp (-ε * w.re ^ 2) :=
    bochner_slice0_bound r R f hf_bound ε hε ξ x₁ y₀ y₀' y₁
  have h_shift := fourier_shift_1d_eps_uIcc y₀ y₀' ε hε g hg_holo hg_bound
  exact h_shift

lemma mem_uIcc_of_mem_Ioo {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    {t : ℝ} (ht : t ∈ uIcc x y) : t ∈ Ioo a b := by
  rw [uIcc] at ht
  constructor
  · calc a < min x y := lt_min hx.1 hy.1
    _ ≤ t := ht.1
  · calc t ≤ max x y := ht.2
    _ < b := max_lt hx.2 hy.2

lemma bochner_shift_to_center (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (ξ : Fin 2 → ℝ)
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i)) =
    ∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * (r / 2)) := by
  have hr2_pos : 0 < r / 2 := by linarith
  have hr2_lt_r : r / 2 < r := by linarith
  have hr2_lt_R : r / 2 < R := by linarith
  have hr2_mem_r : r / 2 ∈ Ioo 0 r := ⟨hr2_pos, hr2_lt_r⟩
  have hr2_mem_R : r / 2 ∈ Ioo 0 R := ⟨hr2_pos, hr2_lt_R⟩
  have hy_eq : (fun (x : Fin 2 → ℝ) => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))) =
      (fun (x : Fin 2 → ℝ) =>
        bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑(y 0), ↑(x 1) + I * ↑(y 1)]) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hcenter_eq :
      (fun (x : Fin 2 → ℝ) => bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * (r / 2))) =
      (fun (x : Fin 2 → ℝ) =>
        bochner_integrand_F f ε ξ ![↑(x 0) + I * ↑(r / 2), ↑(x 1) + I * ↑(r / 2)]) := by
    ext x
    congr 1
    ext i
    fin_cases i <;> (dsimp; push_cast; rfl)
  rw [hy_eq, hcenter_eq]
  rcases hy with ⟨hy0_pos, hy0_r, hy1_pos, hy1_R⟩ | ⟨hy0_pos, hy0_R, hy1_pos, hy1_r⟩
  · have hpath1 : ∀ t ∈ uIcc (y 1) (r / 2), ![y 0, t] ∈ LShape r R := by
      intro t ht
      have ht_mem := mem_uIcc_of_mem_Ioo ⟨hy1_pos, hy1_R⟩ hr2_mem_R ht
      unfold LShape
      left
      exact ⟨hy0_pos, hy0_r, ht_mem.1, ht_mem.2⟩
    have h1 := bochner_shift_axis1 r R hr hR f hf_holo hf_bound ε hε ξ (y 0) (y 1) (r / 2) hpath1
    have hpath0 : ∀ s ∈ uIcc (y 0) (r / 2), ![s, r / 2] ∈ LShape r R := by
      intro s hs
      have hs_mem := mem_uIcc_of_mem_Ioo ⟨hy0_pos, hy0_r⟩ hr2_mem_r hs
      unfold LShape
      left
      exact ⟨hs_mem.1, hs_mem.2, hr2_pos, hr2_lt_R⟩
    have h0 := bochner_shift_axis0 r R hr hR f hf_holo hf_bound ε hε ξ (y 0) (r / 2) (r / 2) hpath0
    rw [h1, h0]
  · have hpath0 : ∀ s ∈ uIcc (y 0) (r / 2), ![s, y 1] ∈ LShape r R := by
      intro s hs
      have hs_mem := mem_uIcc_of_mem_Ioo ⟨hy0_pos, hy0_R⟩ hr2_mem_R hs
      unfold LShape
      right
      exact ⟨hs_mem.1, hs_mem.2, hy1_pos, hy1_r⟩
    have h0 := bochner_shift_axis0 r R hr hR f hf_holo hf_bound ε hε ξ (y 0) (r / 2) (y 1) hpath0
    have hpath1 : ∀ t ∈ uIcc (y 1) (r / 2), ![r / 2, t] ∈ LShape r R := by
      intro t ht
      have ht_mem := mem_uIcc_of_mem_Ioo ⟨hy1_pos, hy1_r⟩ hr2_mem_r ht
      unfold LShape
      right
      exact ⟨hr2_pos, hr2_lt_R, ht_mem.1, ht_mem.2⟩
    have h1 := bochner_shift_axis1 r R hr hR f hf_holo hf_bound ε hε ξ (r / 2) (y 1) (r / 2) hpath1
    rw [h0, h1]

lemma bochner_fourier_transform_shift_eps (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y₁ y₂ : Fin 2 → ℝ) (hy₁ : (fun i => ↑(0 : ℝ) + I * ↑(y₁ i)) ∈ TubeDomain (LShape r R))
    (hy₂ : (fun i => ↑(0 : ℝ) + I * ↑(y₂ i)) ∈ TubeDomain (LShape r R)) (ξ : Fin 2 → ℝ) :
    bochner_fourier_transform_eps f ε y₁ ξ * Real.exp (y₁ 0 * ξ 0 + y₁ 1 * ξ 1) =
    bochner_fourier_transform_eps f ε y₂ ξ * Real.exp (y₂ 0 * ξ 0 + y₂ 1 * ξ 1) := by
  have hy₁_LS : y₁ ∈ LShape r R := (mem_TubeDomain_pure_imag (LShape r R) y₁).mp hy₁
  have hy₂_LS : y₂ ∈ LShape r R := (mem_TubeDomain_pure_imag (LShape r R) y₂).mp hy₂
  have H1 := bochner_fourier_mul_exp_eq_integral f ε y₁ ξ
  have H2 := bochner_fourier_mul_exp_eq_integral f ε y₂ ξ
  have h_center1 := bochner_shift_to_center r R hr hR f hf_holo hf_bound ε hε ξ y₁ hy₁_LS
  have h_center2 := bochner_shift_to_center r R hr hR f hf_holo hf_bound ε hε ξ y₂ hy₂_LS
  have h_eq : (bochner_fourier_transform_eps f ε y₁ ξ * ↑(Real.exp (y₁ 0 * ξ 0 + y₁ 1 * ξ 1))) =
      (bochner_fourier_transform_eps f ε y₂ ξ * ↑(Real.exp (y₂ 0 * ξ 0 + y₂ 1 * ξ 1))) := by
    rw [H1, H2, h_center1, h_center2]
  exact h_eq

lemma bochner_c_eps_norm_le (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y : Fin 2 → ℝ)
    (hy : (fun i => ↑(0 : ℝ) + Complex.I * ↑(y i)) ∈ TubeDomain (LShape r R)) (ξ : Fin 2 → ℝ) :
    ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ =
      ‖bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1))‖ := by
  have hy0 : (fun _ : Fin 2 => r / 2) ∈ LShape r R := by
    unfold LShape
    left
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hy0_tube :
      (fun i => ↑(0 : ℝ) + Complex.I * ↑((fun _ : Fin 2 => r / 2) i)) ∈
        TubeDomain (LShape r R) := by
    simp [TubeDomain, hy0]
  have h_shift := bochner_fourier_transform_shift_eps r R hr hR f hf_holo hf_bound ε hε
    (fun _ => r/2) y hy0_tube hy ξ
  rw [h_shift]

lemma bochner_fourier_mul_exp_norm_le_integral_norm
    (f : (Fin 2 → ℂ) → ℂ) (ε : ℝ) (y ξ : Fin 2 → ℝ) :
    ‖bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1))‖ ≤
      ∫ (x : Fin 2 → ℝ), ‖bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ := by
  have h_int_eq := bochner_fourier_mul_exp_eq_integral f ε y ξ
  have h_norm_eq : ‖bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1))‖ =
      ‖∫ (x : Fin 2 → ℝ), bochner_integrand_F f ε ξ (fun i => ↑(x i) + I * ↑(y i))‖ :=
    congr_arg norm h_int_eq
  exact h_norm_eq.le.trans (norm_integral_le_integral_norm _)

lemma bochner_fourier_mul_exp_norm_le_gaussian (r R : ℝ)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (M : ℝ) (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) (ξ : Fin 2 → ℝ) :
    ‖bochner_fourier_transform_eps f ε y ξ * ↑(Real.exp (y 0 * ξ 0 + y 1 * ξ 1))‖ ≤
      (max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) *
        ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) *
        Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  have h1 := bochner_fourier_mul_exp_norm_le_integral_norm f ε y ξ
  have h2 := bochner_integrand_integral_norm_le r R f hf_holo M hM ε hε ξ y hy
  exact h1.trans h2

lemma bochner_c_eps_pointwise_bound (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (M : ℝ) (hM : ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) (ξ : Fin 2 → ℝ) :
    ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ * ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ ≤
      (max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) *
        ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))) *
        Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  have hy_tube : (fun i => ↑(0 : ℝ) + Complex.I * ↑(y i)) ∈ TubeDomain (LShape r R) :=
    (mem_TubeDomain_pure_imag (LShape r R) y).mpr hy
  have h_shift := bochner_c_eps_norm_le r R hr hR f hf_holo ⟨M, hM⟩ ε hε y hy_tube ξ
  exact h_shift.le.trans (bochner_fourier_mul_exp_norm_le_gaussian r R f hf_holo M hM ε hε y hy ξ)

lemma bochner_c_eps_bound_of_y (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (f : (Fin 2 → ℂ) → ℂ) (hf_holo : DifferentiableOn ℂ f (TubeDomain (LShape r R)))
    (hf_bound : ∃ M : ℝ, ∀ z : Fin 2 → ℂ, ‖f z‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε)
    (y : Fin 2 → ℝ) (hy : y ∈ LShape r R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Fin 2 → ℝ,
      ‖bochner_fourier_transform_eps f ε (fun _ => r/2) ξ *
        ↑(Real.exp ((r/2) * ξ 0 + (r/2) * ξ 1))‖ ≤
        C * Real.exp (y 0 * ξ 0 + y 1 * ξ 1) := by
  rcases hf_bound with ⟨M, hM⟩
  let C := max M 0 * Real.exp (ε * (y 0 ^ 2 + y 1 ^ 2)) *
    ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2))
  have hC : 0 ≤ C := by
    have hI : 0 ≤ ∫ (x : Fin 2 → ℝ), Real.exp (-ε * (x 0 ^ 2 + x 1 ^ 2)) :=
      integral_nonneg (fun _ => (Real.exp_pos _).le)
    dsimp [C]
    positivity
  refine ⟨C, hC, fun ξ => bochner_c_eps_pointwise_bound r R hr hR f hf_holo M hM ε hε y hy ξ⟩

lemma box_eq_pi (R : ℝ) :
    {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < R} = Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo 0 R) := by
  ext x
  simp [Set.mem_pi, Set.mem_Ioo]

lemma convex_box (R : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < R} := by
  rw [box_eq_pi]
  exact convex_pi (fun _ _ => convex_Ioo 0 R)

lemma LShape_subset_box {r R : ℝ} (hR : r < R) :
    LShape r R ⊆ {x : Fin 2 → ℝ | ∀ i, 0 < x i ∧ x i < R} := by
  intro x hx i
  fin_cases i
  · rcases hx with ⟨h0, h0r, h1, h1R⟩ | ⟨h0, h0R, h1, h1r⟩
    · exact ⟨h0, h0r.trans hR⟩
    · exact ⟨h0, h0R⟩
  · rcases hx with ⟨h0, h0r, h1, h1R⟩ | ⟨h0, h0R, h1, h1r⟩
    · exact ⟨h1, h1R⟩
    · exact ⟨h1, h1r.trans hR⟩


end Bochner

end QFT
