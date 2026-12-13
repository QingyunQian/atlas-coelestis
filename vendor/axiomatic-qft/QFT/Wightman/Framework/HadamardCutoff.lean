import QFT.Wightman.CovariantFields
import Math.Lorentz.Minkowski
import Math.Lorentz.Lightcone
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Within
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import QFT.Wightman.Framework.Axioms

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.SpinorTopology MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_lorentz_diff_of_vanish (W : WightmanFamily ι)
    (hspec : SpectrumCondition W)
    (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι)
    (h_diff : ∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier
        (invMinkowskiFourierCLM n
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)) -
         schwartzLorentzCLM n A⁻¹
          (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) p = 0) :
    W n α (invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))) =
    W n α (schwartzLorentzCLM n A⁻¹
      (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) := by
  let f1 := invMinkowskiFourierCLM n
    (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))
  let f2 := schwartzLorentzCLM n A⁻¹
    (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))
  have h_sub : W n α f1 - W n α f2 = W n α (f1 - f2) := by rw [map_sub]
  suffices h_zero : W n α (f1 - f2) = 0 by
    rw [← sub_eq_zero, h_sub, h_zero]
  exact hspec n α (f1 - f2) h_diff

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_lorentz_diff (W : WightmanFamily ι)
    (hspec : SpectrumCondition W)
    (n : ℕ) (hn : n ≤ 1) (A : SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    W n α (invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))) =
    W n α (schwartzLorentzCLM n A⁻¹
      (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) := by
  interval_cases n
  · exact vladimirov_cutoff_lorentz_diff_zero W A z α
  · let f1 := invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))
    let f2 := schwartzLorentzCLM 1 A⁻¹
      (invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one z))
    have h_sub : W 1 α f1 - W 1 α f2 = W 1 α (f1 - f2) := by rw [map_sub]
    suffices h_zero : W 1 α (f1 - f2) = 0 by
      rw [← sub_eq_zero, h_sub, h_zero]
    apply hspec 1 α (f1 - f2)
    exact minkowskiFourier_cutoff_lorentz_diff 1 le_rfl A z

lemma minkowskiInner_comm (x y : Fin 4 → ℝ) : minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner_explicit]
  ring

lemma vladimirov_kernel_zero_z (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n 0 p = 1 := by
  dsimp [vladimirov_kernel]
  have h_zero : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    dsimp [minkowskiInnerC]
    ring
  rw [h_zero]
  ring_nf
  exact Complex.exp_zero

lemma antilipschitzWith_sub_const_n (n : ℕ) (v0 : Fin n → Fin 4 → ℝ) :
    AntilipschitzWith 1 (fun x : Fin n → Fin 4 → ℝ => x - v0) := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  rw [NNReal.coe_one, one_mul]
  simp [dist_eq_norm]

lemma hasTemperateGrowth_sub_const_n (n : ℕ) (v0 : Fin n → Fin 4 → ℝ) :
    Function.HasTemperateGrowth (fun x : Fin n → Fin 4 → ℝ => x - v0) :=
  Function.HasTemperateGrowth.sub
    Function.HasTemperateGrowth.id (Function.HasTemperateGrowth.const v0)

noncomputable def schwartzTranslateN (n : ℕ) (v0 : Fin n → Fin 4 → ℝ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_sub_const_n n v0)
    (antilipschitzWith_sub_const_n n v0)

lemma schwartzTranslateN_apply (n : ℕ) (v0 : Fin n → Fin 4 → ℝ)
    (h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzTranslateN n v0 h x = h (x - v0) := rfl

lemma schwartzTranslateN_shift (n : ℕ) (b : Fin 4 → ℝ)
    (h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzTranslateN n (fun _ => b) h (fun i => x i + b) = h x := by
  rw [schwartzTranslateN_apply]
  have h_sub : (fun i : Fin n => x i + b) - (fun _ => b) = x := by
    ext i μ
    simp
  rw [h_sub]

lemma minkowskiFourier_schwartzTranslateN (n : ℕ) (v0 : Fin n → Fin 4 → ℝ)
    (h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (schwartzTranslateN n v0 h) p =
      Complex.exp (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (v0 k) : ℝ) : ℂ))) *
        minkowskiFourier h p := by
  dsimp [minkowskiFourier]
  have h_shift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : Fin n → Fin 4 → ℝ =>
      schwartzTranslateN n v0 h x *
        Complex.exp (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) v0
  rw [← h_shift, ← MeasureTheory.integral_const_mul]
  congr 1
  ext x
  rw [schwartzTranslateN_apply, add_sub_cancel_right]
  have h_sum : (∑ k : Fin n, minkowskiInner (p k) ((x + v0) k)) =
      (∑ k : Fin n, minkowskiInner (p k) (x k)) +
        (∑ k : Fin n, minkowskiInner (p k) (v0 k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [minkowskiInner_explicit]
    ring
  rw [h_sum]
  have h_exp : -(Complex.I *
      ((((∑ k : Fin n, minkowskiInner (p k) (x k)) +
         (∑ k : Fin n, minkowskiInner (p k) (v0 k))) : ℝ) : ℂ)) =
      (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (v0 k) : ℝ) : ℂ))) +
      (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [h_exp, Complex.exp_add]
  ring

lemma invMinkowskiFourier_vladimirov_real_shift (a : Fin 4 → ℝ) :
    invMinkowskiFourierCLM 1
        (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ))) =
      schwartzTranslateN 1 (fun _ => a)
        (invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)) := by
  apply minkowskiFourier_injective
  intro p
  rw [minkowskiFourier_invMinkowskiFourierCLM_one]
  rw [minkowskiFourier_schwartzTranslateN, minkowskiFourier_invMinkowskiFourierCLM_one]
  change vladimirov_psi 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ)) p =
    Complex.exp (-(Complex.I * ((∑ k : Fin 1, minkowskiInner (p k) a : ℝ) : ℂ))) *
      vladimirov_psi 1 1 Real.zero_lt_one 0 p
  dsimp [vladimirov_psi]
  rw [vladimirov_kernel_zero_z 1 p, mul_one]
  dsimp [vladimirov_kernel]
  have h_sum : (∑ k : Fin 1, minkowskiInnerC (fun μ => (p k μ : ℂ)) (fun μ => (a μ : ℂ))) =
      ((∑ k : Fin 1, minkowskiInner (p k) a : ℝ) : ℂ) := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp [minkowskiInnerC]
    rw [minkowskiInner_explicit]
    push_cast
    ring
  rw [h_sum]
  have h_neg : -Complex.I * ((∑ k : Fin 1, minkowskiInner (p k) a : ℝ) : ℂ) =
      -(Complex.I * ((∑ k : Fin 1, minkowskiInner (p k) a : ℝ) : ℂ)) := by ring
  rw [h_neg, mul_comm]

lemma test_translation (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι) (a : Fin 4 → ℝ) :
    W 1 α (invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ)))) =
    W 1 α (invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)) := by
  let f := invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)
  let f' := invMinkowskiFourierCLM 1
    (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ)))
  have h_eq : f' = schwartzTranslateN 1 (fun _ => a) f :=
    invMinkowskiFourier_vladimirov_real_shift a
  have h_shift : ∀ x : Fin 1 → Fin 4 → ℝ, f' (fun i => x i + a) = f x := by
    intro x
    rw [h_eq]
    exact schwartzTranslateN_shift 1 a f x
  exact translationInvariant_of_poincare R W hP 1 a α f f' h_shift

lemma vladimirov_H_real_eq_const (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ) :
    vladimirov_H W 1 α (fun i k => (x i k : ℂ)) = vladimirov_H W 1 α 0 := by
  have h_x0 : (fun i k => (x i k : ℂ)) = fun _ μ => ((x 0 μ : ℝ) : ℂ) := by
    ext i μ
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  rw [h_x0]
  dsimp [vladimirov_H, vladimirov_H_cutoff]
  exact test_translation R W hP α (x 0)

lemma vladimirov_H_boundary_integrand_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι) (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    (∫ x : Fin 1 → Fin 4 → ℝ,
        vladimirov_H W 1 α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
    vladimirov_H W 1 α 0 * ∫ x, f x := by
  have h_shift : (fun x : Fin 1 → Fin 4 → ℝ =>
      vladimirov_H W 1 α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
      (fun x => vladimirov_H W 1 α 0 * f x) := by
    ext x
    have h_s := shift_zero_of_fin_one t v x
    rw [h_s]
    have h_c := vladimirov_H_real_eq_const R W hP α x
    rw [h_c]
  rw [h_shift]
  exact integral_const_mul (vladimirov_H W 1 α 0) (fun x => f x)

lemma vladimirov_H_boundary_tendsto (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι) (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin 1 → Fin 4 → ℝ,
        vladimirov_H W 1 α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0)
      (𝓝 (vladimirov_H W 1 α 0 * ∫ x, f x)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin 1 → Fin 4 → ℝ,
      vladimirov_H W 1 α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
      (fun _ => vladimirov_H W 1 α 0 * ∫ x, f x) := by
    ext t
    exact vladimirov_H_boundary_integrand_eq R W hP α f v t
  rw [h_eq]
  exact tendsto_const_nhds

lemma vladimirov_kernel_zero_p (z : Fin 1 → Fin 4 → ℂ) :
    vladimirov_kernel 1 z 0 = 1 := by
  dsimp [vladimirov_kernel]
  have h_zero : (∑ k : Fin 1, minkowskiInnerC (fun _ => 0) (z k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    dsimp [minkowskiInnerC]
    ring
  rw [h_zero]
  ring_nf
  exact Complex.exp_zero

lemma vladimirov_psi_zero_p (z : Fin 1 → Fin 4 → ℂ) :
    vladimirov_psi 1 1 Real.zero_lt_one z 0 = 1 := by
  dsimp [vladimirov_psi]
  have h_bump : (vladimirovCutoffBump 1 1 Real.zero_lt_one 0 : ℝ) = 1 := by
    apply (vladimirovCutoffBump 1 1 Real.zero_lt_one).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_self]
    exact zero_le_one
  rw [h_bump, vladimirov_kernel_zero_p]
  push_cast
  ring

lemma vladimirov_fourier_eval_zero (z : Fin 1 → Fin 4 → ℂ) :
    minkowskiFourier (invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one z)) 0 = 1 := by
  rw [minkowskiFourier_invMinkowskiFourierCLM_one]
  change vladimirov_psi 1 1 Real.zero_lt_one z 0 = 1
  exact vladimirov_psi_zero_p z

lemma vladimirov_fourier_diff_zero (z w : Fin 1 → Fin 4 → ℂ) :
    minkowskiFourier
      (invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one z) -
       invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one w)) 0 = 0 := by
  rw [minkowskiFourier_sub]
  rw [vladimirov_fourier_eval_zero, vladimirov_fourier_eval_zero, sub_self]

lemma minkowskiFourier_eval_zero (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    minkowskiFourier f 0 = ∫ x, f x := by
  dsimp [minkowskiFourier]
  have h_exp : (fun x : Fin 1 → Fin 4 → ℝ =>
      f x * Complex.exp (-(Complex.I *
        ((∑ k : Fin 1, minkowskiInner (0 : Fin 4 → ℝ) (x k) : ℝ) : ℂ)))) =
      (fun x => f x) := by
    ext x
    have h_inner : (∑ k : Fin 1, minkowskiInner (0 : Fin 4 → ℝ) (x k)) = 0 := by
      rw [Fin.sum_univ_one]
      simp [minkowskiInner_explicit]
    rw [h_inner]
    push_cast
    ring_nf
    rw [Complex.exp_zero, mul_one]
  rw [h_exp]

lemma vladimirov_H_analytic_at_one
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (_hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (z : Fin 1 → Fin 4 → ℂ) (_hz : z ∈ forward_tube_n 1)
    (h_one : ∀ f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
      W 1 α f = vladimirov_H W 1 α 0 * ∫ x, f x) :
    AnalyticAt ℂ (vladimirov_H W 1 α) z := by
  have h_const : ∀ w : Fin 1 → Fin 4 → ℂ, vladimirov_H W 1 α w = vladimirov_H W 1 α 0 := by
    intro w
    let f_w := invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one w)
    let f_0 := invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)
    change W 1 α f_w = W 1 α f_0
    have h_sub : W 1 α f_w - W 1 α f_0 = W 1 α (f_w - f_0) := (map_sub (W 1 α) f_w f_0).symm
    rw [← sub_eq_zero, h_sub]
    rw [h_one (f_w - f_0)]
    have h_int_zero : (∫ x, (f_w - f_0) x) = 0 := by
      rw [← minkowskiFourier_eval_zero]
      exact vladimirov_fourier_diff_zero w 0
    rw [h_int_zero, mul_zero]
  have h_fun_eq : (vladimirov_H W 1 α) = fun _ => vladimirov_H W 1 α 0 := by
    ext w
    exact h_const w
  rw [h_fun_eq]
  exact analyticAt_const

lemma vladimirov_H_boundary_one
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (_hv : v ∈ forward_light_cone)
    (h_one : W 1 α f = vladimirov_H W 1 α 0 * ∫ x, f x) :
    Tendsto (fun t : ℝ => ∫ x : Fin 1 → Fin 4 → ℝ,
        vladimirov_H W 1 α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W 1 α f)) := by
  rw [h_one]
  exact vladimirov_H_boundary_tendsto R W hP α f v

omit [Fintype ι] [DecidableEq ι] in
lemma W_one_vanish_of_fourier_zero (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (α : Fin 1 → ι)
    (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hf : ∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1, minkowskiFourier f p = 0) :
    W 1 α f = 0 := by
  apply hspec 1 α f
  refine ⟨Metric.ball 0 1, Metric.isOpen_ball, ?_, hf⟩
  intro p hp
  have hp0 : p = 0 := spectralRegion_one_eq_zero p hp
  subst hp0
  exact Metric.mem_ball_self Real.zero_lt_one

omit [Fintype ι] [DecidableEq ι] in
lemma W_one_eq_of_fourier_eq (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (α : Fin 1 → ι)
    (f g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hfg : ∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1,
      minkowskiFourier f p = minkowskiFourier g p) :
    W 1 α f = W 1 α g := by
  have h_sub : W 1 α f - W 1 α g = W 1 α (f - g) := (map_sub (W 1 α) f g).symm
  rw [← sub_eq_zero, h_sub]
  apply W_one_vanish_of_fourier_zero W hspec α (f - g)
  intro p hp
  rw [minkowskiFourier_sub]
  rw [hfg p hp, sub_self]

lemma W_one_eq_integral_of_zero_integral (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (_hspec : SpectrumCondition W) (_hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (h_zero : ∀ g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ, (∫ x, g x) = 0 → W 1 α g = 0)
    (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    W 1 α f = vladimirov_H W 1 α 0 * ∫ x, f x := by
  let g0 := invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)
  have h_int_g0 : (∫ x, g0 x) = 1 := by
    rw [← minkowskiFourier_eval_zero]
    exact vladimirov_fourier_eval_zero 0
  let c := ∫ x, f x
  let g := f - c • g0
  have h_int_g : (∫ x, g x) = 0 := by
    change (∫ x, (f - c • g0) x) = 0
    have h_sub : (∫ x, (f - c • g0) x) = (∫ x, f x) - (∫ x, (c • g0) x) := by
      exact integral_sub f.integrable (g0.integrable.smul c)
    have h_smul : (∫ x, (c • g0) x) = c • (∫ x, g0 x) := integral_smul c g0
    rw [h_sub, h_smul, h_int_g0, smul_eq_mul, mul_one, sub_self]
  have h_Wg : W 1 α g = 0 := h_zero g h_int_g
  dsimp [g] at h_Wg
  rw [map_sub, map_smul] at h_Wg
  change W 1 α f - c • W 1 α g0 = 0 at h_Wg
  rw [sub_eq_zero] at h_Wg
  rw [h_Wg]
  dsimp [c, g0, vladimirov_H, vladimirov_H_cutoff]
  exact mul_comm _ _

lemma W_one_vanish_of_psi_sum_zero (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    {m : ℕ} (c : Fin m → ℂ) (a : Fin m → Fin 4 → ℝ)
    (hc : ∑ j, c j = 0) :
    W 1 α (∑ j, c j • invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a j μ : ℂ)))) = 0 := by
  have h_lin : W 1 α (∑ j, c j • invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a j μ : ℂ)))) =
      ∑ j, c j * W 1 α (invMinkowskiFourierCLM 1
        (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a j μ : ℂ)))) := by
    simp_rw [map_sum, map_smul, smul_eq_mul]
  rw [h_lin]
  have h_trans : ∀ j, W 1 α (invMinkowskiFourierCLM 1
      (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a j μ : ℂ)))) =
      vladimirov_H W 1 α 0 := by
    intro j
    exact test_translation R W hP α (a j)
  simp_rw [h_trans, ← Finset.sum_mul, hc, zero_mul]

lemma W_one_sub_shift_zero (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (h : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin 4 → ℝ)
    (h' : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h_shift : ∀ x, h' (fun i => x i + a) = h x) :
    W 1 α (h' - h) = 0 := by
  rw [map_sub]
  have h_eq : W 1 α h' = W 1 α h :=
    translationInvariant_of_poincare R W hP 1 a α h h' h_shift
  rw [h_eq, sub_self]

lemma W_one_vanish_of_fourier_sub_shift (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin 4 → ℝ)
    (h' : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h_shift : ∀ x, h' (fun i => x i + a) = h x)
    (hfg : ∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1,
      minkowskiFourier g p = minkowskiFourier (h' - h) p) :
    W 1 α g = 0 := by
  have h_eq : W 1 α g = W 1 α (h' - h) := W_one_eq_of_fourier_eq W hspec α g (h' - h) hfg
  rw [h_eq]
  exact W_one_sub_shift_zero R W hP α h a h' h_shift

lemma W_one_sum_shift_zero (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (α : Fin 1 → ι) {m : ℕ}
    (h : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin m → Fin 4 → ℝ)
    (h' : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h_shift : ∀ j x, h' j (fun i => x i + a j) = h j x) :
    W 1 α (∑ j, (h' j - h j)) = 0 := by
  rw [map_sum]
  have h_each : ∀ j, W 1 α (h' j - h j) = 0 := by
    intro j
    exact W_one_sub_shift_zero R W hP α (h j) (a j) (h' j) (h_shift j)
  simp_rw [h_each, Finset.sum_const_zero]

lemma W_one_vanish_of_fourier_sum_shift (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) {m : ℕ}
    (h : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin m → Fin 4 → ℝ)
    (h' : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h_shift : ∀ j x, h' j (fun i => x i + a j) = h j x)
    (hfg : ∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1,
      minkowskiFourier g p = minkowskiFourier (∑ j, (h' j - h j)) p) :
    W 1 α g = 0 := by
  have h_eq : W 1 α g = W 1 α (∑ j, (h' j - h j)) :=
    W_one_eq_of_fourier_eq W hspec α g (∑ j, (h' j - h j)) hfg
  rw [h_eq]
  exact W_one_sum_shift_zero R W hP α h a h' h_shift

omit [Fintype ι] [DecidableEq ι] in
lemma exists_shift_fourier_exp_sub_one (a : Fin 4 → ℝ) :
    ∃ (h h' : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (b : Fin 4 → ℝ),
      (∀ x, h' (fun i => x i + b) = h x) ∧
      (∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1,
        minkowskiFourier (h' - h) p =
          Complex.exp (-(Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) - 1) := by
  let h := invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one 0)
  let h' := invMinkowskiFourierCLM 1
    (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ)))
  refine ⟨h, h', a, ?_, ?_⟩
  · intro x
    have h_eq : h' = schwartzTranslateN 1 (fun _ => a) h :=
      invMinkowskiFourier_vladimirov_real_shift a
    rw [h_eq]
    exact schwartzTranslateN_shift 1 a h x
  · intro p hp
    rw [minkowskiFourier_sub]
    dsimp [h, h']
    rw [minkowskiFourier_invMinkowskiFourierCLM_one, minkowskiFourier_invMinkowskiFourierCLM_one]
    change vladimirov_psi 1 1 Real.zero_lt_one (fun _ μ => (a μ : ℂ)) p -
        vladimirov_psi 1 1 Real.zero_lt_one 0 p =
      Complex.exp (-(Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) - 1
    dsimp [vladimirov_psi]
    have h_bump : (vladimirovCutoffBump 1 1 Real.zero_lt_one p : ℝ) = 1 :=
      (vladimirovCutoffBump 1 1 Real.zero_lt_one).one_of_mem_closedBall
        (Metric.ball_subset_closedBall hp)
    rw [h_bump, Complex.ofReal_one, one_mul, one_mul, vladimirov_kernel_zero_z 1 p]
    dsimp [vladimirov_kernel]
    have h_sum1 : (∑ k : Fin 1, minkowskiInnerC (fun μ => ((p k μ : ℝ) : ℂ))
        (fun μ => ((a μ : ℝ) : ℂ))) =
        ((minkowskiInner (p 0) a : ℝ) : ℂ) := by
      rw [Fin.sum_univ_one]
      dsimp [minkowskiInnerC]
      rw [minkowskiInner_explicit (p 0) a]
      push_cast
      ring
    rw [h_sum1]
    congr 2
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_ftc (f : (Fin 1 → Fin 4 → ℝ) → ℂ) (p : Fin 1 → Fin 4 → ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (t • p)) :
    f p = f 0 + ∫ t in 0..1, fderiv ℝ f (t • p) p := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := 0) (x := 0) (y := p) (hf := by
    intro t ht
    simpa using hf t ht)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    inv_one, iteratedFDeriv_zero_apply, one_smul, pow_zero] at h
  have h_one : ∀ t : ℝ, iteratedFDeriv ℝ 1 f (t • p) (fun _ => p) = fderiv ℝ f (t • p) p := by
    intro t
    exact iteratedFDeriv_one_apply (fun _ => p)
  simp_rw [h_one] at h
  exact h

def stdBasis (k : Fin 4) : Fin 1 → Fin 4 → ℝ :=
  fun _ μ => if μ = k then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma p_eq_sum_stdBasis (p : Fin 1 → Fin 4 → ℝ) :
    p = ∑ k : Fin 4, (p 0 k) • stdBasis k := by
  ext i μ
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact (h (Finset.mem_univ μ)).elim

omit [Fintype ι] [DecidableEq ι] in
lemma fderiv_apply_eq_sum (L : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ) (p : Fin 1 → Fin 4 → ℝ) :
    L p = ∑ k : Fin 4, (p 0 k : ℂ) * L (stdBasis k) := by
  conv_lhs => rw [p_eq_sum_stdBasis p]
  rw [map_sum]
  congr 1
  ext k
  rw [map_smul, Complex.real_smul]

noncomputable def hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ) (k : Fin 4)
    (p : Fin 1 → Fin 4 → ℝ) : ℂ :=
  ∫ t in 0..1, fderiv ℝ f (t • p) (stdBasis k)

omit [Fintype ι] [DecidableEq ι] in
theorem hadamard_identity (f : (Fin 1 → Fin 4 → ℝ) → ℂ) (p : Fin 1 → Fin 4 → ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (t • p)) (hf0 : f 0 = 0)
    (hint : ∀ k : Fin 4, IntervalIntegrable (fun t : ℝ => fderiv ℝ f (t • p) (stdBasis k))
      MeasureTheory.volume 0 1) :
    f p = ∑ k : Fin 4, (p 0 k : ℂ) * hadamardTerm f k p := by
  have h_ftc := taylor_ftc f p hf
  rw [hf0, zero_add] at h_ftc
  rw [h_ftc]
  have h_sum : (fun t : ℝ => fderiv ℝ f (t • p) p) =
      fun t => ∑ k : Fin 4, (p 0 k : ℂ) * fderiv ℝ f (t • p) (stdBasis k) := by
    ext t
    exact fderiv_apply_eq_sum (fderiv ℝ f (t • p)) p
  rw [h_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hint k).const_mul (p 0 k : ℂ))]
  congr 1
  ext k
  dsimp [hadamardTerm]
  exact intervalIntegral.integral_const_mul (p 0 k : ℂ) (fun t => fderiv ℝ f (t • p) (stdBasis k))

noncomputable def evalAtBasis (k : Fin 4) :
    ((Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ (stdBasis k)

lemma evalAtBasis_apply (k : Fin 4) (L : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ) :
    evalAtBasis k L = L (stdBasis k) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_fderiv_apply_top (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) :
    ContDiff ℝ ⊤ (fun q => fderiv ℝ f q (stdBasis k)) := by
  have h_comp : (fun q => fderiv ℝ f q (stdBasis k)) = (evalAtBasis k) ∘ (fderiv ℝ f) := rfl
  rw [h_comp]
  apply (evalAtBasis k).contDiff.comp
  exact hf.fderiv_right le_top

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_fderiv_scaled_apply_top (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) (t : ℝ) :
    ContDiff ℝ ⊤ (fun p => fderiv ℝ f (t • p) (stdBasis k)) := by
  have h_scale : ContDiff ℝ ⊤ (fun p : Fin 1 → Fin 4 → ℝ => t • p) :=
    (t • ContinuousLinearMap.id ℝ (Fin 1 → Fin 4 → ℝ)).contDiff
  exact (contDiff_fderiv_apply_top f hf k).comp h_scale

noncomputable def hadamardIntegrandFDeriv (f : (Fin 1 → Fin 4 → ℝ) → ℂ) (k : Fin 4)
    (t : ℝ) (p : Fin 1 → Fin 4 → ℝ) : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ :=
  t • (fderiv ℝ (fun q => fderiv ℝ f q (stdBasis k)) (t • p))

omit [Fintype ι] [DecidableEq ι] in
lemma hasFDerivAt_hadamardIntegrand (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ 2 f) (k : Fin 4) (t : ℝ) (p : Fin 1 → Fin 4 → ℝ) :
    HasFDerivAt (fun q => fderiv ℝ f (t • q) (stdBasis k))
      (hadamardIntegrandFDeriv f k t p) p := by
  let g := fun q => fderiv ℝ f q (stdBasis k)
  have hg_diff : DifferentiableAt ℝ g (t • p) := by
    have hg_c1 : ContDiff ℝ 1 g := by
      have h_comp : g = (evalAtBasis k) ∘ (fderiv ℝ f) := rfl
      rw [h_comp]
      apply (evalAtBasis k).contDiff.comp
      exact hf.fderiv_right le_rfl
    exact hg_c1.differentiable one_ne_zero (t • p)
  let L_t : (Fin 1 → Fin 4 → ℝ) →L[ℝ] (Fin 1 → Fin 4 → ℝ) :=
    t • ContinuousLinearMap.id ℝ (Fin 1 → Fin 4 → ℝ)
  have h_comp : (fun q => fderiv ℝ f (t • q) (stdBasis k)) = g ∘ L_t := rfl
  rw [h_comp]
  have h_chain := HasFDerivAt.comp p hg_diff.hasFDerivAt L_t.hasFDerivAt
  dsimp [hadamardIntegrandFDeriv, g]
  have h_eq : (fderiv ℝ (fun q => fderiv ℝ f q (stdBasis k)) (t • p)).comp L_t =
      t • (fderiv ℝ (fun q => fderiv ℝ f q (stdBasis k)) (t • p)) := by
    ext v
    simp [L_t]
  rw [h_eq] at h_chain
  exact h_chain

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_hadamardIntegrandFDeriv (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) :
    Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      hadamardIntegrandFDeriv f k pt.2 pt.1) := by
  let g := fun q => fderiv ℝ f q (stdBasis k)
  have hg_c2 : ContDiff ℝ 2 g := by
    have h_comp : g = (evalAtBasis k) ∘ (fderiv ℝ f) := rfl
    rw [h_comp]
    apply (evalAtBasis k).contDiff.comp
    exact hf.fderiv_right le_top
  have h_cont_dg : Continuous (fderiv ℝ g) := hg_c2.continuous_fderiv two_ne_zero
  have h_smul : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => pt.2 • pt.1) :=
    continuous_snd.smul continuous_fst
  have h_comp_cont : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      fderiv ℝ g (pt.2 • pt.1)) :=
    h_cont_dg.comp h_smul
  exact continuous_snd.smul h_comp_cont

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_hadamardIntegrand (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) (x : Fin 1 → Fin 4 → ℝ) :
    Continuous (fun t : ℝ => fderiv ℝ f (t • x) (stdBasis k)) := by
  let g := fun q => fderiv ℝ f q (stdBasis k)
  have hg_cont : Continuous g := (contDiff_fderiv_apply_top f hf k).continuous
  exact hg_cont.comp (continuous_id.smul continuous_const)

omit [Fintype ι] [DecidableEq ι] in
lemma hasFDerivAt_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) :
    HasFDerivAt (hadamardTerm f k)
      (∫ t in (0:ℝ)..1, hadamardIntegrandFDeriv f k t p) p := by
  have hs : Metric.ball p 1 ∈ 𝓝 p := Metric.ball_mem_nhds p zero_lt_one
  have hF_meas : ∀ᶠ (x : Fin 1 → Fin 4 → ℝ) in 𝓝 p,
      AEStronglyMeasurable (fun t : ℝ => fderiv ℝ f (t • x) (stdBasis k))
        (volume.restrict (Ι (0:ℝ) 1)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    exact (continuous_hadamardIntegrand f hf k x).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ => fderiv ℝ f (t • p) (stdBasis k))
      volume 0 1 :=
    (continuous_hadamardIntegrand f hf k p).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (hadamardIntegrandFDeriv f k · p)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    have h_cont : Continuous (fun t : ℝ => hadamardIntegrandFDeriv f k t p) := by
      have h_smul : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
      have h_df : Continuous (fun t : ℝ =>
          fderiv ℝ (fun q => fderiv ℝ f q (stdBasis k)) (t • p)) :=
        (((evalAtBasis k).contDiff.comp (hf.fderiv_right le_top) :
          ContDiff ℝ 2 (fun q => fderiv ℝ f q (stdBasis k))).continuous_fderiv
          two_ne_zero).comp h_smul
      exact continuous_id.smul h_df
    exact h_cont.aestronglyMeasurable
  let K : Set ((Fin 1 → Fin 4 → ℝ) × ℝ) :=
    (Metric.closedBall p 1) ×ˢ (Set.uIcc (0:ℝ) 1)
  have hK_comp : IsCompact K := (isCompact_closedBall p 1).prod isCompact_uIcc
  have h_cont_on : ContinuousOn (fun pt : (Fin 1 → Fin 4 → ℝ) × ℝ =>
      hadamardIntegrandFDeriv f k pt.2 pt.1) K :=
    (continuous_hadamardIntegrandFDeriv f hf k).continuousOn
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn h_cont_on
  have h_bound : ∀ᵐ (t : ℝ) ∂volume.restrict (Ι (0:ℝ) 1),
      ∀ x ∈ Metric.ball p 1, ‖hadamardIntegrandFDeriv f k t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht x hx
    have hx_cl : x ∈ Metric.closedBall p 1 := Metric.ball_subset_closedBall hx
    have ht_icc : t ∈ Set.uIcc (0:ℝ) 1 := Set.uIoc_subset_uIcc ht
    exact hC (x, t) ⟨hx_cl, ht_icc⟩
  have bound_int : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ (t : ℝ) ∂volume.restrict (Ι (0:ℝ) 1),
      ∀ x ∈ Metric.ball p 1,
        HasFDerivAt (fun q => fderiv ℝ f (t • q) (stdBasis k))
          (hadamardIntegrandFDeriv f k t x) x := by
    refine Filter.Eventually.of_forall (fun t => fun x _hx => ?_)
    exact hasFDerivAt_hadamardIntegrand f (hf.of_le le_top) k t x
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun x t => fderiv ℝ f (t • x) (stdBasis k))
    (F' := fun x t => hadamardIntegrandFDeriv f k t x)
    hs hF_meas hF_int hF'_meas h_bound bound_int h_diff

omit [Fintype ι] [DecidableEq ι] in
lemma fderiv_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) :
    fderiv ℝ (hadamardTerm f k) p = ∫ t in (0:ℝ)..1, hadamardIntegrandFDeriv f k t p :=
  (hasFDerivAt_hadamardTerm f hf k p).fderiv

omit [Fintype ι] [DecidableEq ι] in
lemma differentiable_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) :
    Differentiable ℝ (hadamardTerm f k) := fun p =>
  (hasFDerivAt_hadamardTerm f hf k p).differentiableAt

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_fderiv_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) :
    Continuous (fderiv ℝ (hadamardTerm f k)) := by
  have h_eq : (fderiv ℝ (hadamardTerm f k)) =
      fun p => ∫ t in (0:ℝ)..1, hadamardIntegrandFDeriv f k t p := by
    funext p
    exact fderiv_hadamardTerm f hf k p
  rw [h_eq]
  have h_cont : Continuous (Function.uncurry
      fun (p : Fin 1 → Fin 4 → ℝ) (t : ℝ) => hadamardIntegrandFDeriv f k t p) :=
    continuous_hadamardIntegrandFDeriv f hf k
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_cont 0 1

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffOne_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ ⊤ f) (k : Fin 4) :
    ContDiff ℝ 1 (hadamardTerm f k) :=
  contDiff_one_iff_fderiv.mpr
    ⟨differentiable_hadamardTerm f hf k, continuous_fderiv_hadamardTerm f hf k⟩

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_shift_one (h h' : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin 4 → ℝ)
    (h_shift : ∀ x, h' (fun i => x i + a) = h x) (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier h' p =
      Complex.exp (-(Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) *
        minkowskiFourier h p := by
  dsimp [minkowskiFourier]
  let v0 : Fin 1 → Fin 4 → ℝ := fun _ => a
  have h_int := MeasureTheory.integral_add_right_eq_self
    (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure (Fin 1 → Fin 4 → ℝ)))
    (fun y : Fin 1 → Fin 4 → ℝ =>
      h' y * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (y k) : ℝ) : ℂ)))) v0
  rw [← h_int, ← MeasureTheory.integral_const_mul]
  congr 1
  ext x
  have hx_add : x + v0 = fun i => x i + a := rfl
  have h_h' : h' (x + v0) = h x := by
    rw [hx_add]
    exact h_shift x
  dsimp
  rw [h_h']
  have h_sum : (∑ k : Fin 1, minkowskiInner (p k) (x k + v0 k)) =
      (∑ k : Fin 1, minkowskiInner (p k) (x k)) + minkowskiInner (p 0) a := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hv0 : v0 0 = a := rfl
    rw [hv0]
    simp [minkowskiInner_explicit]
    ring
  have h_exp_eq :
      (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) +
        - (Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) =
      (- (Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) +
        (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))) := by ring
  have h_exp :
      -(Complex.I * (((∑ k : Fin 1, minkowskiInner (p k) (x k)) +
        minkowskiInner (p 0) a : ℝ) : ℂ)) =
      (- (Complex.I * ((minkowskiInner (p 0) a : ℝ) : ℂ))) +
        (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [h_sum, h_exp, Complex.exp_add]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma antilipschitzWith_sub_const (v0 : Fin 1 → Fin 4 → ℝ) :
    AntilipschitzWith 1 (fun x : Fin 1 → Fin 4 → ℝ => x - v0) := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  rw [NNReal.coe_one, one_mul]
  simp [dist_eq_norm]

omit [Fintype ι] [DecidableEq ι] in
lemma hasTemperateGrowth_sub_const (v0 : Fin 1 → Fin 4 → ℝ) :
    Function.HasTemperateGrowth (fun x : Fin 1 → Fin 4 → ℝ => x - v0) :=
  Function.HasTemperateGrowth.sub
    Function.HasTemperateGrowth.id (Function.HasTemperateGrowth.const v0)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def schwartzTranslate (v0 : Fin 1 → Fin 4 → ℝ) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_sub_const v0)
    (antilipschitzWith_sub_const v0)

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzTranslate_apply (v0 : Fin 1 → Fin 4 → ℝ)
    (h : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (x : Fin 1 → Fin 4 → ℝ) :
    schwartzTranslate v0 h x = h (x - v0) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma schwartzTranslate_shift (b : Fin 4 → ℝ)
    (h : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (x : Fin 1 → Fin 4 → ℝ) :
    schwartzTranslate (fun _ => b) h (fun i => x i + b) = h x := by
  rw [schwartzTranslate_apply]
  have h_sub : (fun i : Fin 1 => x i + b) - (fun _ => b) = x := by
    ext i μ
    simp
  rw [h_sub]

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_schwartzTranslate_sub (b : Fin 4 → ℝ)
    (h : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (schwartzTranslate (fun _ => b) h - h) p =
      (Complex.exp (-(Complex.I * ((minkowskiInner (p 0) b : ℝ) : ℂ))) - 1) *
        minkowskiFourier h p := by
  rw [minkowskiFourier_sub]
  have h_shift := schwartzTranslate_shift b h
  rw [minkowskiFourier_shift_one h (schwartzTranslate (fun _ => b) h) b h_shift p]
  ring

omit [Fintype ι] [DecidableEq ι] in
noncomputable def sincDenom (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..1, Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ)))

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenom_mul (t : ℝ) :
    (- Complex.I * (t : ℂ)) * sincDenom t =
      Complex.exp (- (Complex.I * (t : ℂ))) - 1 := by
  dsimp [sincDenom]
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun s => Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ)))
  have hF_deriv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt F
        ((- Complex.I * (t : ℂ)) * Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ)))) s := by
    intro s _hs
    have h_lin : HasDerivAt (fun s : ℝ => - (Complex.I * ((s * t : ℝ) : ℂ)))
        (- Complex.I * (t : ℂ)) s := by
      have h1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have h3 : HasDerivAt (fun s : ℝ => ((s * t : ℝ) : ℂ)) (t : ℂ) s := by
        have h_eq : (fun s : ℝ => ((s * t : ℝ) : ℂ)) = fun s : ℝ => (s : ℂ) * (t : ℂ) := by
          ext; push_cast; ring
        rw [h_eq]
        simpa using h2.mul_const (t : ℂ)
      have h4 := h3.const_mul (- Complex.I)
      have h_eq2 : (fun s : ℝ => - (Complex.I * ((s * t : ℝ) : ℂ))) =
          fun s : ℝ => (- Complex.I) * (((s * t : ℝ) : ℂ)) := by
        ext; ring
      rw [h_eq2]
      exact h4
    simpa [F, mul_comm] using h_lin.cexp
  have h_int : IntervalIntegrable
      (fun s => (- Complex.I * (t : ℂ)) * Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ))))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    continuity
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hF_deriv s hs) h_int
  rw [h_ftc]
  dsimp [F]
  have h1 : (1 : ℝ) * t = t := one_mul t
  rw [h1]
  have h0 : (0 : ℝ) * t = 0 := zero_mul t
  rw [h0]
  push_cast
  rw [mul_zero, neg_zero, Complex.exp_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenom_re (t : ℝ) :
    (sincDenom t).re = ∫ s in (0:ℝ)..1, Real.cos (s * t) := by
  dsimp [sincDenom]
  have h_cont : Continuous (fun s : ℝ => Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ)))) := by
    continuity
  have h_int := h_cont.intervalIntegrable (μ := volume) 0 1
  change Complex.reCLM (∫ s in (0:ℝ)..1, Complex.exp (- (Complex.I * ((s * t : ℝ) : ℂ)))) = _
  rw [(Complex.reCLM.intervalIntegral_comp_comm h_int).symm]
  congr 1
  ext s
  have h_eq : - (Complex.I * ((s * t : ℝ) : ℂ)) = (((- (s * t) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h_eq]
  exact (Complex.exp_ofReal_mul_I_re (- (s * t))).trans (Real.cos_neg (s * t))

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenom_ne_zero (t : ℝ) (ht : |t| < 1) : sincDenom t ≠ 0 := by
  intro h_zero
  have h_re_zero : (sincDenom t).re = 0 := by rw [h_zero, Complex.zero_re]
  rw [sincDenom_re] at h_re_zero
  have hpi : (1 : ℝ) < Real.pi / 2 := by
    have h3 := Real.pi_gt_three
    linarith
  have h_cos_pos : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Real.cos (s * t) := by
    intro s hs
    have hs_nonneg : 0 ≤ s := hs.1
    have hs_le : s ≤ 1 := hs.2
    have h_abs : |s * t| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hs_nonneg]
      have h1 : s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs_le (abs_nonneg t)
      rw [one_mul] at h1
      exact h1.trans_lt (ht.trans hpi)
    rw [abs_lt] at h_abs
    exact Real.cos_pos_of_mem_Ioo ⟨h_abs.1, h_abs.2⟩
  have h_int_pos : 0 < ∫ s in (0:ℝ)..1, Real.cos (s * t) := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
    · intro s hs
      exact (h_cos_pos s (Set.Ioc_subset_Icc_self hs)).le
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      exact h_cos_pos 0 ⟨le_rfl, zero_le_one⟩
  linarith

omit [Fintype ι] [DecidableEq ι] in
noncomputable def sincFactor (t : ℝ) : ℂ :=
  Complex.I / sincDenom t

omit [Fintype ι] [DecidableEq ι] in
lemma exp_sub_one_mul_sincFactor (t : ℝ) (ht : |t| < 1) :
    (Complex.exp (- (Complex.I * (t : ℂ))) - 1) * sincFactor t = (t : ℂ) := by
  dsimp [sincFactor]
  rw [← sincDenom_mul t]
  have h_ne := sincDenom_ne_zero t ht
  have h_cancel : sincDenom t * (Complex.I / sincDenom t) = Complex.I :=
    mul_div_cancel₀ Complex.I h_ne
  calc (- Complex.I * (t : ℂ) * sincDenom t) * (Complex.I / sincDenom t)
    _ = (- Complex.I * (t : ℂ)) * (sincDenom t * (Complex.I / sincDenom t)) := by ring
    _ = (- Complex.I * (t : ℂ)) * Complex.I := by rw [h_cancel]
    _ = (t : ℂ) := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination - (t : ℂ) * this

def basisDisplacement (k : Fin 4) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then (if k = 0 then 1 else 0)
           else if μ = k then -1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiInner_basisDisplacement (v : Fin 4 → ℝ) (k : Fin 4) :
    minkowskiInner v (basisDisplacement k) = v k := by
  rw [minkowskiInner_explicit]
  fin_cases k
  · dsimp [basisDisplacement]; ring
  · dsimp [basisDisplacement]; ring
  · dsimp [basisDisplacement]; ring
  · dsimp [basisDisplacement]; ring

omit [Fintype ι] [DecidableEq ι] in
noncomputable def scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (p : Fin 1 → Fin 4 → ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((t ^ m : ℝ) : ℂ) * G (t • p)

omit [Fintype ι] [DecidableEq ι] in
lemma scaledIntegral_zero (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (p : Fin 1 → Fin 4 → ℝ) :
    scaledIntegral 0 G p = ∫ t in (0:ℝ)..1, G (t • p) := by
  dsimp [scaledIntegral]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma hadamardTerm_eq_scaledIntegral (f : (Fin 1 → Fin 4 → ℝ) → ℂ) (k : Fin 4)
    (p : Fin 1 → Fin 4 → ℝ) :
    hadamardTerm f k p = scaledIntegral 0 (fun q => fderiv ℝ f q (stdBasis k)) p := by
  dsimp [hadamardTerm, scaledIntegral]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_scaledIntegrand (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (hG : Continuous G) :
    Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      ((pt.2 ^ m : ℝ) : ℂ) * G (pt.2 • pt.1)) := by
  have h_t : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => ((pt.2 ^ m : ℝ) : ℂ)) := by
    exact Complex.ofRealCLM.continuous.comp (continuous_snd.pow m)
  have h_smul : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => pt.2 • pt.1) :=
    continuous_snd.smul continuous_fst
  exact h_t.mul (hG.comp h_smul)

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (hG : Continuous G) :
    Continuous (scaledIntegral m G) := by
  have h_cont : Continuous (Function.uncurry fun (p : Fin 1 → Fin 4 → ℝ) (t : ℝ) =>
      ((t ^ m : ℝ) : ℂ) * G (t • p)) := by
    change Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      ((pt.2 ^ m : ℝ) : ℂ) * G (pt.2 • pt.1))
    exact continuous_scaledIntegrand m G hG
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_cont 0 1

omit [Fintype ι] [DecidableEq ι] in
noncomputable def scaledIntegrandFDeriv (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (t : ℝ)
    (p : Fin 1 → Fin 4 → ℝ) : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ :=
  ((t ^ m : ℝ) : ℂ) • (t • fderiv ℝ G (t • p))

omit [Fintype ι] [DecidableEq ι] in
lemma hasFDerivAt_scaledIntegrand (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (hG : ContDiff ℝ 1 G)
    (t : ℝ) (p : Fin 1 → Fin 4 → ℝ) :
    HasFDerivAt (fun q => ((t ^ m : ℝ) : ℂ) * G (t • q))
      (scaledIntegrandFDeriv m G t p) p := by
  let L_t : (Fin 1 → Fin 4 → ℝ) →L[ℝ] (Fin 1 → Fin 4 → ℝ) :=
    t • ContinuousLinearMap.id ℝ (Fin 1 → Fin 4 → ℝ)
  have hG_diff : DifferentiableAt ℝ G (t • p) := hG.differentiable one_ne_zero (t • p)
  have h_chain := HasFDerivAt.comp p hG_diff.hasFDerivAt L_t.hasFDerivAt
  have h_mul := h_chain.const_mul ((t ^ m : ℝ) : ℂ)
  have h_eq : ((t ^ m : ℝ) : ℂ) • ((fderiv ℝ G (t • p)).comp L_t) =
      scaledIntegrandFDeriv m G t p := by
    dsimp [scaledIntegrandFDeriv]
    ext v
    simp [L_t]
  rw [h_eq] at h_mul
  exact h_mul

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_scaledIntegrandFDeriv (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ 2 G) :
    Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => scaledIntegrandFDeriv m G pt.2 pt.1) := by
  have h_cont_dG : Continuous (fderiv ℝ G) := hG.continuous_fderiv two_ne_zero
  have h_smul : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => pt.2 • pt.1) :=
    continuous_snd.smul continuous_fst
  have h_comp_cont : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      fderiv ℝ G (pt.2 • pt.1)) :=
    h_cont_dG.comp h_smul
  have h_t_smul : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) =>
      pt.2 • fderiv ℝ G (pt.2 • pt.1)) :=
    continuous_snd.smul h_comp_cont
  have h_tm : Continuous (fun (pt : (Fin 1 → Fin 4 → ℝ) × ℝ) => ((pt.2 ^ m : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (continuous_snd.pow m)
  exact h_tm.smul h_t_smul

omit [Fintype ι] [DecidableEq ι] in
lemma hasFDerivAt_scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ 2 G) (p : Fin 1 → Fin 4 → ℝ) :
    HasFDerivAt (scaledIntegral m G)
      (∫ t in (0:ℝ)..1, scaledIntegrandFDeriv m G t p) p := by
  have hs : Metric.ball p 1 ∈ 𝓝 p := Metric.ball_mem_nhds p zero_lt_one
  have hF_meas : ∀ᶠ (x : Fin 1 → Fin 4 → ℝ) in 𝓝 p,
      AEStronglyMeasurable (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * G (t • x))
        (volume.restrict (Ι (0:ℝ) 1)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h_cont : Continuous (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * G (t • x)) := by
      have h_pair : Continuous (fun t : ℝ => (x, t)) := by fun_prop
      exact (continuous_scaledIntegrand m G hG.continuous).comp h_pair
    exact h_cont.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * G (t • p))
      volume 0 1 := by
    have h_cont : Continuous (fun t : ℝ => ((t ^ m : ℝ) : ℂ) * G (t • p)) := by
      have h_pair : Continuous (fun t : ℝ => (p, t)) := by fun_prop
      exact (continuous_scaledIntegrand m G hG.continuous).comp h_pair
    exact h_cont.intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (scaledIntegrandFDeriv m G · p)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    have h_cont : Continuous (fun t : ℝ => scaledIntegrandFDeriv m G t p) := by
      have h_smul : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
      have h_df : Continuous (fun t : ℝ => fderiv ℝ G (t • p)) :=
        (hG.continuous_fderiv two_ne_zero).comp h_smul
      have h_tm : Continuous (fun t : ℝ => ((t ^ m : ℝ) : ℂ)) :=
        Complex.ofRealCLM.continuous.comp (continuous_id.pow m)
      exact h_tm.smul (continuous_id.smul h_df)
    exact h_cont.aestronglyMeasurable
  let K : Set ((Fin 1 → Fin 4 → ℝ) × ℝ) :=
    (Metric.closedBall p 1) ×ˢ (Set.uIcc (0:ℝ) 1)
  have hK_comp : IsCompact K := (isCompact_closedBall p 1).prod isCompact_uIcc
  have h_cont_on : ContinuousOn (fun pt : (Fin 1 → Fin 4 → ℝ) × ℝ =>
      scaledIntegrandFDeriv m G pt.2 pt.1) K :=
    (continuous_scaledIntegrandFDeriv m G hG).continuousOn
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn h_cont_on
  have h_bound : ∀ᵐ (t : ℝ) ∂volume.restrict (Ι (0:ℝ) 1), ∀ x ∈ Metric.ball p 1,
      ‖scaledIntegrandFDeriv m G t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht x hx
    have hx_cl : x ∈ Metric.closedBall p 1 := Metric.ball_subset_closedBall hx
    have ht_icc : t ∈ Set.uIcc (0:ℝ) 1 := Set.uIoc_subset_uIcc ht
    exact hC (x, t) ⟨hx_cl, ht_icc⟩
  have bound_int : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ (t : ℝ) ∂volume.restrict (Ι (0:ℝ) 1), ∀ x ∈ Metric.ball p 1,
      HasFDerivAt (fun q => ((t ^ m : ℝ) : ℂ) * G (t • q))
        (scaledIntegrandFDeriv m G t x) x := by
    refine Filter.Eventually.of_forall (fun t => fun x _hx => ?_)
    exact hasFDerivAt_scaledIntegrand m G (hG.of_le (by norm_num)) t x
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun x t => ((t ^ m : ℝ) : ℂ) * G (t • x))
    (F' := fun x t => scaledIntegrandFDeriv m G t x)
    hs hF_meas hF_int hF'_meas h_bound bound_int h_diff

omit [Fintype ι] [DecidableEq ι] in
lemma fderiv_scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (hG : ContDiff ℝ 2 G)
    (p : Fin 1 → Fin 4 → ℝ) :
    fderiv ℝ (scaledIntegral m G) p = ∫ t in (0:ℝ)..1, scaledIntegrandFDeriv m G t p :=
  (hasFDerivAt_scaledIntegral m G hG p).fderiv

omit [Fintype ι] [DecidableEq ι] in
lemma differentiable_scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ 2 G) :
    Differentiable ℝ (scaledIntegral m G) := fun p =>
  (hasFDerivAt_scaledIntegral m G hG p).differentiableAt

omit [Fintype ι] [DecidableEq ι] in
lemma scaledIntegrandFDeriv_apply (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ) (t : ℝ)
    (p v : Fin 1 → Fin 4 → ℝ) :
    scaledIntegrandFDeriv m G t p v = ((t ^ (m + 1) : ℝ) : ℂ) * fderiv ℝ G (t • p) v := by
  dsimp [scaledIntegrandFDeriv]
  simp only [_root_.smul_apply, Complex.real_smul]
  push_cast
  rw [pow_succ (t : ℂ) m]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma fderiv_scaledIntegral_apply (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ 2 G) (p v : Fin 1 → Fin 4 → ℝ) :
    fderiv ℝ (scaledIntegral m G) p v =
      scaledIntegral (m + 1) (fun q => fderiv ℝ G q v) p := by
  rw [fderiv_scaledIntegral m G hG p]
  have h_int : IntervalIntegrable (scaledIntegrandFDeriv m G · p) volume 0 1 := by
    have h_pair : Continuous (fun t : ℝ => (p, t)) := by fun_prop
    exact ((continuous_scaledIntegrandFDeriv m G hG).comp h_pair).intervalIntegrable 0 1
  rw [ContinuousLinearMap.intervalIntegral_apply h_int v]
  dsimp [scaledIntegral]
  congr 1
  ext t
  exact scaledIntegrandFDeriv_apply m G t p v

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_fderiv_apply_top' (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (v : Fin 1 → Fin 4 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ G q v) := by
  let L : ((Fin 1 → Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  have h_comp : (fun q => fderiv ℝ G q v) = L ∘ (fderiv ℝ G) := rfl
  rw [h_comp]
  exact L.contDiff.comp (hG.fderiv_right le_rfl)

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_scaledIntegral_nat (n : ℕ) :
    ∀ (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (n : ℕ) (scaledIntegral m G) := by
  induction n with
  | zero =>
    intro m G hG
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_scaledIntegral m G hG.continuous
  | succ n ih =>
    intro m G hG
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨differentiable_scaledIntegral m G (hG.of_le (by decide)), ?_, ?_⟩
    · intro h_omega
      have : (n : ℕ∞ω) ≠ ω := by simp
      contradiction
    · intro v
      have h_eq : (fun x => fderiv ℝ (scaledIntegral m G) x v) =
          scaledIntegral (m + 1) (fun q => fderiv ℝ G q v) := by
        funext x
        exact fderiv_scaledIntegral_apply m G (hG.of_le (by decide)) x v
      rw [h_eq]
      exact ih (m + 1) (fun q => fderiv ℝ G q v) (contDiff_fderiv_apply_top' G hG v)

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_scaledIntegral (m : ℕ) (G : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledIntegral m G) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_scaledIntegral_nat n m G hG

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_hadamardTerm (f : (Fin 1 → Fin 4 → ℝ) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (hadamardTerm f k) := by
  have h_eq : hadamardTerm f k =
      scaledIntegral 0 (fun q => fderiv ℝ f q (stdBasis k)) := by
    funext p
    exact hadamardTerm_eq_scaledIntegral f k p
  rw [h_eq]
  apply contDiffTop_scaledIntegral
  exact contDiff_fderiv_apply_top' f hf (stdBasis k)

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_sincDenom_comp (k : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => sincDenom (p 0 k)) := by
  have h_eq : (fun p : Fin 1 → Fin 4 → ℝ => sincDenom (p 0 k)) =
      scaledIntegral 0 (fun q => Complex.exp (- (Complex.I * ((q 0 k : ℝ) : ℂ)))) := by
    funext p
    dsimp [sincDenom, scaledIntegral]
    congr 1
    ext s
    simp only [pow_zero, Complex.ofReal_one, one_mul]
  rw [h_eq]
  apply contDiffTop_scaledIntegral
  have h_lin : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 1 → Fin 4 → ℝ => q 0 k) := by fun_prop
  have h_c : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin 1 → Fin 4 → ℝ => ((q 0 k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h_lin
  have h_mul : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Fin 1 → Fin 4 → ℝ => - (Complex.I * ((q 0 k : ℝ) : ℂ))) :=
    (contDiff_const.mul h_c).neg
  exact Complex.contDiff_exp.comp h_mul

def cutoffBump12 : ContDiffBump (0 : Fin 1 → Fin 4 → ℝ) where
  rIn := 1
  rOut := 1.2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := by norm_num

omit [Fintype ι] [DecidableEq ι] in
noncomputable def sincDenomReg (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) : ℂ :=
  sincDenom (p 0 k) + 3 * (1 - ((cutoffBump12 p : ℝ) : ℂ))

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenomReg_eq (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) (hp : p ∈ Metric.ball 0 1) :
    sincDenomReg k p = sincDenom (p 0 k) := by
  dsimp [sincDenomReg]
  have hp_cl : p ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hp
  have h_bump : cutoffBump12 p = 1 := cutoffBump12.one_of_mem_closedBall hp_cl
  rw [h_bump]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenom_re_pos_of_lt_pi_div_two (t : ℝ) (ht : |t| < Real.pi / 2) :
    0 < (sincDenom t).re := by
  rw [sincDenom_re]
  have h_cos_pos : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Real.cos (s * t) := by
    intro s hs
    have hs_nonneg : 0 ≤ s := hs.1
    have hs_le : s ≤ 1 := hs.2
    have h_abs : |s * t| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hs_nonneg]
      have h1 : s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs_le (abs_nonneg t)
      rw [one_mul] at h1
      exact h1.trans_lt ht
    rw [abs_lt] at h_abs
    exact Real.cos_pos_of_mem_Ioo ⟨h_abs.1, h_abs.2⟩
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn
  · intro s hs
    exact (h_cos_pos s (Set.Ioc_subset_Icc_self hs)).le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    exact h_cos_pos 0 ⟨le_rfl, zero_le_one⟩

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenom_re_ge_neg_one (t : ℝ) : -1 ≤ (sincDenom t).re := by
  rw [sincDenom_re]
  have h_le : (∫ s in (0:ℝ)..1, (-1 : ℝ)) ≤ ∫ s in (0:ℝ)..1, Real.cos (s * t) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact intervalIntegrable_const
    · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    · intro s _hs
      exact Real.neg_one_le_cos (s * t)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h_le
  exact h_le

omit [Fintype ι] [DecidableEq ι] in
lemma sincDenomReg_ne_zero (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) : sincDenomReg k p ≠ 0 := by
  intro h_zero
  apply_fun Complex.re at h_zero
  rw [Complex.zero_re] at h_zero
  dsimp [sincDenomReg] at h_zero
  have h_re_part : 3 * (1 - ((cutoffBump12 p : ℝ) : ℂ)) =
      (((3 * (1 - cutoffBump12 p) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h_re_part, Complex.ofReal_re] at h_zero
  have h_bump_le : cutoffBump12 p ≤ 1 := cutoffBump12.le_one
  have h_sub_nonneg : 0 ≤ 1 - cutoffBump12 p := sub_nonneg.mpr h_bump_le
  by_cases hp_norm : ‖p‖ < 1.2
  · have hpk : |p 0 k| < Real.pi / 2 := by
      have h1 : |p 0 k| ≤ ‖p‖ := by
        have h_proj : ‖p 0 k‖ ≤ ‖p 0‖ := norm_le_pi_norm (p 0) k
        have h_proj0 : ‖p 0‖ ≤ ‖p‖ := norm_le_pi_norm p 0
        exact h_proj.trans h_proj0
      have hpi : (1.2 : ℝ) < Real.pi / 2 := by
        have h3 := Real.pi_gt_three
        linarith
      exact (h1.trans_lt hp_norm).trans hpi
    have h_pos := sincDenom_re_pos_of_lt_pi_div_two (p 0 k) hpk
    have h_nonneg : 0 ≤ 3 * (1 - cutoffBump12 p) := mul_nonneg (by norm_num) h_sub_nonneg
    linarith
  · have hp_dist : 1.2 ≤ dist p 0 := by
      rw [dist_zero_right]
      linarith
    have h_zero_bump : cutoffBump12 p = 0 := cutoffBump12.zero_of_le_dist hp_dist
    have h_ge := sincDenom_re_ge_neg_one (p 0 k)
    rw [h_zero_bump] at h_zero
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_sincDenomReg (k : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (sincDenomReg k) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ =>
    sincDenom (p 0 k) + 3 * (1 - ((cutoffBump12 p : ℝ) : ℂ)))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => sincDenom (p 0 k)) :=
    contDiffTop_sincDenom_comp k
  have h_bump : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => ((cutoffBump12 p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp cutoffBump12.contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ =>
      (3 : ℂ) * (1 - ((cutoffBump12 p : ℝ) : ℂ))) :=
    contDiff_const.mul (contDiff_const.sub h_bump)
  exact h1.add h2

omit [Fintype ι] [DecidableEq ι] in
noncomputable def sincFactorReg (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) : ℂ :=
  Complex.I / sincDenomReg k p

omit [Fintype ι] [DecidableEq ι] in
lemma sincFactorReg_eq (k : Fin 4) (p : Fin 1 → Fin 4 → ℝ) (hp : p ∈ Metric.ball 0 1) :
    sincFactorReg k p = sincFactor (p 0 k) := by
  dsimp [sincFactorReg, sincFactor]
  rw [sincDenomReg_eq k p hp]

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_sincFactorReg (k : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (sincFactorReg k) := by
  have h_eq : sincFactorReg k =
      (fun p : Fin 1 → Fin 4 → ℝ => Complex.I * (sincDenomReg k p)⁻¹) := by
    ext p
    dsimp [sincFactorReg]
    ring
  rw [h_eq]
  have h_inv : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => (sincDenomReg k p)⁻¹) :=
    (contDiffTop_sincDenomReg k).inv (sincDenomReg_ne_zero k)
  exact contDiff_const.mul h_inv

omit [Fintype ι] [DecidableEq ι] in
noncomputable def minkowskiFourierSchwartzMap (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 1 × Fin 4)) ℂ :=
  (SchwartzMap.fourierTransformCLM ℂ)
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv 1).symm)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv 1)) g))

omit [Fintype ι] [DecidableEq ι] in
noncomputable def posScaledMomentumCLM :
    (Fin 1 → Fin 4 → ℝ) →L[ℝ] (Fin 1 → Fin 4 → ℝ) :=
  (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → Fin 4 → ℝ)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def momentumToEuclidCLM :
    (Fin 1 → Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 4) :=
  (piSpaceEquiv 1).toContinuousLinearMap.comp posScaledMomentumCLM

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_eq_schwartzMap (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier g p = (minkowskiFourierSchwartzMap g) (momentumToEuclidCLM p) := by
  have h_meas := measurePreserving_minkowskiFlip_piSpace_one
  have h_emb := measurableEmbedding_minkowskiFlip_piSpace_one
  have h_fourier_coe : ((minkowskiFourierSchwartzMap g) : EuclideanSpace ℝ (Fin 1 × Fin 4) → ℂ) =
      𝓕 (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv 1).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv 1)) g)) :
          EuclideanSpace ℝ (Fin 1 × Fin 4) → ℂ) :=
    SchwartzMap.fourier_coe _
  have h_rhs : (minkowskiFourierSchwartzMap g) (momentumToEuclidCLM p) =
      𝓕 (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv 1).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv 1)) g)) :
          EuclideanSpace ℝ (Fin 1 × Fin 4) → ℂ) (momentumToEuclidCLM p) := by
    rw [← h_fourier_coe]
  rw [h_rhs, Real.fourier_eq]
  dsimp [minkowskiFourier]
  have h_comp := (MeasurePreserving.integral_comp h_meas h_emb
    (fun u : EuclideanSpace ℝ (Fin 1 × Fin 4) =>
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv 1).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv 1)) g)) u *
        Real.fourierChar (- inner ℝ u (piSpaceEquiv 1 (posScaledMomentum p))))).symm
  have h_integrand : (fun x : Fin 1 → Fin 4 → ℝ =>
      g x * Complex.exp (-(Complex.I * ((∑ k : Fin 1, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
      (fun x =>
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv 1).symm)
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv 1)) g))
            (piSpaceEquiv 1 (minkowskiFlipFun 1 x)) *
          Real.fourierChar (- inner ℝ (piSpaceEquiv 1 (minkowskiFlipFun 1 x))
            (piSpaceEquiv 1 (posScaledMomentum p)))) := by
    ext x
    congr 1
    · simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg g (minkowskiFlipFun_involutive 1 x).symm
    · have h_phase := fourier_phase_eq p x
      simp only [Real.fourierChar_apply]
      have h_eq : -(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) =
          (((-2 * Real.pi * inner ℝ (piSpaceEquiv 1 (minkowskiFlipFun 1 x))
            (piSpaceEquiv 1 (posScaledMomentum p)) : ℝ) : ℂ) * Complex.I) := by
        simp only [Fin.sum_univ_one]
        rw [h_phase]
        push_cast
        ring
      rw [h_eq]
      congr 1
      push_cast
      ring
  rw [h_integrand, ← h_comp]
  dsimp [momentumToEuclidCLM, posScaledMomentumCLM, SchwartzMap.compCLMOfContinuousLinearEquiv]
  congr 1
  ext v
  rw [mul_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_minkowskiFourier (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (minkowskiFourier g) := by
  have h_eq : minkowskiFourier g =
      (minkowskiFourierSchwartzMap g) ∘ momentumToEuclidCLM := by
    ext p
    exact minkowskiFourier_eq_schwartzMap g p
  rw [h_eq]
  exact (minkowskiFourierSchwartzMap g).smooth'.comp momentumToEuclidCLM.contDiff

omit [Fintype ι] [DecidableEq ι] in
noncomputable def psiFun (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : Fin 4)
    (p : Fin 1 → Fin 4 → ℝ) : ℂ :=
  ((cutoffBump12 p : ℝ) : ℂ) * (sincFactorReg k p * hadamardTerm (minkowskiFourier g) k p)

omit [Fintype ι] [DecidableEq ι] in
lemma contDiffTop_psiFun (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (psiFun g k) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ =>
    ((cutoffBump12 p : ℝ) : ℂ) * (sincFactorReg k p * hadamardTerm (minkowskiFourier g) k p))
  have h_bump : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Fin 1 → Fin 4 → ℝ => ((cutoffBump12 p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp cutoffBump12.contDiff
  have h_sinc : ContDiff ℝ (⊤ : ℕ∞) (sincFactorReg k) :=
    contDiffTop_sincFactorReg k
  have h_g : ContDiff ℝ (⊤ : ℕ∞) (minkowskiFourier g) :=
    contDiffTop_minkowskiFourier g
  have h_hadamard : ContDiff ℝ (⊤ : ℕ∞) (hadamardTerm (minkowskiFourier g) k) :=
    contDiffTop_hadamardTerm (minkowskiFourier g) h_g k
  exact h_bump.mul (h_sinc.mul h_hadamard)

omit [Fintype ι] [DecidableEq ι] in
lemma hasCompactSupport_psiFun (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : Fin 4) :
    HasCompactSupport (psiFun g k) := by
  have h_supp : HasCompactSupport
      (fun p : Fin 1 → Fin 4 → ℝ => ((cutoffBump12 p : ℝ) : ℂ)) := by
    have h1 := cutoffBump12.hasCompactSupport
    exact h1.comp_left (g := fun (r : ℝ) => (r : ℂ)) Complex.ofReal_zero
  exact h_supp.mul_right

omit [Fintype ι] [DecidableEq ι] in
noncomputable def psiSchwartz (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (k : Fin 4) :
    SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  (hasCompactSupport_psiFun g k).toSchwartzMap (contDiffTop_psiFun g k)

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_sum {m : ℕ} (F : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (∑ j, F j) p = ∑ j, minkowskiFourier (F j) p := by
  dsimp [minkowskiFourier]
  have h_sum : (fun x : Fin 1 → Fin 4 → ℝ => (∑ j, F j) x *
      Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
      (fun x => ∑ j, (F j x *
        Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))))) := by
    ext x
    simp only [_root_.sum_apply, Finset.sum_mul]
  rw [h_sum]
  exact integral_finsetSum Finset.univ (fun j _ => integrable_f_mul_exp_phase 1 (F j) p)

lemma W_one_exists_shift_rep (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (hg : ∫ x, g x = 0) :
    ∃ (m : ℕ) (h : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (a : Fin m → Fin 4 → ℝ)
      (h' : Fin m → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
      (∀ j x, h' j (fun i => x i + a j) = h j x) ∧
      (∀ p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) 1,
        minkowskiFourier g p = minkowskiFourier (∑ j, (h' j - h j)) p) := by
  let m : ℕ := 4
  let a : Fin 4 → Fin 4 → ℝ := basisDisplacement
  let h : Fin 4 → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun k =>
    invMinkowskiFourierCLM 1 (psiSchwartz g k)
  let h' : Fin 4 → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun k =>
    schwartzTranslate (fun _ => a k) (h k)
  refine ⟨m, h, a, h', ?_, ?_⟩
  · intro j x
    exact schwartzTranslate_shift (a j) (h j) x
  · intro p hp
    rw [minkowskiFourier_sum]
    have hp_norm : ‖p‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact hp
    have hp_cl : p ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hp
    have h_bump : cutoffBump12 p = 1 := cutoffBump12.one_of_mem_closedBall hp_cl
    have h_g0 : minkowskiFourier g 0 = 0 := by
      rw [minkowskiFourier_eval_zero]
      exact hg
    have h_g_top := contDiffTop_minkowskiFourier g
    have h_g_smooth : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 1 (minkowskiFourier g) (t • p) := by
      intro t _ht
      exact (h_g_top.of_le (by decide)).contDiffAt
    have hint : ∀ k : Fin 4, IntervalIntegrable
        (fun t => fderiv ℝ (minkowskiFourier g) (t • p) (stdBasis k)) volume 0 1 := by
      intro k
      have h_cont : Continuous
          (fun t : ℝ => fderiv ℝ (minkowskiFourier g) (t • p) (stdBasis k)) := by
        have h_c1 := contDiff_fderiv_apply_top' (minkowskiFourier g) h_g_top (stdBasis k)
        exact h_c1.continuous.comp (continuous_id.smul continuous_const)
      exact h_cont.intervalIntegrable 0 1
    have h_hadamard := hadamard_identity (minkowskiFourier g) p h_g_smooth h_g0 hint
    rw [h_hadamard]
    congr 1
    ext k
    rw [minkowskiFourier_schwartzTranslate_sub]
    dsimp [h]
    rw [minkowskiFourier_invMinkowskiFourierCLM_one]
    have h_psi_eval : (psiSchwartz g k) p = psiFun g k p := rfl
    rw [h_psi_eval]
    dsimp [psiFun]
    rw [h_bump]
    push_cast
    rw [one_mul]
    rw [sincFactorReg_eq k p hp]
    rw [minkowskiInner_basisDisplacement (p 0) k]
    have hpk : |p 0 k| < 1 := by
      have h1 : |p 0 k| ≤ ‖p‖ := by
        have h_proj : ‖p 0 k‖ ≤ ‖p 0‖ := norm_le_pi_norm (p 0) k
        have h_proj0 : ‖p 0‖ ≤ ‖p‖ := norm_le_pi_norm p 0
        exact h_proj.trans h_proj0
      exact h1.trans_lt hp_norm
    have h_cancel := exp_sub_one_mul_sincFactor (p 0 k) hpk
    calc (p 0 k : ℂ) * hadamardTerm (minkowskiFourier g) k p
      _ = ((Complex.exp (- (Complex.I * ((p 0 k : ℝ) : ℂ))) - 1) * sincFactor (p 0 k)) *
          hadamardTerm (minkowskiFourier g) k p := by rw [h_cancel]
      _ = (Complex.exp (- (Complex.I * ((p 0 k : ℝ) : ℂ))) - 1) *
          (sincFactor (p 0 k) * hadamardTerm (minkowskiFourier g) k p) := by ring

lemma W_one_vanish_of_integral_zero (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (hg : ∫ x, g x = 0) :
    W 1 α g = 0 := by
  obtain ⟨m, h, a, h', h_shift, hfg⟩ := W_one_exists_shift_rep g hg
  exact W_one_vanish_of_fourier_sum_shift R W hspec hP α g h a h' h_shift hfg

lemma W_one_eq_integral (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) (α : Fin 1 → ι)
    (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    W 1 α f = vladimirov_H W 1 α 0 * ∫ x, f x := by
  apply W_one_eq_integral_of_zero_integral R W hspec hP α
  intro g hg
  exact W_one_vanish_of_integral_zero R W hspec hP α g hg

lemma n0_integral (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    ∫ x : Fin 0 → Fin 4 → ℝ, f x = f 0 := by
  have h_vol : (volume : Measure (Fin 0 → Fin 4 → ℝ)) = Measure.dirac 0 :=
    Measure.volume_pi_eq_dirac 0
  rw [h_vol, integral_dirac]

lemma n0_euclid_integral (H : EuclideanSpace ℝ (Fin 0 × Fin 4) → ℂ) :
    ∫ u : EuclideanSpace ℝ (Fin 0 × Fin 4), H u = H 0 := by
  have h_meas := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0 × Fin 4)
  have h_eq : (∫ u : EuclideanSpace ℝ (Fin 0 × Fin 4), H u) =
      ∫ v : (Fin 0 × Fin 4) → ℝ, H ((MeasurableEquiv.toLp 2 (Fin 0 × Fin 4 → ℝ)) v) := by
    rw [← MeasurePreserving.integral_comp' h_meas]
    rfl
  rw [h_eq]
  have h_pi_vol : (volume : Measure ((Fin 0 × Fin 4) → ℝ)) = Measure.dirac 0 :=
    Measure.volume_pi_eq_dirac 0
  rw [h_pi_vol, integral_dirac]
  have : (MeasurableEquiv.toLp 2 (Fin 0 × Fin 4 → ℝ)) 0 = 0 := Subsingleton.elim _ 0
  rw [this]

lemma schwartz_eq_of_apply_zero (f g : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ)
    (h : f 0 = g 0) : f = g := by
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx, h]

lemma vladimirov_psi_schwartz_zero_apply (x : Fin 0 → Fin 4 → ℝ) :
    (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0) x = 1 := by
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx]
  change vladimirov_psi 0 1 Real.zero_lt_one 0 0 = 1
  dsimp [vladimirov_psi]
  have h_bump : (vladimirovCutoffBump 0 1 Real.zero_lt_one 0 : ℝ) = 1 := by
    apply (vladimirovCutoffBump 0 1 Real.zero_lt_one).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_self]
    exact zero_le_one
  rw [h_bump]
  dsimp [vladimirov_kernel]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  rw [mul_zero, Complex.exp_zero, mul_one]

lemma invMinkowskiFourierCLM_zero_apply
    (g : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) (x : Fin 0 → Fin 4 → ℝ) :
    (invMinkowskiFourierCLM 0 g) x = g 0 := by
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx]
  have h_f0 : ∀ f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ, minkowskiFourier f 0 = f 0 := by
    intro f
    dsimp [minkowskiFourier]
    have h_exp : (fun y : Fin 0 → Fin 4 → ℝ =>
        f y * Complex.exp (-(Complex.I *
          ((∑ k : Fin 0, minkowskiInner (0 : Fin 4 → ℝ) (y k) : ℝ) : ℂ)))) =
        (fun y => f y) := by
      ext y
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero,
        mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [h_exp, n0_integral]
  rw [← h_f0 (invMinkowskiFourierCLM 0 g), minkowskiFourier_invMinkowskiFourierCLM_all]

lemma e0_zero_apply (x : Fin 0 → Fin 4 → ℝ) :
    (invMinkowskiFourierCLM 0 (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0)) x = 1 := by
  rw [invMinkowskiFourierCLM_zero_apply, vladimirov_psi_schwartz_zero_apply]

lemma schwartz_n0_eq_smul_e0 (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    f = (f 0) • (invMinkowskiFourierCLM 0 (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0)) := by
  apply schwartz_eq_of_apply_zero
  have h_apply : ((f 0) • (invMinkowskiFourierCLM 0
      (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0))) 0 =
      f 0 * (invMinkowskiFourierCLM 0 (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0)) 0 := rfl
  rw [h_apply, e0_zero_apply 0, mul_one]

omit [Fintype ι] [DecidableEq ι] in
lemma W_zero_eq_integral (W : WightmanFamily ι) (α : Fin 0 → ι)
    (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    W 0 α f = vladimirov_H W 0 α 0 * ∫ x, f x := by
  dsimp [vladimirov_H, vladimirov_H_cutoff]
  have h_f : f = (f 0) • (invMinkowskiFourierCLM 0
      (vladimirov_psi_schwartz 0 1 Real.zero_lt_one 0)) :=
    schwartz_n0_eq_smul_e0 f
  nth_rw 1 [h_f]
  rw [map_smul (W 0 α), smul_eq_mul]
  rw [n0_integral f]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_boundary_zero (W : WightmanFamily ι) (α : Fin 0 → ι)
    (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (_hv : v ∈ (forward_light_cone : Set (Fin 4 → ℝ))) :
    Tendsto (fun t : ℝ => ∫ x : Fin 0 → Fin 4 → ℝ,
        vladimirov_H W 0 α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] (0:ℝ)) (𝓝 (W 0 α f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin 0 → Fin 4 → ℝ,
      vladimirov_H W 0 α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
      (fun _ => W 0 α f) := by
    ext t
    have h_int : (fun x : Fin 0 → Fin 4 → ℝ =>
        vladimirov_H W 0 α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
        (fun x => vladimirov_H W 0 α 0 * f x) := by
      ext x
      have hx : (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) = 0 :=
        Subsingleton.elim _ 0
      rw [hx]
    rw [h_int, integral_const_mul]
    rw [W_zero_eq_integral]
  rw [h_eq]
  exact tendsto_const_nhds

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_family_analyticAt_zero (R : ℝ) (hR : 0 < R)
    (z : Fin 0 → Fin 4 → ℂ) :
    SchwartzFamilyAnalyticAt 0 R hR z := by
  intro T
  have h_const : ∀ w1 w2 : Fin 0 → Fin 4 → ℂ,
      T (vladimirov_psi_schwartz 0 R hR w1) = T (vladimirov_psi_schwartz 0 R hR w2) := by
    intro w1 w2
    have h_eq : w1 = w2 := Subsingleton.elim w1 w2
    rw [h_eq]
  have h_fun : (fun w => T (vladimirov_psi_schwartz 0 R hR w)) =
      fun _ => T (vladimirov_psi_schwartz 0 R hR 0) := by
    ext w
    exact h_const w 0
  rw [h_fun]
  exact analyticAt_const

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_deriv_psi_add (n : ℕ) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ)
    (h1 h2 : Fin n → Fin 4 → ℂ) :
    vladimirov_deriv_psi_schwartz n R hR z (h1 + h2) =
    vladimirov_deriv_psi_schwartz n R hR z h1 +
    vladimirov_deriv_psi_schwartz n R hR z h2 := by
  ext p
  exact vladimirov_deriv_psi_add_eval n R hR z h1 h2 p

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_deriv_psi_smul (n : ℕ) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ)
    (c : ℂ) (h : Fin n → Fin 4 → ℂ) :
    vladimirov_deriv_psi_schwartz n R hR z (c • h) =
    c • vladimirov_deriv_psi_schwartz n R hR z h := by
  ext p
  exact vladimirov_deriv_psi_smul_eval n R hR z c h p

omit [Fintype ι] [DecidableEq ι] in
noncomputable def vladimirov_deriv_T_CLM (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => T (vladimirov_deriv_psi_schwartz n R hR z h)
      map_add' := by
        intro h1 h2
        rw [vladimirov_deriv_psi_add n R hR z h1 h2]
        exact map_add T _ _
      map_smul' := by
        intro c h
        rw [vladimirov_deriv_psi_smul n R hR z c h]
        exact map_smul T c _ }

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_deriv_T_CLM_apply (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (h : Fin n → Fin 4 → ℂ) :
    (vladimirov_deriv_T_CLM n R hR z T) h =
    T (vladimirov_deriv_psi_schwartz n R hR z h) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_fderiv_remainder_linear (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (w : Fin n → Fin 4 → ℂ) :
    T (vladimirov_psi_schwartz n R hR w) - T (vladimirov_psi_schwartz n R hR z) -
      (vladimirov_deriv_T_CLM n R hR z T) (w - z) =
    T (vladimirov_psi_schwartz n R hR w - vladimirov_psi_schwartz n R hR z -
       vladimirov_deriv_psi_schwartz n R hR z (w - z)) := by
  rw [vladimirov_deriv_T_CLM_apply]
  rw [← map_sub, ← map_sub]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_eval (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z w : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    (vladimirov_psi_schwartz n R hR w - vladimirov_psi_schwartz n R hR z -
     vladimirov_deriv_psi_schwartz n R hR z (w - z)) p =
    vladimirov_psi n R hR z p *
      (Complex.exp (vladimirov_phase_CLM n (w - z) p) - 1 - vladimirov_phase_CLM n (w - z) p) := by
  change (vladimirov_psi n R hR w p) - (vladimirov_psi n R hR z p) -
    (vladimirov_phase_CLM n (w - z) p * vladimirov_psi n R hR z p) = _
  dsimp [vladimirov_psi]
  have h_ker_w : vladimirov_kernel n w p =
      vladimirov_kernel n z p * Complex.exp (vladimirov_phase_CLM n (w - z) p) := by
    change Complex.exp (vladimirov_phase_CLM n w p) =
      Complex.exp (vladimirov_phase_CLM n z p) * Complex.exp (vladimirov_phase_CLM n (w - z) p)
    rw [← Complex.exp_add]
    congr 1
    rw [vladimirov_phase_clm_eq_phase_z_clm n w,
        vladimirov_phase_clm_eq_phase_z_clm n z,
        vladimirov_phase_clm_eq_phase_z_clm n (w - z)]
    rw [← map_add]
    congr 1
    ext i μ
    dsimp
    ring
  rw [h_ker_w]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma clm_isLittleO_of_norm_le {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (g : α → E) (f : α → ℂ) (l : Filter α)
    (h_o : g =o[l] f) :
    (fun x => T (g x)) =o[l] f := by
  have h_O : (fun x => T (g x)) =O[l] g := ContinuousLinearMap.isBigO_comp T g l
  exact h_O.trans_isLittleO h_o

omit [Fintype ι] [DecidableEq ι] in
lemma isLittleO_of_pow_two {α : Type*} [NormedAddCommGroup α] (z : α)
    (f : α → ℂ) (C : ℝ)
    (h_bound : ∀ᶠ x in 𝓝 z, ‖f x‖ ≤ C * ‖x - z‖ ^ 2) :
    f =o[𝓝 z] fun x => x - z := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h_cont : Continuous (fun x : α => C * ‖x - z‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have h_lim := h_cont.tendsto z
  simp only [sub_self, norm_zero, mul_zero] at h_lim
  have h_event : ∀ᶠ x in 𝓝 z, C * ‖x - z‖ < c := h_lim.eventually (gt_mem_nhds hc)
  filter_upwards [h_bound, h_event] with x hx h_lt
  calc ‖f x‖ ≤ C * ‖x - z‖ ^ 2 := hx
    _ = (C * ‖x - z‖) * ‖x - z‖ := by ring
    _ ≤ c * ‖x - z‖ := by
      nlinarith [norm_nonneg (x - z)]

omit [Fintype ι] [DecidableEq ι] in
lemma exp_sub_one_sub_id_bound (u : ℂ) (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 :=
  Complex.norm_exp_sub_one_sub_id_le hu

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_bound (n : ℕ) (h : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    ‖vladimirov_phase_CLM n h p‖ ≤ ‖vladimirov_phase_z_CLM n p‖ * ‖h‖ := by
  rw [vladimirov_phase_clm_eq_phase_z_clm]
  exact ContinuousLinearMap.le_opNorm (vladimirov_phase_z_CLM n p) h

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_pointwise_norm_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hu : ‖vladimirov_phase_CLM n (x' - z) p‖ ≤ 1) :
    ‖(vladimirov_psi_schwartz n R hR x' -
       vladimirov_psi_schwartz n R hR z -
       vladimirov_deriv_psi_schwartz n R hR z (x' - z)) p‖ ≤
    ‖vladimirov_psi n R hR z p‖ * ‖vladimirov_phase_z_CLM n p‖ ^ 2 * ‖x' - z‖ ^ 2 := by
  rw [vladimirov_psi_taylor_eval]
  rw [norm_mul]
  have h_exp := exp_sub_one_sub_id_bound (vladimirov_phase_CLM n (x' - z) p) hu
  have h_phase := vladimirov_phase_bound n (x' - z) p
  have h_sq : ‖vladimirov_phase_CLM n (x' - z) p‖ ^ 2 ≤
      (‖vladimirov_phase_z_CLM n p‖ * ‖x' - z‖) ^ 2 := by
    nlinarith [norm_nonneg (vladimirov_phase_CLM n (x' - z) p),
               norm_nonneg (vladimirov_phase_z_CLM n p),
               norm_nonneg (x' - z)]
  rw [mul_pow] at h_sq
  calc ‖vladimirov_psi n R hR z p‖ *
        ‖Complex.exp (vladimirov_phase_CLM n (x' - z) p) - 1 - vladimirov_phase_CLM n (x' - z) p‖
      ≤ ‖vladimirov_psi n R hR z p‖ * ‖vladimirov_phase_CLM n (x' - z) p‖ ^ 2 := by
        gcongr
    _ ≤ ‖vladimirov_psi n R hR z p‖ * (‖vladimirov_phase_z_CLM n p‖ ^ 2 * ‖x' - z‖ ^ 2) := by
        gcongr
    _ = ‖vladimirov_psi n R hR z p‖ * ‖vladimirov_phase_z_CLM n p‖ ^ 2 * ‖x' - z‖ ^ 2 := by
        ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_eq_zero_of_not_mem_support (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∉ Function.support (vladimirovCutoffBump n R hR)) :
    vladimirov_psi n R hR z p = 0 := by
  dsimp [vladimirov_psi]
  rw [Function.mem_support, Classical.not_not] at hp
  rw [hp]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_zero_of_not_mem_support (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∉ Function.support (vladimirovCutoffBump n R hR)) :
    (vladimirov_psi_schwartz n R hR x' -
     vladimirov_psi_schwartz n R hR z -
     vladimirov_deriv_psi_schwartz n R hR z (x' - z)) p = 0 := by
  rw [vladimirov_psi_taylor_eval]
  rw [vladimirov_psi_eq_zero_of_not_mem_support n R hR z p hp]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_le_one_of_dist_le (n : ℕ) (h : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (h_dist : ‖h‖ ≤ (‖vladimirov_phase_z_CLM n p‖ + 1)⁻¹) :
    ‖vladimirov_phase_CLM n h p‖ ≤ 1 := by
  have h_bound := vladimirov_phase_bound n h p
  have h_pos : 0 < ‖vladimirov_phase_z_CLM n p‖ + 1 := by
    linarith [norm_nonneg (vladimirov_phase_z_CLM n p)]
  have h_le : ‖vladimirov_phase_z_CLM n p‖ * ‖h‖ ≤ 1 := by
    calc ‖vladimirov_phase_z_CLM n p‖ * ‖h‖
        ≤ ‖vladimirov_phase_z_CLM n p‖ * (‖vladimirov_phase_z_CLM n p‖ + 1)⁻¹ := by
          gcongr
      _ ≤ (‖vladimirov_phase_z_CLM n p‖ + 1) * (‖vladimirov_phase_z_CLM n p‖ + 1)⁻¹ := by
          gcongr
          linarith
      _ = 1 := mul_inv_cancel₀ (ne_of_gt h_pos)
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_pointwise_bound_of_dist_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (h_dist : ‖x' - z‖ ≤ (‖vladimirov_phase_z_CLM n p‖ + 1)⁻¹) :
    ‖(vladimirov_psi_schwartz n R hR x' -
       vladimirov_psi_schwartz n R hR z -
       vladimirov_deriv_psi_schwartz n R hR z (x' - z)) p‖ ≤
    ‖vladimirov_psi n R hR z p‖ * ‖vladimirov_phase_z_CLM n p‖ ^ 2 * ‖x' - z‖ ^ 2 := by
  have hu := vladimirov_phase_le_one_of_dist_le n (x' - z) p h_dist
  exact vladimirov_psi_taylor_pointwise_norm_le n R hR z x' p hu

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_deriv_psi_zero (n : ℕ) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_deriv_psi_schwartz n R hR z 0 = 0 := by
  have h0 : (0 : Fin n → Fin 4 → ℂ) = (0 : ℂ) • 0 := by simp
  rw [h0, vladimirov_deriv_psi_smul, zero_smul]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def vladimirov_remainder_ratio (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (x' : Fin n → Fin 4 → ℂ) : ℝ :=
  if x' = z then 0 else
    ‖T (vladimirov_psi_schwartz n R hR x' -
        vladimirov_psi_schwartz n R hR z -
        vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖ / ‖x' - z‖ ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma norm_le_ratio_mul_sq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (x' : Fin n → Fin 4 → ℂ) :
    ‖T (vladimirov_psi_schwartz n R hR x' -
        vladimirov_psi_schwartz n R hR z -
        vladimirov_deriv_psi_schwartz n R hR z (x' - z))‖ ≤
    (vladimirov_remainder_ratio n R hR z T x') * ‖x' - z‖ ^ 2 := by
  dsimp [vladimirov_remainder_ratio]
  split_ifs with h_eq
  · subst h_eq
    rw [sub_self, sub_self, vladimirov_deriv_psi_zero, sub_zero, map_zero, norm_zero]
    simp
  · rw [div_mul_cancel₀]
    have h_ne : ‖x' - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h_eq)
    exact pow_ne_zero 2 h_ne

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_clm_bound (n : ℕ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      ‖T f‖ ≤ C * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) f := by
  have h_with : WithSeminorms (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ) :=
    schwartz_withSeminorms ℝ _ _
  let T_real : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℝ] ℂ :=
    T.toLinearMap.restrictScalars ℝ
  let q : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
    (normSeminorm ℝ ℂ).comp T_real
  have hq_cont : Continuous q := by
    change Continuous (fun f => ‖T f‖)
    exact continuous_norm.comp T.continuous
  obtain ⟨s, C, hC_ne, hq_le⟩ := Seminorm.bound_of_continuous h_with q hq_cont
  refine ⟨s, C, ?_, ?_⟩
  · have hC_ne' : (C : ℝ) ≠ 0 := by exact_mod_cast hC_ne
    exact lt_of_le_of_ne (NNReal.coe_nonneg C) hC_ne'.symm
  · intro f
    have h_eval := hq_le f
    exact h_eval

omit [Fintype ι] [DecidableEq ι] in
noncomputable def schwartz_single_seminorm_ratio (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (km : ℕ × ℕ) (x' : Fin n → Fin 4 → ℂ) : ℝ :=
  if x' = z then 0 else
    (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
      (vladimirov_psi_schwartz n R hR x' -
       vladimirov_psi_schwartz n R hR z -
       vladimirov_deriv_psi_schwartz n R hR z (x' - z)) / ‖x' - z‖ ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma seminorm_le_single_ratio_mul_sq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (km : ℕ × ℕ) (x' : Fin n → Fin 4 → ℂ) :
    (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
      (vladimirov_psi_schwartz n R hR x' -
       vladimirov_psi_schwartz n R hR z -
       vladimirov_deriv_psi_schwartz n R hR z (x' - z)) ≤
    (schwartz_single_seminorm_ratio n R hR z km x') * ‖x' - z‖ ^ 2 := by
  dsimp [schwartz_single_seminorm_ratio]
  split_ifs with h_eq
  · subst h_eq
    rw [sub_self, sub_self, vladimirov_deriv_psi_zero, sub_zero, map_zero]
    simp
  · rw [div_mul_cancel₀]
    have h_ne : ‖x' - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h_eq)
    exact pow_ne_zero 2 h_ne

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_ratio_le_iff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (km : ℕ × ℕ) (C : ℝ) (hC : 0 ≤ C) :
    schwartz_single_seminorm_ratio (n + 1) R hR z km x' ≤ C ↔
    (schwartzSeminormFamily ℝ (Fin (n + 1) → Fin 4 → ℝ) ℂ km)
      (vladimirov_psi_schwartz (n + 1) R hR x' -
       vladimirov_psi_schwartz (n + 1) R hR z -
       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  dsimp [schwartz_single_seminorm_ratio]
  split_ifs with h_eq
  · subst h_eq
    simp only [sub_self, vladimirov_deriv_psi_zero, map_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_iff, zero_pow, mul_zero, le_rfl]
    simp [hC]
  · have h_pos : 0 < ‖x' - z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h_eq))
    rw [div_le_iff₀ h_pos]

omit [Fintype ι] [DecidableEq ι] in
lemma seminorm_zero_le_of_pointwise_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin n → Fin 4 → ℂ) (k : ℕ) (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hM : ∀ p, ‖p‖ ^ k * ‖(vladimirov_psi_schwartz n R hR x' -
         vladimirov_psi_schwartz n R hR z -
         vladimirov_deriv_psi_schwartz n R hR z (x' - z)) p‖ ≤ M) :
    (SchwartzMap.seminorm ℝ k 0)
        (vladimirov_psi_schwartz n R hR x' -
         vladimirov_psi_schwartz n R hR z -
         vladimirov_deriv_psi_schwartz n R hR z (x' - z)) ≤ M := by
  refine SchwartzMap.seminorm_le_bound ℝ k 0 _ hM_nonneg ?_
  intro p
  simpa only [norm_iteratedFDeriv_zero] using hM p

omit [Fintype ι] [DecidableEq ι] in
lemma seminorm_succ_le_of_pointwise_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin n → Fin 4 → ℂ) (k m : ℕ) (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hM : ∀ p, ‖p‖ ^ k * ‖iteratedFDeriv ℝ (m + 1)
         (⇑(vladimirov_psi_schwartz n R hR x' -
            vladimirov_psi_schwartz n R hR z -
            vladimirov_deriv_psi_schwartz n R hR z (x' - z))) p‖ ≤ M) :
    (SchwartzMap.seminorm ℝ k (m + 1))
        (vladimirov_psi_schwartz n R hR x' -
         vladimirov_psi_schwartz n R hR z -
         vladimirov_deriv_psi_schwartz n R hR z (x' - z)) ≤ M := by
  refine SchwartzMap.seminorm_le_bound ℝ k (m + 1) _ hM_nonneg (fun p => hM p)

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_support_norm_lt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)) :
    ‖p‖ < 2 * R := by
  have h_supp := (vladimirovCutoffBump (n + 1) R hR).support_eq
  rw [h_supp, Metric.mem_ball, dist_zero_right] at hp
  exact hp

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_pi_bound (n : ℕ) (p : Fin (n + 1) → Fin 4 → ℝ) (k : Fin (n + 1)) (μ : Fin 4) :
    |p k μ| ≤ ‖p‖ := by
  have h1 : |p k μ| = ‖p k μ‖ := Real.norm_eq_abs (p k μ) ▸ rfl
  rw [h1]
  have h2 : ‖p k μ‖ ≤ ‖p k‖ := norm_le_pi_norm (p k) μ
  have h3 : ‖p k‖ ≤ ‖p‖ := norm_le_pi_norm p k
  exact h2.trans h3

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_pi_bound_c (n : ℕ) (z : Fin (n + 1) → Fin 4 → ℂ) (k : Fin (n + 1)) (μ : Fin 4) :
    ‖z k μ‖ ≤ ‖z‖ := by
  have h2 : ‖z k μ‖ ≤ ‖z k‖ := norm_le_pi_norm (z k) μ
  have h3 : ‖z k‖ ≤ ‖z‖ := norm_le_pi_norm z k
  exact h2.trans h3

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_term_bound (n : ℕ) (p : Fin (n + 1) → Fin 4 → ℝ) (z : Fin (n + 1) → Fin 4 → ℂ)
    (k : Fin (n + 1)) (μ : Fin 4) :
    ‖(p k μ : ℂ) * z k μ‖ ≤ ‖p‖ * ‖z‖ := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (vladimirov_pi_bound n p k μ) (vladimirov_pi_bound_c n z k μ)
    (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_inner_bound (n : ℕ) (p : Fin (n + 1) → Fin 4 → ℝ) (z : Fin (n + 1) → Fin 4 → ℂ)
    (k : Fin (n + 1)) :
    ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ ≤ 4 * (‖p‖ * ‖z‖) := by
  dsimp [minkowskiInnerC]
  have h0 := vladimirov_term_bound n p z k 0
  have h1 := vladimirov_term_bound n p z k 1
  have h2 := vladimirov_term_bound n p z k 2
  have h3 := vladimirov_term_bound n p z k 3
  have s1 : ‖(p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1 - (p k 2 : ℂ) * z k 2 - (p k 3 : ℂ) * z k 3‖
      ≤ ‖(p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1 - (p k 2 : ℂ) * z k 2‖ + ‖(p k 3 : ℂ) * z k 3‖ :=
    norm_sub_le _ _
  have s2 : ‖(p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1 - (p k 2 : ℂ) * z k 2‖
      ≤ ‖(p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1‖ + ‖(p k 2 : ℂ) * z k 2‖ :=
    norm_sub_le _ _
  have s3 : ‖(p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1‖
      ≤ ‖(p k 0 : ℂ) * z k 0‖ + ‖(p k 1 : ℂ) * z k 1‖ :=
    norm_sub_le _ _
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_z_clm_linear_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Fin (n + 1) → Fin 4 → ℝ,
      ‖vladimirov_phase_z_CLM (n + 1) p‖ ≤ M * ‖p‖ := by
  use 4 * ((n : ℝ) + 1)
  refine ⟨by positivity, ?_⟩
  intro p
  have h_bound : ∀ z : Fin (n + 1) → Fin 4 → ℂ,
      ‖(vladimirov_phase_z_CLM (n + 1) p) z‖ ≤ (4 * ((n : ℝ) + 1) * ‖p‖) * ‖z‖ := by
    intro z
    have h_eval : (vladimirov_phase_z_CLM (n + 1) p) z =
        - Complex.I * (∑ k : Fin (n + 1), minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) := rfl
    rw [h_eval, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have h_sum_le : ‖∑ k : Fin (n + 1), minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ ≤
        ∑ k : Fin (n + 1), ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ :=
      norm_sum_le _ _
    have h_each_le : ∑ k : Fin (n + 1), ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ ≤
        ∑ k : Fin (n + 1), 4 * (‖p‖ * ‖z‖) :=
      Finset.sum_le_sum (fun k _ => vladimirov_inner_bound n p z k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_each_le
    push_cast at h_each_le
    have h_comb : ‖∑ k : Fin (n + 1), minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ ≤
        ((n : ℝ) + 1) * (4 * (‖p‖ * ‖z‖)) :=
      h_sum_le.trans h_each_le
    calc ‖∑ k : Fin (n + 1), minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖
        ≤ ((n : ℝ) + 1) * (4 * (‖p‖ * ‖z‖)) := h_comb
      _ = (4 * ((n : ℝ) + 1) * ‖p‖) * ‖z‖ := by ring
  have h_pos : 0 ≤ 4 * ((n : ℝ) + 1) * ‖p‖ := by positivity
  exact ContinuousLinearMap.opNorm_le_bound (vladimirov_phase_z_CLM (n + 1) p) h_pos h_bound

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_z_clm_support_bound (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR),
      ‖vladimirov_phase_z_CLM (n + 1) p‖ ≤ B := by
  obtain ⟨M, hM_nonneg, hM⟩ := vladimirov_phase_z_clm_linear_bound n
  use M * (2 * R)
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hp_lt := vladimirov_support_norm_lt n R hR p hp
  have hp_le : ‖p‖ ≤ 2 * R := hp_lt.le
  have h_bound := hM p
  calc ‖vladimirov_phase_z_CLM (n + 1) p‖
      ≤ M * ‖p‖ := h_bound
    _ ≤ M * (2 * R) := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_z_clm_ball_bound (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖p‖ ≤ 2 * R →
      ‖vladimirov_phase_z_CLM (n + 1) p‖ ≤ B := by
  obtain ⟨M, hM_nonneg, hM⟩ := vladimirov_phase_z_clm_linear_bound n
  use M * (2 * R)
  refine ⟨by positivity, ?_⟩
  intro p hp
  have h_bound := hM p
  calc ‖vladimirov_phase_z_CLM (n + 1) p‖
      ≤ M * ‖p‖ := h_bound
    _ ≤ M * (2 * R) := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_dist_bound_exists (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x' : Fin (n + 1) → Fin 4 → ℂ), ‖x' - z‖ ≤ δ →
      ∀ p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR),
        ‖x' - z‖ ≤ (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1)⁻¹ := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_support_bound n R hR
  have hB_pos : 0 < B + 1 := by linarith
  use (B + 1)⁻¹
  refine ⟨inv_pos.mpr hB_pos, ?_⟩
  intro x' hx' p hp
  have h_le := hB p hp
  have h_add_le : ‖vladimirov_phase_z_CLM (n + 1) p‖ + 1 ≤ B + 1 := by linarith
  have h_pos_p : 0 < ‖vladimirov_phase_z_CLM (n + 1) p‖ + 1 := by
    linarith [norm_nonneg (vladimirov_phase_z_CLM (n + 1) p)]
  have h_inv_le : (B + 1)⁻¹ ≤ (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1)⁻¹ :=
    (inv_le_inv₀ hB_pos h_pos_p).mpr h_add_le
  exact hx'.trans h_inv_le

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_norm_exp_le (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  have h : w.re ≤ ‖w‖ := Complex.re_le_norm w
  exact Real.exp_le_exp.mpr h

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_bump_norm_le (n : ℕ) (R : ℝ) (hR : 0 < R) (p : Fin (n + 1) → Fin 4 → ℝ) :
    ‖((vladimirovCutoffBump (n + 1) R hR p : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h_nonneg : 0 ≤ (vladimirovCutoffBump (n + 1) R hR : (Fin (n + 1) → Fin 4 → ℝ) → ℝ) p :=
    (vladimirovCutoffBump (n + 1) R hR).nonneg
  have h_le : (vladimirovCutoffBump (n + 1) R hR : (Fin (n + 1) → Fin 4 → ℝ) → ℝ) p ≤ 1 :=
    (vladimirovCutoffBump (n + 1) R hR).le_one
  rw [abs_of_nonneg h_nonneg]
  exact h_le

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_bound_on_support (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)) :
    ‖vladimirov_kernel (n + 1) z p‖ ≤ Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) := by
  have h_eval : vladimirov_kernel (n + 1) z p =
      Complex.exp ((vladimirov_phase_CLM (n + 1) z) p) := rfl
  rw [h_eval]
  have h_exp := vladimirov_norm_exp_le ((vladimirov_phase_CLM (n + 1) z) p)
  have hp_lt := vladimirov_support_norm_lt n R hR p hp
  have hp_le : ‖p‖ ≤ 2 * R := hp_lt.le
  have h_clm := (vladimirov_phase_CLM (n + 1) z).le_opNorm p
  have h_le : ‖(vladimirov_phase_CLM (n + 1) z) p‖ ≤
      ‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R) := by
    calc ‖(vladimirov_phase_CLM (n + 1) z) p‖
        ≤ ‖vladimirov_phase_CLM (n + 1) z‖ * ‖p‖ := h_clm
      _ ≤ ‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R) := by gcongr
  have h_exp_le : Real.exp ‖(vladimirov_phase_CLM (n + 1) z) p‖ ≤
      Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) :=
    Real.exp_le_exp.mpr h_le
  exact h_exp.trans h_exp_le

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_bound_on_support (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)) :
    ‖vladimirov_psi (n + 1) R hR z p‖ ≤ Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) := by
  dsimp [vladimirov_psi]
  rw [norm_mul]
  have h_bump := vladimirov_bump_norm_le n R hR p
  have h_ker := vladimirov_kernel_bound_on_support n R hR z p hp
  calc ‖((vladimirovCutoffBump (n + 1) R hR p : ℝ) : ℂ)‖ * ‖vladimirov_kernel (n + 1) z p‖
      ≤ 1 * ‖vladimirov_kernel (n + 1) z p‖ := by gcongr
    _ = ‖vladimirov_kernel (n + 1) z p‖ := one_mul _
    _ ≤ Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) := h_ker

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_support_bound_exists (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR),
      ‖p‖ ^ k * ‖vladimirov_psi (n + 1) R hR z p‖ * ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 ≤ C := by
  obtain ⟨B, hB_nonneg, hB⟩ := vladimirov_phase_z_clm_support_bound n R hR
  let C := (2 * R) ^ k * Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) * B ^ 2
  use C
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hp_lt := vladimirov_support_norm_lt n R hR p hp
  have hp_le : ‖p‖ ≤ 2 * R := hp_lt.le
  have h_pk : ‖p‖ ^ k ≤ (2 * R) ^ k := by gcongr
  have h_psi := vladimirov_psi_bound_on_support n R hR z p hp
  have h_phase := hB p hp
  have h_phase2 : ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 ≤ B ^ 2 := by gcongr
  calc ‖p‖ ^ k * ‖vladimirov_psi (n + 1) R hR z p‖ * ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2
      ≤ (2 * R) ^ k * Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) * B ^ 2 := by gcongr

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_seminorm_zero_pointwise_bound (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k : ℕ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      ∀ p, ‖p‖ ^ k * ‖(vladimirov_psi_schwartz (n + 1) R hR x' -
                       vladimirov_psi_schwartz (n + 1) R hR z -
                       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) p‖ ≤
        C * ‖x' - z‖ ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := vladimirov_phase_dist_bound_exists n R hR z
  obtain ⟨C, hC_nonneg, hC⟩ := vladimirov_psi_taylor_support_bound_exists n R hR z k
  use C
  refine ⟨hC_nonneg, ?_⟩
  have h_ball : Metric.closedBall z δ ∈ 𝓝 z := Metric.closedBall_mem_nhds z hδ_pos
  have h_eq : Metric.closedBall z δ = {x' | ‖x' - z‖ ≤ δ} := by
    ext x'
    rw [Metric.mem_closedBall, dist_eq_norm]
    rfl
  have h_nhds : {x' | ‖x' - z‖ ≤ δ} ∈ 𝓝 z := by rwa [← h_eq]
  filter_upwards [h_nhds] with x' hx'
  intro p
  by_cases hp : p ∈ Function.support (vladimirovCutoffBump (n + 1) R hR)
  · have h_dist := hδ x' hx' p hp
    have h_point := vladimirov_psi_taylor_pointwise_bound_of_dist_le (n + 1) R hR z x' p h_dist
    have h_C_p := hC p hp
    calc ‖p‖ ^ k * ‖(vladimirov_psi_schwartz (n + 1) R hR x' -
                     vladimirov_psi_schwartz (n + 1) R hR z -
                     vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) p‖
        ≤ ‖p‖ ^ k * (‖vladimirov_psi (n + 1) R hR z p‖ *
                     ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 * ‖x' - z‖ ^ 2) := by
          gcongr
      _ = (‖p‖ ^ k * ‖vladimirov_psi (n + 1) R hR z p‖ *
           ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2) * ‖x' - z‖ ^ 2 := by ring
      _ ≤ C * ‖x' - z‖ ^ 2 := by
          gcongr
  · have h_zero := vladimirov_psi_taylor_zero_of_not_mem_support (n + 1) R hR z x' p hp
    rw [h_zero, norm_zero, mul_zero]
    positivity

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_quadratic_zero_deriv (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (SchwartzMap.seminorm ℝ k 0)
        (vladimirov_psi_schwartz (n + 1) R hR x' -
         vladimirov_psi_schwartz (n + 1) R hR z -
         vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ C * ‖x' - z‖ ^ 2 := by
  obtain ⟨C, hC_nonneg, hC⟩ := vladimirov_psi_taylor_seminorm_zero_pointwise_bound n R hR z k
  use C
  refine ⟨hC_nonneg, ?_⟩
  filter_upwards [hC] with x' hx'
  have h_bound_nonneg : 0 ≤ C * ‖x' - z‖ ^ 2 := mul_nonneg hC_nonneg (sq_nonneg _)
  exact seminorm_zero_le_of_pointwise_bound (n + 1) R hR z x' k
    (C * ‖x' - z‖ ^ 2) h_bound_nonneg hx'

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_eventually_zero_of_lt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (hp : 2 * R < ‖p‖) :
    (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
       vladimirov_psi_schwartz (n + 1) R hR z -
       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) =ᶠ[𝓝 p]
      (0 : (Fin (n + 1) → Fin 4 → ℝ) → ℂ) := by
  have h_open : IsOpen {q : Fin (n + 1) → Fin 4 → ℝ | 2 * R < ‖q‖} :=
    isOpen_lt continuous_const continuous_norm
  have h_mem : {q : Fin (n + 1) → Fin 4 → ℝ | 2 * R < ‖q‖} ∈ 𝓝 p :=
    h_open.mem_nhds hp
  filter_upwards [h_mem] with q hq
  have h_not : q ∉ Function.support (vladimirovCutoffBump (n + 1) R hR) := by
    rw [(vladimirovCutoffBump (n + 1) R hR).support_eq, Metric.mem_ball, dist_zero_right]
    exact not_lt.mpr (le_of_lt hq)
  exact vladimirov_psi_taylor_zero_of_not_mem_support (n + 1) R hR z x' q h_not

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_zero_of_lt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (hp : 2 * R < ‖p‖) :
    iteratedFDeriv ℝ (m + 1)
      (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
         vladimirov_psi_schwartz (n + 1) R hR z -
         vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p = 0 := by
  have h_eq := vladimirov_psi_taylor_succ_eventually_zero_of_lt n R hR z x' p hp
  have h_deriv := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h_eq (m + 1)).self_of_nhds
  rw [h_deriv, iteratedFDeriv_zero]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_funext (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) :
    ⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
       vladimirov_psi_schwartz (n + 1) R hR z -
       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) =
    fun p => vladimirov_psi (n + 1) R hR z p *
      (Complex.exp (vladimirov_phase_CLM (n + 1) (x' - z) p) - 1 -
       vladimirov_phase_CLM (n + 1) (x' - z) p) := by
  ext p
  exact vladimirov_psi_taylor_eval (n + 1) R hR z x' p

omit [Fintype ι] [DecidableEq ι] in
lemma norm_iteratedFDeriv_le_seminorm (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
    (SchwartzMap.seminorm ℝ 0 (m + 1))
      (vladimirov_psi_schwartz (n + 1) R hR x' -
       vladimirov_psi_schwartz (n + 1) R hR z -
       vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) := by
  have h := SchwartzMap.le_seminorm (𝕜 := ℝ) 0 (m + 1)
    (vladimirov_psi_schwartz (n + 1) R hR x' -
     vladimirov_psi_schwartz (n + 1) R hR z -
     vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) p
  simp only [pow_zero, one_mul] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_remainder_two_of_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : ℝ → E) (ϕ' ϕ'' : ℝ → E) (C2 : ℝ)
    (hϕ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' t) t)
    (hϕ'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ' (ϕ'' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ϕ'' t‖ ≤ C2) :
    ‖ϕ 1 - ϕ 0 - ϕ' 0‖ ≤ C2 := by
  have hC2 : 0 ≤ C2 := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, zero_le_one⟩)
  have hϕ'_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ϕ' (ϕ'' t) (Set.Icc 0 1) t :=
    fun t ht => (hϕ'' t ht).hasDerivWithinAt (s := Set.Icc 0 1)
  have hϕ'_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ϕ'' t‖ ≤ C2 :=
    fun t ht => hbound t (Set.Ico_subset_Icc_self ht)
  have h_mvt1 := norm_image_sub_le_of_norm_deriv_le_segment' hϕ'_diff hϕ'_bound
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => ϕ s - s • ϕ' 0) (ϕ' t - ϕ' 0) (Set.Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivWithinAt ϕ (ϕ' t) (Set.Icc 0 1) t := (hϕ' t ht).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s => s • ϕ' 0) (ϕ' 0) (Set.Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).hasDerivWithinAt (s := Set.Icc 0 1)).smul_const (ϕ' 0)
    exact h1.sub h2
  have hψ_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ϕ' t - ϕ' 0‖ ≤ C2 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have h_le := h_mvt1 t ht_icc
    rw [sub_zero] at h_le
    calc ‖ϕ' t - ϕ' 0‖ ≤ C2 * t := h_le
      _ ≤ C2 * 1 := by nlinarith [ht.2]
      _ = C2 := mul_one C2
  have h_mvt2 := norm_image_sub_le_of_norm_deriv_le_segment' hψ hψ_bound 1
    (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero, mul_one] at h_mvt2
  have h_reorder : ϕ 1 - ϕ 0 - ϕ' 0 = ϕ 1 - ϕ' 0 - ϕ 0 := by abel
  rw [h_reorder]
  exact h_mvt2

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_compact_pointwise_bound_eq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (M : ℝ) (_hM_nonneg : 0 ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (z - z))) p‖ ≤
      M * ‖z - z‖ ^ 2 := by
  have h1 : z - z = 0 := sub_self z
  rw [h1, vladimirov_deriv_psi_zero]
  have h2 : (vladimirov_psi_schwartz (n + 1) R hR z -
      vladimirov_psi_schwartz (n + 1) R hR z - 0) = 0 := by simp
  rw [h2]
  simp only [FunLike.coe_zero, Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_bound_sq (n : ℕ) (h : Fin (n + 1) → Fin 4 → ℂ)
    (p : Fin (n + 1) → Fin 4 → ℝ) :
    ‖vladimirov_phase_CLM (n + 1) h p‖ ^ 2 ≤ ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 * ‖h‖ ^ 2 := by
  have h_bound := vladimirov_phase_bound (n + 1) h p
  have h_sq : ‖vladimirov_phase_CLM (n + 1) h p‖ ^ 2 ≤
      (‖vladimirov_phase_z_CLM (n + 1) p‖ * ‖h‖) ^ 2 := by
    nlinarith [norm_nonneg (vladimirov_phase_CLM (n + 1) h p),
               norm_nonneg (vladimirov_phase_z_CLM (n + 1) p),
               norm_nonneg h]
  rwa [mul_pow] at h_sq

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_norm_le_ratio (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      (schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x') * ‖x' - z‖ ^ 2 := by
  have h_norm := norm_iteratedFDeriv_le_seminorm n R hR z x' p m
  have h_ratio := seminorm_le_single_ratio_mul_sq (n + 1) R hR z (0, m + 1) x'
  exact h_norm.trans h_ratio

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_compact_pointwise_bound_of_eq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (h_eq : x' = z) (M : ℝ)
    (hM : Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) *
      (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1) ^ 2 ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      M * ‖x' - z‖ ^ 2 := by
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 ≤ Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) *
      (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1) ^ 2 := by positivity
    exact h1.trans hM
  rw [h_eq]
  exact vladimirov_psi_taylor_succ_compact_pointwise_bound_eq n R hR z p m M hM_nonneg

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_compact_pointwise_bound_of_ne (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (_h_ne : x' ≠ z) (_hp : ‖p‖ ≤ 2 * R) (_hx' : x' ∈ Metric.closedBall z 1) (M : ℝ)
    (h_ratio_le : schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      M * ‖x' - z‖ ^ 2 := by
  have h_bound := vladimirov_psi_taylor_succ_norm_le_ratio n R hR z x' p m
  have h_mul : (schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' * ‖x' - z‖ ^ 2) ≤
      M * ‖x' - z‖ ^ 2 := by gcongr
  exact h_bound.trans h_mul

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_deriv_eq (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ) :
    iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p =
    iteratedFDeriv ℝ (m + 1)
       (fun q => vladimirov_psi (n + 1) R hR z q *
         (Complex.exp (vladimirov_phase_CLM (n + 1) (x' - z) q) - 1 -
          vladimirov_phase_CLM (n + 1) (x' - z) q)) p := by
  have h_ext := vladimirov_psi_taylor_funext n R hR z x'
  rw [h_ext]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_compact_pointwise_bound_of_ratio_le (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (hp : ‖p‖ ≤ 2 * R) (hx' : x' ∈ Metric.closedBall z 1) (M : ℝ)
    (hM : Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) *
      (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1) ^ 2 ≤ M)
    (h_ratio_le : schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      M * ‖x' - z‖ ^ 2 := by
  by_cases h_eq : x' = z
  · exact vladimirov_psi_taylor_succ_compact_pointwise_bound_of_eq n R hR z x' p m h_eq M hM
  · exact vladimirov_psi_taylor_succ_compact_pointwise_bound_of_ne n R hR z x' p m
      h_eq hp hx' M h_ratio_le

omit [Fintype ι] [DecidableEq ι] in
lemma sq_norm_sub_pos_of_ne {E : Type*} [NormedAddCommGroup E] {x' z : E} (h : x' ≠ z) :
    0 < ‖x' - z‖ ^ 2 :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))

omit [Fintype ι] [DecidableEq ι] in
lemma norm_le_mul_sq_iff_div_le {E : Type*} [NormedAddCommGroup E] {x' z : E} (h : x' ≠ z)
    (a M : ℝ) :
    a ≤ M * ‖x' - z‖ ^ 2 ↔ a / ‖x' - z‖ ^ 2 ≤ M := by
  have h_pos := sq_norm_sub_pos_of_ne h
  rw [div_le_iff₀ h_pos]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_pointwise_ratio_le_seminorm_ratio (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (h_ne : x' ≠ z) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ / ‖x' - z‖ ^ 2 ≤
      schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' := by
  have h_pos := sq_norm_sub_pos_of_ne h_ne
  rw [div_le_iff₀ h_pos]
  exact vladimirov_psi_taylor_succ_norm_le_ratio n R hR z x' p m

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_deriv_norm_le_of_ratio (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (h_ne : x' ≠ z) (M : ℝ)
    (h_ratio : schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      M * ‖x' - z‖ ^ 2 := by
  have h_norm := norm_le_mul_sq_iff_div_le h_ne
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ M
  rw [h_norm]
  have h_le := vladimirov_psi_taylor_succ_pointwise_ratio_le_seminorm_ratio n R hR z x' p m h_ne
  exact h_le.trans h_ratio

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_taylor_succ_compact_pointwise_bound_closed (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z x' : Fin (n + 1) → Fin 4 → ℂ) (p : Fin (n + 1) → Fin 4 → ℝ) (m : ℕ)
    (_hp : ‖p‖ ≤ 2 * R) (_hx' : x' ∈ Metric.closedBall z 1) (M : ℝ)
    (hM : Real.exp (‖vladimirov_phase_CLM (n + 1) z‖ * (2 * R)) *
      (‖vladimirov_phase_z_CLM (n + 1) p‖ + 1) ^ 2 ≤ M)
    (h_ratio : schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M) :
    ‖iteratedFDeriv ℝ (m + 1)
       (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
          vladimirov_psi_schwartz (n + 1) R hR z -
          vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
      M * ‖x' - z‖ ^ 2 := by
  by_cases h_eq : x' = z
  · exact vladimirov_psi_taylor_succ_compact_pointwise_bound_of_eq n R hR z x' p m h_eq M hM
  · exact vladimirov_psi_taylor_succ_deriv_norm_le_of_ratio n R hR z x' p m h_eq M h_ratio

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_sq_factor (n : ℕ) (z x' : Fin (n + 1) → Fin 4 → ℂ)
    (p : Fin (n + 1) → Fin 4 → ℝ) :
    ‖vladimirov_phase_CLM (n + 1) (x' - z) p‖ ^ 2 ≤
      ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 * ‖x' - z‖ ^ 2 :=
  vladimirov_phase_bound_sq n (x' - z) p

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_taylor_kernel_norm_le (n : ℕ) (z x' : Fin (n + 1) → Fin 4 → ℂ)
    (p : Fin (n + 1) → Fin 4 → ℝ)
    (hu : ‖vladimirov_phase_CLM (n + 1) (x' - z) p‖ ≤ 1) :
    ‖Complex.exp (vladimirov_phase_CLM (n + 1) (x' - z) p) - 1 -
      vladimirov_phase_CLM (n + 1) (x' - z) p‖ ≤
      ‖vladimirov_phase_z_CLM (n + 1) p‖ ^ 2 * ‖x' - z‖ ^ 2 := by
  have h_exp := exp_sub_one_sub_id_bound (vladimirov_phase_CLM (n + 1) (x' - z) p) hu
  have h_sq := vladimirov_phase_sq_factor n z x' p
  exact h_exp.trans h_sq

lemma norm_iteratedFDeriv_comp_clm_le {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →L[ℝ] E) (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : G) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf x (WithTop.coe_le_coe.mpr le_top)]
  have h_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f (L x)) (fun _ : Fin j => L)
  have h_prod : ∏ _i : Fin j, ‖L‖ = ‖L‖ ^ j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rwa [h_prod] at h_le

noncomputable def taylor_kernel_1d (w : ℂ) : ℂ := Complex.exp w - 1 - w

lemma taylor_kernel_1d_contDiff : ContDiff ℝ (⊤ : ℕ∞) taylor_kernel_1d := by
  have h_exp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
  have h_id : ContDiff ℝ (⊤ : ℕ∞) (id : ℂ → ℂ) := contDiff_id
  exact (h_exp.sub contDiff_const).sub h_id

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_eq_comp (n : ℕ) (h : Fin (n + 1) → Fin 4 → ℂ) :
    (fun q : Fin (n + 1) → Fin 4 → ℝ =>
      Complex.exp ((vladimirov_phase_CLM (n + 1) h) q) - 1 - (vladimirov_phase_CLM (n + 1) h) q) =
    taylor_kernel_1d ∘ (vladimirov_phase_CLM (n + 1) h) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma taylor_kernel_contDiff (n : ℕ) (h : Fin (n + 1) → Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin (n + 1) → Fin 4 → ℝ =>
      Complex.exp ((vladimirov_phase_CLM (n + 1) h) q) - 1 -
        (vladimirov_phase_CLM (n + 1) h) q) := by
  rw [taylor_kernel_eq_comp]
  exact taylor_kernel_1d_contDiff.comp (vladimirov_phase_CLM (n + 1) h).contDiff

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_clm_norm_le (n : ℕ) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ h, ‖vladimirov_phase_CLM (n + 1) h‖ ≤ C_L * ‖h‖ := by
  obtain ⟨C_L, hC_L_nonneg, hC_L⟩ := vladimirov_phase_z_clm_ball_bound n 1 zero_lt_one
  use C_L
  refine ⟨hC_L_nonneg, ?_⟩
  intro h
  have h_bound_nonneg : 0 ≤ C_L * ‖h‖ := mul_nonneg hC_L_nonneg (norm_nonneg h)
  refine ContinuousLinearMap.opNorm_le_bound _ h_bound_nonneg fun p => ?_
  by_cases hp : p = 0
  · subst hp
    simp only [map_zero, norm_zero, mul_zero]
    exact le_rfl
  · have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let p_unit := ‖p‖⁻¹ • p
    have hp_unit_norm : ‖p_unit‖ = 1 := by
      dsimp [p_unit]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hp_norm_pos)]
    have hp_unit_le : ‖p_unit‖ ≤ 2 * 1 := by
      rw [hp_unit_norm]
      linarith
    have h_unit_bound := hC_L p_unit hp_unit_le
    have h_phase := vladimirov_phase_bound (n + 1) h p_unit
    have h_p_eq : p = ‖p‖ • p_unit := by
      dsimp [p_unit]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hp_norm_pos), one_smul]
    conv_lhs => rw [h_p_eq]
    rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, norm_norm]
    calc ‖p‖ * ‖vladimirov_phase_CLM (n + 1) h p_unit‖
        ≤ ‖p‖ * (‖vladimirov_phase_z_CLM (n + 1) p_unit‖ * ‖h‖) := by gcongr
      _ ≤ ‖p‖ * (C_L * ‖h‖) := by gcongr
      _ = (C_L * ‖h‖) * ‖p‖ := by ring

lemma taylor_kernel_1d_fderiv_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖fderiv ℝ taylor_kernel_1d w‖ ≤ 2 * ‖w‖ := by
  have h_diff : DifferentiableAt ℂ taylor_kernel_1d w := by
    have h1 : DifferentiableAt ℂ Complex.exp w := Complex.differentiable_exp.differentiableAt
    have h2 : DifferentiableAt ℂ (fun _ => (1 : ℂ)) w := differentiableAt_const _
    have h3 : DifferentiableAt ℂ id w := differentiableAt_id
    exact (h1.sub h2).sub h3
  rw [h_diff.fderiv_restrictScalars (𝕜 := ℝ)]
  rw [ContinuousLinearMap.norm_restrictScalars]
  rw [← norm_deriv_eq_norm_fderiv]
  have h_deriv : deriv taylor_kernel_1d w = Complex.exp w - 1 := by
    have h1 : HasDerivAt Complex.exp (Complex.exp w) w := Complex.hasDerivAt_exp w
    have h2 : HasDerivAt (fun _ => (1 : ℂ)) 0 w := hasDerivAt_const w 1
    have h3 : HasDerivAt id 1 w := hasDerivAt_id w
    have h_total := (h1.sub h2).sub h3
    simp only [sub_zero] at h_total
    exact h_total.deriv
  rw [h_deriv]
  exact Complex.norm_exp_sub_one_le hw

lemma taylor_kernel_1d_deriv_locally_bounded (j : ℕ) :
    ∃ K > 0, ∀ᶠ w in 𝓝 0, ‖iteratedFDeriv ℝ j taylor_kernel_1d w‖ ≤ K := by
  have h_cont : Continuous (iteratedFDeriv ℝ j taylor_kernel_1d) :=
    taylor_kernel_1d_contDiff.continuous_iteratedFDeriv (mod_cast le_top)
  have h_norm_cont : ContinuousAt (fun w ↦ ‖iteratedFDeriv ℝ j taylor_kernel_1d w‖) 0 :=
    h_cont.norm.continuousAt
  let K := ‖iteratedFDeriv ℝ j taylor_kernel_1d 0‖ + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, ?_⟩
  have h_lt : ‖iteratedFDeriv ℝ j taylor_kernel_1d 0‖ < K := lt_add_one _
  exact (h_norm_cont.eventually (gt_mem_nhds h_lt)).mono fun w hw ↦ le_of_lt hw

omit [Fintype ι] [DecidableEq ι] in
lemma schwartz_single_seminorm_ratio_bounded_of_pointwise_bound
    (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (m : ℕ)
    (M : ℝ) (hM_nonneg : 0 ≤ M)
    (h_pointwise : ∀ᶠ x' in 𝓝 z, ∀ p, ‖p‖ ≤ 2 * R →
      ‖iteratedFDeriv ℝ (m + 1)
         (⇑(vladimirov_psi_schwartz (n + 1) R hR x' -
            vladimirov_psi_schwartz (n + 1) R hR z -
            vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z))) p‖ ≤
        M * ‖x' - z‖ ^ 2) :
    ∀ᶠ x' in 𝓝 z,
      schwartz_single_seminorm_ratio (n + 1) R hR z (0, m + 1) x' ≤ M := by
  filter_upwards [h_pointwise] with x' hx'
  by_cases h_eq : x' = z
  · subst h_eq
    rw [schwartz_single_seminorm_ratio, ite_eq_left rfl]
    exact hM_nonneg
  · rw [schwartz_single_seminorm_ratio_le_iff _ _ _ _ _ _ _ hM_nonneg]
    change (SchwartzMap.seminorm ℝ 0 (m + 1))
        (vladimirov_psi_schwartz (n + 1) R hR x' -
         vladimirov_psi_schwartz (n + 1) R hR z -
         vladimirov_deriv_psi_schwartz (n + 1) R hR z (x' - z)) ≤ M * ‖x' - z‖ ^ 2
    have h_bound_nonneg : 0 ≤ M * ‖x' - z‖ ^ 2 := mul_nonneg hM_nonneg (sq_nonneg _)
    refine seminorm_succ_le_of_pointwise_bound (n + 1) R hR z x' 0 m
      (M * ‖x' - z‖ ^ 2) h_bound_nonneg ?_
    intro p
    simp only [pow_zero, one_mul]
    by_cases hp : ‖p‖ ≤ 2 * R
    · exact hx' p hp
    · have hp_lt : 2 * R < ‖p‖ := not_le.mp hp
      have hz := vladimirov_psi_taylor_succ_zero_of_lt n R hR z x' p m hp_lt
      rw [hz, norm_zero]
      exact h_bound_nonneg

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_deriv_norm_le_seminorm (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin (n + 1) → Fin 4 → ℂ) (i : ℕ) (p : Fin (n + 1) → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ i (vladimirov_psi (n + 1) R hR z) p‖ ≤
      SchwartzMap.seminorm ℝ 0 i (vladimirov_psi_schwartz (n + 1) R hR z) := by
  have h := SchwartzMap.le_seminorm (𝕜 := ℝ) 0 i (vladimirov_psi_schwartz (n + 1) R hR z) p
  simp only [pow_zero, one_mul] at h
  exact h


end QFT
