import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Math.SCV.DistributionEOW.SmoothTest

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff
namespace Distribution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
variable (Ω : Opens E)
variable {n : ℕ} (V_plus : Set (Fin n → ℝ)) (Ω_n : Opens (Fin n → ℝ))
open Finset

lemma fourier_laplace_total_deriv_eq
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (z h : Fin n → ℂ) :
    FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z h =
    applySmoothComplex Ω_n T hT
      (fun x => ∑ k, h k * deriv_k_term z k x)
      (Complex.reCLM.contDiff.comp
        (ContDiff.sum (fun k _ => contDiff_const.mul (deriv_k_term_smooth z k))))
      (Complex.imCLM.contDiff.comp
        (ContDiff.sum (fun k _ => contDiff_const.mul (deriv_k_term_smooth z k))))
      V hV χ hχ_one := by
  rw [FourierLaplaceTotalDeriv_apply]
  have h_term : (fun k => h k * FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z) =
      fun k => applySmoothComplex Ω_n T hT (fun x => h k * deriv_k_term z k x)
        (Complex.reCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
        (Complex.imCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
        V hV χ hχ_one := by
    ext k
    exact fourier_laplace_deriv_term Ω_n T hT V hV χ hχ_one z k (h k)
  rw [h_term]
  exact (applySmoothComplex_sum Ω_n Finset.univ T hT
    (fun k x => h k * deriv_k_term z k x)
    (fun k => Complex.reCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
    (fun k => Complex.imCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
    _ _ V hV χ hχ_one).symm

lemma fourier_laplace_diff_rem
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (z h : Fin n → ℂ) :
    FourierLaplaceTransform Ω_n T hT V hV χ hχ_one (z + h) -
    FourierLaplaceTransform Ω_n T hT V hV χ hχ_one z -
    FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z h =
    applySmoothComplex Ω_n T hT (expTaylorRem z h)
      (expTaylorRem_re_smooth z h) (expTaylorRem_im_smooth z h) V hV χ hχ_one := by
  dsimp [FourierLaplaceTransform]
  rw [fourier_laplace_total_deriv_eq]
  have h_re3 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (∑ k, h k * deriv_k_term z k x).re) :=
    Complex.reCLM.contDiff.comp
      (ContDiff.sum (fun k _ => (contDiff_const (c := h k)).mul (deriv_k_term_smooth z k)))
  have h_im3 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (∑ k, h k * deriv_k_term z k x).im) :=
    Complex.imCLM.contDiff.comp
      (ContDiff.sum (fun k _ => (contDiff_const (c := h k)).mul (deriv_k_term_smooth z k)))
  have h_sub := applySmoothComplex_sub_sub Ω_n T hT V hV χ hχ_one
    (fun x => Complex.exp (-Complex.I * (∑ i, ((z + h) i) * (x i : ℂ))))
    (fun x => Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))
    (fun x => ∑ k, h k * deriv_k_term z k x)
    (exp_izx_re_smooth (z + h)) (exp_izx_im_smooth (z + h))
    (exp_izx_re_smooth z) (exp_izx_im_smooth z)
    h_re3 h_im3
  refine h_sub.symm.trans ?_
  exact applySmoothComplex_congr Ω_n T hT _ _ _ _
    (expTaylorRem_re_smooth z h) (expTaylorRem_im_smooth z h) (fun _ => rfl) V hV χ hχ_one

lemma bound_mul_le (C : ℝ≥0) (c : ℝ) (hc : 0 ≤ c) (h : Fin n → ℂ) (B : ℝ)
    (hB : B ≤ (c / (2 * (C : ℝ) + 1)) * ‖h‖) :
    (2 * (C : ℝ)) * B ≤ c * ‖h‖ := by
  have h_pos : 0 < 2 * (C : ℝ) + 1 := by positivity
  have h_nonneg : 0 ≤ 2 * (C : ℝ) := by positivity
  have h_norm : 0 ≤ ‖h‖ := norm_nonneg h
  have h_frac : (2 * (C : ℝ)) * (c / (2 * (C : ℝ) + 1)) ≤ c := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ h_pos]
    nlinarith
  calc (2 * (C : ℝ)) * B
    _ ≤ (2 * (C : ℝ)) * ((c / (2 * (C : ℝ) + 1)) * ‖h‖) :=
      mul_le_mul_of_nonneg_left hB h_nonneg
    _ = ((2 * (C : ℝ)) * (c / (2 * (C : ℝ) + 1))) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ :=
      mul_le_mul_of_nonneg_right h_frac h_norm

lemma expTaylorRem_bound_exists_of_single
    (Ω_n : Opens (Fin n → ℝ))
    (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ)
    (h_single : ∀ (i : ℕ) (c : ℝ), 0 < c → ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      ∀ x ∈ (⟨tsupport χ, χ.hasCompactSupport'⟩ : Compacts (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y) x‖ ≤ c * ‖h‖)
    (s : Finset ℕ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∀ c > 0, ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (expTaylorRem z h y).re) x‖ ≤ c * ‖h‖) ∧
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (expTaylorRem z h y).im) x‖ ≤ c * ‖h‖) := by
  intro K c hc
  rw [Filter.eventually_and]
  constructor
  · rw [Filter.eventually_all_finset]
    intro i _hi
    have h_ev := h_single i c hc
    filter_upwards [h_ev] with h hh x hx
    have h_re := norm_re_iteratedFDeriv_le i
      (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y)
      (chi_mul_rem_smooth Ω_n χ z h) x
    have h_eval : (fun y => ((χ.toFun y : ℂ) * expTaylorRem z h y).re) =
        fun y => χ.toFun y * (expTaylorRem z h y).re := by
      ext y
      simp [Complex.mul_re]
    rw [h_eval] at h_re
    exact h_re.trans (hh x hx)
  · rw [Filter.eventually_all_finset]
    intro i _hi
    have h_ev := h_single i c hc
    filter_upwards [h_ev] with h hh x hx
    have h_im := norm_im_iteratedFDeriv_le i
      (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y)
      (chi_mul_rem_smooth Ω_n χ z h) x
    have h_eval : (fun y => ((χ.toFun y : ℂ) * expTaylorRem z h y).im) =
        fun y => χ.toFun y * (expTaylorRem z h y).im := by
      ext y
      simp [Complex.mul_im]
    rw [h_eval] at h_im
    exact h_im.trans (hh x hx)

lemma norm_expTaylorRem_le (z h : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖expTaylorRem z h x‖ ≤
      ‖Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))‖ *
        (‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ^ 2 *
          Real.exp ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖) := by
  rw [expTaylorRem_factor]
  rw [norm_mul]
  gcongr
  exact exp_two_rem _

lemma norm_sum_h_x_le (h : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ≤ ∑ i, ‖h i‖ * |x i| := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_sum_h_x_le_pi (h : Fin n → ℂ) (x : Fin n → ℝ) :
    (∑ i, ‖h i‖ * |x i|) ≤ (n : ℝ) * ‖h‖ * ‖x‖ := by
  have h1 : ∀ i, ‖h i‖ ≤ ‖h‖ := fun i => norm_le_pi_norm h i
  have h2 : ∀ i, |x i| ≤ ‖x‖ := fun i => norm_le_pi_norm x i
  have h3 : ∀ i, ‖h i‖ * |x i| ≤ ‖h‖ * ‖x‖ := by
    intro i
    exact mul_le_mul (h1 i) (h2 i) (abs_nonneg _) (norm_nonneg _)
  calc ∑ i, ‖h i‖ * |x i|
    _ ≤ ∑ i : Fin n, ‖h‖ * ‖x‖ := Finset.sum_le_sum (fun i _ => h3 i)
    _ = (n : ℝ) * (‖h‖ * ‖x‖) := by simp
    _ = (n : ℝ) * ‖h‖ * ‖x‖ := by ring

lemma norm_exp_izx_le (z : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))‖ ≤
      Real.exp ((n : ℝ) * ‖z‖ * ‖x‖) := by
  rw [Complex.norm_exp]
  have h_re : (-Complex.I * (∑ i, z i * (x i : ℂ))).re = ∑ i, (z i).im * x i := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul]
    have h_im : (∑ i, z i * (x i : ℂ)).im = ∑ i, ((z i * (x i : ℂ)).im) :=
      map_sum Complex.imCLM _ _
    rw [zero_sub, neg_neg, h_im]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [h_re]
  apply Real.exp_le_exp_of_le
  calc ∑ i, (z i).im * x i
    _ ≤ ∑ i, |(z i).im * x i| := Finset.sum_le_sum (fun i _ => le_abs_self _)
    _ = ∑ i, |(z i).im| * |x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, ‖z i‖ * |x i| := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (z i)) (abs_nonneg _)
    _ ≤ (n : ℝ) * ‖z‖ * ‖x‖ := by
      have h1 : ∀ i, ‖z i‖ ≤ ‖z‖ := fun i => norm_le_pi_norm z i
      have h2 : ∀ i, |x i| ≤ ‖x‖ := fun i => norm_le_pi_norm x i
      have h3 : ∀ i, ‖z i‖ * |x i| ≤ ‖z‖ * ‖x‖ := by
        intro i
        exact mul_le_mul (h1 i) (h2 i) (abs_nonneg _) (norm_nonneg _)
      calc ∑ i, ‖z i‖ * |x i|
        _ ≤ ∑ i : Fin n, ‖z‖ * ‖x‖ := Finset.sum_le_sum (fun i _ => h3 i)
        _ = (n : ℝ) * (‖z‖ * ‖x‖) := by simp
        _ = (n : ℝ) * ‖z‖ * ‖x‖ := by ring

lemma exists_norm_le_of_compact (K : Compacts (Fin n → ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  rcases K.isCompact'.isBounded.subset_ball 0 with ⟨M, hM⟩
  refine ⟨max 0 M, le_max_left 0 M, ?_⟩
  intro x hx
  have h := hM hx
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h.le.trans (le_max_right 0 M)

lemma exists_norm_iteratedFDeriv_bound (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (j : ℕ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y => (χ.toFun y : ℂ)) x‖ ≤ M := by
  intro K
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (χ.toFun y : ℂ)) := by
    have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) χ.toFun := χ.contDiff' (n := ⊤)
    exact (ContinuousLinearMap.contDiff Complex.ofRealCLM).comp h1
  have hj : (j : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h_cont : Continuous (fun x => ‖iteratedFDeriv ℝ j (fun y => (χ.toFun y : ℂ)) x‖) :=
    (hχ.continuous_iteratedFDeriv hj).norm
  rcases K.isCompact'.bddAbove_image h_cont.continuousOn with ⟨M, hM⟩
  refine ⟨max 0 M, le_max_left 0 M, ?_⟩
  intro x hx
  have h := hM (mem_image_of_mem _ hx)
  exact h.trans (le_max_right 0 M)

lemma expTaylorRem_zero_bound_exists
    (Ω_n : Opens (Fin n → ℝ))
    (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∀ c > 0, ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖(χ.toFun x : ℂ) * expTaylorRem z h x‖ ≤ c * ‖h‖ := by
  intro K c hc
  rcases exists_norm_le_of_compact K with ⟨MK, hMK, hxMK⟩
  rcases exists_norm_iteratedFDeriv_bound Ω_n χ 0 with ⟨Mχ, hMχ, hxMχ⟩
  simp only [norm_iteratedFDeriv_zero] at hxMχ
  let Ez := Real.exp ((n : ℝ) * ‖z‖ * MK)
  have hEz_pos : 0 < Ez := Real.exp_pos _
  let Eh1 := Real.exp ((n : ℝ) * 1 * MK)
  let C := Mχ * Ez * ((n : ℝ) * MK)^2 * Eh1
  have hC_nonneg : 0 ≤ C := by positivity
  let δ := min (1 : ℝ) (c / (C + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc (by linarith))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, ?_⟩
  intro h hh x hx
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (le_of_lt hh).trans (min_le_left 1 _)
  have hhC : ‖h‖ ≤ c / (C + 1) := (le_of_lt hh).trans (min_le_right 1 _)
  have hx_le : ‖x‖ ≤ MK := hxMK x hx
  have h_exp_z : ‖Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))‖ ≤ Ez := by
    have h1 := norm_exp_izx_le z x
    have h2 : (n : ℝ) * ‖z‖ * ‖x‖ ≤ (n : ℝ) * ‖z‖ * MK := by
      gcongr
    exact h1.trans (Real.exp_le_exp_of_le h2)
  have hu_le : ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ≤ (n : ℝ) * ‖h‖ * MK := by
    have h1 := norm_sum_h_x_le h x
    have h2 := norm_sum_h_x_le_pi h x
    have h3 : (n : ℝ) * ‖h‖ * ‖x‖ ≤ (n : ℝ) * ‖h‖ * MK := by
      gcongr
    exact (h1.trans h2).trans h3
  have hu_le1 : ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ≤ (n : ℝ) * 1 * MK := by
    calc ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖
      _ ≤ (n : ℝ) * ‖h‖ * MK := hu_le
      _ ≤ (n : ℝ) * 1 * MK := by gcongr
  have h_exp_u : Real.exp ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ≤ Eh1 :=
    Real.exp_le_exp_of_le hu_le1
  have h_rem := norm_expTaylorRem_le z h x
  have h_u2 : ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ^ 2 ≤ ((n : ℝ) * MK)^2 * ‖h‖^2 := by
    have h_nonneg : 0 ≤ ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ := norm_nonneg _
    have h_ring : ((n : ℝ) * ‖h‖ * MK)^2 = ((n : ℝ) * MK)^2 * ‖h‖^2 := by ring
    rw [← h_ring]
    nlinarith
  have h_rem_bound : ‖expTaylorRem z h x‖ ≤ Ez * (((n : ℝ) * MK)^2 * Eh1) * ‖h‖^2 := by
    calc ‖expTaylorRem z h x‖
      _ ≤ ‖Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))‖ *
            (‖-Complex.I * (∑ i, h i * (x i : ℂ))‖ ^ 2 *
              Real.exp ‖-Complex.I * (∑ i, h i * (x i : ℂ))‖) := h_rem
      _ ≤ Ez * (((n : ℝ) * MK)^2 * ‖h‖^2 * Eh1) := by
        apply mul_le_mul h_exp_z _ (by positivity) (by positivity)
        apply mul_le_mul h_u2 h_exp_u (by positivity) (by positivity)
      _ = Ez * (((n : ℝ) * MK)^2 * Eh1) * ‖h‖^2 := by ring
  calc ‖(χ.toFun x : ℂ) * expTaylorRem z h x‖
    _ = ‖(χ.toFun x : ℂ)‖ * ‖expTaylorRem z h x‖ := norm_mul _ _
    _ ≤ Mχ * (Ez * (((n : ℝ) * MK)^2 * Eh1) * ‖h‖^2) :=
      mul_le_mul (hxMχ x hx) h_rem_bound (norm_nonneg _) hMχ
    _ = C * ‖h‖^2 := by
      dsimp [C]
      ring
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C * (c / (C + 1))) * ‖h‖ := by
      gcongr
    _ ≤ c * ‖h‖ := by
      have h_frac : C * (c / (C + 1)) ≤ c := by
        rw [mul_div_assoc']
        have h_pos : 0 < C + 1 := by positivity
        rw [div_le_iff₀ h_pos]
        nlinarith
      exact mul_le_mul_of_nonneg_right h_frac (norm_nonneg _)

lemma expTaylorRem_single_zero_bound_exists
    (Ω_n : Opens (Fin n → ℝ))
    (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∀ c > 0, ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ 0 (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y) x‖ ≤ c * ‖h‖ := by
  intro K c hc
  have h := expTaylorRem_zero_bound_exists Ω_n χ z c hc
  filter_upwards [h] with w hw x hx
  rw [norm_iteratedFDeriv_zero]
  exact hw x hx

noncomputable def g_rem (w : ℂ) : ℂ := Complex.exp w - 1 - w

lemma g_rem_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) g_rem := by
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w => Complex.exp w - 1 - w)
  exact ContDiff.sub (ContDiff.sub contDiff_id.cexp contDiff_const) contDiff_id

noncomputable def L_h (h : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  -Complex.I • (∑ i, (h i) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)))

lemma L_h_apply (h : Fin n → ℂ) (x : Fin n → ℝ) :
    L_h h x = -Complex.I * (∑ i, h i * (x i : ℂ)) := by
  dsimp [L_h]
  simp only [smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

lemma opNorm_L_h_le (h : Fin n → ℂ) :
    ‖L_h h‖ ≤ (n : ℝ) * ‖h‖ := by
  have h_nonneg : 0 ≤ (n : ℝ) * ‖h‖ := by positivity
  refine opNorm_le_bound _ h_nonneg ?_
  intro x
  rw [L_h_apply]
  have h1 := norm_sum_h_x_le h x
  have h2 := norm_sum_h_x_le_pi h x
  exact h1.trans h2

lemma norm_L_h_apply_le (h : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖L_h h x‖ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := by
  rw [L_h_apply]
  have h1 := norm_sum_h_x_le h x
  have h2 := norm_sum_h_x_le_pi h x
  exact h1.trans h2

lemma norm_iteratedFDeriv_comp_L_h_le (h : Fin n → ℂ) (k : ℕ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (g_rem ∘ L_h h) x‖ ≤
      ‖iteratedFDeriv ℝ k g_rem (L_h h x)‖ * ‖L_h h‖ ^ k := by
  have hk : (k : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (L_h h) g_rem_smooth x hk]
  have h_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k g_rem (L_h h x)) (fun _ => L_h h)
  refine h_le.trans ?_
  have h_prod : (∏ _i : Fin k, ‖L_h h‖) = ‖L_h h‖ ^ k := by
    simp
  rw [h_prod]

lemma hasFDerivAt_g_rem_zero : HasFDerivAt g_rem (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  let δ := min (1 : ℝ) (c / (Real.exp 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  intro w hw
  rw [dist_zero_right] at hw
  have hw1 : ‖w‖ ≤ 1 := (le_of_lt hw).trans (min_le_left 1 _)
  have hwc : ‖w‖ ≤ c / (Real.exp 1) := (le_of_lt hw).trans (min_le_right 1 _)
  dsimp [g_rem]
  simp only [zero_add, Complex.exp_zero, sub_self, sub_zero, zero_apply]
  have h_rem := exp_two_rem w
  have h_exp : Real.exp ‖w‖ ≤ Real.exp 1 := Real.exp_le_exp_of_le hw1
  calc ‖Complex.exp w - 1 - w‖
    _ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := h_rem
    _ ≤ (‖w‖ * (c / Real.exp 1)) * Real.exp 1 := by
      have h_w2 : ‖w‖ ^ 2 ≤ ‖w‖ * (c / Real.exp 1) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hwc (norm_nonneg _)
      exact mul_le_mul h_w2 h_exp (Real.exp_pos _).le (by positivity)
    _ = ‖w‖ * ((c / Real.exp 1) * Real.exp 1) := by ring
    _ = ‖w‖ * c := by
      have h_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      rw [div_mul_cancel₀ _ h_ne]
    _ = c * ‖w‖ := mul_comm _ _

lemma fderiv_g_rem_zero : fderiv ℝ g_rem 0 = 0 :=
  hasFDerivAt_g_rem_zero.fderiv

lemma norm_iteratedFDeriv_one_g_rem_le (R : ℝ) (hR : 0 ≤ R) (C2 : ℝ)
    (hC2 : ∀ w : ℂ, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ 2 g_rem w‖ ≤ C2) :
    ∀ w : ℂ, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ 1 g_rem w‖ ≤ C2 * ‖w‖ := by
  intro w hw
  have hle : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h_contdiff : ContDiff ℝ 1 (fderiv ℝ g_rem) :=
    ContDiff.fderiv_right (m := 1) g_rem_smooth hle
  have h_diff : ∀ y ∈ Metric.closedBall (0 : ℂ) R,
      DifferentiableAt ℝ (fderiv ℝ g_rem) y := by
    intro y _
    exact (h_contdiff.differentiable one_ne_zero).differentiableAt
  have h_bound : ∀ y ∈ Metric.closedBall (0 : ℂ) R,
      ‖fderiv ℝ (fderiv ℝ g_rem) y‖ ≤ C2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : ‖fderiv ℝ (fderiv ℝ g_rem) y‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ g_rem) y‖ := by
      rw [norm_iteratedFDeriv_one]
    have h2 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ g_rem) y‖ = ‖iteratedFDeriv ℝ 2 g_rem y‖ := by
      exact norm_iteratedFDeriv_fderiv (n := 1)
    rw [h1, h2]
    exact hC2 y hy
  have h_conv : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact hR
  have h_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le h_diff h_bound h_conv h0_mem hw_mem
  rw [fderiv_g_rem_zero, sub_zero, sub_zero] at h_mvt
  rw [norm_iteratedFDeriv_one]
  exact h_mvt

lemma exists_norm_iteratedFDeriv_g_rem_bound (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ k g_rem w‖ ≤ C := by
  by_cases hR : 0 ≤ R
  · have hk : (k : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h_cont : Continuous (fun w => ‖iteratedFDeriv ℝ k g_rem w‖) :=
      (g_rem_smooth.continuous_iteratedFDeriv hk).norm
    have h_comp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    rcases h_comp.bddAbove_image h_cont.continuousOn with ⟨M, hM⟩
    refine ⟨max 0 M, le_max_left 0 M, ?_⟩
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw
    have hw_mem : (fun w => ‖iteratedFDeriv ℝ k g_rem w‖) w ∈
        (fun w => ‖iteratedFDeriv ℝ k g_rem w‖) '' Metric.closedBall (0 : ℂ) R :=
      mem_image_of_mem _ hw'
    exact (hM hw_mem).trans (le_max_right 0 M)
  · refine ⟨0, le_rfl, ?_⟩
    intro w hw
    have : 0 ≤ ‖w‖ := norm_nonneg _
    linarith

lemma pow_mul_norm_sq_le (h : Fin n → ℂ) (hh : ‖h‖ ≤ 1) (k : ℕ) (hk : 2 ≤ k) :
    ((n : ℝ) * ‖h‖) ^ k ≤ (n : ℝ) ^ k * ‖h‖ ^ 2 := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (norm_nonneg _) hh hk

lemma exists_g_rem_comp_L_h_bound_sq (MK : ℝ) (hMK : 0 ≤ MK) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin n → ℂ) (_hh : ‖h‖ ≤ 1) (x : Fin n → ℝ) (_hx : ‖x‖ ≤ MK),
      ‖iteratedFDeriv ℝ k (g_rem ∘ L_h h) x‖ ≤ C * ‖h‖ ^ 2 := by
  let R := (n : ℝ) * MK
  have hR : 0 ≤ R := by positivity
  rcases k with _ | k
  · refine ⟨((n : ℝ) * MK) ^ 2 * Real.exp R, by positivity, ?_⟩
    intro h hh x hx
    rw [norm_iteratedFDeriv_zero]
    dsimp [Function.comp]
    have h_rem := exp_two_rem (L_h h x)
    have hx_le : ‖L_h h x‖ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := norm_L_h_apply_le h x
    have hx_le' : ‖L_h h x‖ ≤ ((n : ℝ) * MK) * ‖h‖ := by
      calc ‖L_h h x‖
        _ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := hx_le
        _ ≤ (n : ℝ) * ‖h‖ * MK :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = ((n : ℝ) * MK) * ‖h‖ := by ring
    have h_w_le_R : ‖L_h h x‖ ≤ R := by
      calc ‖L_h h x‖
        _ ≤ ((n : ℝ) * MK) * ‖h‖ := hx_le'
        _ ≤ ((n : ℝ) * MK) * 1 :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = R := by ring
    have h_exp : Real.exp ‖L_h h x‖ ≤ Real.exp R := Real.exp_le_exp_of_le h_w_le_R
    have h_sq : ‖L_h h x‖ ^ 2 ≤ (((n : ℝ) * MK) * ‖h‖) ^ 2 := by
      have : 0 ≤ ‖L_h h x‖ := norm_nonneg _
      exact sq_le_sq' (by linarith) hx_le'
    calc ‖Complex.exp (L_h h x) - 1 - L_h h x‖
      _ ≤ ‖L_h h x‖ ^ 2 * Real.exp ‖L_h h x‖ := h_rem
      _ ≤ (((n : ℝ) * MK) * ‖h‖) ^ 2 * Real.exp R :=
        mul_le_mul h_sq h_exp (Real.exp_pos _).le (by positivity)
      _ = (((n : ℝ) * MK) ^ 2 * Real.exp R) * ‖h‖ ^ 2 := by ring
  · rcases k with _ | k
    · rcases exists_norm_iteratedFDeriv_g_rem_bound 2 R with ⟨C2, hC2_nonneg, hC2⟩
      refine ⟨C2 * (n : ℝ) ^ 2 * MK, by positivity, ?_⟩
      intro h hh x hx
      have h_comp_le := norm_iteratedFDeriv_comp_L_h_le h 1 x
      rw [pow_one] at h_comp_le
      have hx_le : ‖L_h h x‖ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := norm_L_h_apply_le h x
      have hx_le' : ‖L_h h x‖ ≤ ((n : ℝ) * MK) * ‖h‖ := by
        calc ‖L_h h x‖
          _ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := hx_le
          _ ≤ (n : ℝ) * ‖h‖ * MK :=
            mul_le_mul_of_nonneg_left hx (by positivity)
          _ = ((n : ℝ) * MK) * ‖h‖ := by ring
      have h_w_le_R : ‖L_h h x‖ ≤ R := by
        calc ‖L_h h x‖
          _ ≤ ((n : ℝ) * MK) * ‖h‖ := hx_le'
          _ ≤ ((n : ℝ) * MK) * 1 :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = R := by ring
      have h_g1 : ‖iteratedFDeriv ℝ 1 g_rem (L_h h x)‖ ≤ C2 * ‖L_h h x‖ :=
        norm_iteratedFDeriv_one_g_rem_le R hR C2 hC2 (L_h h x) h_w_le_R
      have h_op : ‖L_h h‖ ≤ (n : ℝ) * ‖h‖ := opNorm_L_h_le h
      calc ‖iteratedFDeriv ℝ 1 (g_rem ∘ L_h h) x‖
        _ ≤ ‖iteratedFDeriv ℝ 1 g_rem (L_h h x)‖ * ‖L_h h‖ := h_comp_le
        _ ≤ (C2 * ‖L_h h x‖) * ((n : ℝ) * ‖h‖) :=
          mul_le_mul h_g1 h_op (norm_nonneg _) (by positivity)
        _ ≤ (C2 * (((n : ℝ) * MK) * ‖h‖)) * ((n : ℝ) * ‖h‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hx_le' hC2_nonneg
        _ = (C2 * (n : ℝ) ^ 2 * MK) * ‖h‖ ^ 2 := by ring
    · let m := k + 2
      have hm : 2 ≤ m := by omega
      rcases exists_norm_iteratedFDeriv_g_rem_bound m R with ⟨Cm, hCm_nonneg, hCm⟩
      refine ⟨Cm * (n : ℝ) ^ m, by positivity, ?_⟩
      intro h hh x hx
      have h_comp_le := norm_iteratedFDeriv_comp_L_h_le h m x
      have h_w_le_R : ‖L_h h x‖ ≤ R := by
        have hx_le := norm_L_h_apply_le h x
        calc ‖L_h h x‖
          _ ≤ (n : ℝ) * ‖h‖ * ‖x‖ := hx_le
          _ ≤ (n : ℝ) * 1 * MK := by
            refine mul_le_mul ?_ hx (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hh (by positivity)
          _ = R := by ring
      have h_gm : ‖iteratedFDeriv ℝ m g_rem (L_h h x)‖ ≤ Cm := hCm (L_h h x) h_w_le_R
      have h_op : ‖L_h h‖ ≤ (n : ℝ) * ‖h‖ := opNorm_L_h_le h
      have h_op_pow : ‖L_h h‖ ^ m ≤ ((n : ℝ) * ‖h‖) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) h_op m
      have h_pow_le : ((n : ℝ) * ‖h‖) ^ m ≤ (n : ℝ) ^ m * ‖h‖ ^ 2 :=
        pow_mul_norm_sq_le h hh m hm
      calc ‖iteratedFDeriv ℝ m (g_rem ∘ L_h h) x‖
        _ ≤ ‖iteratedFDeriv ℝ m g_rem (L_h h x)‖ * ‖L_h h‖ ^ m := h_comp_le
        _ ≤ Cm * ((n : ℝ) ^ m * ‖h‖ ^ 2) := by
          refine mul_le_mul h_gm (h_op_pow.trans h_pow_le) (by positivity) hCm_nonneg
        _ = (Cm * (n : ℝ) ^ m) * ‖h‖ ^ 2 := by ring

lemma expTaylorRem_eq_mul (z h : Fin n → ℂ) (x : Fin n → ℝ) :
    expTaylorRem z h x =
      Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) * (g_rem ∘ L_h h) x := by
  rw [expTaylorRem_factor]
  dsimp [g_rem, Function.comp]
  rw [L_h_apply]

noncomputable def chi_mul_exp (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) :
    (Fin n → ℝ) → ℂ :=
  fun y => (χ.toFun y : ℂ) * Complex.exp (-Complex.I * (∑ k, z k * (y k : ℂ)))

lemma chi_mul_exp_smooth (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (chi_mul_exp Ω_n χ z) := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (χ.toFun y : ℂ)) := by
    have hχ' : ContDiff ℝ (↑(⊤ : ℕ∞)) χ.toFun := χ.contDiff' (n := ⊤)
    exact (ContinuousLinearMap.contDiff Complex.ofRealCLM).comp hχ'
  have h2 := exp_izx_smooth z
  exact h1.mul h2

lemma exists_chi_mul_exp_bound (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) (j : ℕ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ ≤ M := by
  intro K
  have hF := chi_mul_exp_smooth Ω_n χ z
  have hj : (j : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h_cont : Continuous (fun x => ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖) :=
    (hF.continuous_iteratedFDeriv hj).norm
  rcases K.isCompact'.bddAbove_image h_cont.continuousOn with ⟨M, hM⟩
  refine ⟨max 0 M, le_max_left 0 M, ?_⟩
  intro x hx
  have h := hM (mem_image_of_mem _ hx)
  exact h.trans (le_max_right 0 M)

lemma expTaylorRem_fun_eq (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (z h : Fin n → ℂ) :
    (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y) =
      (fun y => (chi_mul_exp Ω_n χ z y) * (g_rem ∘ L_h h) y) := by
  ext y
  dsimp [chi_mul_exp, Function.comp]
  rw [expTaylorRem_eq_mul]
  dsimp [Function.comp]
  ring

lemma expTaylorRem_single_bound_exists
    (Ω_n : Opens (Fin n → ℝ))
    (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) (i : ℕ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∀ c > 0, ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y) x‖ ≤ c * ‖h‖ := by
  intro K c hc
  rcases exists_norm_le_of_compact K with ⟨MK, hMK, hxMK⟩
  have h_bound_F : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ (K : Set (Fin n → ℝ)), ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ ≤ M :=
    fun j => exists_chi_mul_exp_bound Ω_n χ z j
  have h_bound_G : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : Fin n → ℂ) (hh : ‖h‖ ≤ 1) (x : Fin n → ℝ) (hx : ‖x‖ ≤ MK),
        ‖iteratedFDeriv ℝ k (g_rem ∘ L_h h) x‖ ≤ C * ‖h‖ ^ 2 :=
    fun k => exists_g_rem_comp_L_h_bound_sq MK hMK k
  choose M_F hM_F_nonneg hM_F using h_bound_F
  choose C_G hC_G_nonneg hC_G using h_bound_G
  let C_total := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_F j * C_G (i - j)
  have hC_total_nonneg : 0 ≤ C_total := by
    refine Finset.sum_nonneg ?_
    intro j _
    have h1 : 0 ≤ (i.choose j : ℝ) := by positivity
    have h2 := hM_F_nonneg j
    have h3 := hC_G_nonneg (i - j)
    positivity
  let δ := min (1 : ℝ) (c / (C_total + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (le_of_lt hh).trans (min_le_left 1 _)
  have hhc : ‖h‖ ≤ c / (C_total + 1) := (le_of_lt hh).trans (min_le_right 1 _)
  intro x hx
  rw [expTaylorRem_fun_eq]
  have hF_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (chi_mul_exp Ω_n χ z) :=
    chi_mul_exp_smooth Ω_n χ z
  have hG_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (g_rem ∘ L_h h) :=
    g_rem_smooth.comp (L_h h).contDiff
  have hi : (i : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h_leibniz := norm_iteratedFDeriv_mul_le hF_smooth hG_smooth x (n := i) hi
  have h_term : ∀ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖ ≤
        ((i.choose j : ℝ) * M_F j * C_G (i - j)) * ‖h‖ ^ 2 := by
    intro j _
    have hF_le := hM_F j x hx
    have hG_le := hC_G (i - j) h hh1 x (hxMK x hx)
    have h_mul1 : ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
        ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖ ≤
      (M_F j * C_G (i - j)) * ‖h‖ ^ 2 := by
      calc ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖
        _ ≤ M_F j * (C_G (i - j) * ‖h‖ ^ 2) :=
          mul_le_mul hF_le hG_le (norm_nonneg _) (hM_F_nonneg j)
        _ = (M_F j * C_G (i - j)) * ‖h‖ ^ 2 := by ring
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖
      _ = (i.choose j : ℝ) * (‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
          ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖) := by ring
      _ ≤ (i.choose j : ℝ) * ((M_F j * C_G (i - j)) * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_mul1 (by positivity)
      _ = ((i.choose j : ℝ) * M_F j * C_G (i - j)) * ‖h‖ ^ 2 := by ring
  calc ‖iteratedFDeriv ℝ i (fun y => (chi_mul_exp Ω_n χ z y) * (g_rem ∘ L_h h) y) x‖
    _ ≤ ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (chi_mul_exp Ω_n χ z) x‖ *
            ‖iteratedFDeriv ℝ (i - j) (g_rem ∘ L_h h) x‖ := h_leibniz
    _ ≤ ∑ j ∈ Finset.range (i + 1),
          ((i.choose j : ℝ) * M_F j * C_G (i - j)) * ‖h‖ ^ 2 :=
        Finset.sum_le_sum h_term
    _ = C_total * ‖h‖ ^ 2 := by
      rw [← Finset.sum_mul]
    _ = (C_total * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h_c : C_total * ‖h‖ ≤ C_total * (c / (C_total + 1)) :=
        mul_le_mul_of_nonneg_left hhc hC_total_nonneg
      refine h_c.trans ?_
      calc C_total * (c / (C_total + 1))
        _ = (C_total / (C_total + 1)) * c := by ring
        _ ≤ 1 * c := by
          refine mul_le_mul_of_nonneg_right ?_ hc.le
          have : C_total ≤ C_total + 1 := by linarith
          exact div_le_one_of_le₀ this (by positivity)
        _ = c := one_mul c

lemma expTaylorRem_bound_exists
    (Ω_n : Opens (Fin n → ℝ))
    (χ : 𝓓(Ω_n, ℝ)) (z : Fin n → ℂ) (s : Finset ℕ) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∀ c > 0, ∀ᶠ (h : Fin n → ℂ) in nhds 0,
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (expTaylorRem z h y).re) x‖ ≤ c * ‖h‖) ∧
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (expTaylorRem z h y).im) x‖ ≤ c * ‖h‖) := by
  apply expTaylorRem_bound_exists_of_single Ω_n χ z (expTaylorRem_single_bound_exists Ω_n χ z)

lemma fourier_laplace_hasFDerivAt
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) (z : Fin n → ℂ) :
    HasFDerivAt (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one)
      (FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z) z := by
  by_cases hn : n = 0
  · subst hn
    have h_deriv_zero : FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z = 0 := by
      ext h
      rw [FourierLaplaceTotalDeriv_apply]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rfl
    rw [h_deriv_zero]
    have h_subsingleton : Subsingleton (Fin 0 → ℂ) := inferInstance
    have h_const : ∀ w : Fin 0 → ℂ, w = z := fun w => Subsingleton.elim w z
    have h_eq : (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) =
        fun _ => FourierLaplaceTransform Ω_n T hT V hV χ hχ_one z := by
      ext w
      rw [h_const w]
    rw [h_eq]
    exact hasFDerivAt_const (𝕜 := ℂ) _ z
  · by_cases h_supp : Distribution.support Ω_n T = ∅
    · exact fourier_laplace_empty_support Ω_n T hT h_supp V hV χ hχ_one z
    · have h_bound := applySmoothComplex_bound Ω_n T hT V hV χ hχ_one
      rcases h_bound with ⟨s, C, h_eval⟩
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hc_pos : 0 < c / (2 * (C : ℝ) + 1) := by
        have h_denom : 0 < 2 * (C : ℝ) + 1 := by positivity
        exact div_pos hc h_denom
      have h_ev := expTaylorRem_bound_exists Ω_n χ z s (c / (2 * (C : ℝ) + 1)) hc_pos
      filter_upwards [h_ev] with h hh
      rw [fourier_laplace_diff_rem]
      have hB_nonneg : 0 ≤ (c / (2 * (C : ℝ) + 1)) * ‖h‖ :=
        mul_nonneg hc_pos.le (norm_nonneg h)
      have h_app := h_eval (expTaylorRem z h) (expTaylorRem_re_smooth z h)
        (expTaylorRem_im_smooth z h) ((c / (2 * (C : ℝ) + 1)) * ‖h‖) hB_nonneg hh.1 hh.2
      exact h_app.trans (bound_mul_le C c hc.le h _ le_rfl)

lemma FourierLaplaceTransform_is_entire
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    Differentiable ℂ (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) := by
  intro z
  exact (fourier_laplace_hasFDerivAt Ω_n T hT V hV χ hχ_one z).differentiableAt

lemma FourierLaplaceTransform_is_holomorphic
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    DifferentiableOn ℂ (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) (TubeDomain V_plus) := by
  exact (FourierLaplaceTransform_is_entire Ω_n T hT V hV χ hχ_one).differentiableOn

def EqualOn (T₁ T₂ : 𝓓'(Ω_n, ℂ)) (U : Opens (Fin n → ℝ))
    (_hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n) : Prop :=
  ∀ φ : 𝓓(Ω_n, ℝ), tsupport (fun x => φ x) ⊆ (U : Set (Fin n → ℝ)) → T₁ φ = T₂ φ

inductive EOWCoverIdx (U : Set (Fin n → ℝ))
  | plus : EOWCoverIdx U
  | minus : EOWCoverIdx U
  | loc (x : U) : EOWCoverIdx U

noncomputable def eowCoverSet (V_plus V_minus : Set (Fin n → ℝ)) (U : Set (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) : EOWCoverIdx U → Set (Fin n → ℂ)
  | .plus => TubeDomain V_plus
  | .minus => TubeDomain V_minus
  | .loc ⟨x, _hx⟩ => Metric.ball (fun i => (x i : ℂ)) (r x)

def eowCoverFun (U : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ) :
    EOWCoverIdx U → (Fin n → ℂ) → ℂ
  | .plus => f_plus
  | .minus => f_minus
  | .loc ⟨x, _hx⟩ => F_loc x

lemma isOpen_eowCoverSet (V_plus V_minus : Set (Fin n → ℝ)) (U : Set (Fin n → ℝ))
    (hVp : IsOpen V_plus) (hVm : IsOpen V_minus)
    (r : (Fin n → ℝ) → ℝ) (i : EOWCoverIdx U) :
    IsOpen (eowCoverSet V_plus V_minus U r i) := by
  cases i with
  | plus => exact isOpen_TubeDomain hVp
  | minus => exact isOpen_TubeDomain hVm
  | loc x => exact Metric.isOpen_ball

lemma local_eow_glue (V_plus V_minus : Set (Fin n → ℝ)) (U : Opens (Fin n → ℝ))
    (hVp : IsOpen V_plus) (hVm : IsOpen V_minus)
    (h_disj : Disjoint (TubeDomain V_plus) (TubeDomain V_minus))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (hf_plus : DifferentiableOn ℂ f_plus (TubeDomain V_plus))
    (hf_minus : DifferentiableOn ℂ f_minus (TubeDomain V_minus))
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 < r x)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ)
    (hF_holo : ∀ x ∈ (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x)))
    (hF_eq_plus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_plus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_plus))
    (hF_eq_minus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_minus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_minus))
    (hF_compat : ∀ (x y : (U : Set (Fin n → ℝ))),
      EqOn (F_loc x.1) (F_loc y.1)
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  have hs_open : ∀ i : EOWCoverIdx (U : Set (Fin n → ℝ)),
      IsOpen (eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r i) :=
    isOpen_eowCoverSet V_plus V_minus U hVp hVm r
  have h_diff : ∀ i : EOWCoverIdx (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ (eowCoverFun (U : Set (Fin n → ℝ)) f_plus f_minus F_loc i)
        (eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r i) := by
    intro i
    cases i with
    | plus => exact hf_plus
    | minus => exact hf_minus
    | loc x => exact hF_holo x.1 x.2
  have h_compat : ∀ i j : EOWCoverIdx (U : Set (Fin n → ℝ)),
      EqOn (eowCoverFun (U : Set (Fin n → ℝ)) f_plus f_minus F_loc i)
           (eowCoverFun (U : Set (Fin n → ℝ)) f_plus f_minus F_loc j)
           (eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r i ∩
            eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r j) := by
    intro i j z hz
    cases i with
    | plus =>
      cases j with
      | plus => rfl
      | minus =>
        have h_inter : z ∈ TubeDomain V_plus ∩ TubeDomain V_minus := hz
        exact False.elim (Set.disjoint_iff.mp h_disj h_inter)
      | loc x =>
        exact (hF_eq_plus x.1 x.2 ⟨hz.2, hz.1⟩).symm
    | minus =>
      cases j with
      | plus =>
        have h_inter : z ∈ TubeDomain V_plus ∩ TubeDomain V_minus := ⟨hz.2, hz.1⟩
        exact False.elim (Set.disjoint_iff.mp h_disj h_inter)
      | minus => rfl
      | loc x =>
        exact (hF_eq_minus x.1 x.2 ⟨hz.2, hz.1⟩).symm
    | loc x =>
      cases j with
      | plus => exact hF_eq_plus x.1 x.2 ⟨hz.1, hz.2⟩
      | minus => exact hF_eq_minus x.1 x.2 ⟨hz.1, hz.2⟩
      | loc y => exact hF_compat x y hz
  rcases differentiableOn_iUnion_of_locally_differentiable
    (eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r) hs_open
    (eowCoverFun (U : Set (Fin n → ℝ)) f_plus f_minus F_loc) h_diff h_compat with
    ⟨F, hF_diff, hF_eq_i⟩
  let W_set := ⋃ i, eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r i
  have hW_open : IsOpen W_set := isOpen_iUnion hs_open
  let W : Opens (Fin n → ℂ) := ⟨W_set, hW_open⟩
  refine ⟨W, F, ?_, hF_diff, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.2 ⟨.loc ⟨x, hx⟩, Metric.mem_ball_self (hr x hx)⟩
  · intro z hz
    have hz_W : z ∈ eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r .plus := hz.2
    exact hF_eq_i .plus hz_W
  · intro z hz
    have hz_W : z ∈ eowCoverSet V_plus V_minus (U : Set (Fin n → ℝ)) r .minus := hz.2
    exact hF_eq_i .minus hz_W

structure LocalEpsteinData
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℝ) where
  r : ℝ
  hr : 0 < r
  F : (Fin n → ℂ) → ℂ
  hF_diff : DifferentiableOn ℂ F (Metric.ball (fun i => (x i : ℂ)) r)
  hF_plus : EqOn F f_plus (Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain V_plus)
  hF_minus : EqOn F f_minus (Metric.ball (fun i => (x i : ℂ)) r ∩ TubeDomain V_minus)

lemma norm_im_le_norm_sub_real (z : Fin n → ℂ) (x : Fin n → ℝ) :
    ‖fun i => (z i).im‖ ≤ ‖z - (fun i => (x i : ℂ))‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h1 : (z i).im = ((z - (fun i => (x i : ℂ))) i).im := by
    simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [h1]
  have h2 : ‖((z - (fun i => (x i : ℂ))) i).im‖ ≤ ‖(z - (fun i => (x i : ℂ))) i‖ := by
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  exact h2.trans (norm_le_pi_norm (z - (fun i => (x i : ℂ))) i)

lemma local_eow_glue_balls (V_plus V_minus : Set (Fin n → ℝ)) (U : Opens (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 < r x)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ)
    (hF_holo : ∀ x ∈ (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x)))
    (hF_eq_plus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_plus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_plus))
    (hF_eq_minus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_minus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_minus))
    (hF_compat : ∀ (x y : {x // x ∈ (U : Set (Fin n → ℝ))}),
      EqOn (F_loc x.1) (F_loc y.1)
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (r y.1))) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  let ball_set : {x // x ∈ (U : Set (Fin n → ℝ))} → Set (Fin n → ℂ) :=
    fun x => Metric.ball (fun i => (x.1 i : ℂ)) (r x.1)
  have hs_open : ∀ x : {x // x ∈ (U : Set (Fin n → ℝ))}, IsOpen (ball_set x) :=
    fun _ => Metric.isOpen_ball
  have h_diff : ∀ x : {x // x ∈ (U : Set (Fin n → ℝ))},
      DifferentiableOn ℂ (F_loc x.1) (ball_set x) :=
    fun x => hF_holo x.1 x.2
  have h_compat : ∀ x y : {x // x ∈ (U : Set (Fin n → ℝ))},
      EqOn (F_loc x.1) (F_loc y.1) (ball_set x ∩ ball_set y) :=
    fun x y => hF_compat x y
  rcases differentiableOn_iUnion_of_locally_differentiable
    ball_set hs_open (fun x => F_loc x.1) h_diff h_compat with ⟨F, hF_diff, hF_eq_i⟩
  let W_set := ⋃ x : {x // x ∈ (U : Set (Fin n → ℝ))}, ball_set x
  have hW_open : IsOpen W_set := isOpen_iUnion hs_open
  let W : Opens (Fin n → ℂ) := ⟨W_set, hW_open⟩
  have hF_diff' : DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) := hF_diff
  refine ⟨W, F, ?_, hF_diff', ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr x hx)⟩
  · intro z hz
    rcases mem_iUnion.1 hz.1 with ⟨x, hzx⟩
    have hF_eq := hF_eq_i x hzx
    have hF_plus := hF_eq_plus x.1 x.2 ⟨hzx, hz.2⟩
    rw [hF_eq, hF_plus]
  · intro z hz
    rcases mem_iUnion.1 hz.1 with ⟨x, hzx⟩
    have hF_eq := hF_eq_i x hzx
    have hF_minus := hF_eq_minus x.1 x.2 ⟨hzx, hz.2⟩
    rw [hF_eq, hF_minus]

lemma local_eow_epstein_from_data
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (data : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x)
    (h_compat : ∀ (x y : {x // x ∈ (U : Set (Fin n → ℝ))}),
      EqOn (data x.1 x.2).F (data y.1 y.2).F
        (Metric.ball (fun i => (x.1 i : ℂ)) (data x.1 x.2).r ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (data y.1 y.2).r)) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  classical
  let r : (Fin n → ℝ) → ℝ := fun x =>
    if hx : x ∈ (U : Set (Fin n → ℝ)) then (data x hx).r else 1
  let F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ := fun x =>
    if hx : x ∈ (U : Set (Fin n → ℝ)) then (data x hx).F else 0
  have hr_pos : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 < r x := by
    intro x hx
    dsimp [r]
    simp only [hx, ↓reduceDIte]
    exact (data x hx).hr
  have hF_holo : ∀ x ∈ (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x)) := by
    intro x hx
    dsimp [F_loc, r]
    simp only [hx, ↓reduceDIte]
    exact (data x hx).hF_diff
  have hF_plus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_plus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_plus) := by
    intro x hx
    dsimp [F_loc, r]
    simp only [hx, ↓reduceDIte]
    exact (data x hx).hF_plus
  have hF_minus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_minus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_minus) := by
    intro x hx
    dsimp [F_loc, r]
    simp only [hx, ↓reduceDIte]
    exact (data x hx).hF_minus
  have hF_c : ∀ (x y : {x // x ∈ (U : Set (Fin n → ℝ))}),
      EqOn (F_loc x.1) (F_loc y.1)
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (r y.1)) := by
    intro x y
    dsimp [F_loc, r]
    simp only [x.2, y.2, ↓reduceDIte]
    exact h_compat x y
  exact local_eow_glue_balls V_plus V_minus U f_plus f_minus r hr_pos F_loc
    hF_holo hF_plus hF_minus hF_c

lemma local_epstein_extension_of_common_F
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus : (Fin n → ℂ) → ℂ)
    (f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 < r x)
    (F : (Fin n → ℂ) → ℂ)
    (hF_diff : ∀ x ∈ (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ F (Metric.ball (fun i => (x i : ℂ)) (r x)))
    (hF_plus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn F f_plus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_plus))
    (hF_minus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn F f_minus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_minus)) :
    ∃ (W : Opens (Fin n → ℂ)) (F_ext : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F_ext (W : Set (Fin n → ℂ)) ∧
      EqOn F_ext f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F_ext f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  have h_compat : ∀ (x y : {x // x ∈ (U : Set (Fin n → ℝ))}),
      EqOn F F
        (Metric.ball (fun i => (x.1 i : ℂ)) (r x.1) ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (r y.1)) := by
    intro x y z hz
    rfl
  exact local_eow_glue_balls V_plus V_minus U f_plus f_minus r hr
    (fun _ => F) hF_diff hF_plus hF_minus h_compat

noncomputable def localEpsteinData_of_open_matches
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus) (hV_plus_conv : Convex ℝ V_plus)
    (hV_minus_open : IsOpen V_minus) (hV_minus_conv : Convex ℝ V_minus)
    (f_plus : (Fin n → ℂ) → ℂ)
    (f_minus : (Fin n → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f_plus (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f_minus (TubeDomain V_minus))
    (x : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (F : (Fin n → ℂ) → ℂ)
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (fun i => (x i : ℂ)) ρ))
    (W₁ : Set (Fin n → ℂ)) (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty)
    (hW₁_sub : W₁ ⊆ Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus)
    (hF_eq1 : EqOn F f_plus W₁)
    (W₂ : Set (Fin n → ℂ)) (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty)
    (hW₂_sub : W₂ ⊆ Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_minus)
    (hF_eq2 : EqOn F f_minus W₂) :
    LocalEpsteinData V_plus V_minus f_plus f_minus x := by
  have hB_open : IsOpen (Metric.ball (fun i => (x i : ℂ)) ρ) := Metric.isOpen_ball
  have hB_conv : Convex ℝ (Metric.ball (fun i => (x i : ℂ)) ρ) := convex_ball _ _
  have hT_plus_open : IsOpen (TubeDomain V_plus) := isOpen_TubeDomain hV_plus_open
  have hT_minus_open : IsOpen (TubeDomain V_minus) := isOpen_TubeDomain hV_minus_open
  have hT_plus_conv : Convex ℝ (TubeDomain V_plus) := convex_TubeDomain hV_plus_conv
  have hT_minus_conv : Convex ℝ (TubeDomain V_minus) := convex_TubeDomain hV_minus_conv
  let S₁ := Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus
  have hS₁_open : IsOpen S₁ := hB_open.inter hT_plus_open
  have hS₁_conv : Convex ℝ S₁ := hB_conv.inter hT_plus_conv
  have hd₁ : DifferentiableOn ℂ (F - f_plus) S₁ :=
    (hF_diff.mono inter_subset_left).sub (hf_plus_holo.mono inter_subset_right)
  have h_zero1 : EqOn (F - f_plus) 0 S₁ := by
    apply eqOn_zero_of_convex_differentiableOn hS₁_open hS₁_conv hd₁ hW₁_open hW₁_sub hW₁_ne
    intro z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hF_eq1 hz
  have hF_plus : EqOn F f_plus S₁ := by
    intro z hz
    have := h_zero1 hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  let S₂ := Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_minus
  have hS₂_open : IsOpen S₂ := hB_open.inter hT_minus_open
  have hS₂_conv : Convex ℝ S₂ := hB_conv.inter hT_minus_conv
  have hd₂ : DifferentiableOn ℂ (F - f_minus) S₂ :=
    (hF_diff.mono inter_subset_left).sub (hf_minus_holo.mono inter_subset_right)
  have h_zero2 : EqOn (F - f_minus) 0 S₂ := by
    apply eqOn_zero_of_convex_differentiableOn hS₂_open hS₂_conv hd₂ hW₂_open hW₂_sub hW₂_ne
    intro z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hF_eq2 hz
  have hF_minus : EqOn F f_minus S₂ := by
    intro z hz
    have := h_zero2 hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  exact ⟨ρ, hρ, F, hF_diff, hF_plus, hF_minus⟩

lemma isOpen_neg_image {s : Set (Fin n → ℝ)} (hs : IsOpen s) :
    IsOpen ((fun v => -v) '' s) := by
  have : ((fun v => -v) '' s) = (fun v => -v) ⁻¹' s := by
    ext v; simp
  rw [this]
  exact hs.preimage continuous_neg

lemma convex_neg_image {s : Set (Fin n → ℝ)} (hs : Convex ℝ s) :
    Convex ℝ ((fun v => -v) '' s) := by
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
  exact ⟨a • v₁ + b • v₂, hs hv₁ hv₂ ha hb hab, by simp [add_comm]⟩

noncomputable def localEpsteinData_of_core
    (V_plus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus) (hV_plus_conv : Convex ℝ V_plus)
    (f : (Fin n → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ)
    (h_core : LocalEOWCore V_plus f x) :
    LocalEpsteinData V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) f f x := by
  have h_ex :
      ∃ (d : LocalEpsteinData V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) f f x),
        True := by
    obtain ⟨ρ, hρ, F, hF_an, ⟨W₁, hW₁o, hW₁n, hW₁s, hW₁e⟩, ⟨W₂, hW₂o, hW₂n, hW₂s, hW₂e⟩⟩ := h_core
    have hVm_conv : Convex ℝ ((fun v : Fin n → ℝ => -v) '' V_plus) := convex_neg_image hV_plus_conv
    have hVm_open : IsOpen ((fun v : Fin n → ℝ => -v) '' V_plus) := isOpen_neg_image hV_plus_open
    exact ⟨localEpsteinData_of_open_matches V_plus ((fun v : Fin n → ℝ => -v) '' V_plus)
      hV_plus_open hV_plus_conv hVm_open hVm_conv
      f f hf_plus_holo hf_minus_holo x ρ hρ F hF_an.differentiableOn
      W₁ hW₁o hW₁n hW₁s hW₁e W₂ hW₂o hW₂n hW₂s hW₂e, trivial⟩
  exact Classical.choose h_ex

def localEpsteinData_of_disjoint
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (h_disj_plus : Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_plus = ∅)
    (h_disj_minus : Metric.ball (fun i => (x i : ℂ)) ρ ∩ TubeDomain V_minus = ∅) :
    LocalEpsteinData V_plus V_minus f_plus f_minus x := by
  refine ⟨ρ, hρ, fun _ => 0, ?_, ?_, ?_⟩
  · exact differentiable_const 0 |>.differentiableOn
  · rw [h_disj_plus]
    exact eqOn_empty _ _
  · rw [h_disj_minus]
    exact eqOn_empty _ _

def localEpsteinData_shrink
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℝ)
    (d : LocalEpsteinData V_plus V_minus f_plus f_minus x)
    (r' : ℝ) (hr'_pos : 0 < r') (hr'_le : r' ≤ d.r) :
    LocalEpsteinData V_plus V_minus f_plus f_minus x := by
  have h_sub : Metric.ball (fun i => (x i : ℂ)) r' ⊆ Metric.ball (fun i => (x i : ℂ)) d.r :=
    Metric.ball_subset_ball hr'_le
  refine ⟨r', hr'_pos, d.F, ?_, ?_, ?_⟩
  · exact d.hF_diff.mono h_sub
  · exact d.hF_plus.mono (inter_subset_inter_left _ h_sub)
  · exact d.hF_minus.mono (inter_subset_inter_left _ h_sub)

lemma localEpsteinData_compat_of_inter_nonempty
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x y : Fin n → ℝ)
    (dx : LocalEpsteinData V_plus V_minus f_plus f_minus x)
    (dy : LocalEpsteinData V_plus V_minus f_plus f_minus y)
    (h_inter_nonempty : (Metric.ball (fun i => (x i : ℂ)) dx.r ∩
                         Metric.ball (fun i => (y i : ℂ)) dy.r ∩
                         TubeDomain V_plus).Nonempty) :
    EqOn dx.F dy.F (Metric.ball (fun i => (x i : ℂ)) dx.r ∩
                    Metric.ball (fun i => (y i : ℂ)) dy.r) := by
  let B := Metric.ball (fun i => (x i : ℂ)) dx.r ∩ Metric.ball (fun i => (y i : ℂ)) dy.r
  have hB_open : IsOpen B := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hB_conv : Convex ℝ B := (convex_ball _ _).inter (convex_ball _ _)
  have hd : DifferentiableOn ℂ (dx.F - dy.F) B :=
    (dx.hF_diff.mono inter_subset_left).sub (dy.hF_diff.mono inter_subset_right)
  let W := B ∩ TubeDomain V_plus
  have hW_open : IsOpen W := hB_open.inter (isOpen_TubeDomain hV_plus_open)
  have hW_sub : W ⊆ B := inter_subset_left
  have hW_eq : EqOn (dx.F - dy.F) 0 W := by
    intro z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have hz_x : z ∈ Metric.ball (fun i => (x i : ℂ)) dx.r ∩ TubeDomain V_plus :=
      ⟨hz.1.1, hz.2⟩
    have hz_y : z ∈ Metric.ball (fun i => (y i : ℂ)) dy.r ∩ TubeDomain V_plus :=
      ⟨hz.1.2, hz.2⟩
    rw [dx.hF_plus hz_x, dy.hF_plus hz_y]
  have h_zero := eqOn_zero_of_convex_differentiableOn
    hB_open hB_conv hd hW_open hW_sub h_inter_nonempty hW_eq
  intro z hz
  have hz0 := h_zero hz
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hz0
  exact hz0

lemma re_mem_ball_of_mem_ball (x : Fin n → ℝ) (r : ℝ) (z : Fin n → ℂ)
    (hz : z ∈ Metric.ball (fun i => (x i : ℂ)) r) :
    (fun i => (z i).re) ∈ Metric.ball x r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have hr_pos : 0 < r := (norm_nonneg _).trans_lt hz
  rw [pi_norm_lt_iff hr_pos] at hz ⊢
  intro i
  have h1 : ‖((fun i => (z i).re) - x) i‖ = |(z i).re - x i| := by
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have h2 : |(z i).re - x i| = |(z i - (x i : ℂ)).re| := by
    simp only [Complex.sub_re, Complex.ofReal_re]
  have h3 : |(z i - (x i : ℂ)).re| ≤ ‖(z - (fun i => (x i : ℂ))) i‖ := by
    simp only [Pi.sub_apply]
    exact Complex.abs_re_le_norm _
  rw [h1, h2]
  exact h3.trans_lt (hz i)

lemma re_mem_inter_balls (x y : Fin n → ℝ) (rx ry : ℝ) (z : Fin n → ℂ)
    (hz : z ∈ Metric.ball (fun i => (x i : ℂ)) rx ∩ Metric.ball (fun i => (y i : ℂ)) ry) :
    (fun i => (z i).re) ∈ Metric.ball x rx ∩ Metric.ball y ry :=
  ⟨re_mem_ball_of_mem_ball x rx z hz.1, re_mem_ball_of_mem_ball y ry z hz.2⟩

lemma norm_real_add_I_sub_le (p x u : Fin n → ℝ) :
    ‖(fun i => (p i : ℂ) + (u i : ℂ) * Complex.I) - (fun i => (x i : ℂ))‖ ≤
      ‖p - x‖ + ‖u‖ := by
  let z : Fin n → ℂ := fun i => (p i : ℂ) + (u i : ℂ) * Complex.I
  have h_comp : ∀ i, ‖(z - (fun i => (x i : ℂ))) i‖ ≤ ‖p - x‖ + ‖u‖ := by
    intro i
    have h_eq : (z - (fun i => (x i : ℂ))) i = ((p i - x i : ℝ) : ℂ) + (u i : ℂ) * Complex.I := by
      dsimp [z]
      push_cast
      ring
    rw [h_eq]
    have h_add := norm_add_le ((p i - x i : ℝ) : ℂ) ((u i : ℂ) * Complex.I)
    have h1 : ‖((p i - x i : ℝ) : ℂ)‖ = ‖p i - x i‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(u i : ℂ) * Complex.I‖ = ‖u i‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2] at h_add
    have h_p_le : ‖p i - x i‖ ≤ ‖p - x‖ := by
      have : ‖p i - x i‖ = ‖(p - x) i‖ := by simp only [Pi.sub_apply]
      rw [this]
      exact norm_le_pi_norm (p - x) i
    have h_u_le : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
    exact h_add.trans (add_le_add h_p_le h_u_le)
  have h_nonneg : 0 ≤ ‖p - x‖ + ‖u‖ := by positivity
  exact (pi_norm_le_iff_of_nonneg h_nonneg).mpr h_comp

lemma inter_balls_tube_nonempty_of_mem_inter_real
    (V_plus : Set (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (x y : Fin n → ℝ) (rx ry : ℝ)
    (p : Fin n → ℝ) (hp : p ∈ Metric.ball x rx ∩ Metric.ball y ry) :
    (Metric.ball (fun i => (x i : ℂ)) rx ∩ Metric.ball (fun i => (y i : ℂ)) ry ∩
     TubeDomain V_plus).Nonempty := by
  have hpx : ‖p - x‖ < rx := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hp.1
  have hpy : ‖p - y‖ < ry := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hp.2
  let δx := rx - ‖p - x‖
  let δy := ry - ‖p - y‖
  have hδx : 0 < δx := sub_pos.mpr hpx
  have hδy : 0 < δy := sub_pos.mpr hpy
  let δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  rw [Metric.mem_closure_iff] at h0
  rcases h0 δ hδ with ⟨u, hu_V, hu_dist⟩
  have hu_norm : ‖u‖ < δ := by
    rw [dist_zero_left] at hu_dist
    exact hu_dist
  let z : Fin n → ℂ := fun i => (p i : ℂ) + (u i : ℂ) * Complex.I
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have h_le := norm_real_add_I_sub_le p x u
    have h_lt : ‖p - x‖ + ‖u‖ < rx := by
      have : ‖u‖ < δx := hu_norm.trans_le (min_le_left _ _)
      linarith
    exact h_le.trans_lt h_lt
  · rw [Metric.mem_ball, dist_eq_norm]
    have h_le := norm_real_add_I_sub_le p y u
    have h_lt : ‖p - y‖ + ‖u‖ < ry := by
      have : ‖u‖ < δy := hu_norm.trans_le (min_le_right _ _)
      linarith
    exact h_le.trans_lt h_lt
  · dsimp [TubeDomain, mem_ofPred_eq]
    have h_im : (fun i => (z i).im) = u := by
      ext i
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
                 zero_add]
    rw [h_im]
    exact hu_V

lemma localEpsteinData_compat
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x y : Fin n → ℝ)
    (dx : LocalEpsteinData V_plus V_minus f_plus f_minus x)
    (dy : LocalEpsteinData V_plus V_minus f_plus f_minus y) :
    EqOn dx.F dy.F (Metric.ball (fun i => (x i : ℂ)) dx.r ∩
                    Metric.ball (fun i => (y i : ℂ)) dy.r) := by
  let B := Metric.ball (fun i => (x i : ℂ)) dx.r ∩ Metric.ball (fun i => (y i : ℂ)) dy.r
  by_cases h_inter : B.Nonempty
  · rcases h_inter with ⟨w, hw⟩
    let p : Fin n → ℝ := fun i => (w i).re
    have hp : p ∈ Metric.ball x dx.r ∩ Metric.ball y dy.r :=
      re_mem_inter_balls x y dx.r dy.r w hw
    have h_tube_nonempty : (B ∩ TubeDomain V_plus).Nonempty :=
      inter_balls_tube_nonempty_of_mem_inter_real V_plus h0 x y dx.r dy.r p hp
    exact localEpsteinData_compat_of_inter_nonempty V_plus V_minus hV_plus_open
      f_plus f_minus x y dx dy h_tube_nonempty
  · intro z hz
    exact False.elim (h_inter ⟨z, hz⟩)

lemma localEpsteinData_family_compat
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (data : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x) :
    ∀ (x y : {x // x ∈ (U : Set (Fin n → ℝ))}),
      EqOn (data x.1 x.2).F (data y.1 y.2).F
        (Metric.ball (fun i => (x.1 i : ℂ)) (data x.1 x.2).r ∩
         Metric.ball (fun i => (y.1 i : ℂ)) (data y.1 y.2).r) := by
  intro x y
  exact localEpsteinData_compat V_plus V_minus hV_plus_open h0 f_plus f_minus
    x.1 y.1 (data x.1 x.2) (data y.1 y.2)

lemma local_eow_epstein_of_data_family
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (data : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  have h_compat :=
    localEpsteinData_family_compat V_plus V_minus hV_plus_open h0 f_plus f_minus U data
  exact local_eow_epstein_from_data V_plus V_minus f_plus f_minus U data h_compat

lemma local_eow_epstein_of_core_family
    (V_plus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus) (hV_plus_conv : Convex ℝ V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f : (Fin n → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (U : Opens (Fin n → ℝ))
    (h_core : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEOWCore V_plus f x) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f ((W : Set (Fin n → ℂ)) ∩ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) := by
  let data : ∀ x ∈ (U : Set (Fin n → ℝ)),
      LocalEpsteinData V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) f f x :=
    fun x hx => localEpsteinData_of_core V_plus hV_plus_open hV_plus_conv f
      hf_plus_holo hf_minus_holo x (h_core x hx)
  exact local_eow_epstein_of_data_family V_plus ((fun v : Fin n → ℝ => -v) '' V_plus)
    hV_plus_open h0 f f U data

lemma local_eow_epstein_of_local_balls
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (r : (Fin n → ℝ) → ℝ) (hr : ∀ x ∈ (U : Set (Fin n → ℝ)), 0 < r x)
    (F_loc : (Fin n → ℝ) → (Fin n → ℂ) → ℂ)
    (hF_diff : ∀ x ∈ (U : Set (Fin n → ℝ)),
      DifferentiableOn ℂ (F_loc x) (Metric.ball (fun i => (x i : ℂ)) (r x)))
    (hF_plus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_plus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_plus))
    (hF_minus : ∀ x ∈ (U : Set (Fin n → ℝ)),
      EqOn (F_loc x) f_minus (Metric.ball (fun i => (x i : ℂ)) (r x) ∩ TubeDomain V_minus)) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  let data : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x :=
    fun x hx => ⟨r x, hr x hx, F_loc x, hF_diff x hx, hF_plus x hx, hF_minus x hx⟩
  exact local_eow_epstein_of_data_family V_plus V_minus hV_plus_open h0 f_plus f_minus U data

lemma local_epstein_extension_of_data_exists
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (U : Opens (Fin n → ℝ))
    (h_data_ex : Nonempty (∀ x ∈ (U : Set (Fin n → ℝ)),
      LocalEpsteinData V_plus V_minus f_plus f_minus x)) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  rcases h_data_ex with ⟨data⟩
  exact local_eow_epstein_of_data_family V_plus V_minus hV_plus_open h0 f_plus f_minus U data


end Distribution
