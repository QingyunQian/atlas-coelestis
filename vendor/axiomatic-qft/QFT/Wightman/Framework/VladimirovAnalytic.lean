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
import QFT.Wightman.Framework.VladimirovBounds

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.SpinorTopology MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_phase_clm_opnorm_le (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖vladimirov_phase_CLM n
      (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ))‖ ≤
      4 * ((n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) := by
  let z : Fin n → Fin 4 → ℂ :=
    fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)
  have h_bound_nonneg : 0 ≤ 4 * ((n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) := by
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h_bound_nonneg (fun p => ?_)
  rw [vladimirov_phase_clm_eq_phase_z_clm]
  dsimp [vladimirov_phase_z_CLM, LinearMap.toContinuousLinearMap, vladimirov_phase_z_LM]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have h_term : ∀ k : Fin n,
      ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖ ≤
        4 * ‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖) := by
    intro k
    have h_le := norm_minkowskiInnerC_le (p k) (x k) v t ht (k : ℕ)
    have hpk : ‖p k‖ ≤ ‖p‖ := norm_le_pi_norm p k
    have hxk : ‖x k‖ ≤ ‖x‖ := norm_le_pi_norm x k
    have h_mul1 : ‖p k‖ * (‖x k‖ + ((k : ℕ) : ℝ) * ‖v‖) ≤
        ‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖) := by
      have h1 : ‖x k‖ + ((k : ℕ) : ℝ) * ‖v‖ ≤ ‖x‖ + ((k : ℕ) : ℝ) * ‖v‖ := by linarith
      have h2 : 0 ≤ ‖x k‖ + ((k : ℕ) : ℝ) * ‖v‖ := by positivity
      exact mul_le_mul hpk h1 h2 (norm_nonneg _)
    calc ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖
        ≤ 4 * ‖p k‖ * (‖x k‖ + ((k : ℕ) : ℝ) * ‖v‖) := h_le
      _ = 4 * (‖p k‖ * (‖x k‖ + ((k : ℕ) : ℝ) * ‖v‖)) := by ring
      _ ≤ 4 * (‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖)) := by linarith
      _ = 4 * ‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖) := by ring
  have h_sum : (∑ k : Fin n, ‖minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)‖) ≤
      ∑ k : Fin n, (4 * ‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖)) :=
    Finset.sum_le_sum (fun k _ => h_term k)
  refine h_sum.trans ?_
  have h_ring : (∑ k : Fin n, (4 * ‖p‖ * (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖))) =
      4 * ((n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * ‖p‖ := by
    rw [← Finset.mul_sum]
    have h_split : (∑ k : Fin n, (‖x‖ + ((k : ℕ) : ℝ) * ‖v‖)) =
        (n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      · simp only [Finset.card_univ, Fintype.card_fin]
      · simp_rw [mul_comm _ ‖v‖]
        rw [← Finset.mul_sum]
    rw [h_split]
    ring
  rw [h_ring]

lemma pow_one_add_le_two_pow_mul (r : ℝ) (hr : 0 ≤ r) (j m : ℕ) (hjm : j ≤ m) :
    (1 + r) ^ j ≤ 2 ^ m * (1 + r ^ m) := by
  by_cases h : r ≤ 1
  · have h1 : 1 + r ≤ 2 := by linarith
    have h2 : (1 + r) ^ j ≤ 2 ^ j := by
      refine pow_le_pow_left₀ (by linarith) h1 j
    have h3 : (2 : ℝ) ^ j ≤ 2 ^ m := by
      refine pow_le_pow_right₀ (by norm_num) hjm
    have h5 : (2 : ℝ) ^ m ≤ 2 ^ m * (1 + r ^ m) := by
      have hrm : 0 ≤ r ^ m := by positivity
      have h_one : (1 : ℝ) ≤ 1 + r ^ m := by linarith
      have hmul := mul_le_mul_of_nonneg_left h_one (by positivity : 0 ≤ (2 : ℝ) ^ m)
      linarith
    linarith
  · push Not at h
    have h1 : 1 + r ≤ 2 * r := by linarith
    have h2 : (1 + r) ^ j ≤ (2 * r) ^ j := by
      refine pow_le_pow_left₀ (by linarith) h1 j
    rw [mul_pow] at h2
    have h3 : (2 : ℝ) ^ j ≤ 2 ^ m := by
      refine pow_le_pow_right₀ (by norm_num) hjm
    have h4 : r ^ j ≤ r ^ m := by
      refine pow_le_pow_right₀ h.le hjm
    have h5 : (2 : ℝ) ^ j * r ^ j ≤ 2 ^ m * r ^ m := by
      refine mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 : 2 ^ m * r ^ m ≤ 2 ^ m * (1 + r ^ m) := by
      have : r ^ m ≤ 1 + r ^ m := by linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith

lemma opnorm_phase_le_D_mul_one_add_norm (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    4 * ((n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) ≤
      4 * ((n : ℝ) + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * (1 + ‖x‖) := by
  have h_eq : 4 * ((n : ℝ) + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * (1 + ‖x‖) -
      4 * ((n : ℝ) * ‖x‖ + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) =
      4 * (n : ℝ) + 4 * (‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * ‖x‖ := by ring
  have h_pos : 0 ≤ 4 * (n : ℝ) + 4 * (‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) * ‖x‖ := by
    positivity
  linarith

lemma vladimirov_psi_inside_poly_bound (n : ℕ) (m : ℕ) (v : Fin 4 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ)
      (p : Fin n → Fin 4 → ℝ) (_hp : ‖p‖ ≤ 2),
      ‖iteratedFDeriv ℝ m (vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) p‖ ≤
        C * (1 + ‖x‖ ^ m) := by
  let D : ℝ := 4 * ((n : ℝ) + ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ))
  let C : ℝ := ∑ i ∈ Finset.range (m + 1),
    ((m.choose i : ℝ) *
     SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) *
     (Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
      D ^ (m - i) * (2 : ℝ) ^ m))
  have hC : 0 ≤ C := by
    refine Finset.sum_nonneg fun i _ => ?_
    positivity
  use C, hC
  intro t ht x p hp
  let z : Fin n → Fin 4 → ℂ :=
    fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)
  let f : (Fin n → Fin 4 → ℝ) → ℂ :=
    fun q => ((vladimirovCutoffBump n 1 Real.zero_lt_one q : ℝ) : ℂ)
  let g : (Fin n → Fin 4 → ℝ) → ℂ := vladimirov_kernel n z
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp (vladimirovCutoffBump n 1 Real.zero_lt_one).contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := vladimirov_kernel_contDiff n z
  have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (E := Fin n → Fin 4 → ℝ) (A := ℂ)
    (f := f) (g := g) (n := m) (N := (⊤ : ℕ∞))
    hf hg p (WithTop.coe_le_coe.mpr le_top)
  have h_psi_eq : (fun q => f q * g q) = vladimirov_psi n 1 Real.zero_lt_one z := rfl
  rw [h_psi_eq] at h_le
  refine h_le.trans ?_
  have h_term_le : ∀ i ∈ Finset.range (m + 1),
      ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (m - i) g p‖) ≤
        ((m.choose i : ℝ) *
         SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) *
         (Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
          D ^ (m - i) * (2 : ℝ) ^ m)) * (1 + ‖x‖ ^ m) := by
    intro i hi
    have h_sub_le : m - i ≤ m := Nat.sub_le m i
    have hf_i := vladimirov_cutoff_bump_deriv_bound n i p
    have hg_i := vladimirov_kernel_deriv_bound_inside n x p hp v t ht (m - i)
    have h_opnorm := vladimirov_phase_clm_opnorm_le n x v t ht
    have h_opnorm_D := opnorm_phase_le_D_mul_one_add_norm n x v
    have h_opnorm_le : ‖vladimirov_phase_CLM n z‖ ≤ D * (1 + ‖x‖) :=
      h_opnorm.trans h_opnorm_D
    have h_pow_le : ‖vladimirov_phase_CLM n z‖ ^ (m - i) ≤ (D * (1 + ‖x‖)) ^ (m - i) := by
      refine pow_le_pow_left₀ (norm_nonneg _) h_opnorm_le (m - i)
    rw [mul_pow] at h_pow_le
    have h_one_add := pow_one_add_le_two_pow_mul ‖x‖ (norm_nonneg _) (m - i) m h_sub_le
    have h_pow_full : ‖vladimirov_phase_CLM n z‖ ^ (m - i) ≤
        D ^ (m - i) * ((2 : ℝ) ^ m * (1 + ‖x‖ ^ m)) := by
      refine h_pow_le.trans ?_
      exact mul_le_mul_of_nonneg_left h_one_add (by positivity)
    have h_pow_full' : ‖vladimirov_phase_CLM n z‖ ^ (m - i) ≤
        (D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m) := by
      calc ‖vladimirov_phase_CLM n z‖ ^ (m - i)
          ≤ D ^ (m - i) * ((2 : ℝ) ^ m * (1 + ‖x‖ ^ m)) := h_pow_full
        _ = (D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m) := by ring
    have hg_bound : ‖iteratedFDeriv ℝ (m - i) g p‖ ≤
        (Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
          D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m) := by
      calc ‖iteratedFDeriv ℝ (m - i) g p‖
          ≤ Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
              ‖vladimirov_phase_CLM n z‖ ^ (m - i) := hg_i
        _ ≤ Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
              ((D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m)) := by
            refine mul_le_mul_of_nonneg_left h_pow_full' (by positivity)
        _ = (Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
              D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m) := by ring
    have h_step1 : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ ≤
        (m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) :=
      mul_le_mul_of_nonneg_left hf_i (Nat.cast_nonneg _)
    have h_step2 : ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖) * ‖iteratedFDeriv ℝ (m - i) g p‖ ≤
        ((m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n)) *
          ((Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
            D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m)) := by
      refine mul_le_mul h_step1 hg_bound (norm_nonneg _) (by positivity)
    calc ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (m - i) g p‖)
        = ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖) * ‖iteratedFDeriv ℝ (m - i) g p‖ := by ring
      _ ≤ ((m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n)) *
            ((Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
              D ^ (m - i) * (2 : ℝ) ^ m) * (1 + ‖x‖ ^ m)) := h_step2
      _ = ((m.choose i : ℝ) *
           SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) *
           (Real.exp (8 * ‖v‖ * ∑ k : Fin n, ((k : ℕ) : ℝ)) *
            D ^ (m - i) * (2 : ℝ) ^ m)) * (1 + ‖x‖ ^ m) := by ring
  have h_sum_le := Finset.sum_le_sum h_term_le
  refine h_sum_le.trans ?_
  rw [← Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_seminorm_poly_bound (n : ℕ) (l m : ℕ)
    (v : Fin 4 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ),
      (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ (l, m))
        (vladimirov_psi_schwartz n 1 Real.zero_lt_one
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) ≤
        C * (1 + ‖x‖ ^ m) := by
  obtain ⟨C_in, hC_in, h_in⟩ := vladimirov_psi_inside_poly_bound n m v
  exact vladimirov_psi_schwartz_bound_of_inside_bound n l m v C_in hC_in h_in

lemma one_add_pow_le_two_mul_one_add_pow (r : ℝ) (hr : 0 ≤ r) (a b : ℕ) (hab : a ≤ b) :
    1 + r ^ a ≤ 2 * (1 + r ^ b) := by
  by_cases h : r ≤ 1
  · have hra : r ^ a ≤ 1 := by
      cases a with
      | zero => simp
      | succ a' => exact pow_le_one₀ hr h
    have hrb : 0 ≤ r ^ b := by positivity
    linarith
  · push Not at h
    have h_le : r ^ a ≤ r ^ b := pow_le_pow_right₀ h.le hab
    have hrb : 0 ≤ r ^ b := by positivity
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_schwartz_finset_poly_bound (n : ℕ) (s : Finset (ℕ × ℕ))
    (v : Fin 4 → ℝ)
    (h_single : ∀ lm ∈ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ),
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ lm)
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) ≤
          C * (1 + ‖x‖ ^ lm.2)) :
    ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧
      ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ),
        (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) ≤
          C * (1 + ‖x‖ ^ m) := by
  induction s using Finset.induction_on with
  | empty =>
    use 0, 0
    refine ⟨le_rfl, ?_⟩
    intro t _ht x
    rw [Finset.sup_empty]
    change 0 ≤ (0 : ℝ) * (1 + ‖x‖ ^ 0)
    simp
  | @insert a s' ha ih =>
    have h_single_a := h_single a (Finset.mem_insert_self a s')
    have h_single_s : ∀ lm ∈ s', _ := fun lm hlm => h_single lm (Finset.mem_insert_of_mem hlm)
    obtain ⟨Ca, hCa_nonneg, h_a⟩ := h_single_a
    obtain ⟨Cs, Ms, hCs_nonneg, h_s⟩ := ih h_single_s
    let C := 2 * max Ca Cs
    let M := max a.2 Ms
    have hC_nonneg : 0 ≤ C := mul_nonneg (by norm_num) (le_max_of_le_left hCa_nonneg)
    use C, M
    refine ⟨hC_nonneg, ?_⟩
    intro t ht x
    rw [Finset.sup_insert, Seminorm.sup_apply]
    have h_ha := h_a t ht x
    have h_hs := h_s t ht x
    have ha_bound := one_add_pow_le_two_mul_one_add_pow ‖x‖ (norm_nonneg _)
      a.2 M (le_max_left a.2 Ms)
    have hs_bound := one_add_pow_le_two_mul_one_add_pow ‖x‖ (norm_nonneg _)
      Ms M (le_max_right a.2 Ms)
    have ha_le : Ca * (1 + ‖x‖ ^ a.2) ≤ C * (1 + ‖x‖ ^ M) := by
      calc Ca * (1 + ‖x‖ ^ a.2)
          ≤ (max Ca Cs) * (2 * (1 + ‖x‖ ^ M)) :=
            mul_le_mul (le_max_left Ca Cs) ha_bound (by positivity) (le_max_of_le_left hCa_nonneg)
        _ = C * (1 + ‖x‖ ^ M) := by ring
    have hs_le : Cs * (1 + ‖x‖ ^ Ms) ≤ C * (1 + ‖x‖ ^ M) := by
      calc Cs * (1 + ‖x‖ ^ Ms)
          ≤ (max Ca Cs) * (2 * (1 + ‖x‖ ^ M)) :=
            mul_le_mul (le_max_right Ca Cs) hs_bound (by positivity) (le_max_of_le_left hCa_nonneg)
        _ = C * (1 + ‖x‖ ^ M) := by ring
    exact max_le (h_ha.trans ha_le) (h_hs.trans hs_le)

lemma vladimirov_H_poly_bounded (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (_hP : PoincareCovariant R W) (n : ℕ) (_hn : ¬ n ≤ 1)
    (α : Fin n → ι) (v : Fin 4 → ℝ) (_hv : v ∈ forward_light_cone) :
    ∃ C : ℝ, ∃ m : ℕ, ∀ᶠ (t : ℝ) in 𝓝[>] 0, ∀ (x : Fin n → Fin 4 → ℝ),
      ‖vladimirov_H W n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))‖ ≤
        C * (1 + ‖x‖ ^ m) := by
  let T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  obtain ⟨s, CT, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  have h_bound_each : ∀ lm ∈ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (_ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → Fin 4 → ℝ),
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ lm)
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) ≤
          C * (1 + ‖x‖ ^ lm.2) := by
    intro lm _
    exact vladimirov_psi_schwartz_seminorm_poly_bound n lm.1 lm.2 v
  obtain ⟨Cs, M, hCs_nonneg, h_sup_le⟩ :=
    vladimirov_psi_schwartz_finset_poly_bound n s v h_bound_each
  use CT * Cs, M
  have h_eventually : ∀ᶠ (t : ℝ) in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := by
    have h_lt : ∀ᶠ (t : ℝ) in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds Real.zero_lt_one)
    have h_gt : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact h_gt.and h_lt
  refine h_eventually.mono fun t ht x => ?_
  have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ht
  have hT := hT_bound (vladimirov_psi_schwartz n 1 Real.zero_lt_one
    (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)))
  have h_sup := h_sup_le t ht_ioo x
  calc ‖vladimirov_H W n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))‖
      = ‖T (vladimirov_psi_schwartz n 1 Real.zero_lt_one
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)))‖ := rfl
    _ ≤ CT * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ))) := hT
    _ ≤ CT * (Cs * (1 + ‖x‖ ^ M)) := by gcongr
    _ = (CT * Cs) * (1 + ‖x‖ ^ M) := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_real_def (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (x : Fin n → Fin 4 → ℝ) :
    vladimirov_H W n α (fun i k => (x i k : ℂ)) =
      W n α (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)))) := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_psi_real_zero_of_two_le (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (p : Fin n → Fin 4 → ℝ) (hp : 2 ≤ ‖p‖) :
    vladimirov_psi n 1 Real.zero_lt_one z p = 0 := by
  dsimp [vladimirov_psi]
  have hb := vladimirovCutoffBump_eq_zero_of_two_le n p hp
  rw [hb, Complex.ofReal_zero, MulZeroClass.zero_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma integral_f_mul_psi_real_zero_of_two_le (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (hp : 2 ≤ ‖p‖) :
    (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) = 0 := by
  have h_zero : ∀ x, f x * vladimirov_psi n 1 Real.zero_lt_one (fun i k => (x i k : ℂ)) p = 0 := by
    intro x
    rw [vladimirov_psi_real_zero_of_two_le n (fun i k => (x i k : ℂ)) p hp, mul_zero]
  simp_rw [h_zero, integral_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma integral_f_mul_psi_real_hasCompactSupport (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    HasCompactSupport (fun p : Fin n → Fin 4 → ℝ =>
      ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro p hp
  rw [Function.mem_support] at hp
  by_contra h_not
  rw [Metric.mem_closedBall, dist_zero_right] at h_not
  push Not at h_not
  have hz := integral_f_mul_psi_real_zero_of_two_le n f p (le_of_lt h_not)
  exact hp hz

omit [Fintype ι] [DecidableEq ι] in
lemma integral_f_mul_psi_real_eq_cutoff_mul_fourier (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) =
    ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p := by
  have hv : (0 : Fin 4 → ℝ) ∈ forward_light_cone ∨ True := Or.inr trivial
  have h1 := (vladimirov_boundary_F_zero_eq_integral n f 0 p).symm
  have h2 := vladimirov_boundary_F_zero n 1 Real.zero_lt_one f 0 p
  rw [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
lemma cutoff_mul_fourier_hasCompactSupport (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    HasCompactSupport (fun p : Fin n → Fin 4 → ℝ =>
      ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p) := by
  have h_eq : (fun p : Fin n → Fin 4 → ℝ =>
      ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p) =
    (fun p => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n 1 Real.zero_lt_one
        (fun i k => (x i k : ℂ)) p) := by
    ext p
    exact (integral_f_mul_psi_real_eq_cutoff_mul_fourier n f p).symm
  rw [h_eq]
  exact integral_f_mul_psi_real_hasCompactSupport n f

omit [Fintype ι] [DecidableEq ι] in
lemma cutoff_mul_fourier_sub_zero_on_ball (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1) :
    ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p -
    minkowskiFourier f p = 0 := by
  rw [vladimirov_cutoff_mul_fourier_eq_on_ball n f p hp, sub_self]

omit [Fintype ι] [DecidableEq ι] in
lemma fourier_diff_zero_of_cutoff_fourier_eq (n : ℕ)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ)
    (hfg : minkowskiFourier g p =
      ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) * minkowskiFourier f p)
    (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1) :
    minkowskiFourier (g - f) p = 0 := by
  rw [minkowskiFourier_sub, hfg]
  exact cutoff_mul_fourier_sub_zero_on_ball n f p hp

omit [Fintype ι] [DecidableEq ι] in
lemma W_eq_of_scaledCom_fourier_diff_zero (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (f g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hfg : ∀ p ∈ comNeighborhood n 1 1, minkowskiFourier (g - f) p = 0) :
    W n α g = W n α f := by
  have h_sub := close_lorentz_cov_step W hspec n 1 α g f hfg
  exact sub_eq_zero.mp h_sub

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_real_eq_of_comm (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (n : ℕ)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hfg : ∀ p ∈ comNeighborhood n 1 1, minkowskiFourier (g - f) p = 0)
    (h_comm : (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) =
      W n α g) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f := by
  rw [h_comm]
  exact W_eq_of_scaledCom_fourier_diff_zero W hspec n α f g hfg

lemma vladimirov_H_real_eq_le_one (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (hn : n ≤ 1)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f := by
  interval_cases n
  · have hW := W_zero_eq_integral W α f
    rw [hW]
    have hH : ∀ x : Fin 0 → Fin 4 → ℝ,
        vladimirov_H W 0 α (fun i k => (x i k : ℂ)) = vladimirov_H W 0 α 0 := by
      intro x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      rfl
    simp_rw [hH]
    rw [integral_const_mul]
  · have hW := W_one_eq_integral R W hspec.toSpectrumCondition hP α f
    have hH := vladimirov_H_boundary_integrand_eq R W hP α f 0 0
    simp only [MulZeroClass.zero_mul, Complex.ofReal_zero, mul_zero, add_zero] at hH
    rw [hW, hH]

def unit_time_vector : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0

lemma unit_time_vector_mem_forward_light_cone :
    unit_time_vector ∈ forward_light_cone := by
  constructor
  · simp [unit_time_vector]
  · simp [minkowskiInner_explicit, unit_time_vector]

lemma exists_mem_forward_light_cone : ∃ v : Fin 4 → ℝ, v ∈ forward_light_cone :=
  ⟨unit_time_vector, unit_time_vector_mem_forward_light_cone⟩

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_real_eq_of_tendsto_unique
    (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ)
    (h_tend_real : Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)))
    (h_tend_W : Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W n α f))) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f :=
  tendsto_nhds_unique h_tend_real h_tend_W

lemma vladimirov_H_tend_real (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (n : ℕ) (hn : ¬ n ≤ 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x)) := by
  obtain ⟨C, m, hC⟩ := vladimirov_H_poly_bounded R W hP n hn α v hv
  exact vladimirov_H_boundary_step_h_tend_real_of_poly W n hn α f v hv C m hC

lemma vladimirov_kernel_zero_p_n (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_kernel n z 0 = 1 := by
  dsimp [vladimirov_kernel]
  have h_zero : (∑ k : Fin n, minkowskiInnerC (fun _ => 0) (z k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    dsimp [minkowskiInnerC]
    ring
  rw [h_zero]
  ring_nf
  exact Complex.exp_zero

lemma vladimirov_psi_zero_p_n (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_psi n 1 Real.zero_lt_one z 0 = 1 := by
  dsimp [vladimirov_psi]
  have h_bump : (vladimirovCutoffBump n 1 Real.zero_lt_one 0 : ℝ) = 1 := by
    apply (vladimirovCutoffBump n 1 Real.zero_lt_one).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_self]
    exact zero_le_one
  rw [h_bump, vladimirov_kernel_zero_p_n]
  push_cast
  ring

lemma vladimirov_fourier_eval_zero_n (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    minkowskiFourier (invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one z)) 0 = 1 := by
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  change vladimirov_psi n 1 Real.zero_lt_one z 0 = 1
  exact vladimirov_psi_zero_p_n n z

lemma minkowskiFourier_eval_zero_n (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    minkowskiFourier f 0 = ∫ x, f x := by
  dsimp [minkowskiFourier]
  have h_exp : (fun x : Fin n → Fin 4 → ℝ =>
      f x * Complex.exp (-(Complex.I *
        ((∑ k : Fin n, minkowskiInner (0 : Fin 4 → ℝ) (x k) : ℝ) : ℂ)))) =
      (fun x => f x) := by
    ext x
    have h_inner : (∑ k : Fin n, minkowskiInner (0 : Fin 4 → ℝ) (x k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [minkowskiInner_explicit]
    rw [h_inner]
    push_cast
    ring_nf
    rw [Complex.exp_zero, mul_one]
  rw [h_exp]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_eq_const_of_zero_fourier (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (h_zero : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, minkowskiFourier g 0 = 0 → W n α g = 0)
    (z : Fin n → Fin 4 → ℂ) :
    vladimirov_H W n α z = vladimirov_H W n α 0 := by
  let f_z := invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z)
  let f_0 := invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one 0)
  change W n α f_z = W n α f_0
  rw [← sub_eq_zero, ← map_sub]
  apply h_zero (f_z - f_0)
  rw [minkowskiFourier_sub, vladimirov_fourier_eval_zero_n,
      vladimirov_fourier_eval_zero_n, sub_self]

omit [Fintype ι] [DecidableEq ι] in
lemma W_n_eq_integral_of_zero_fourier (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (h_zero : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, minkowskiFourier g 0 = 0 → W n α g = 0)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = vladimirov_H W n α 0 * ∫ x, f x := by
  let g0 := invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one 0)
  let c := ∫ x, f x
  let g := f - c • g0
  have h_f0 : minkowskiFourier g 0 = 0 := by
    dsimp [g]
    rw [minkowskiFourier_sub, minkowskiFourier_eval_zero_n, minkowskiFourier_eval_zero_n]
    have h_smul : (∫ x, (c • g0) x) = c * ∫ x, g0 x := integral_const_mul c _
    have h_g0_int : (∫ x, g0 x) = 1 := by
      rw [← minkowskiFourier_eval_zero_n, vladimirov_fourier_eval_zero_n]
    rw [h_smul, h_g0_int, mul_one]
    exact sub_self c
  have h_Wg : W n α g = 0 := h_zero g h_f0
  dsimp [g] at h_Wg
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h_Wg
  rw [h_Wg, mul_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_real_integral_eq_of_zero_fourier (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (h_zero : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, minkowskiFourier g 0 = 0 → W n α g = 0)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f := by
  have h_const : (fun x : Fin n → Fin 4 → ℝ =>
      vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) =
      (fun x => vladimirov_H W n α 0 * f x) := by
    ext x
    rw [vladimirov_H_eq_const_of_zero_fourier W n α h_zero]
  rw [h_const, integral_const_mul, W_n_eq_integral_of_zero_fourier W n α h_zero f]

lemma vladimirov_H_boundary_step (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (hn : ¬ n ≤ 1)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W n α f)) := by
  have h_tend_real := vladimirov_H_tend_real R W hP n hn α f v hv
  have h_zero : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ, minkowskiFourier g 0 = 0 → W n α g = 0 :=
    fun g hg => hspec n α g hg
  have h_real_eq := vladimirov_H_real_integral_eq_of_zero_fourier W n α h_zero f
  rw [h_real_eq] at h_tend_real
  exact h_tend_real

lemma vladimirov_H_real_integral_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f := by
  by_cases hn : n ≤ 1
  · exact vladimirov_H_real_eq_le_one R W hspec hP n hn α f
  · obtain ⟨v, hv⟩ := exists_mem_forward_light_cone
    have h_tend_real := vladimirov_H_tend_real R W hP n hn α f v hv
    have h_tend_W := vladimirov_H_boundary_step R W hspec hP n hn α f v hv
    exact vladimirov_H_real_eq_of_tendsto_unique W n α f v h_tend_real h_tend_W

lemma exists_g_for_real_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ∃ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      (∀ p ∈ comNeighborhood n 1 1, minkowskiFourier (g - f) p = 0) ∧
      (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α g := by
  refine ⟨f, fun p _ => ?_, vladimirov_H_real_integral_eq R W hspec hP n α f⟩
  rw [sub_self, minkowskiFourier_zero]

lemma vladimirov_H_real_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (_hn : ¬ n ≤ 1)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, vladimirov_H W n α (fun i k => (x i k : ℂ)) * f x) = W n α f :=
  vladimirov_H_real_integral_eq R W hspec hP n α f

lemma vladimirov_H_boundary (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_H W n α
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W n α f)) := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · exact vladimirov_H_boundary_zero W α f v hv
    · exact vladimirov_H_boundary_one R W hP α f v hv
        (W_one_eq_integral R W hspec.toSpectrumCondition hP α f)
  · exact vladimirov_H_boundary_step R W hspec hP n hn α f v hv

noncomputable def vladimirovTubeExtension (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) : TubeExtension W where
  H := vladimirov_H W
  analytic := vladimirov_H_analytic R W hspec.toSpectrumCondition hP
  boundary := vladimirov_H_boundary R W hspec hP

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_diff_eval (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ)
    (f_z f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_z : f_z = invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))
    (hf1 : f1 = invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)))
    (hf2 : f2 = schwartzLorentzCLM n A⁻¹ f_z)
    (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (f1 - f2) p =
      vladimirov_psi n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p -
      vladimirov_psi n 1 Real.zero_lt_one z ((lorentzEquiv n A⁻¹) p) := by
  subst hf1 hf2 hf_z
  rw [minkowskiFourier_sub]
  rw [minkowskiFourier_schwartzLorentzCLM_n]
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_ne_zero (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n z p ≠ 0 := by
  dsimp [vladimirov_kernel]
  exact Complex.exp_ne_zero _

omit [Fintype ι] [DecidableEq ι] in
lemma mul_kernel_eq_zero_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) (c : ℂ) :
    c * vladimirov_kernel n z p = 0 ↔ c = 0 := by
  have h_ne := vladimirov_kernel_ne_zero n z p
  exact mul_eq_zero_iff_right h_ne

omit [Fintype ι] [DecidableEq ι] in
lemma cutoffBump_diff_complex_eq_zero_iff (a b : ℝ) :
    ((a : ℂ) - (b : ℂ) = 0) ↔ a = b := by
  rw [sub_eq_zero, Complex.ofReal_inj]

omit [Fintype ι] [DecidableEq ι] in
lemma norm_fin1_eq (q : Fin 1 → Fin 4 → ℝ) : ‖q‖ = ‖q 0‖ := by
  have hpos : 0 ≤ ‖q 0‖ := norm_nonneg _
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hpos]
    intro i
    fin_cases i
    exact le_rfl
  · exact norm_le_pi_norm q 0

omit [Fintype ι] [DecidableEq ι] in
lemma total_momentum_LM_one (q : Fin 1 → Fin 4 → ℝ) :
    total_momentum_LM 1 q = q 0 := by
  dsimp [total_momentum_LM]
  rw [Fin.sum_univ_one]

omit [Fintype ι] [DecidableEq ι] in
lemma mem_comNeighborhood_subset_cutoffNeighborhood (n : ℕ) (A : SL2C) (q : Fin n → Fin 4 → ℝ)
    (hq : q ∈ comNeighborhood n A 1) :
    q ∈ cutoffNeighborhood n A :=
  ⟨hq.2.2.1, hq.2.2.2⟩

omit [Fintype ι] [DecidableEq ι] in
lemma mem_comNeighborhood_one_iff (A : SL2C) (q : Fin 1 → Fin 4 → ℝ) :
    q ∈ comNeighborhood 1 A 1 ↔ q ∈ cutoffNeighborhood 1 A := by
  dsimp [comNeighborhood, cutoffNeighborhood]
  rw [Set.mem_inter_iff, Set.mem_preimage]
  simp only [Metric.mem_ball, dist_zero_right, total_momentum_LM_one]
  have h1 : ‖q 0‖ = ‖q‖ := (norm_fin1_eq q).symm
  have h2 : ‖(lorentzOfSL2C A⁻¹).mulVec (q 0)‖ = ‖(lorentzEquiv 1 A⁻¹) q‖ := by
    rw [norm_fin1_eq (lorentzEquiv 1 A⁻¹ q)]
    rfl
  rw [h1, h2]
  tauto

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_one (A : SL2C) (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ comNeighborhood 1 A 1) :
    vladimirovCutoffBump 1 1 Real.zero_lt_one p =
    vladimirovCutoffBump 1 1 Real.zero_lt_one ((lorentzEquiv 1 A⁻¹) p) := by
  have hp_cut : p ∈ cutoffNeighborhood 1 A :=
    mem_comNeighborhood_subset_cutoffNeighborhood 1 A p hp
  have ⟨h1, h2⟩ := cutoff_eq_one_in_neighborhood_gen 1 A p hp_cut
  rw [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_of_mem_cutoffNeighborhood (n : ℕ) (A : SL2C)
    (q : Fin n → Fin 4 → ℝ) (hq : q ∈ cutoffNeighborhood n A) :
    vladimirovCutoffBump n 1 Real.zero_lt_one q =
    vladimirovCutoffBump n 1 Real.zero_lt_one ((lorentzEquiv n A⁻¹) q) := by
  have ⟨h1, h2⟩ := cutoff_eq_one_in_neighborhood_gen n A q hq
  rw [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_of_two_le (n : ℕ) (A : SL2C) (q : Fin n → Fin 4 → ℝ)
    (h1 : 2 ≤ ‖q‖) (h2 : 2 ≤ ‖(lorentzEquiv n A⁻¹) q‖) :
    vladimirovCutoffBump n 1 Real.zero_lt_one q =
    vladimirovCutoffBump n 1 Real.zero_lt_one ((lorentzEquiv n A⁻¹) q) := by
  rw [vladimirovCutoffBump_eq_zero_of_two_le n q h1]
  rw [vladimirovCutoffBump_eq_zero_of_two_le n ((lorentzEquiv n A⁻¹) q) h2]

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_bound (n : ℕ) (q1 q2 : Fin n → Fin 4 → ℝ) :
    |vladimirovCutoffBump n 1 Real.zero_lt_one q1 -
     vladimirovCutoffBump n 1 Real.zero_lt_one q2| ≤ 1 := by
  have h1 := vladimirovCutoffBump_nonneg_and_le_one n q1
  have h2 := vladimirovCutoffBump_nonneg_and_le_one n q2
  rw [abs_le]
  constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_eq_of_sub_zero (n : ℕ) (q1 q2 : Fin n → Fin 4 → ℝ)
    (h_sub : vladimirovCutoffBump n 1 Real.zero_lt_one q1 -
             vladimirovCutoffBump n 1 Real.zero_lt_one q2 = 0) :
    vladimirovCutoffBump n 1 Real.zero_lt_one q1 = vladimirovCutoffBump n 1 Real.zero_lt_one q2 :=
  sub_eq_zero.mp h_sub

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_diff_ge_two (n : ℕ)
    (A : SL2C) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ comNeighborhood n A 1) :
    vladimirovCutoffBump n 1 Real.zero_lt_one p =
    vladimirovCutoffBump n 1 Real.zero_lt_one ((lorentzEquiv n A⁻¹) p) :=
  vladimirovCutoffBump_diff_of_mem_cutoffNeighborhood n A p
    (mem_comNeighborhood_subset_cutoffNeighborhood n A _ hp)

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_lorentz_diff_mul_kernel_zero
    (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ comNeighborhood n A 1) :
    (((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) -
     ((vladimirovCutoffBump n 1 Real.zero_lt_one
         ((lorentzEquiv n A⁻¹) p) : ℝ) : ℂ)) *
      vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) = 0 := by
  rw [mul_kernel_eq_zero_iff]
  rw [cutoffBump_diff_complex_eq_zero_iff]
  exact vladimirovCutoffBump_diff_ge_two n A p hp

lemma vladimirov_tubeCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    TubeCovariant R (vladimirovTubeExtension R W hspec hP) := by
  intro n A z hz hz_trans α
  dsimp [vladimirovTubeExtension, vladimirov_H, vladimirov_H_cutoff]
  let f_z : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z)
  have h_cov := wightman_lorentz_cov R W hP n A f_z α
  rw [← h_cov]
  by_cases hn : n ≤ 1
  · exact vladimirov_cutoff_lorentz_diff W hspec.toSpectrumCondition n hn A z α
  · let f1 := invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))
    let f2 := schwartzLorentzCLM n A⁻¹ f_z
    rw [← sub_eq_zero]
    apply close_lorentz_cov_step W hspec n A α f1 f2
    intro p hp
    rw [minkowskiFourier_diff_eval n A z f_z f1 f2 rfl rfl rfl p]
    have h_com := vladimirov_psi_com_lorentz_diff_zero n A 1 Real.zero_lt_one z p hp
    have ⟨h_c1, h_c2⟩ := comCutoff_lorentz_eq_one n A 1 Real.zero_lt_one p hp
    dsimp [vladimirov_psi_com] at h_com
    rw [h_c1, h_c2] at h_com
    push_cast at h_com
    rw [one_mul, one_mul] at h_com
    have _h_ker_eq : vladimirov_kernel n (spinorPhi (A, sl2c_conj A) • z) p =
      vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) :=
      sub_eq_zero.mp h_com
    change vladimirov_psi n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p -
           vladimirov_psi n 1 Real.zero_lt_one z ((lorentzEquiv n A⁻¹) p) = 0
    dsimp [vladimirov_psi]
    rw [_h_ker_eq]
    have h_factor :
      ((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) *
        vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) -
      ((vladimirovCutoffBump n 1 Real.zero_lt_one
          ((lorentzEquiv n A⁻¹) p) : ℝ) : ℂ) *
        vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) =
      (((vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) : ℂ) -
       ((vladimirovCutoffBump n 1 Real.zero_lt_one
           ((lorentzEquiv n A⁻¹) p) : ℝ) : ℂ)) *
        vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) := by ring
    rw [h_factor]
    exact vladimirovCutoffBump_lorentz_diff_mul_kernel_zero n A z p hp

theorem exists_tube_extension (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    ∃ E : TubeExtension W, TubeCovariant R E :=
  ⟨vladimirovTubeExtension R W hspec hP, vladimirov_tubeCovariant R W hspec hP⟩


section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def partial_sum_p_LM (n : ℕ) (k : Fin n) :
    (Fin n → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := partial_sum_p n p k
  map_add' x y := by
    dsimp [partial_sum_p]
    exact Finset.sum_add_distrib
  map_smul' c x := by
    dsimp [partial_sum_p]
    rw [Finset.smul_sum]

noncomputable def partial_sum_p_CLM (n : ℕ) (k : Fin n) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (partial_sum_p_LM n k)

lemma isClosed_spectralRegion (n : ℕ) : IsClosed (spectralRegion n) := by
  have h_eq : spectralRegion n =
      ((total_momentum_CLM n) ⁻¹' {(0 : Fin 4 → ℝ)}) ∩
      ⋂ k : Fin n, (partial_sum_p_CLM n k) ⁻¹' (closure forward_light_cone) := by
    ext p
    simp [spectralRegion, total_momentum_CLM, total_momentum_LM,
      partial_sum_p_CLM, partial_sum_p_LM, partial_sum_p]
  rw [h_eq]
  exact (isClosed_singleton.preimage (total_momentum_CLM n).continuous).inter
    (isClosed_iInter fun k => isClosed_closure.preimage (partial_sum_p_CLM n k).continuous)

omit [Fintype ι] [DecidableEq ι] in
theorem spectrumCondition_iff_tsupport (W : WightmanFamily ι) :
    SpectrumCondition W ↔
      ∀ (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        Disjoint (tsupport (minkowskiFourierCLM n f : (Fin n → Fin 4 → ℝ) → ℂ))
          (spectralRegion n) →
        W n α f = 0 := by
  constructor
  · intro hspec n α f hdisj
    apply hspec n α f
    refine ⟨(tsupport (minkowskiFourierCLM n f : (Fin n → Fin 4 → ℝ) → ℂ))ᶜ,
      (isClosed_tsupport _).isOpen_compl, hdisj.symm.subset_compl_right, ?_⟩
    intro p hp
    rw [← minkowskiFourierCLM_apply n f p]
    by_contra hne
    exact hp (subset_tsupport _ (Function.mem_support.mpr hne))
  · intro htsupp n α f ⟨U, hU, hsub, hfU⟩
    apply htsupp n α f
    have hsupp_sub : Function.support (minkowskiFourierCLM n f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Uᶜ := by
      intro p hp
      rw [Function.mem_support, minkowskiFourierCLM_apply] at hp
      intro hpU
      exact hp (hfU p hpU)
    have htsupp_sub : tsupport (minkowskiFourierCLM n f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Uᶜ :=
      closure_minimal hsupp_sub hU.isClosed_compl
    exact Set.disjoint_left.mpr fun p hp1 hp2 => (htsupp_sub hp1) (hsub hp2)

lemma closure_forward_light_cone_eq :
    closure forward_light_cone = closed_forward_light_cone := by
  apply Set.Subset.antisymm closure_forward_light_cone_subset
  intro q hq
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := ε / 2
  have ht : 0 < t := half_pos hε
  refine ⟨q + t • unit_time_vector, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, unit_time_vector, ↓reduceIte, smul_eq_mul, mul_one]
      linarith [hq.1]
    · have hqq : 0 ≤ minkowskiInner q q := hq.2
      have hq0 : 0 ≤ q 0 := hq.1
      have h_inner : minkowskiInner (q + t • unit_time_vector) (q + t • unit_time_vector) =
          minkowskiInner q q + 2 * t * q 0 + t ^ 2 := by
        simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          unit_time_vector, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero, mul_one]
        ring
      rw [h_inner]
      nlinarith
  · rw [dist_comm, dist_eq_norm_sub]
    have h_sub : (q + t • unit_time_vector) - q = t • unit_time_vector := add_sub_cancel_left _ _
    rw [h_sub, norm_smul, Real.norm_of_nonneg ht.le]
    have h_ut_norm : ‖unit_time_vector‖ ≤ 1 := by
      refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun μ => ?_
      by_cases hμ : μ = 0 <;> simp [unit_time_vector, hμ]
    have h_le : t * ‖unit_time_vector‖ ≤ t * 1 :=
      mul_le_mul_of_nonneg_left h_ut_norm ht.le
    dsimp [t] at h_le ⊢
    linarith

lemma continuous_sl2c_conj : Continuous sl2c_conj := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_star.comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

lemma continuous_lorentzOfSL2C_entry (i j : Fin 4) :
    Continuous (fun A : SL2C => lorentzOfSL2C A i j) := by
  have h_pair : Continuous (fun A : SL2C => (A, sl2c_conj A)) :=
    continuous_id.prodMk continuous_sl2c_conj
  have h_phi : Continuous (fun A : SL2C => spinorPhi (A, sl2c_conj A)) :=
    continuous_spinorPhi.comp h_pair
  have h_gl : Continuous (fun A : SL2C => (spinorPhi (A, sl2c_conj A)).val) :=
    continuous_subtype_val.comp h_phi
  have h_val : Continuous (fun M : Matrix.GeneralLinearGroup (Fin 4) ℂ => M.val) :=
    Units.continuous_val
  have h_mat : Continuous (fun A : SL2C => (spinorPhi (A, sl2c_conj A)).val.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (h_val.comp h_gl))
  have h_eq : (fun A : SL2C => lorentzOfSL2C A i j) =
      (Complex.re ∘ fun A : SL2C => (spinorPhi (A, sl2c_conj A)).val.val i j) := by
    funext A
    unfold lorentzOfSL2C
    rfl
  rw [h_eq]
  exact Complex.continuous_re.comp h_mat

theorem lorentzOfSL2C_preserves_forward_light_cone (A : SL2C)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    (lorentzOfSL2C A).mulVec v ∈ forward_light_cone := by
  have h_inner : minkowskiInner ((lorentzOfSL2C A).mulVec v) ((lorentzOfSL2C A).mulVec v) =
      minkowskiInner v v := minkowskiInner_lorentz A v v
  refine ⟨?_, by linarith [hv.2]⟩
  let g : SL2C → ℝ := fun B => ((lorentzOfSL2C B).mulVec v) 0
  have hg_cont : Continuous g := by
    have h_eq : g = fun B => ∑ j : Fin 4, lorentzOfSL2C B 0 j * v j := by
      ext B
      simp [g, Matrix.mulVec, dotProduct]
    rw [h_eq]
    exact continuous_finsetSum Finset.univ fun j _ =>
      (continuous_lorentzOfSL2C_entry 0 j).mul continuous_const
  have hg_ne : ∀ B : SL2C, g B ≠ 0 := by
    intro B hB0
    have hB_in := minkowskiInner_lorentz B v v
    rw [minkowskiInner_explicit] at hB_in
    have hB0' : ((lorentzOfSL2C B).mulVec v) 0 = 0 := hB0
    rw [hB0'] at hB_in
    have h_sq_nonneg : 0 ≤ (((lorentzOfSL2C B).mulVec v) 1) ^ 2 +
        (((lorentzOfSL2C B).mulVec v) 2) ^ 2 +
        (((lorentzOfSL2C B).mulVec v) 3) ^ 2 := by positivity
    linarith [hv.2]
  have hg1 : 0 < g 1 := by
    dsimp [g]
    rw [lorentzOfSL2C_one, Matrix.one_mulVec]
    exact hv.1
  by_contra h_le
  push Not at h_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g A) (g 1) := ⟨h_le, hg1.le⟩
  have h_iv := isPreconnected_univ.intermediate_value (Set.mem_univ A) (Set.mem_univ 1)
    hg_cont.continuousOn h0_mem
  rcases h_iv with ⟨B, _, hB⟩
  exact hg_ne B hB

lemma lorentzOfSL2C_preserves_closure_forward_light_cone (A : SL2C)
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    (lorentzOfSL2C A).mulVec q ∈ closure forward_light_cone := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (lorentzOfSL2C A))
  have h_img : L '' closure forward_light_cone ⊆ closure (L '' forward_light_cone) :=
    image_closure_subset_closure_image L.continuous
  have h_sub : L '' forward_light_cone ⊆ forward_light_cone := by
    rintro _ ⟨v, hv, rfl⟩
    exact lorentzOfSL2C_preserves_forward_light_cone A hv
  exact closure_mono h_sub (h_img ⟨q, hq, rfl⟩)

lemma lorentzEquiv_preserves_spectralRegion (n : ℕ) (A : SL2C)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ spectralRegion n) :
    lorentzEquiv n A p ∈ spectralRegion n := by
  refine ⟨total_momentum_lorentz_eq_zero n A p hp, fun k => ?_⟩
  have h_part : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), lorentzEquiv n A p i) =
      (lorentzOfSL2C A).mulVec (partial_sum_p n p k) := by
    dsimp [partial_sum_p, lorentzEquiv, lorentzActLM]
    rw [Matrix.mulVec_sum]
    rfl
  rw [h_part]
  exact lorentzOfSL2C_preserves_closure_forward_light_cone A (hp.2 k)

def LocalCommutativity (η : ℂ) (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (α : Fin n → ι)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
      { x | is_spacelike (x i - x ⟨i.val + 1, hi⟩) } →
    (∀ x : Fin n → Fin 4 → ℝ, f' (x ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = f x) →
    W n α f = η * W n (α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) f'

def pairwiseSpacelike_n (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { x | ∀ i j : Fin n, i ≠ j → is_spacelike (x i - x j) }

def permInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card

def PermSpacelikeLocality (η : ℂ) (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ pairwiseSpacelike_n n →
    (∀ x : Fin n → Fin 4 → ℝ, f' (x ∘ σ) = f x) →
    W n α f = η ^ permInversions σ * W n (α ∘ σ) f'

noncomputable def permCoordCLE (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.funCongrLeft ℝ (Fin 4 → ℝ) σ)

noncomputable def schwartzPermCLM (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (permCoordCLE n σ)

lemma schwartzPermCLM_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzPermCLM n σ f x = f (x ∘ σ) := rfl

lemma permInversions_one (n : ℕ) : permInversions (1 : Equiv.Perm (Fin n)) = 0 := by
  dsimp [permInversions]
  rw [Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun ⟨a, b⟩ _ ⟨hab, hba⟩ => lt_asymm hab hba

lemma exists_adjacent_inversion_of_pos {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hpos : 0 < permInversions σ) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), σ ⟨i.val + 1, hi⟩ < σ i := by
  by_contra h_none
  push Not at h_none
  have h_mono : ∀ (d : ℕ) (a b : Fin n), b.val - a.val = d → a ≤ b → σ a ≤ σ b := by
    intro d
    induction d with
    | zero =>
      intro a b hd hab
      have h_eq : a = b := by
        apply Fin.ext
        have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
        omega
      rw [h_eq]
    | succ m ih =>
      intro a b hd hab
      have ha_lt_b : a.val < b.val := by
        have hab' : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
        omega
      have ha1 : a.val + 1 < n := lt_of_le_of_lt ha_lt_b b.isLt
      let a' : Fin n := ⟨a.val + 1, ha1⟩
      have h1 : σ a ≤ σ a' := h_none a ha1
      have h2 : σ a' ≤ σ b := ih a' b (by dsimp [a']; omega)
        (Fin.le_iff_val_le_val.mpr (by dsimp [a']; omega))
      exact h1.trans h2
  have h_zero : permInversions σ = 0 := by
    dsimp [permInversions]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨hab, hba⟩
    have hle := h_mono (b.val - a.val) a b rfl hab.le
    exact not_lt_of_ge hle hba
  omega

lemma adjacent_swap_lt_iff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {a b : Fin n} (hab : a < b) (hne : (a, b) ≠ (i, ⟨i.val + 1, hi⟩)) :
    Equiv.swap i ⟨i.val + 1, hi⟩ a < Equiv.swap i ⟨i.val + 1, hi⟩ b := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  rw [Fin.lt_def] at hab ⊢
  by_cases ha : a = i
  · subst ha
    have hb_ne : b ≠ i' := fun hb => hne (Prod.ext rfl hb)
    have hb_gt : a.val + 1 < b.val := by
      have hne_val : b.val ≠ a.val + 1 := fun hv => hb_ne (Fin.ext hv)
      omega
    have hb_ne_a : b ≠ a := ne_of_gt (Fin.lt_def.mpr hab)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb_ne_a hb_ne]
    exact hb_gt
  · by_cases ha' : a = i'
    · subst ha'
      have hb_ne_i : b ≠ i := by
        intro hb
        subst hb
        dsimp [i'] at hab
        omega
      have hb_ne_i' : b ≠ i' := ne_of_gt (Fin.lt_def.mpr hab)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne_i hb_ne_i']
      dsimp [i'] at hab
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
      by_cases hb : b = i
      · subst hb
        rw [Equiv.swap_apply_left]
        dsimp [i']
        omega
      · by_cases hb' : b = i'
        · subst hb'
          rw [Equiv.swap_apply_right]
          have hne_val : a.val ≠ i.val := fun hv => ha (Fin.ext hv)
          dsimp [i'] at hab
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb hb']
          exact hab

lemma permInversions_mul_adjacent_swap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (hi : i.val + 1 < n) (hinv : σ ⟨i.val + 1, hi⟩ < σ i) :
    permInversions σ = permInversions (σ * Equiv.swap i ⟨i.val + 1, hi⟩) + 1 := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i i'
  let S1 := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)
  let S2 := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ (σ * s) ij.2 < (σ * s) ij.1)
  change S1.card = S2.card + 1
  have hii'_lt : i < i' := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  have h_mem : (i, i') ∈ S1 := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hii'_lt, hinv⟩
  rw [← Finset.card_erase_add_one h_mem]
  congr 1
  apply Finset.card_bij (fun (ab : Fin n × Fin n) _ => (s ab.1, s ab.2))
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_erase] at hab
    rcases hab with ⟨hne, hab_mem⟩
    rw [Finset.mem_filter] at hab_mem ⊢
    rcases hab_mem with ⟨_, hab_lt, hσ_lt⟩
    have hs_lt : s a < s b := adjacent_swap_lt_iff i hi hab_lt hne
    refine ⟨Finset.mem_univ _, hs_lt, ?_⟩
    simp only [Equiv.Perm.mul_apply, s, Equiv.swap_apply_self]
    exact hσ_lt
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h_eq
    rcases Prod.mk.inj h_eq with ⟨h1, h2⟩
    exact Prod.ext (s.injective h1) (s.injective h2)
  · intro ⟨c, d⟩ hcd
    rw [Finset.mem_filter] at hcd
    rcases hcd with ⟨_, hcd_lt, hσs_lt⟩
    have hcd_ne : (c, d) ≠ (i, i') := by
      intro h_eq
      rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
      simp only [Equiv.Perm.mul_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hσs_lt
      exact lt_asymm hinv hσs_lt
    have hs_cd_lt : s c < s d := adjacent_swap_lt_iff i hi hcd_lt hcd_ne
    refine ⟨(s c, s d), ?_, ?_⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro h_eq
        rcases Prod.mk.inj h_eq with ⟨hc_eq, hd_eq⟩
        have hc : c = i' := by
          have := congr_arg s hc_eq
          simpa [s] using this
        have hd : d = i := by
          have := congr_arg s hd_eq
          simpa [s] using this
        subst hc hd
        exact lt_asymm hii'_lt hcd_lt
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hs_cd_lt, hσs_lt⟩
    · simp [s]

lemma is_spacelike_neg_iff (v : Fin 4 → ℝ) : is_spacelike (-v) ↔ is_spacelike v := by
  have h : minkowskiInner (-v) (-v) = minkowskiInner v v := by
    simp [minkowskiInner_explicit]
  simp [is_spacelike, h]

lemma tsupport_schwartzPermCLM_subset (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (S : Set (Fin n → Fin 4 → ℝ))
    (hS : ∀ y ∈ S, (y ∘ σ.symm) ∈ S)
    (hf : tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ S) :
    tsupport (schwartzPermCLM n σ f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ S := by
  let e : (Fin n → Fin 4 → ℝ) ≃ₜ (Fin n → Fin 4 → ℝ) := (permCoordCLE n σ).toHomeomorph
  have h_comp : (schwartzPermCLM n σ f : (Fin n → Fin 4 → ℝ) → ℂ) =
      (f : (Fin n → Fin 4 → ℝ) → ℂ) ∘ e := rfl
  rw [h_comp, tsupport_comp_eq_preimage (f : (Fin n → Fin 4 → ℝ) → ℂ) e]
  intro x hx
  have hx_mem : e x ∈ S := hf hx
  have h_inv : (e x) ∘ σ.symm = x := by
    ext i μ
    change x (σ (σ.symm i)) μ = x i μ
    simp
  simpa [h_inv] using hS (e x) hx_mem

lemma perm_eq_one_of_permInversions_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h0 : permInversions σ = 0) : σ = 1 := by
  have h_mono : StrictMono σ := by
    intro a b hab
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · exact hlt
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · have h_in : (a, b) ∈ Finset.univ.filter
          (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hab, hgt⟩
      have h_pos : 0 < permInversions σ := Finset.card_pos.mpr ⟨(a, b), h_in⟩
      omega
  apply Equiv.ext
  intro j
  let h_iso := StrictMono.orderIsoOfSurjective σ h_mono σ.surjective
  have h_uniq : h_iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  exact congr_fun (congr_arg DFunLike.coe h_uniq) j

omit [Fintype ι] [DecidableEq ι] in
theorem PermSpacelikeLocality.of_localCommutativity {η : ℂ} {W : WightmanFamily ι}
    (hloc : LocalCommutativity η W) : PermSpacelikeLocality η W := by
  intro n σ
  suffices h_ind : ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), permInversions σ = k →
      ∀ (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ pairwiseSpacelike_n n →
        (∀ x : Fin n → Fin 4 → ℝ, f' (x ∘ σ) = f x) →
        W n α f = η ^ k * W n (α ∘ σ) f' by
    exact h_ind (permInversions σ) σ rfl
  intro k
  induction k with
  | zero =>
    intro σ hk α f f' _hf hf'
    have hσ1 : σ = 1 := perm_eq_one_of_permInversions_zero hk
    subst hσ1
    have hff' : f' = f := by
      ext x
      exact hf' x
    subst hff'
    simp
  | succ m ih =>
    intro σ hk α f f' hf hf'
    have hpos : 0 < permInversions σ := by omega
    obtain ⟨i, hi, hinv⟩ := exists_adjacent_inversion_of_pos hpos
    let s : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
    let τ : Equiv.Perm (Fin n) := σ * s
    have hτ_inv : permInversions τ = m := by
      have h_step := permInversions_mul_adjacent_swap σ i hi hinv
      change permInversions σ = permInversions τ + 1 at h_step
      omega
    let g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := schwartzPermCLM n τ.symm f
    have hg_rel : ∀ x : Fin n → Fin 4 → ℝ, g (x ∘ τ) = f x := by
      intro x
      change f ((x ∘ τ) ∘ τ.symm) = f x
      have h_id : (x ∘ τ) ∘ τ.symm = x := by
        ext j
        simp
      rw [h_id]
    have h_step1 := ih τ hτ_inv α f g hf hg_rel
    have hg_supp : tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ pairwiseSpacelike_n n := by
      apply tsupport_schwartzPermCLM_subset n τ.symm f (pairwiseSpacelike_n n) _ hf
      intro y hy a b hab
      exact hy (τ.symm.symm a) (τ.symm.symm b) (fun h => hab (τ.symm.symm.injective h))
    have hg_adj : tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
        { y | is_spacelike (y i - y ⟨i.val + 1, hi⟩) } := by
      intro y hy
      have hy_pw := hg_supp hy
      have hii' : i ≠ ⟨i.val + 1, hi⟩ := by
        intro h
        have hv := congr_arg Fin.val h
        dsimp at hv
        omega
      exact hy_pw i ⟨i.val + 1, hi⟩ hii'
    have hτs : τ * s = σ := by
      ext j
      simp [τ, s]
    have hf'_rel : ∀ y : Fin n → Fin 4 → ℝ, f' (y ∘ s) = g y := by
      intro y
      have hy_eq : (y ∘ τ.symm) ∘ σ = y ∘ s := by
        ext j
        rw [← hτs]
        simp
      rw [← hy_eq, hf' (y ∘ τ.symm)]
      rfl
    have h_step2 := hloc n i hi (α ∘ τ) g f' hg_adj hf'_rel
    have hα_eq : (α ∘ τ) ∘ s = α ∘ σ := by
      ext j
      rw [← hτs]
      rfl
    rw [h_step1, h_step2, hα_eq, pow_succ]
    ring

def finRevPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

lemma permInversions_finRevPerm (n : ℕ) :
    permInversions (finRevPerm n) = n * (n - 1) / 2 := by
  dsimp [permInversions]
  have h_eq : Finset.univ.filter
      (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ finRevPerm n ij.2 < finRevPerm n ij.1) =
      Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hab
    exact Fin.rev_lt_rev.mpr hab
  rw [h_eq]
  suffices h_all : ∀ k : ℕ,
      (Finset.univ.filter (fun ij : Fin k × Fin k => ij.1 < ij.2)).card = k * (k - 1) / 2 from
    h_all n
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    have h_card : (Finset.univ.filter
        (fun ij : Fin (m + 1) × Fin (m + 1) => ij.1 < ij.2)).card =
        (Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2)).card + m := by
      let S_m := Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2)
      let emb_top : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
        ⟨fun a => (a.castSucc, Fin.last m),
          fun a1 a2 h => Fin.castSucc_injective m (Prod.mk.inj h).1⟩
      let S_top : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.map emb_top
      let emb : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
        ⟨fun ab => (ab.1.castSucc, ab.2.castSucc), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.castSucc_injective m h1) (Fin.castSucc_injective m h2)⟩
      have h_disj : Disjoint (S_m.map emb) S_top := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨a, b⟩, _, hab_eq⟩
        rcases Finset.mem_map.mp h2 with ⟨c, _, hc_eq⟩
        have hy1 : y = b.castSucc := (Prod.mk.inj hab_eq).2.symm
        have hy2 : y = Fin.last m := (Prod.mk.inj hc_eq).2.symm
        have hb_last : b.castSucc = Fin.last m := hy1.symm.trans hy2
        exact Fin.castSucc_lt_last b |>.ne hb_last
      have h_union : Finset.univ.filter
          (fun ij : Fin (m + 1) × Fin (m + 1) => ij.1 < ij.2) = S_m.map emb ∪ S_top := by
        ext ⟨x, y⟩
        dsimp only [S_top]
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hxy
          rcases Fin.eq_castSucc_or_eq_last y with ⟨b, rfl⟩ | rfl
          · have hx_lt : x < b.castSucc := hxy
            rcases Fin.eq_castSucc_or_eq_last x with ⟨a, rfl⟩ | rfl
            · left
              refine ⟨(a, b), ?_, rfl⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mp hx_lt⟩
            · exact absurd hx_lt (not_lt_of_ge (Fin.le_last _))
          · rcases Fin.eq_castSucc_or_eq_last x with ⟨a, rfl⟩ | rfl
            · right
              exact ⟨a, rfl⟩
            · exact absurd hxy (lt_irrefl _)
        · rintro (⟨⟨a, b⟩, hab, heq⟩ | ⟨a, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [Finset.mem_filter] at hab
            exact Fin.castSucc_lt_castSucc_iff.mpr hab.2
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact Fin.castSucc_lt_last a
      rw [h_union, Finset.card_union_of_disjoint h_disj, Finset.card_map]
      have h_top_card : S_top.card = m := by simp [S_top]
      rw [h_top_card]
    rw [h_card, ih]
    rcases m with _ | l
    · simp
    · rcases Nat.even_mul_pred_self (l + 1) with ⟨q, hq⟩
      have h_sub : l + 1 + 1 - 1 = l + 1 := Nat.add_sub_cancel (l + 1) 1
      rw [h_sub]
      have h_prod : (l + 1 + 1) * (l + 1) = (l + 1) * (l + 1 - 1) + 2 * (l + 1) := by
        have h_sub2 : l + 1 - 1 = l := Nat.add_sub_cancel l 1
        rw [h_sub2]
        ring
      rw [h_prod, hq]
      omega

lemma telescope_jost_diff {n : ℕ} (x : Fin n → Fin 4 → ℝ)
    (i : Fin n) (d : ℕ) (hd : i.val + d < n) :
    x i - x ⟨i.val + d, hd⟩ =
      ∑ r : Fin d, (x ⟨i.val + r.val, by omega⟩ - x ⟨i.val + r.val + 1, by omega⟩) := by
  induction d with
  | zero =>
    have h_eq : (⟨i.val + 0, hd⟩ : Fin n) = i := Fin.ext (by simp)
    rw [h_eq, sub_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hm : i.val + m < n := by omega
    have h_ih := ih hm
    ext μ
    have h_ih_μ := congr_fun h_ih μ
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Fin.val_castSucc, Fin.val_last]
      at h_ih_μ ⊢
    have h1 : (⟨i.val + (m + 1), hd⟩ : Fin n) = ⟨i.val + m + 1, by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [h1]
    linarith

lemma jost_points_subset_pairwiseSpacelike (n : ℕ) :
    jost_points_n n ⊆ pairwiseSpacelike_n n := by
  intro x hx i j hij
  suffices h_lt : ∀ a b : Fin n, a < b → is_spacelike (x a - x b) by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h_lt i j hlt
    · exact absurd rfl hij
    · rw [← is_spacelike_neg_iff, neg_sub]
      exact h_lt j i hgt
  intro a b hab
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  let d : ℕ := b.val - a.val
  have hd_pos : 0 < d := by omega
  have hd_lt : a.val + d < n := by
    have : a.val + d = b.val := by omega
    rw [this]
    exact b.isLt
  have hb_eq : (⟨a.val + d, hd_lt⟩ : Fin n) = b := Fin.ext (by dsimp [d]; omega)
  have h_tel := telescope_jost_diff x a d hd_lt
  rw [hb_eq] at h_tel
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_real_pos
  let w : Fin 4 → ℝ := (d : ℝ)⁻¹ • (x a - x b)
  have hw_mem : w ∈ jost_convex_hull n x := by
    have hw_eq : w = ∑ r : Fin d, (d : ℝ)⁻¹ •
        (x ⟨a.val + r.val, by omega⟩ - x ⟨a.val + r.val + 1, by omega⟩) := by
      dsimp [w]
      rw [h_tel, Finset.smul_sum]
    rw [hw_eq]
    apply (jost_convex_hull_convex n x).sum_mem
    · intro r _
      exact inv_nonneg.mpr hd_real_pos.le
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_ne
    · intro r _
      apply subset_convexHull ℝ (jost_differences_n n x)
      exact ⟨⟨a.val + r.val, by omega⟩, by dsimp; omega, rfl⟩
  have hw_sp : is_spacelike w := hx w hw_mem
  have hx_eq : x a - x b = (d : ℝ) • w := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  rw [hx_eq]
  dsimp [is_spacelike] at hw_sp ⊢
  have h_smul : minkowskiInner ((d : ℝ) • w) ((d : ℝ) • w) =
      (d : ℝ) ^ 2 * minkowskiInner w w := by
    simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h_smul]
  exact mul_neg_of_pos_of_neg (pow_pos hd_real_pos 2) hw_sp

omit [Fintype ι] [DecidableEq ι] in
theorem PermSpacelikeLocality.toWeakLocality {η : ℂ} {W : WightmanFamily ι}
    (hperm : PermSpacelikeLocality η W) : WeakLocality η W := by
  intro n α f f' hf hf'
  have hf_pw : tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ pairwiseSpacelike_n n :=
    hf.trans (jost_points_subset_pairwiseSpacelike n)
  have h := hperm n (finRevPerm n) α f f' hf_pw hf'
  rwa [permInversions_finRevPerm n] at h

omit [Fintype ι] [DecidableEq ι] in
theorem LocalCommutativity.toWeakLocality {η : ℂ} {W : WightmanFamily ι}
    (hloc : LocalCommutativity η W) : WeakLocality η W :=
  (PermSpacelikeLocality.of_localCommutativity hloc).toWeakLocality

end

noncomputable def spatialProjCLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj i.succ)

lemma spatialProjCLM_norm_sq (q : Fin 4 → ℝ) :
    ‖spatialProjCLM q‖ ^ 2 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [spatialProjCLM]

noncomputable def spatialBracket (q : Fin 4 → ℝ) : ℝ :=
  (1 + ‖spatialProjCLM q‖ ^ 2) ^ (1 / 2 : ℝ)

lemma spatialBracket_eq_sqrt (q : Fin 4 → ℝ) :
    spatialBracket q = Real.sqrt (1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
  unfold spatialBracket
  rw [spatialProjCLM_norm_sq, Real.sqrt_eq_rpow]
  ring_nf

lemma hasTemperateGrowth_spatialBracket :
    Function.HasTemperateGrowth spatialBracket := by
  unfold spatialBracket
  exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow
    (EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ)).comp spatialProjCLM.hasTemperateGrowth

lemma fderiv_smoothTransition_hasCompactSupport :
    HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra h_not
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h_not
  rcases h_not with h_lt | h_gt
  · have h_ev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h_lt] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    have hf0 : fderiv ℝ Real.smoothTransition x = 0 := by
      rw [h_ev.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    exact hx hf0
  · have h_ev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h_gt] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    have hf0 : fderiv ℝ Real.smoothTransition x = 0 := by
      rw [h_ev.fderiv_eq]
      exact (hasFDerivAt_const (1 : ℝ) x).fderiv
    exact hx hf0

lemma hasTemperateGrowth_smoothTransition :
    Function.HasTemperateGrowth Real.smoothTransition := by
  apply Function.HasTemperateGrowth.of_fderiv (k := 0) (C := 1)
  · apply fderiv_smoothTransition_hasCompactSupport.hasTemperateGrowth
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  · exact (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  · intro x
    rw [pow_zero, mul_one, Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x

noncomputable def coneStepArg (q : Fin 4 → ℝ) : ℝ :=
  3 + q 0 - spatialBracket q

lemma hasTemperateGrowth_coneStepArg :
    Function.HasTemperateGrowth coneStepArg := by
  unfold coneStepArg
  have h0 : Function.HasTemperateGrowth (fun q : Fin 4 → ℝ => q 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ => ℝ) 0).hasTemperateGrowth
  exact ((Function.HasTemperateGrowth.const (3 : ℝ)).add h0).sub hasTemperateGrowth_spatialBracket

lemma continuous_coneStepArg : Continuous coneStepArg :=
  hasTemperateGrowth_coneStepArg.1.continuous

noncomputable def coneSpectralCutoff (n : ℕ) (p : Fin n → Fin 4 → ℝ) : ℝ :=
  comCutoff n 1 Real.zero_lt_one p *
    ∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
      Real.smoothTransition (coneStepArg (partial_sum_p n p k))

lemma hasTemperateGrowth_comCutoff (n : ℕ) :
    Function.HasTemperateGrowth (comCutoff n 1 Real.zero_lt_one) := by
  have h_bump : Function.HasTemperateGrowth (comCutoffBump 1 Real.zero_lt_one) :=
    (comCutoffBump 1 Real.zero_lt_one).hasCompactSupport.hasTemperateGrowth
      (comCutoffBump 1 Real.zero_lt_one).contDiff
  exact h_bump.comp (total_momentum_CLM n).hasTemperateGrowth

lemma hasTemperateGrowth_coneSpectralCutoff (n : ℕ) :
    Function.HasTemperateGrowth (coneSpectralCutoff n) := by
  have h_prod : ∀ s : Finset (Fin n),
      Function.HasTemperateGrowth (fun p : Fin n → Fin 4 → ℝ =>
        ∏ k ∈ s, Real.smoothTransition (coneStepArg (partial_sum_p n p k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact Function.HasTemperateGrowth.const (1 : ℝ)
    | @insert a s' ha ih =>
      have h_factor : Function.HasTemperateGrowth (fun p : Fin n → Fin 4 → ℝ =>
          Real.smoothTransition (coneStepArg (partial_sum_p n p a))) := by
        have h_arg : Function.HasTemperateGrowth (fun p : Fin n → Fin 4 → ℝ =>
            coneStepArg (partial_sum_p n p a)) :=
          hasTemperateGrowth_coneStepArg.comp (partial_sum_p_CLM n a).hasTemperateGrowth
        exact hasTemperateGrowth_smoothTransition.comp h_arg
      have h_eq : (fun p : Fin n → Fin 4 → ℝ =>
            ∏ k ∈ insert a s', Real.smoothTransition (coneStepArg (partial_sum_p n p k))) =
          fun p => Real.smoothTransition (coneStepArg (partial_sum_p n p a)) *
            ∏ k ∈ s', Real.smoothTransition (coneStepArg (partial_sum_p n p k)) := by
        ext p
        exact Finset.prod_insert ha
      rw [h_eq]
      exact h_factor.mul ih
  exact (hasTemperateGrowth_comCutoff n).mul
    (h_prod (Finset.univ.filter (fun k : Fin n => k.val + 1 < n)))

lemma coneSpectralCutoff_nonneg (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    0 ≤ coneSpectralCutoff n p := by
  dsimp [coneSpectralCutoff, comCutoff]
  refine mul_nonneg (comCutoffBump 1 Real.zero_lt_one).nonneg ?_
  exact Finset.prod_nonneg fun k _ => Real.smoothTransition.nonneg _

lemma coneSpectralCutoff_le_one (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    coneSpectralCutoff n p ≤ 1 := by
  dsimp [coneSpectralCutoff, comCutoff]
  have h1 : comCutoffBump 1 Real.zero_lt_one (total_momentum_LM n p) ≤ 1 :=
    (comCutoffBump 1 Real.zero_lt_one).le_one
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
      Real.smoothTransition (coneStepArg (partial_sum_p n p k))) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => Real.smoothTransition.nonneg _)
      (fun k _ => Real.smoothTransition.le_one _)
  have h2_nn : 0 ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
      Real.smoothTransition (coneStepArg (partial_sum_p n p k)) :=
    Finset.prod_nonneg fun k _ => Real.smoothTransition.nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right h1 h2_nn) ?_
  rw [one_mul]
  exact h2

def coneOpenNhd (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { p | total_momentum_LM n p ∈ Metric.ball (0 : Fin 4 → ℝ) 1 ∧
        ∀ k : Fin n, k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) }

lemma isOpen_coneOpenNhd (n : ℕ) : IsOpen (coneOpenNhd n) := by
  have h1 : IsOpen { p : Fin n → Fin 4 → ℝ |
      total_momentum_LM n p ∈ Metric.ball (0 : Fin 4 → ℝ) 1 } :=
    Metric.isOpen_ball.preimage (total_momentum_CLM n).continuous
  have h2 : IsOpen { p : Fin n → Fin 4 → ℝ |
      ∀ k : Fin n, k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) } := by
    have h_eq : { p : Fin n → Fin 4 → ℝ |
        ∀ k : Fin n, k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) } =
        ⋂ k : Fin n, { p | k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) } := by
      ext p
      simp
    rw [h_eq]
    refine isOpen_iInter_of_finite fun k => ?_
    by_cases hk : k.val + 1 < n
    · have h_simp : { p : Fin n → Fin 4 → ℝ |
          k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) } =
          { p | 3 / 2 < coneStepArg (partial_sum_p n p k) } := by
        ext p
        simp [hk]
      rw [h_simp]
      exact isOpen_lt continuous_const
        (continuous_coneStepArg.comp (partial_sum_p_CLM n k).continuous)
    · have h_univ : { p : Fin n → Fin 4 → ℝ |
          k.val + 1 < n → 3 / 2 < coneStepArg (partial_sum_p n p k) } = Set.univ := by
        ext p
        simp [hk]
      rw [h_univ]
      exact isOpen_univ
  exact h1.inter h2

lemma two_le_coneStepArg_of_closed_cone {q : Fin 4 → ℝ} (hq : q ∈ closed_forward_light_cone) :
    2 ≤ coneStepArg q := by
  dsimp [coneStepArg]
  rw [spatialBracket_eq_sqrt]
  have hq0 : 0 ≤ q 0 := hq.1
  have hqq : 0 ≤ minkowskiInner q q := hq.2
  rw [minkowskiInner_explicit] at hqq
  have h_sp : 1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ (q 0 + 1) ^ 2 := by nlinarith
  have h_sqrt : Real.sqrt (1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ≤ q 0 + 1 := by
    have h1 := Real.sqrt_le_sqrt h_sp
    rwa [Real.sqrt_sq (by linarith)] at h1
  linarith

lemma spectralRegion_subset_coneOpenNhd (n : ℕ) :
    spectralRegion n ⊆ coneOpenNhd n := by
  intro p hp
  refine ⟨?_, ?_⟩
  · have h0 : total_momentum_LM n p = 0 := hp.1
    rw [h0]
    exact Metric.mem_ball_self Real.zero_lt_one
  · intro k _hk
    have hq : partial_sum_p n p k ∈ closed_forward_light_cone :=
      closure_forward_light_cone_subset (hp.2 k)
    have h2 := two_le_coneStepArg_of_closed_cone hq
    linarith

lemma coneSpectralCutoff_eq_one_of_mem_coneOpenNhd (n : ℕ) {p : Fin n → Fin 4 → ℝ}
    (hp : p ∈ coneOpenNhd n) :
    coneSpectralCutoff n p = 1 := by
  dsimp [coneSpectralCutoff, comCutoff]
  have h1 : comCutoffBump 1 Real.zero_lt_one (total_momentum_LM n p) = 1 :=
    (comCutoffBump 1 Real.zero_lt_one).one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1)
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
      Real.smoothTransition (coneStepArg (partial_sum_p n p k))) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Finset.mem_filter] at hk
    exact Real.smoothTransition.one_of_one_le (by linarith [hp.2 k hk.2])
  rw [h1, h2, mul_one]

lemma coneSpectralCutoff_support_bounds (n : ℕ) {p : Fin n → Fin 4 → ℝ}
    (hp : p ∈ Function.support (coneSpectralCutoff n)) :
    ‖total_momentum_LM n p‖ ≤ 2 ∧
      ∀ k : Fin n, k.val + 1 < n → 0 < coneStepArg (partial_sum_p n p k) := by
  rw [Function.mem_support] at hp
  dsimp [coneSpectralCutoff] at hp
  have h_com_ne : comCutoff n 1 Real.zero_lt_one p ≠ 0 := left_ne_zero_of_mul hp
  have h_prod_ne : (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
      Real.smoothTransition (coneStepArg (partial_sum_p n p k))) ≠ 0 := right_ne_zero_of_mul hp
  refine ⟨?_, ?_⟩
  · by_contra h_gt
    push Not at h_gt
    apply h_com_ne
    dsimp [comCutoff]
    apply (comCutoffBump 1 Real.zero_lt_one).zero_of_le_dist
    dsimp [comCutoffBump]
    rw [dist_zero_right]
    linarith
  · intro k hk
    by_contra h_le
    push Not at h_le
    apply h_prod_ne
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) ?_
    exact Real.smoothTransition.zero_of_nonpos h_le

lemma shifted_mem_closed_cone_of_coneStepArg_pos {q : Fin 4 → ℝ} (hq : 0 < coneStepArg q) :
    q + (3 : ℝ) • unit_time_vector ∈ closed_forward_light_cone ∧ ‖q‖ ≤ q 0 + 6 := by
  dsimp [coneStepArg] at hq
  rw [spatialBracket_eq_sqrt] at hq
  have h_sqrt_pos : 0 < Real.sqrt (1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hq0_pos : 0 < q 0 + 3 := by linarith
  have h_lt_sq : 1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 < (q 0 + 3) ^ 2 := by
    have h1 : Real.sqrt (1 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) < q 0 + 3 := by linarith
    have h2 := pow_lt_pow_left₀ h1 (le_of_lt h_sqrt_pos) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hu0 : unit_time_vector 0 = 1 := rfl
  have hu1 : unit_time_vector 1 = 0 := rfl
  have hu2 : unit_time_vector 2 = 0 := rfl
  have hu3 : unit_time_vector 3 = 0 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0]
    linarith
  · rw [minkowskiInner_explicit]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0, hu1, hu2, hu3]
    nlinarith
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro μ
    fin_cases μ
    · dsimp
      rw [abs_le]
      constructor <;> linarith
    · dsimp
      rw [abs_le]
      have h1 : q 1 ^ 2 ≤ (q 0 + 3) ^ 2 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
      constructor <;> nlinarith
    · dsimp
      rw [abs_le]
      have h2 : q 2 ^ 2 ≤ (q 0 + 3) ^ 2 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 3)]
      constructor <;> nlinarith
    · dsimp
      rw [abs_le]
      have h3 : q 3 ^ 2 ≤ (q 0 + 3) ^ 2 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
      constructor <;> nlinarith

lemma partial_sum_p_zero_idx {n : ℕ} (hn : 0 < n) (p : Fin n → Fin 4 → ℝ) :
    partial_sum_p n p ⟨0, hn⟩ = p ⟨0, hn⟩ := by
  dsimp [partial_sum_p]
  have h_filt : Finset.univ.filter (fun i : Fin n => i ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hi))
    · rintro rfl
      exact le_rfl
  rw [h_filt, Finset.sum_singleton]

lemma partial_sum_p_succ_sub {n : ℕ} (p : Fin n → Fin 4 → ℝ) (k : ℕ) (hk : k + 1 < n) :
    partial_sum_p n p ⟨k + 1, hk⟩ - partial_sum_p n p ⟨k, by omega⟩ = p ⟨k + 1, hk⟩ := by
  dsimp [partial_sum_p]
  have h_ins : Finset.univ.filter (fun i : Fin n => i ≤ ⟨k + 1, hk⟩) =
      insert (⟨k + 1, hk⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i ≤ ⟨k, by omega⟩)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  have h_not : (⟨k + 1, hk⟩ : Fin n) ∉
      Finset.univ.filter (fun i : Fin n => i ≤ ⟨k, by omega⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  rw [h_ins, Finset.sum_insert h_not, add_sub_cancel_right]

lemma partial_sum_p_last_eq_total {m : ℕ} (p : Fin (m + 1) → Fin 4 → ℝ) :
    partial_sum_p (m + 1) p (Fin.last m) = total_momentum_LM (m + 1) p := by
  dsimp [partial_sum_p, total_momentum_LM]
  have h_all : Finset.univ.filter (fun i : Fin (m + 1) => i ≤ Fin.last m) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [h_all]

lemma norm_p_le_on_coneSpectralCutoff_support {n : ℕ} (hn : ¬ n ≤ 1)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ Function.support (coneSpectralCutoff n)) :
    ‖p‖ ≤ (2 + 12 * (n : ℝ)) +
      2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val + 1 < n),
        (partial_sum_p n p k 0 + 3) := by
  obtain ⟨htot, hstep⟩ := coneSpectralCutoff_support_bounds n hp
  let S := Finset.univ.filter (fun k : Fin n => k.val + 1 < n)
  have h_term_nn : ∀ k ∈ S, 0 ≤ partial_sum_p n p k 0 + 3 := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have h_sh := (shifted_mem_closed_cone_of_coneStepArg_pos (hstep k hk.2)).1.1
    simp [unit_time_vector] at h_sh
    linarith
  have h_sum_nn : 0 ≤ ∑ k ∈ S, (partial_sum_p n p k 0 + 3) :=
    Finset.sum_nonneg h_term_nn
  have h_Q_le : ∀ k : Fin n, (hk : k.val + 1 < n) →
      ‖partial_sum_p n p k‖ ≤ (∑ r ∈ S, (partial_sum_p n p r 0 + 3)) + 3 := by
    intro k hk
    have h_q := (shifted_mem_closed_cone_of_coneStepArg_pos (hstep k hk)).2
    have h_in : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have h_single : partial_sum_p n p k 0 + 3 ≤ ∑ r ∈ S, (partial_sum_p n p r 0 + 3) :=
      Finset.single_le_sum h_term_nn h_in
    linarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hn2 : 2 ≤ n := by omega
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq, ← partial_sum_p_zero_idx (by omega) p]
    have h1 := h_Q_le ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only [S] at h1 h_sum_nn
    have hn_nn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hj_eq : j = ⟨k + 1, by omega⟩ := Fin.ext hk_eq
    rw [hj_eq, ← partial_sum_p_succ_sub p k (by omega)]
    by_cases hj_lt : k + 1 + 1 < n
    · have h1 := h_Q_le ⟨k + 1, by omega⟩ (by dsimp; exact hj_lt)
      have h2 := h_Q_le ⟨k, by omega⟩ (by dsimp; omega)
      dsimp only [S] at h1 h2 h_sum_nn
      have h_tri := norm_sub_le (partial_sum_p n p ⟨k + 1, by omega⟩)
        (partial_sum_p n p ⟨k, by omega⟩)
      have hn_nn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    · have hn_eq : n = k + 2 := by omega
      subst hn_eq
      have h_last : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
      rw [h_last, partial_sum_p_last_eq_total]
      have h2 := h_Q_le ⟨k, by omega⟩ (by dsimp; omega)
      dsimp only [S] at h2 h_sum_nn
      have h_tri := norm_sub_le (total_momentum_LM (k + 2) p)
        (partial_sum_p (k + 2) p ⟨k, by omega⟩)
      have hn_nn : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hn2
      linarith

lemma abel_summation_minkowskiInner_general (m : ℕ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (z : Fin (m + 1) → Fin 4 → ℂ) :
    ∑ j : Fin (m + 1), minkowskiInner (p j) (fun μ => (z j μ).im) =
      - totalConePairing (m + 1) p z +
        minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im) := by
  let p_ext : ℕ → Fin 4 → ℝ := fun j => if hj : j < m + 1 then p ⟨j, hj⟩ else 0
  let v_ext : ℕ → Fin 4 → ℝ := fun j => if hj : j < m + 1 then (fun μ => (z ⟨j, hj⟩ μ).im) else 0
  have hp_ext (j : Fin (m + 1)) : p_ext j.val = p j := dite_eq_left j.isLt
  have hv_ext (j : Fin (m + 1)) : v_ext j.val = (fun μ => (z j μ).im) := dite_eq_left j.isLt
  have h_abel_comp (μ : Fin 4) :=
    abel_summation_step m (fun j => p_ext j μ) (fun j => v_ext j μ)
  have h_tot_ext : (∑ j ∈ Finset.range (m + 1), p_ext j) = total_momentum_LM (m + 1) p := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => hp_ext j)
  have hv_m : v_ext m = (fun μ => (z (Fin.last m) μ).im) := dite_eq_left (Nat.lt_succ_self m)
  have h_rhs : (∑ j : Fin (m + 1), minkowskiInner (p j) (fun μ => (z j μ).im)) =
      ∑ j ∈ Finset.range (m + 1), minkowskiInner (p_ext j) (v_ext j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [hp_ext j, hv_ext j]
  have h_lhs_eq : - totalConePairing (m + 1) p z =
      ∑ i ∈ Finset.range m,
        minkowskiInner (∑ j ∈ Finset.range (i + 1), p_ext j) (v_ext i - v_ext (i + 1)) := by
    rw [totalConePairing_succ, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_lt : i.val < m + 1 := lt_trans i.isLt (Nat.lt_succ_self m)
    have hi1_lt : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    have h_part : partial_sum_p (m + 1) p i.castSucc =
        ∑ j ∈ Finset.range (i.val + 1), p_ext j := by
      have h1 := partial_sum_p_eq (m + 1) p i.castSucc p_ext hp_ext
      rwa [Fin.val_castSucc] at h1
    have hv_sub : v_ext i.val - v_ext (i.val + 1) =
        - diff_im (m + 1) z i.castSucc hi1_lt := by
      have h1 : v_ext i.val = fun μ => (z i.castSucc μ).im := dite_eq_left hi_lt
      have h2 : v_ext (i.val + 1) = fun μ => (z ⟨i.val + 1, hi1_lt⟩ μ).im := dite_eq_left hi1_lt
      rw [h1, h2]
      exact sub_im_eq_neg_diff_im (m + 1) z i.castSucc hi1_lt
    rw [h_part, hv_sub, minkowskiInner_neg_right]
  rw [h_rhs, h_lhs_eq, ← h_tot_ext, ← hv_m]
  simp_rw [minkowskiInner_explicit, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_apply]
  have h0 := (h_abel_comp 0).symm
  have h1 := (h_abel_comp 1).symm
  have h2 := (h_abel_comp 2).symm
  have h3 := (h_abel_comp 3).symm
  linarith

lemma cone_vladimirov_kernel_exp_decay {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ∃ (c_z B_z : ℝ), 0 < c_z ∧ ∀ p ∈ Function.support (coneSpectralCutoff n),
      ‖vladimirov_kernel n z p‖ ≤ Real.exp (B_z - c_z * ‖p‖) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let γ_z : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin m => coneGap (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)))
  have hγ_pos : 0 < γ_z := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact coneGap_pos _ (hz i.castSucc (Nat.succ_lt_succ i.isLt))
  let S_v : ℝ := ∑ i : Fin m, 3 * (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) 0
  let B_z : ℝ := 8 * ‖z‖ + S_v + (γ_z / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ))
  refine ⟨γ_z / 2, B_z, by positivity, ?_⟩
  intro p hp
  rw [vladimirov_kernel_norm]
  apply Real.exp_le_exp.mpr
  rw [abel_summation_minkowskiInner_general m p z]
  obtain ⟨htot, hstep⟩ := coneSpectralCutoff_support_bounds (m + 1) hp
  have h_last_bound :
      minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im) ≤ 8 * ‖z‖ := by
    have h1 := minkowskiInner_le_norm (total_momentum_LM (m + 1) p)
      (fun μ => (z (Fin.last m) μ).im)
    have h_im_norm : ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖ ≤ ‖z‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
      intro μ
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (z (Fin.last m) μ)).trans
        ((norm_le_pi_norm (z (Fin.last m)) μ).trans (norm_le_pi_norm z (Fin.last m)))
    have h_le_abs := le_abs_self
      (minkowskiInner (total_momentum_LM (m + 1) p) (fun μ => (z (Fin.last m) μ).im))
    have h_prod : 4 * ‖total_momentum_LM (m + 1) p‖ *
        ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖ ≤ 8 * ‖z‖ := by
      calc 4 * ‖total_momentum_LM (m + 1) p‖ * ‖(fun μ : Fin 4 => (z (Fin.last m) μ).im)‖
          ≤ 4 * 2 * ‖z‖ := by gcongr
        _ = 8 * ‖z‖ := by ring
    linarith
  rw [totalConePairing_succ]
  have h_each : ∀ i : Fin m,
      - minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
          (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) ≤
        3 * (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) 0 -
          γ_z * (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
    intro i
    let q := partial_sum_p (m + 1) p i.castSucc
    let v := diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)
    have hq_cone := (shifted_mem_closed_cone_of_coneStepArg_pos
      (hstep i.castSucc (Nat.succ_lt_succ i.isLt))).1
    have h_gap := minkowskiInner_ge_coneGap v (q + (3 : ℝ) • unit_time_vector) hq_cone
    have h_lin : minkowskiInner (q + (3 : ℝ) • unit_time_vector) v =
        minkowskiInner q v + 3 * v 0 := by
      simp [minkowskiInner_explicit, unit_time_vector]
      ring
    have h_q0 : (q + (3 : ℝ) • unit_time_vector) 0 = q 0 + 3 := by
      simp [unit_time_vector]
    rw [h_lin, h_q0] at h_gap
    have hq0_nn : 0 ≤ q 0 + 3 := by
      have h0 := hq_cone.1
      rwa [h_q0] at h0
    have hγ_le : γ_z ≤ coneGap v := Finset.inf'_le _ (Finset.mem_univ i)
    have h_mul : γ_z * (q 0 + 3) ≤ coneGap v * (q 0 + 3) :=
      mul_le_mul_of_nonneg_right hγ_le hq0_nn
    linarith
  have h_sum_neg : - (∑ i : Fin m, minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
        (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt))) ≤
      S_v - γ_z * ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
    rw [← Finset.sum_neg_distrib]
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_each i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum Finset.univ _ γ_z] at h1
    exact h1
  have h_filt_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.val + 1 < m + 1),
        (partial_sum_p (m + 1) p k 0 + 3)) =
      ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
    refine Finset.sum_bij (fun (k : Fin (m + 1)) hk => ⟨k.val, by
        rw [Finset.mem_filter] at hk
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k1 _ k2 _ h => by
        have hv := congr_arg Fin.val h
        dsimp at hv
        exact Fin.ext hv)
      (fun i _ => ⟨i.castSucc, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.succ_lt_succ i.isLt⟩, Fin.ext rfl⟩)
      (fun k _ => by
        congr 2)
  have h_norm_p := norm_p_le_on_coneSpectralCutoff_support hn hp
  rw [h_filt_eq] at h_norm_p
  have h_mul_p : (γ_z / 2) * ‖p‖ ≤ (γ_z / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ)) +
      γ_z * ∑ i : Fin m, (partial_sum_p (m + 1) p i.castSucc 0 + 3) := by
    have h1 := mul_le_mul_of_nonneg_left h_norm_p (by positivity : 0 ≤ γ_z / 2)
    linarith
  have hB_def : B_z = 8 * ‖z‖ + S_v + (γ_z / 2) * (2 + 12 * ((m + 1 : ℕ) : ℝ)) := rfl
  linarith [hB_def]

noncomputable def cone_psi (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  ((coneSpectralCutoff n p : ℝ) : ℂ) * vladimirov_kernel n z p

lemma cone_psi_contDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (cone_psi n z) := by
  unfold cone_psi
  have h_cut : ContDiff ℝ (⊤ : ℕ∞) (fun p => ((coneSpectralCutoff n p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hasTemperateGrowth_coneSpectralCutoff n).1
  exact h_cut.mul (vladimirov_kernel_contDiff n z)

lemma poly_mul_neg_exp_bounded (k : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k * Real.exp (-α * r) ≤ M := by
  let M : ℝ := (2 : ℝ) ^ k * (1 + (k.factorial : ℝ) / α ^ k)
  refine ⟨M, by positivity, ?_⟩
  intro r hr
  have h1 := pow_one_add_le_two_pow_mul r hr k k le_rfl
  have h_rk : r ^ k * Real.exp (-α * r) ≤ (k.factorial : ℝ) / α ^ k := by
    have hαr : 0 ≤ α * r := mul_nonneg hα.le hr
    have h_term : (α * r) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * r) := by
      have h_in : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
      have h_le_sum : (α * r) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (α * r) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hαr i) (Nat.cast_nonneg _)) h_in
      exact h_le_sum.trans (Real.sum_le_exp_of_nonneg hαr (k + 1))
    have h_exp_mul : Real.exp (α * r) * Real.exp (-α * r) = 1 := by
      rw [← Real.exp_add]
      simp
    have h_mul := mul_le_mul_of_nonneg_right h_term (Real.exp_pos (-α * r)).le
    rw [h_exp_mul, mul_pow] at h_mul
    have h_pos_fac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h_pos_ak : (0 : ℝ) < α ^ k := pow_pos hα k
    rw [div_mul_eq_mul_div, div_le_one h_pos_fac] at h_mul
    rw [le_div_iff₀ h_pos_ak]
    linarith
  have h_exp_le : Real.exp (-α * r) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  calc (1 + r) ^ k * Real.exp (-α * r)
      ≤ (2 ^ k * (1 + r ^ k)) * Real.exp (-α * r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ k * (Real.exp (-α * r) + r ^ k * Real.exp (-α * r)) := by ring
    _ ≤ 2 ^ k * (1 + (k.factorial : ℝ) / α ^ k) := by
        gcongr

lemma cone_psi_tsupport_subset (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    tsupport (cone_psi n z) ⊆ tsupport (coneSpectralCutoff n) := by
  apply closure_mono
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  dsimp [cone_psi]
  rw [h0, Complex.ofReal_zero, zero_mul]

lemma cone_psi_iteratedFDeriv_exp_decay {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ∃ c_z : ℝ, 0 < c_z ∧ ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ p : Fin n → Fin 4 → ℝ,
        ‖iteratedFDeriv ℝ m (cone_psi n z) p‖ ≤ A * Real.exp (-c_z * ‖p‖) := by
  obtain ⟨c0, B_z, hc0_pos, h_ker_supp⟩ := cone_vladimirov_kernel_exp_decay hn hz
  have h_ker_tsupp : ∀ p ∈ tsupport (coneSpectralCutoff n),
      ‖vladimirov_kernel n z p‖ ≤ Real.exp (B_z - c0 * ‖p‖) := by
    have h_closed : IsClosed { p : Fin n → Fin 4 → ℝ |
        ‖vladimirov_kernel n z p‖ ≤ Real.exp (B_z - c0 * ‖p‖) } :=
      isClosed_le (vladimirov_kernel_contDiff n z).continuous.norm
        (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_norm)))
    exact closure_minimal (fun p hp => h_ker_supp p hp) h_closed
  refine ⟨c0 / 2, by positivity, ?_⟩
  intro m
  let cutC : (Fin n → Fin 4 → ℝ) → ℂ := fun p => ((coneSpectralCutoff n p : ℝ) : ℂ)
  have h_cut_temp : Function.HasTemperateGrowth cutC :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_coneSpectralCutoff n)
  obtain ⟨k_c, C_c, hCc_nn, h_cut_deriv⟩ := h_cut_temp.norm_iteratedFDeriv_le_uniform m
  obtain ⟨M_poly, hM_nn, hM_poly⟩ := poly_mul_neg_exp_bounded k_c (c0 / 2) (by positivity)
  let A : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C_c * M_poly * Real.exp B_z * ‖vladimirov_phase_CLM n z‖ ^ (m - i)
  refine ⟨A, Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
  intro p
  by_cases hp_ts : p ∈ tsupport (coneSpectralCutoff n)
  · have h_le := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := cutC) (g := vladimirov_kernel n z)
      (n := m) (N := (⊤ : ℕ∞)) h_cut_temp.1 (vladimirov_kernel_contDiff n z) p
      (WithTop.coe_le_coe.mpr le_top)
    have h_eq : (fun q => cutC q * vladimirov_kernel n z q) = cone_psi n z := rfl
    rw [h_eq] at h_le
    refine h_le.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hf_i := h_cut_deriv i (by omega) p
    have hg_i : ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖ ≤
        Real.exp (B_z - c0 * ‖p‖) * ‖vladimirov_phase_CLM n z‖ ^ (m - i) := by
      have h_comp : vladimirov_kernel n z = Complex.exp ∘ (vladimirov_phase_CLM n z) := rfl
      rw [h_comp]
      have h1 := norm_iteratedFDeriv_comp_clm_le (vladimirov_phase_CLM n z)
        Complex.exp Complex.contDiff_exp p (m - i)
      rw [norm_iteratedFDeriv_real_exp, ← Complex.norm_exp] at h1
      have h2 : ‖Complex.exp (vladimirov_phase_CLM n z p)‖ ≤ Real.exp (B_z - c0 * ‖p‖) :=
        h_ker_tsupp p hp_ts
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h_exp_split : Real.exp (B_z - c0 * ‖p‖) =
        Real.exp B_z * Real.exp (-(c0 / 2) * ‖p‖) * Real.exp (-(c0 / 2) * ‖p‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h_poly_bound := hM_poly ‖p‖ (norm_nonneg p)
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ *
          ‖iteratedFDeriv ℝ (m - i) (vladimirov_kernel n z) p‖
        ≤ (m.choose i : ℝ) * (C_c * (1 + ‖p‖) ^ k_c) *
          (Real.exp (B_z - c0 * ‖p‖) * ‖vladimirov_phase_CLM n z‖ ^ (m - i)) := by
            have h_a : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i cutC p‖ ≤
                (m.choose i : ℝ) * (C_c * (1 + ‖p‖) ^ k_c) :=
              mul_le_mul_of_nonneg_left hf_i (Nat.cast_nonneg _)
            exact mul_le_mul h_a hg_i (norm_nonneg _) (by positivity)
      _ = ((m.choose i : ℝ) * C_c * Real.exp B_z * ‖vladimirov_phase_CLM n z‖ ^ (m - i) *
            Real.exp (-(c0 / 2) * ‖p‖)) *
          ((1 + ‖p‖) ^ k_c * Real.exp (-(c0 / 2) * ‖p‖)) := by
            rw [h_exp_split]
            ring
      _ ≤ ((m.choose i : ℝ) * C_c * Real.exp B_z * ‖vladimirov_phase_CLM n z‖ ^ (m - i) *
            Real.exp (-(c0 / 2) * ‖p‖)) * M_poly :=
            mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
      _ = (m.choose i : ℝ) * C_c * M_poly * Real.exp B_z *
            ‖vladimirov_phase_CLM n z‖ ^ (m - i) * Real.exp (-(c0 / 2) * ‖p‖) := by ring
  · have hp_not : p ∉ tsupport (cone_psi n z) := fun h => hp_ts (cone_psi_tsupport_subset n z h)
    have h_zero : iteratedFDeriv ℝ m (cone_psi n z) p = 0 := by
      by_contra h_ne
      exact hp_not (support_iteratedFDeriv_subset m (Function.mem_support.mpr h_ne))
    rw [h_zero, norm_zero]
    positivity

noncomputable def cone_psi_schwartz (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ where
  toFun := cone_psi n z
  smooth' := cone_psi_contDiff n z
  decay' k m := by
    obtain ⟨c_z, hc_pos, h_dec⟩ := cone_psi_iteratedFDeriv_exp_decay hn hz
    obtain ⟨A, hA_nn, hA⟩ := h_dec m
    obtain ⟨M_k, hMk_nn, hMk⟩ := poly_mul_neg_exp_bounded k c_z hc_pos
    refine ⟨A * M_k, fun p => ?_⟩
    have h_pk : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
    calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (cone_psi n z) p‖
        ≤ (1 + ‖p‖) ^ k * (A * Real.exp (-c_z * ‖p‖)) :=
          mul_le_mul h_pk (hA p) (norm_nonneg _) (by positivity)
      _ = A * ((1 + ‖p‖) ^ k * Real.exp (-c_z * ‖p‖)) := by ring
      _ ≤ A * M_k := mul_le_mul_of_nonneg_left (hMk ‖p‖ (norm_nonneg p)) hA_nn

open Classical in
noncomputable def cone_psi_schwartz_total (n : ℕ) (hn : ¬ n ≤ 1) (w : Fin n → Fin 4 → ℂ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  if hw : w ∈ forward_tube_n n then cone_psi_schwartz n hn w hw else 0

open Classical in
lemma cone_psi_schwartz_total_eq {n : ℕ} (hn : ¬ n ≤ 1)
    {w : Fin n → Fin 4 → ℂ} (hw : w ∈ forward_tube_n n) :
    cone_psi_schwartz_total n hn w = cone_psi_schwartz n hn w hw := by
  unfold cone_psi_schwartz_total
  exact dite_eq_left hw

noncomputable def cone_H {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  if hn : n ≤ 1 then vladimirov_H W n α z
  else W n α (invMinkowskiFourierCLM n (cone_psi_schwartz_total n hn z))

lemma taylor_kernel_1d_contDiff_complex : ContDiff ℂ (⊤ : ℕ∞) taylor_kernel_1d :=
  (Complex.contDiff_exp.sub contDiff_const).sub contDiff_id

lemma deriv_taylor_kernel_1d : deriv taylor_kernel_1d = fun w => Complex.exp w - 1 := by
  ext w
  have h1 : HasDerivAt Complex.exp (Complex.exp w) w := Complex.hasDerivAt_exp w
  have h2 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 w := hasDerivAt_const w 1
  have h3 : HasDerivAt (fun z : ℂ => z) 1 w := hasDerivAt_id w
  have h := (h1.sub h2).sub h3
  rw [sub_zero] at h
  exact h.deriv

lemma deriv_exp_sub_one : deriv (fun w : ℂ => Complex.exp w - 1) = Complex.exp := by
  ext w
  have h := (Complex.hasDerivAt_exp w).sub (hasDerivAt_const w (1 : ℂ))
  rw [sub_zero] at h
  exact h.deriv

lemma norm_iteratedFDeriv_real_taylor_kernel_1d (j : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ j taylor_kernel_1d w‖ = ‖iteratedDeriv j taylor_kernel_1d w‖ := by
  have h_cont : ContDiffAt ℂ j taylor_kernel_1d w :=
    (taylor_kernel_1d_contDiff_complex.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h_eq := (ContDiffAt.restrictScalars_iteratedFDeriv
    (𝕜 := ℝ) (𝕜' := ℂ) (n := j) h_cont).symm
  rw [h_eq, Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

lemma norm_taylor_kernel_comp_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (taylor_kernel_1d ∘ L) p‖ ≤
      3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by
  have h_comp := norm_iteratedFDeriv_comp_clm_le L taylor_kernel_1d taylor_kernel_1d_contDiff p j
  rw [norm_iteratedFDeriv_real_taylor_kernel_1d] at h_comp
  refine h_comp.trans ?_
  have hLp : ‖L p‖ ≤ ‖L‖ * ‖p‖ := L.le_opNorm p
  have hexp_le : Real.exp ‖L p‖ ≤ Real.exp (‖L‖ * ‖p‖) := Real.exp_le_exp.mpr hLp
  have hexp_re : ‖Complex.exp (L p)‖ ≤ Real.exp ‖L p‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm (L p)))
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp (‖L‖ * ‖p‖) :=
    Real.one_le_exp (mul_nonneg (norm_nonneg L) (norm_nonneg p))
  rcases j with _ | _ | i
  · simp only [iteratedDeriv_zero, pow_zero, mul_one]
    by_cases hw : ‖L p‖ ≤ 1
    · have h1 : ‖taylor_kernel_1d (L p)‖ ≤ ‖L p‖ ^ 2 := exp_sub_one_sub_id_bound (L p) hw
      have h2 : ‖L p‖ ^ 2 ≤ ‖L‖ ^ 2 * (1 + ‖p‖) ^ 2 := by
        calc ‖L p‖ ^ 2 ≤ (‖L‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLp 2
          _ = ‖L‖ ^ 2 * ‖p‖ ^ 2 := mul_pow _ _ 2
          _ ≤ ‖L‖ ^ 2 * (1 + ‖p‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
                (sq_nonneg _)
      have h3 : (1 : ℝ) ≤ 3 * Real.exp (‖L‖ * ‖p‖) := by linarith
      nlinarith [sq_nonneg ‖L‖, sq_nonneg (1 + ‖p‖)]
    · push Not at hw
      have h_tri : ‖taylor_kernel_1d (L p)‖ ≤ ‖Complex.exp (L p)‖ + 1 + ‖L p‖ := by
        dsimp [taylor_kernel_1d]
        calc ‖Complex.exp (L p) - 1 - L p‖
            ≤ ‖Complex.exp (L p) - 1‖ + ‖L p‖ := norm_sub_le _ _
          _ ≤ ‖Complex.exp (L p)‖ + ‖(1 : ℂ)‖ + ‖L p‖ := by
              linarith [norm_sub_le (Complex.exp (L p)) 1]
          _ = ‖Complex.exp (L p)‖ + 1 + ‖L p‖ := by simp
      have h_add_exp : ‖L p‖ + 1 ≤ Real.exp ‖L p‖ := Real.add_one_le_exp ‖L p‖
      have h_le2 : ‖taylor_kernel_1d (L p)‖ ≤ 2 * Real.exp ‖L p‖ := by linarith
      have h_sq1 : 1 ≤ ‖L p‖ ^ 2 := by nlinarith
      have h_lp_sq : ‖L p‖ ^ 2 ≤ ‖L‖ ^ 2 * (1 + ‖p‖) ^ 2 := by
        calc ‖L p‖ ^ 2 ≤ (‖L‖ * ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLp 2
          _ = ‖L‖ ^ 2 * ‖p‖ ^ 2 := mul_pow _ _ 2
          _ ≤ ‖L‖ ^ 2 * (1 + ‖p‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
                (sq_nonneg _)
      calc ‖taylor_kernel_1d (L p)‖
          ≤ 2 * Real.exp ‖L p‖ := h_le2
        _ ≤ 2 * ‖L p‖ ^ 2 * Real.exp ‖L p‖ := by nlinarith [Real.exp_pos ‖L p‖]
        _ ≤ 3 * (‖L‖ ^ 2 * (1 + ‖p‖) ^ 2) * Real.exp (‖L‖ * ‖p‖) := by
            have h_a : 2 * ‖L p‖ ^ 2 ≤ 3 * (‖L‖ ^ 2 * (1 + ‖p‖) ^ 2) := by linarith
            exact mul_le_mul h_a hexp_le (Real.exp_pos _).le (by positivity)
        _ = 3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by ring
  · rw [iteratedDeriv_one, deriv_taylor_kernel_1d, pow_one]
    by_cases hw : ‖L p‖ ≤ 1
    · have h1 : ‖Complex.exp (L p) - 1‖ ≤ 2 * ‖L p‖ := Complex.norm_exp_sub_one_le hw
      have h2 : (2 * ‖L p‖) * ‖L‖ ≤ 2 * ‖p‖ * ‖L‖ ^ 2 := by
        calc (2 * ‖L p‖) * ‖L‖ ≤ (2 * (‖L‖ * ‖p‖)) * ‖L‖ := by gcongr
          _ = 2 * ‖p‖ * ‖L‖ ^ 2 := by ring
      have h3 : 2 * ‖p‖ ≤ 3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖) := by
        have h_quad : 2 * ‖p‖ ≤ 3 * (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
        nlinarith [sq_nonneg (1 + ‖p‖)]
      calc ‖Complex.exp (L p) - 1‖ * ‖L‖
          ≤ (2 * ‖L p‖) * ‖L‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg L)
        _ ≤ (2 * ‖p‖) * ‖L‖ ^ 2 := h2
        _ ≤ (3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖)) * ‖L‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = 3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by ring
    · push Not at hw
      have h_tri : ‖Complex.exp (L p) - 1‖ ≤ 2 * Real.exp ‖L p‖ := by
        have h1 : ‖Complex.exp (L p) - 1‖ ≤ ‖Complex.exp (L p)‖ + 1 := by
          simpa using norm_sub_le (Complex.exp (L p)) 1
        have h2 : (1 : ℝ) ≤ Real.exp ‖L p‖ := Real.one_le_exp (norm_nonneg _)
        linarith
      have h_mul1 : 2 * Real.exp ‖L p‖ ≤ 2 * ‖L p‖ * Real.exp ‖L p‖ := by
        nlinarith [Real.exp_pos ‖L p‖]
      have h_p_le : 2 * ‖p‖ ≤ 3 * (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
      calc ‖Complex.exp (L p) - 1‖ * ‖L‖
          ≤ (2 * ‖L p‖ * Real.exp ‖L p‖) * ‖L‖ :=
            mul_le_mul_of_nonneg_right (h_tri.trans h_mul1) (norm_nonneg L)
        _ ≤ (2 * (‖L‖ * ‖p‖) * Real.exp (‖L‖ * ‖p‖)) * ‖L‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg L)
            exact mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
        _ = (2 * ‖p‖) * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by ring
        _ ≤ (3 * (1 + ‖p‖) ^ 2) * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by gcongr
  · have h_id : iteratedDeriv (i + 2) taylor_kernel_1d (L p) = Complex.exp (L p) := by
      rw [show i + 2 = i + 1 + 1 from rfl, iteratedDeriv_succ', deriv_taylor_kernel_1d,
        iteratedDeriv_succ', deriv_exp_sub_one]
      exact iteratedDeriv_cexp i (L p)
    rw [h_id]
    have h_pow : ‖L‖ ^ (i + 2) ≤ ‖L‖ ^ 2 := by
      rw [pow_add]
      have hi1 : ‖L‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
      exact mul_le_of_le_one_left (sq_nonneg _) hi1
    have h_one_le : (1 : ℝ) ≤ 3 * (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
    calc ‖Complex.exp (L p)‖ * ‖L‖ ^ (i + 2)
        ≤ Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 :=
          mul_le_mul (hexp_re.trans hexp_le) h_pow (pow_nonneg (norm_nonneg L) _)
            (Real.exp_pos _).le
      _ = 1 * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by ring
      _ ≤ 3 * (1 + ‖p‖) ^ 2 * Real.exp (‖L‖ * ‖p‖) * ‖L‖ ^ 2 := by gcongr

noncomputable def cone_iter_psi_schwartz (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (y : Fin n → Fin 4 → ℂ) (k : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => (vladimirov_phase_CLM n y p) ^ k)
    (cone_psi_schwartz n hn z hz)

lemma cone_iter_psi_schwartz_apply (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (y : Fin n → Fin 4 → ℂ) (k : ℕ) (p : Fin n → Fin 4 → ℝ) :
    cone_iter_psi_schwartz n hn z hz y k p =
      (vladimirov_phase_CLM n y p) ^ k * cone_psi n z p := by
  dsimp [cone_iter_psi_schwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply (vladimirov_phase_clm_pow_temperate n y k)]
  rfl

noncomputable def cone_deriv_T_CLM (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin n × Fin 4,
    (T (cone_iter_psi_schwartz n hn z hz (vladimirov_basis n i) 1)) •
      ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) i.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) i.1))

lemma cone_deriv_T_CLM_apply (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (y : Fin n → Fin 4 → ℂ) :
    cone_deriv_T_CLM n hn z hz T y = T (cone_iter_psi_schwartz n hn z hz y 1) := by
  dsimp [cone_deriv_T_CLM]
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h_sum_eq : (∑ i : Fin n × Fin 4,
      y i.1 i.2 • cone_iter_psi_schwartz n hn z hz (vladimirov_basis n i) 1) =
      cone_iter_psi_schwartz n hn z hz y 1 := by
    ext p
    have h_ev := map_sum (schwartz_eval n p)
      (fun i : Fin n × Fin 4 =>
        y i.1 i.2 • cone_iter_psi_schwartz n hn z hz (vladimirov_basis n i) 1) Finset.univ
    change (schwartz_eval n p) (∑ i, _) = _
    rw [h_ev]
    dsimp [schwartz_eval]
    simp_rw [_root_.smul_apply, smul_eq_mul, cone_iter_psi_schwartz_apply, pow_one,
      vladimirov_phase_clm_eq_phase_z_clm, ← mul_assoc, ← Finset.sum_mul]
    rw [← vladimirov_phase_basis_expansion n p y]
  rw [← h_sum_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

lemma cone_psi_rem_funext (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (x' : Fin n → Fin 4 → ℂ) (hx' : x' ∈ forward_tube_n n) :
    ⇑(cone_psi_schwartz n hn x' hx' - cone_psi_schwartz n hn z hz -
        cone_iter_psi_schwartz n hn z hz (x' - z) 1) =
      fun p => cone_psi n z p * (taylor_kernel_1d ∘ vladimirov_phase_CLM n (x' - z)) p := by
  ext p
  simp only [_root_.sub_apply, cone_iter_psi_schwartz_apply, pow_one, Function.comp_apply]
  change cone_psi n x' p - cone_psi n z p - vladimirov_phase_CLM n (x' - z) p * cone_psi n z p =
    cone_psi n z p * taylor_kernel_1d (vladimirov_phase_CLM n (x' - z) p)
  dsimp [cone_psi, taylor_kernel_1d]
  have h_ker : vladimirov_kernel n x' p =
      vladimirov_kernel n z p * Complex.exp (vladimirov_phase_CLM n (x' - z) p) := by
    have h_add : x' = z + (x' - z) := (add_sub_cancel z x').symm
    conv_lhs => rw [h_add]
    dsimp [vladimirov_kernel]
    have h_lin :
        -Complex.I * ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k + (x' k - z k)) =
        (-Complex.I * ∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) +
        vladimirov_phase_CLM n (x' - z) p := by
      rw [vladimirov_phase_clm_eq_phase_z_clm]
      exact vladimirov_phase_z_CLM_add n p z (x' - z)
    rw [h_lin, Complex.exp_add]
  rw [h_ker]
  ring

lemma cone_psi_seminorm_quadratic {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (km : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km)
        (cone_psi_schwartz_total n hn x' - cone_psi_schwartz n hn z hz -
          cone_iter_psi_schwartz n hn z hz (x' - z) 1) ≤ C * ‖x' - z‖ ^ 2 := by
  rcases km with ⟨k, m⟩
  obtain ⟨c_z, hc_pos, h_dec⟩ := cone_psi_iteratedFDeriv_exp_decay hn hz
  choose A hA_nn hA using h_dec
  obtain ⟨C_L, hCL_nn, hCL⟩ := vladimirov_phase_clm_norm_le_all n
  obtain ⟨M_poly, hM_nn, hM_poly⟩ :=
    poly_mul_neg_exp_bounded (k + 2) (c_z / 2) (by positivity)
  let C_tot : ℝ := ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * M_poly
  have hCtot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nn (m - j)))
      (by norm_num)) (sq_nonneg C_L)) hM_nn
  refine ⟨C_tot, hCtot_nn, ?_⟩
  have h_tube : ∀ᶠ x' in 𝓝 z, x' ∈ forward_tube_n n :=
    (forward_tube_n_isOpen n).mem_nhds hz
  have h_small : ∀ᶠ x' in 𝓝 z, ‖x' - z‖ < min 1 (c_z / 2) / (C_L + 1) := by
    have h_pos : 0 < min 1 (c_z / 2) / (C_L + 1) := by positivity
    have h_cont : ContinuousAt (fun x' => ‖x' - z‖) z :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have h0 : (fun x' => ‖x' - z‖) z = 0 := by simp
    exact h_cont.eventually (by rw [h0]; exact Iio_mem_nhds h_pos)
  filter_upwards [h_tube, h_small] with x' hx' h_lt
  rw [cone_psi_schwartz_total_eq hn hx']
  change (SchwartzMap.seminorm ℝ k m) _ ≤ C_tot * ‖x' - z‖ ^ 2
  refine SchwartzMap.seminorm_le_bound ℝ k m _ (mul_nonneg hCtot_nn (sq_nonneg _)) fun p => ?_
  rw [cone_psi_rem_funext n hn z hz x' hx']
  let L := vladimirov_phase_CLM n (x' - z)
  have hL_le_min : ‖L‖ ≤ min 1 (c_z / 2) := by
    have h1 : ‖L‖ ≤ C_L * ‖x' - z‖ := hCL (x' - z)
    have h2 : (C_L + 1) * ‖x' - z‖ < min 1 (c_z / 2) := by
      rwa [lt_div_iff₀' (by positivity)] at h_lt
    nlinarith [norm_nonneg (x' - z)]
  have hL1 : ‖L‖ ≤ 1 := hL_le_min.trans (min_le_left _ _)
  have hLc : ‖L‖ ≤ c_z / 2 := hL_le_min.trans (min_le_right _ _)
  have hL_CL : ‖L‖ ^ 2 ≤ C_L ^ 2 * ‖x' - z‖ ^ 2 := by
    calc ‖L‖ ^ 2 ≤ (C_L * ‖x' - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg L) (hCL (x' - z)) 2
      _ = C_L ^ 2 * ‖x' - z‖ ^ 2 := mul_pow _ _ 2
  have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
    (f := cone_psi n z) (g := taylor_kernel_1d ∘ L) (n := m) (N := (⊤ : ℕ∞))
    (cone_psi_contDiff n z) (taylor_kernel_1d_contDiff.comp L.contDiff) p
    (WithTop.coe_le_coe.mpr le_top)
  have h_pk : ‖p‖ ^ k ≤ (1 + ‖p‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg p) (by linarith) k
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q => cone_psi n z q * (taylor_kernel_1d ∘ L) q) p‖
      ≤ (1 + ‖p‖) ^ k * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cone_psi n z) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (taylor_kernel_1d ∘ L) p‖ :=
        mul_le_mul h_pk h_leib (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1),
          (1 + ‖p‖) ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cone_psi n z) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (taylor_kernel_1d ∘ L) p‖) := Finset.mul_sum _ _ _
    _ = ∑ j ∈ Finset.range (m + 1),
          (1 + ‖p‖) ^ k * ((m.choose (m - j) : ℝ) * ‖iteratedFDeriv ℝ (m - j) (cone_psi n z) p‖ *
            ‖iteratedFDeriv ℝ (m - (m - j)) (taylor_kernel_1d ∘ L) p‖) :=
        (Finset.sum_range_reflect _ (m + 1)).symm
    _ ≤ ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * M_poly) * ‖x' - z‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h_sub : m - (m - j) = j := by omega
        rw [h_sub, Nat.choose_symm (by omega : j ≤ m)]
        have hf_j := hA (m - j) p
        have hg_j := norm_taylor_kernel_comp_clm_le L hL1 j p
        have hexp_L : Real.exp (‖L‖ * ‖p‖) ≤ Real.exp ((c_z / 2) * ‖p‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hLc (norm_nonneg p))
        have hg_j' : ‖iteratedFDeriv ℝ j (taylor_kernel_1d ∘ L) p‖ ≤
            3 * (1 + ‖p‖) ^ 2 * Real.exp ((c_z / 2) * ‖p‖) * (C_L ^ 2 * ‖x' - z‖ ^ 2) := by
          refine hg_j.trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_L (by positivity))
            hL_CL (sq_nonneg _) (by positivity)
        have h_exp_prod : Real.exp (-c_z * ‖p‖) * Real.exp ((c_z / 2) * ‖p‖) =
            Real.exp (-(c_z / 2) * ‖p‖) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h_poly_b := hM_poly ‖p‖ (norm_nonneg p)
        calc (1 + ‖p‖) ^ k * ((m.choose j : ℝ) * ‖iteratedFDeriv ℝ (m - j) (cone_psi n z) p‖ *
              ‖iteratedFDeriv ℝ j (taylor_kernel_1d ∘ L) p‖)
            ≤ (1 + ‖p‖) ^ k * ((m.choose j : ℝ) * (A (m - j) * Real.exp (-c_z * ‖p‖)) *
              (3 * (1 + ‖p‖) ^ 2 * Real.exp ((c_z / 2) * ‖p‖) * (C_L ^ 2 * ‖x' - z‖ ^ 2))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hf_j (Nat.cast_nonneg _))
                  hg_j' (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA_nn (m - j)) (Real.exp_pos _).le))
          _ = ((m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * ‖x' - z‖ ^ 2) *
              ((1 + ‖p‖) ^ (k + 2) * (Real.exp (-c_z * ‖p‖) * Real.exp ((c_z / 2) * ‖p‖))) := by
                rw [pow_add]
                ring
          _ = ((m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * ‖x' - z‖ ^ 2) *
              ((1 + ‖p‖) ^ (k + 2) * Real.exp (-(c_z / 2) * ‖p‖)) := by rw [h_exp_prod]
          _ ≤ ((m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * ‖x' - z‖ ^ 2) * M_poly :=
              mul_le_mul_of_nonneg_left h_poly_b
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (hA_nn (m - j))) (by norm_num)) (sq_nonneg C_L)) (sq_nonneg _))
          _ = ((m.choose j : ℝ) * A (m - j) * 3 * C_L ^ 2 * M_poly) * ‖x' - z‖ ^ 2 := by ring
    _ = C_tot * ‖x' - z‖ ^ 2 := (Finset.sum_mul _ _ _).symm

lemma cone_psi_finset_seminorm_quadratic {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x' in 𝓝 z,
      (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
        (cone_psi_schwartz_total n hn x' - cone_psi_schwartz n hn z hz -
          cone_iter_psi_schwartz n hn z hz (x' - z) 1) ≤ C * ‖x' - z‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards with x'
    simp
  | @insert a s' ha ih =>
    obtain ⟨C1, hC1_nn, hC1⟩ := cone_psi_seminorm_quadratic hn hz a
    obtain ⟨C2, _hC2_nn, hC2⟩ := ih
    refine ⟨max C1 C2, le_max_of_le_left hC1_nn, ?_⟩
    filter_upwards [hC1, hC2] with x' hx1 hx2
    rw [Finset.sup_insert, Seminorm.sup_apply]
    exact max_le
      (hx1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (sq_nonneg _)))
      (hx2.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (sq_nonneg _)))

lemma cone_hasFDerivAt_schwartz_family {n : ℕ} (hn : ¬ n ≤ 1)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    HasFDerivAt (fun w => T (cone_psi_schwartz_total n hn w))
      (cone_deriv_T_CLM n hn z hz T) z := by
  rw [hasFDerivAt_iff_isLittleO]
  obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound n T
  obtain ⟨C_s, _hCs_nn, hC_s⟩ := cone_psi_finset_seminorm_quadratic hn hz s
  refine isLittleO_of_pow_two z _ (C_T * C_s) ?_
  filter_upwards [hC_s] with x' hx'
  have h_lin : T (cone_psi_schwartz_total n hn x') - T (cone_psi_schwartz_total n hn z) -
      cone_deriv_T_CLM n hn z hz T (x' - z) =
      T (cone_psi_schwartz_total n hn x' - cone_psi_schwartz n hn z hz -
        cone_iter_psi_schwartz n hn z hz (x' - z) 1) := by
    rw [cone_psi_schwartz_total_eq hn hz, cone_deriv_T_CLM_apply, map_sub, map_sub]
  rw [h_lin]
  calc ‖T (cone_psi_schwartz_total n hn x' - cone_psi_schwartz n hn z hz -
          cone_iter_psi_schwartz n hn z hz (x' - z) 1)‖
      ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (cone_psi_schwartz_total n hn x' - cone_psi_schwartz n hn z hz -
            cone_iter_psi_schwartz n hn z hz (x' - z) 1) := hT_bound _
    _ ≤ C_T * (C_s * ‖x' - z‖ ^ 2) := mul_le_mul_of_nonneg_left hx' hCT_pos.le
    _ = (C_T * C_s) * ‖x' - z‖ ^ 2 := by ring

lemma hasTemperateGrowth_prod_phase (n : ℕ) (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    Function.HasTemperateGrowth
      (fun p : Fin n → Fin 4 → ℝ => ∏ m : Fin k, vladimirov_phase_CLM n (h m) p) := by
  suffices ∀ s : Finset (Fin k),
      Function.HasTemperateGrowth
        (fun p : Fin n → Fin 4 → ℝ => ∏ m ∈ s, vladimirov_phase_CLM n (h m) p) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Function.HasTemperateGrowth.const (1 : ℂ)
  | @insert a s' ha ih =>
    have h_eq : (fun p : Fin n → Fin 4 → ℝ => ∏ m ∈ insert a s', vladimirov_phase_CLM n (h m) p) =
        fun p => vladimirov_phase_CLM n (h a) p * ∏ m ∈ s', vladimirov_phase_CLM n (h m) p := by
      ext p
      exact Finset.prod_insert ha
    rw [h_eq]
    exact (vladimirov_phase_CLM n (h a)).hasTemperateGrowth.mul ih

noncomputable def cone_multilinear_psi (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  (∏ m : Fin k, vladimirov_phase_CLM n (h m) p) * cone_psi n z p

noncomputable def cone_multilinear_psi_schwartz (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => ∏ m : Fin k, vladimirov_phase_CLM n (h m) p)
    (cone_psi_schwartz n hn z hz)

lemma cone_multilinear_psi_schwartz_apply (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) (p : Fin n → Fin 4 → ℝ) :
    cone_multilinear_psi_schwartz n hn z hz k h p = cone_multilinear_psi n z k h p := by
  dsimp [cone_multilinear_psi_schwartz, cone_multilinear_psi]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_prod_phase n k h)]
  rfl

lemma cone_multilinear_psi_contDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (k : ℕ) (h : Fin k → (Fin n → Fin 4 → ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (cone_multilinear_psi n z k h) :=
  (hasTemperateGrowth_prod_phase n k h).1.mul (cone_psi_contDiff n z)

lemma cone_multilinear_psi_taylor_norm_le (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (m : ℕ) (B_op : ℝ) (hB_nn : 0 ≤ B_op)
    (hB_op : ∀ i : Fin n × Fin 4, ‖vladimirov_phase_CLM n (vladimirov_basis n i)‖ ≤ B_op)
    (k : ℕ) (j : Fin k → Fin n × Fin 4) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_taylor_norm m
      (cone_multilinear_psi n z k (fun r => vladimirov_basis n (j r))) p ≤
      (B_op * (1 + ‖p‖)) ^ k * vladimirov_taylor_norm m (cone_psi n z) p := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have h0 : cone_multilinear_psi n z 0 (fun r => vladimirov_basis n (j r)) = cone_psi n z := by
      ext q
      simp [cone_multilinear_psi]
    rw [h0]
  | succ k' ih =>
    rw [pow_succ']
    have h_succ : cone_multilinear_psi n z (k' + 1) (fun r => vladimirov_basis n (j r)) =
        fun q => vladimirov_phase_CLM n (vladimirov_basis n (j 0)) q *
          cone_multilinear_psi n z k' (fun r => vladimirov_basis n (j r.succ)) q := by
      ext q
      dsimp [cone_multilinear_psi]
      rw [Fin.prod_univ_succ, mul_assoc]
    rw [h_succ]
    let L0 := vladimirov_phase_CLM n (vladimirov_basis n (j 0))
    have hL0_p : ‖L0 p‖ ≤ B_op * ‖p‖ :=
      (L0.le_opNorm p).trans (mul_le_mul_of_nonneg_right (hB_op (j 0)) (norm_nonneg p))
    have h_step := vladimirov_taylor_norm_clm_mul_le m L0
      (cone_multilinear_psi n z k' (fun r => vladimirov_basis n (j r.succ)))
      (cone_multilinear_psi_contDiff n z k' _) p (B_op * ‖p‖) B_op
      (mul_nonneg hB_nn (norm_nonneg p)) hB_nn hL0_p (hB_op (j 0))
    have h_add : B_op * ‖p‖ + B_op = B_op * (1 + ‖p‖) := by ring
    rw [h_add] at h_step
    exact h_step.trans ((mul_le_mul_of_nonneg_left (ih (fun r => j r.succ))
      (mul_nonneg hB_nn (by positivity))).trans_eq (by ring))

noncomputable def cone_basis_coeff (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (k : ℕ) (j : Fin k → Fin n × Fin 4) : ℂ :=
  (k.factorial : ℂ)⁻¹ *
    T (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))

noncomputable def cone_formal_series (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    FormalMultilinearSeries ℂ (Fin n → Fin 4 → ℂ) ℂ :=
  fun k => ∑ j : Fin k → Fin n × Fin 4,
    cone_basis_coeff n hn z hz T k j • vladimirov_monomial_multilinear n k j

lemma cone_formal_series_diag (n : ℕ) (hn : ¬ n ≤ 1)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) (y : Fin n → Fin 4 → ℂ) :
    cone_formal_series n hn z hz T k (fun _ => y) =
      (k.factorial : ℂ)⁻¹ * T (cone_iter_psi_schwartz n hn z hz y k) := by
  dsimp [cone_formal_series, cone_basis_coeff]
  simp only [_root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, vladimirov_monomial_multilinear_diag]
  have h_sum_eq : (∑ j : Fin k → Fin n × Fin 4,
      (∏ r : Fin k, y (j r).1 (j r).2) •
        cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r))) =
      cone_iter_psi_schwartz n hn z hz y k := by
    ext p
    have h_ev := map_sum (schwartz_eval n p)
      (fun j : Fin k → Fin n × Fin 4 =>
        (∏ r : Fin k, y (j r).1 (j r).2) •
          cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))
      Finset.univ
    change (schwartz_eval n p) (∑ j, _) = _
    rw [h_ev]
    dsimp [schwartz_eval]
    simp_rw [_root_.smul_apply, smul_eq_mul, cone_multilinear_psi_schwartz_apply,
      cone_iter_psi_schwartz_apply, cone_multilinear_psi, vladimirov_phase_clm_eq_phase_z_clm,
      ← mul_assoc, ← Finset.sum_mul]
    rw [← vladimirov_phase_pow_expansion n p y k]
  have h_pull : (∑ j : Fin k → Fin n × Fin 4,
      ((k.factorial : ℂ)⁻¹ *
        T (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r)))) *
        ∏ r : Fin k, y (j r).1 (j r).2) =
      (k.factorial : ℂ)⁻¹ * ∑ j : Fin k → Fin n × Fin 4,
        (∏ r : Fin k, y (j r).1 (j r).2) *
          T (cone_multilinear_psi_schwartz n hn z hz k (fun r => vladimirov_basis n (j r))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h_pull]
  congr 1
  rw [← h_sum_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]


end QFT
