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
import Math.SCV.Analysis.OrthantBasis

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal
namespace QFT
variable {n : ℕ}
open Analysis

noncomputable def orthantPowerSeries (n : ℕ) (g : (Fin n → ℂ) → ℂ) (ρ : ℝ) :
    FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ :=
  fun m => ∑ α : Fin m → Fin n, orthantBasisCoeff n g ρ 0 m α • orthantMonomial n m α

lemma norm_orthantPowerSeries_le {n : ℕ} (_hn : 0 < n) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bd : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (ρ / 8),
      ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (5 / 4),
        ‖orthantSlice g x y ζ‖ ≤ M) (m : ℕ) :
    ‖orthantPowerSeries n g ρ m‖ ≤ M * (16 * Real.exp 1 * (n : ℝ) / ρ) ^ m := by
  dsimp [orthantPowerSeries]
  refine (norm_sum_le Finset.univ _).trans ?_
  cases m with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, mul_one,
      norm_smul, orthantBasisCoeff]
    have hy0_box : (fun _ : Fin n => ρ / 4) ∈ orthantBox n ρ := fun _ => ⟨by linarith, by linarith⟩
    have hc : ‖orthantSliceCoeff g 0 (fun _ => ρ / 4) 0‖ ≤ M :=
      norm_orthantSliceCoeff_le hM_nn
        (fun ζ hζ => hM_bd 0 (Metric.mem_closedBall_self (by positivity)) _ hy0_box ζ
          (Metric.sphere_subset_closedBall hζ)) 0
    exact (mul_le_of_le_one_right (norm_nonneg _) (orthantMonomial_norm_le n 0 _)).trans hc
  | succ m =>
    let k := m + 1
    have hk : 0 < k := Nat.succ_pos m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h_each : ∀ α : Fin k → Fin n,
        ‖orthantBasisCoeff n g ρ 0 k α • orthantMonomial n k α‖ ≤
          M * (16 * Real.exp 1 / ρ) ^ k := by
      intro α
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (orthantMonomial_norm_le n k α)).trans ?_
      dsimp [orthantBasisCoeff]
      change ‖(((k.factorial : ℂ) * ((ρ / (8 * (k : ℝ)) : ℝ) : ℂ) ^ k)⁻¹ *
          ∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card) *
            orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k)‖ ≤ _
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have h_sum_le :
          ‖∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card) *
              orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖ ≤ (2 : ℝ) ^ k * M := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ S : Finset (Fin k), ‖(-1 : ℂ) ^ (k - S.card) *
                orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖
            ≤ ∑ _S : Finset (Fin k), M := by
              refine Finset.sum_le_sum fun S _ => ?_
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              exact norm_orthantSliceCoeff_le hM_nn
                (fun ζ hζ => hM_bd 0 (Metric.mem_closedBall_self (by positivity)) _
                  (orthantYStep_mem_box hρ hk α S) ζ (Metric.sphere_subset_closedBall hζ)) k
          _ = (2 : ℝ) ^ k * M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
      have h_exp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [h_exp_pow] at h_exp
      have h_alg : ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ * ((2 : ℝ) ^ k * M) =
          M * (16 / ρ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        have h16 : (16 / ρ) ^ k = (2 : ℝ) ^ k * (8 / ρ) ^ k := by
          rw [← mul_pow]; congr 1; ring
        have h8 : (ρ / (8 * (k : ℝ))) ^ k = ((8 / ρ) ^ k)⁻¹ * ((k : ℝ) ^ k)⁻¹ := by
          rw [← inv_pow, ← inv_pow, ← mul_pow]
          congr 1
          field_simp [hρ.ne', hk_pos.ne']
        have h8_ne : (8 / ρ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
        have hk_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
        rw [h16, h8]
        field_simp [h_fac_pos.ne', h8_ne, hk_ne]
      calc ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ *
            ‖∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card) *
              orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖
          ≤ ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ * ((2 : ℝ) ^ k * M) :=
            mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = M * (16 / ρ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := h_alg
        _ ≤ M * (16 / ρ) ^ k * (Real.exp 1) ^ k :=
            mul_le_mul_of_nonneg_left h_exp (by positivity)
        _ = M * (16 * Real.exp 1 / ρ) ^ k := by
            rw [mul_assoc, ← mul_pow]
            congr 2
            ring
    calc ∑ α : Fin k → Fin n, ‖orthantBasisCoeff n g ρ 0 k α • orthantMonomial n k α‖
        ≤ ∑ _α : Fin k → Fin n, (M * (16 * Real.exp 1 / ρ) ^ k) :=
          Finset.sum_le_sum fun α _ => h_each α
      _ = ((n : ℝ) ^ k) * (M * (16 * Real.exp 1 / ρ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ = M * ((16 * Real.exp 1 / ρ) ^ k * (n : ℝ) ^ k) := by ring
      _ = M * (16 * Real.exp 1 * (n : ℝ) / ρ) ^ k := by
          rw [← mul_pow]
          congr 2
          ring

theorem orthant_eow_extension (n : ℕ) (g : (Fin n → ℂ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : OrthantEOWData n g ρ) :
    OrthantEOWCore n g := by
  by_cases hn0 : n = 0
  · subst hn0
    let G : (Fin 0 → ℂ) → ℂ := fun _ => g 0
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 ρ) := fun _ _ => analyticAt_const
    have hG_eq : ∀ w : Fin 0 → ℂ, G w = g w := by
      intro w
      dsimp [G]
      congr 1
      ext i
      exact Fin.elim0 i
    refine ⟨ρ, hρ, G, hG_an,
      ⟨Metric.ball 0 ρ, Metric.isOpen_ball, Metric.nonempty_ball.mpr hρ,
        fun w hw => ⟨hw, fun i => Fin.elim0 i⟩, fun w _ => hG_eq w⟩,
      ⟨Metric.ball 0 ρ, Metric.isOpen_ball, Metric.nonempty_ball.mpr hρ,
        fun w hw => ⟨hw, fun i => Fin.elim0 i⟩, fun w _ => hG_eq w⟩⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨M, hM_nn, hM_bd⟩ := orthant_eowData_uniform_box_bound n g hρ hdata
    let P := orthantPowerSeries n g ρ
    let r₀ : ℝ := min (ρ / 8) (ρ / (32 * Real.exp 1 * (n : ℝ)))
    have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
    let r₀_nn : NNReal := ⟨r₀, hr₀_pos.le⟩
    have hr₀_rad : (r₀_nn : ENNReal) ≤ P.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound P M fun m => ?_
      have hPm := norm_orthantPowerSeries_le hn g hρ hM_nn hM_bd m
      have hr_le : (r₀_nn : ℝ) ≤ ρ / (32 * Real.exp 1 * (n : ℝ)) := min_le_right _ _
      have h_prod : (16 * Real.exp 1 * (n : ℝ) / ρ) ^ m * (r₀_nn : ℝ) ^ m ≤ 1 := by
        rw [← mul_pow]
        refine pow_le_one₀ (by positivity) ?_
        have h1 : (16 * Real.exp 1 * (n : ℝ) / ρ) * (r₀_nn : ℝ) ≤
            (16 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (32 * Real.exp 1 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
        have h2 : (16 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (32 * Real.exp 1 * (n : ℝ))) = 1 / 2 := by
          have he : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
          field_simp [hρ.ne', hn_pos.ne', he]
          ring
        linarith
      calc ‖P m‖ * (r₀_nn : ℝ) ^ m
          ≤ (M * (16 * Real.exp 1 * (n : ℝ) / ρ) ^ m) * (r₀_nn : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hPm (pow_nonneg hr₀_pos.le m)
        _ = M * ((16 * Real.exp 1 * (n : ℝ) / ρ) ^ m * (r₀_nn : ℝ) ^ m) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left h_prod hM_nn
        _ = M := mul_one M
    let G : (Fin n → ℂ) → ℂ := P.sum
    have hr₀_enn_pos : (0 : ENNReal) < (r₀_nn : ENNReal) :=
      ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr₀_pos)
    have hP_rad_pos : 0 < P.radius := lt_of_lt_of_le hr₀_enn_pos hr₀_rad
    have hG_series : HasFPowerSeriesOnBall G P 0 r₀_nn := by
      have h_full := P.hasFPowerSeriesOnBall hP_rad_pos
      exact h_full.mono hr₀_enn_pos hr₀_rad
    have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r₀) := by
      intro z hz
      have hze : z ∈ Metric.eball (0 : Fin n → ℂ) r₀_nn := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        change ‖z‖ < r₀
        simpa [Metric.mem_ball, dist_zero_right] using hz
      exact hG_series.analyticAt_of_mem hze
    have hG_real_pos : ∀ y : Fin n → ℝ, y ∈ PosOrthant n → ‖y‖ < r₀ →
        G (fun i => (y i : ℂ)) = g (fun i => (y i : ℂ)) := by
      intro y hy_pos hy_lt
      have hy_38 : ‖y‖ ≤ 3 * ρ / 8 := by
        have h1 : r₀ ≤ ρ / 8 := min_le_left _ _
        linarith
      have hye : (fun i => (y i : ℂ)) ∈ Metric.eball (0 : Fin n → ℂ) r₀_nn := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        change ‖fun i => (y i : ℂ)‖ < r₀
        refine (pi_norm_lt_iff hr₀_pos).mpr fun i => ?_
        simpa [Complex.norm_real] using (norm_le_pi_norm y i).trans_lt hy_lt
      have h_sumG := hG_series.hasSum hye
      rw [zero_add] at h_sumG
      have h0_le : ‖(0 : Fin n → ℝ)‖ ≤ ρ / 8 := by rw [norm_zero]; positivity
      have hP_y := orthantSlice_hasFPowerSeriesOnBall n g hρ hdata h0_le hy_pos hy_38
      have h1e : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (5 / 4 : NNReal) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        change ‖(1 : ℂ)‖ < ((5 / 4 : NNReal) : ℝ)
        have hc : ((5 / 4 : NNReal) : ℝ) = 5 / 4 := by norm_num
        rw [hc, norm_one]
        norm_num
      have h_sumg := hP_y.hasSum h1e
      rw [zero_add] at h_sumg
      have hg1 : orthantSlice g 0 y 1 = g (fun i => (y i : ℂ)) := by
        dsimp [orthantSlice]
        congr 1
        ext i
        simp
      rw [hg1] at h_sumg
      have h_terms : (fun m => P m (fun _ => fun i => (y i : ℂ))) =
          fun m => (cauchyPowerSeries (orthantSlice g 0 y) 0 (5 / 4) m) (fun _ => 1) := by
        ext m
        dsimp [P, orthantPowerSeries]
        rw [_root_.sum_apply]
        simp only [_root_.smul_apply, orthantMonomial_diag, smul_eq_mul]
        exact (orthantSliceCoeff_eq_sum_orthantBasisCoeff hn g hρ hdata hy_pos hy_38 m).symm
      rw [h_terms] at h_sumG
      exact h_sumG.unique h_sumg
    let a : ℝ := r₀ / 4
    have ha_pos : 0 < a := by dsimp [a]; positivity
    let c_a : Fin n → ℝ := fun _ => a
    have h_slice_eq : ∀ x y : Fin n → ℝ,
        x ∈ Metric.ball c_a (a / 2) → y ∈ Metric.ball c_a (a / 2) →
        ∀ ζ ∈ Metric.ball (0 : ℂ) (6 / 5),
          G (fun i => (x i : ℂ) + ζ * (y i : ℂ)) = g (fun i => (x i : ℂ) + ζ * (y i : ℂ)) := by
      intro x y hx_b hy_b
      have hx_bounds : ∀ i : Fin n, a / 2 < x i ∧ |x i| < 3 * a / 2 := by
        intro i
        have hdi : |x i - a| < a / 2 := by
          simpa [Real.dist_eq, c_a] using
            (dist_le_pi_dist x c_a i).trans_lt (Metric.mem_ball.mp hx_b)
        rw [abs_lt] at hdi ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      have hy_bounds : ∀ i : Fin n, a / 2 < y i ∧ |y i| < 3 * a / 2 := by
        intro i
        have hdi : |y i - a| < a / 2 := by
          simpa [Real.dist_eq, c_a] using
            (dist_le_pi_dist y c_a i).trans_lt (Metric.mem_ball.mp hy_b)
        rw [abs_lt] at hdi ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      have hx_norm : ‖x‖ ≤ ρ / 8 := by
        have hr8 : r₀ ≤ ρ / 8 := min_le_left _ _
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        rw [Real.norm_eq_abs]
        have := (hx_bounds i).2
        dsimp [a] at this
        linarith
      have hy_pos : y ∈ PosOrthant n := fun i => lt_trans (half_pos ha_pos) (hy_bounds i).1
      have hy_norm : ‖y‖ ≤ 3 * ρ / 8 := by
        have hr8 : r₀ ≤ ρ / 8 := min_le_left _ _
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        rw [Real.norm_eq_abs]
        have := (hy_bounds i).2
        dsimp [a] at this
        linarith
      let γ : ℂ → (Fin n → ℂ) := fun ζ i => (x i : ℂ) + ζ * (y i : ℂ)
      have hγ_an : ∀ ζ : ℂ, AnalyticAt ℂ γ ζ := by
        let L : ℂ →L[ℂ] (Fin n → ℂ) :=
          ContinuousLinearMap.pi fun i =>
            (ContinuousLinearMap.id ℂ ℂ).smulRight (y i : ℂ)
        intro ζ
        have heq : γ = fun w => (fun i => (x i : ℂ)) + L w := by
          ext w i; simp [γ, L]
        rw [heq]
        exact analyticAt_const.add (L.analyticAt ζ)
      have hγ_r0 : ∀ ζ ∈ Metric.ball (0 : ℂ) (6 / 5), γ ζ ∈ Metric.ball (0 : Fin n → ℂ) r₀ := by
        intro ζ hζ
        have hζ_lt : ‖ζ‖ < 6 / 5 := by simpa using hζ
        rw [Metric.mem_ball, dist_zero_right]
        refine (pi_norm_lt_iff hr₀_pos).mpr fun i => ?_
        calc ‖(x i : ℂ) + ζ * (y i : ℂ)‖
            ≤ |x i| + ‖ζ‖ * |y i| := by
              simpa [Complex.norm_real] using norm_add_le (x i : ℂ) (ζ * (y i : ℂ))
          _ < 3 * a / 2 + (6 / 5) * (3 * a / 2) := by
              nlinarith [(hx_bounds i).2, (hy_bounds i).2, abs_nonneg (y i), norm_nonneg ζ]
          _ < r₀ := by dsimp [a]; linarith
      have hGγ_an : AnalyticOnNhd ℂ (G ∘ γ) (Metric.ball 0 (6 / 5)) :=
        fun ζ hζ => (hG_an (γ ζ) (hγ_r0 ζ hζ)).comp (hγ_an ζ)
      have hgγ_an : AnalyticOnNhd ℂ (g ∘ γ) (Metric.ball 0 (6 / 5)) := by
        refine (orthantSlice_analyticOnNhd n g hρ hdata hx_norm hy_pos hy_norm).mono ?_
        exact Metric.ball_subset_ball (by norm_num)
      have h_real_ev : ∀ᶠ t : ℝ in nhds 0, (G ∘ γ) (t : ℂ) = (g ∘ γ) (t : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 4) (1 / 4) by norm_num)]
          with t ht
        have h_pos_t : (fun i => x i + t * y i) ∈ PosOrthant n := by
          intro i
          have hxi := (hx_bounds i).1
          have hyi := (hy_bounds i).2
          rw [abs_lt] at hyi
          nlinarith [ht.1, ht.2]
        have h_norm_t : ‖fun i => x i + t * y i‖ < r₀ := by
          refine (pi_norm_lt_iff hr₀_pos).mpr fun i => ?_
          rw [Real.norm_eq_abs]
          have hxi := (hx_bounds i).2
          have hyi := (hy_bounds i).2
          have ht_abs : |t| < 1 / 4 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
          calc |x i + t * y i| ≤ |x i| + |t| * |y i| := by
                simpa [abs_mul] using abs_add_le (x i) (t * y i)
            _ < 3 * a / 2 + (1 / 4) * (3 * a / 2) := by nlinarith [abs_nonneg (y i)]
            _ < r₀ := by dsimp [a]; linarith
        have hγ_t : γ (t : ℂ) = fun i => ((x i + t * y i : ℝ) : ℂ) := by
          ext i; simp [γ]
        dsimp [Function.comp]
        rw [hγ_t]
        exact hG_real_pos _ h_pos_t h_norm_t
      have h_ev0 := Analysis.analytic_nhds_eq_of_real_eq_1D (G ∘ γ) (g ∘ γ) 0
        (hGγ_an 0 (by simp)) (hgγ_an 0 (by simp)) h_real_ev
      exact hGγ_an.eqOn_of_preconnected_of_eventuallyEq hgγ_an
        (convex_ball (0 : ℂ) (6 / 5)).isPreconnected (by simp) h_ev0
    let reMap : (Fin n → ℂ) → (Fin n → ℝ) := fun z i => (z i).re
    let imMap : (Fin n → ℂ) → (Fin n → ℝ) := fun z i => (z i).im
    have hre_cont : Continuous reMap :=
      continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
    have him_cont : Continuous imMap :=
      continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)
    refine ⟨r₀, hr₀_pos, G, hG_an, ?_, ?_⟩
    · let W₁ : Set (Fin n → ℂ) :=
        reMap ⁻¹' Metric.ball c_a (a / 2) ∩ imMap ⁻¹' Metric.ball c_a (a / 2)
      have hW₁_open : IsOpen W₁ :=
        (Metric.isOpen_ball.preimage hre_cont).inter (Metric.isOpen_ball.preimage him_cont)
      have hW₁_ne : W₁.Nonempty := by
        refine ⟨fun _ => (a : ℂ) + Complex.I * (a : ℂ), ?_, ?_⟩
        · rw [Set.mem_preimage]
          convert Metric.mem_ball_self (half_pos ha_pos) using 1
          ext i; simp [reMap, c_a]
        · rw [Set.mem_preimage]
          convert Metric.mem_ball_self (half_pos ha_pos) using 1
          ext i; simp [imMap, c_a]
      have hW₁_sub : W₁ ⊆ Metric.ball 0 r₀ ∩ TubeDomain (PosOrthant n) := by
        rintro z ⟨hz_re, hz_im⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          refine (pi_norm_lt_iff hr₀_pos).mpr fun i => ?_
          have hri : |(z i).re - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (reMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_re)
            rw [Real.dist_eq] at h1
            exact h1
          have hii : |(z i).im - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (imMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_im)
            rw [Real.dist_eq] at h1
            exact h1
          rw [abs_lt] at hri hii
          calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
            _ < 3 * a / 2 + 3 * a / 2 := by
                refine add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
                  (abs_lt.mpr ⟨by linarith, by linarith⟩)
            _ < r₀ := by dsimp [a]; linarith
        · intro i
          have hii : |(z i).im - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (imMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_im)
            rw [Real.dist_eq] at h1
            exact h1
          rw [abs_lt] at hii
          linarith
      refine ⟨W₁, hW₁_open, hW₁_ne, hW₁_sub, fun z ⟨hz_re, hz_im⟩ => ?_⟩
      have hz_eq : z = fun i => ((reMap z i : ℝ) : ℂ) + Complex.I * ((imMap z i : ℝ) : ℂ) := by
        ext i; exact (Complex.re_add_im (z i)).symm.trans (by ring)
      rw [hz_eq]
      exact h_slice_eq (reMap z) (imMap z) hz_re hz_im Complex.I
        (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num)
    · let negImMap : (Fin n → ℂ) → (Fin n → ℝ) := fun z i => -(z i).im
      have hnim_cont : Continuous negImMap :=
        continuous_pi fun i => continuous_neg.comp (Complex.continuous_im.comp (continuous_apply i))
      let W₂ : Set (Fin n → ℂ) :=
        reMap ⁻¹' Metric.ball c_a (a / 2) ∩ negImMap ⁻¹' Metric.ball c_a (a / 2)
      have hW₂_open : IsOpen W₂ :=
        (Metric.isOpen_ball.preimage hre_cont).inter (Metric.isOpen_ball.preimage hnim_cont)
      have hW₂_ne : W₂.Nonempty := by
        refine ⟨fun _ => (a : ℂ) - Complex.I * (a : ℂ), ?_, ?_⟩
        · rw [Set.mem_preimage]
          convert Metric.mem_ball_self (half_pos ha_pos) using 1
          ext i; simp [reMap, c_a]
        · rw [Set.mem_preimage]
          convert Metric.mem_ball_self (half_pos ha_pos) using 1
          ext i; simp [negImMap, c_a]
      have hW₂_sub : W₂ ⊆ Metric.ball 0 r₀ ∩ TubeDomain (NegOrthant n) := by
        rintro z ⟨hz_re, hz_im⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          refine (pi_norm_lt_iff hr₀_pos).mpr fun i => ?_
          have hri : |(z i).re - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (reMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_re)
            rw [Real.dist_eq] at h1
            exact h1
          have hii : |-(z i).im - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (negImMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_im)
            rw [Real.dist_eq] at h1
            exact h1
          rw [abs_lt] at hri hii
          calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
            _ < 3 * a / 2 + 3 * a / 2 := by
                refine add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
                  (abs_lt.mpr ⟨by linarith, by linarith⟩)
            _ < r₀ := by dsimp [a]; linarith
        · intro i
          have hii : |-(z i).im - a| < a / 2 := by
            have h1 := (dist_le_pi_dist (negImMap z) c_a i).trans_lt (Metric.mem_ball.mp hz_im)
            rw [Real.dist_eq] at h1
            exact h1
          rw [abs_lt] at hii
          linarith
      refine ⟨W₂, hW₂_open, hW₂_ne, hW₂_sub, fun z ⟨hz_re, hz_im⟩ => ?_⟩
      have hz_eq :
          z = fun i => ((reMap z i : ℝ) : ℂ) + (-Complex.I) * ((negImMap z i : ℝ) : ℂ) := by
        ext i
        dsimp [reMap, negImMap]
        push_cast
        exact (Complex.re_add_im (z i)).symm.trans (by ring)
      rw [hz_eq]
      exact h_slice_eq (reMap z) (negImMap z) hz_re hz_im (-Complex.I)
        (by rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_I]; norm_num)

lemma eow_local_core_all_dim {n : ℕ} (V_plus U : Set (Fin n → ℝ))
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
    LocalEOWCore V_plus f x := by
  by_cases h0 : n = 0
  · subst h0
    exact eow_local_core_0d V_plus U hV_plus_ne f x
  · have hn : 0 < n := Nat.pos_of_ne_zero h0
    obtain ⟨v, hli, hv⟩ := exists_linearIndependent_mem_open hV_plus_open hV_plus_ne
    obtain ⟨ρ, hρ, hdata⟩ := orthant_eowData_of_wedge n hn V_plus U hV_plus_convex hV_plus_cone
      hU_open f h_cont h_holo_plus h_holo_minus x hx_U v hv
    have h_orth := orthant_eow_extension n _ hρ hdata
    exact eow_local_core_of_orthant hn V_plus hV_plus_open hV_plus_convex hV_plus_cone f
      h_holo_plus h_holo_minus x v hli hv h_orth

lemma eow_local_exists_all_dim {n : ℕ} (V_plus U : Set (Fin n → ℝ))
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
  have h_core := eow_local_core_all_dim V_plus U hV_plus_open hV_plus_convex hV_plus_cone
    hV_plus_ne hU_open f h_cont h_holo_plus h_holo_minus x hx_U
  obtain ⟨F_x, hF_ana, hF_eq⟩ := exists_local_analytic_extension_of_core V_plus U hV_plus_open
    hV_plus_convex hV_plus_cone f h_cont h_holo_plus h_holo_minus x h_core
  obtain ⟨r_x, hr_x_pos, h_sub, h_ana_nhd⟩ :=
    exists_ball_subset_and_analyticOnNhd hU_open hx_U hF_ana
  exact ⟨r_x, hr_x_pos, h_sub, F_x, h_ana_nhd, hF_eq.mono Set.inter_subset_right⟩

lemma eow_local_exists_pos_dim {n : ℕ} (hn : 0 < n) (V_plus U : Set (Fin n → ℝ))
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
  obtain ⟨v, hli, hv⟩ := exists_linearIndependent_mem_open hV_plus_open hV_plus_ne
  obtain ⟨ρ, hρ, hdata⟩ := orthant_eowData_of_wedge n hn V_plus U hV_plus_convex hV_plus_cone
    hU_open f h_cont h_holo_plus h_holo_minus x hx_U v hv
  have h_orth := orthant_eow_extension n _ hρ hdata
  have h_core := eow_local_core_of_orthant hn V_plus hV_plus_open hV_plus_convex hV_plus_cone f
    h_holo_plus h_holo_minus x v hli hv h_orth
  obtain ⟨F_x, hF_ana, hF_eq⟩ := exists_local_analytic_extension_of_core V_plus U hV_plus_open
    hV_plus_convex hV_plus_cone f h_cont h_holo_plus h_holo_minus x h_core
  obtain ⟨r_x, hr_x_pos, h_sub, h_ana_nhd⟩ :=
    exists_ball_subset_and_analyticOnNhd hU_open hx_U hF_ana
  exact ⟨r_x, hr_x_pos, h_sub, F_x, h_ana_nhd, hF_eq.mono Set.inter_subset_right⟩

theorem eow_all_dim {n : ℕ} (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_convex : Convex ℝ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hV_plus_ne : V_plus.Nonempty)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus))) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧
      (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) ⊆ W ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F W ∧
      EqOn F f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
  have h_exists : ∀ x ∈ U, ∃ r_x > 0, Metric.ball x r_x ⊆ U ∧ ∃ F_x : (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F_x (Metric.ball (fun i => (x i : ℂ)) r_x) ∧
      EqOn F_x f (Metric.ball (fun i => (x i : ℂ)) r_x ∩
        WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) :=
    fun x hx => eow_local_exists_all_dim V_plus U hV_plus_open hV_plus_convex hV_plus_cone
      hV_plus_ne hU_open f h_cont h_holo_plus h_holo_minus x hx
  rcases local_extension_assembly V_plus U f h_exists (eow_local_compat V_plus U f) with
    ⟨r, hr, F_loc, hF_holo, hF_eq, hF_compat⟩
  let W : Set (Fin n → ℂ) :=
    TubeDomain V_plus ∪ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) ∪
    ⋃ x ∈ U, Metric.ball (fun i => (x i : ℂ)) (r x)
  refine ⟨W, isOpen_wedge_neighborhood V_plus U hV_plus_open r,
    wedge_subset_union_balls V_plus U r hr, ?_⟩
  exact eow_nd_glue V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus r hr F_loc hF_holo hF_eq hF_compat

lemma partial_deriv_pi_eq_intervalIntegral {N : ℕ}
    (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) (m : Fin N) (R : ℝ) (hR : 0 < R)
    (h_diff : DifferentiableOn ℂ (fun w => f (Function.update z m w))
      (Metric.closedBall (z m) R)) :
    deriv (fun w => f (Function.update z m w)) (z m) =
      (2 * ↑Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (I / (↑R * exp (↑θ * I))) * f (Function.update z m (z m + ↑R * exp (↑θ * I))) := by
  let g : ℂ × ℂ → ℂ := fun p => f (Function.update z m p.1)
  exact Analysis.partial_deriv_eq_intervalIntegral g (z m) 0 R hR h_diff

lemma continuousAt_partial_deriv_pi {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (f : (Fin N → ℂ) → ℂ) (h_cont : ContinuousOn f U) (m : Fin N)
    (h_holo : ∀ z ∈ U, DifferentiableAt ℂ (fun w => f (Function.update z m w)) (z m))
    {z₀ : Fin N → ℂ} (hz₀ : z₀ ∈ U) :
    ContinuousAt (fun z => deriv (fun w => f (Function.update z m w)) (z m)) z₀ := by
  rcases Metric.isOpen_iff.mp hU z₀ hz₀ with ⟨ε, hε, h_ball⟩
  let R : ℝ := ε / 2
  have hR : 0 < R := half_pos hε
  have h_upd_mem : ∀ z ∈ Metric.ball z₀ R, ∀ w ∈ Metric.closedBall (z m) R,
      Function.update z m w ∈ U := by
    intro z hz w hw
    apply h_ball
    rw [Metric.mem_ball] at hz ⊢
    refine (dist_pi_lt_iff hε).mpr fun j => ?_
    by_cases hjm : j = m
    · subst hjm
      rw [Function.update_self]
      have hw' : dist w (z j) ≤ R := Metric.mem_closedBall.mp hw
      have hz' : dist (z j) (z₀ j) < R := (dist_le_pi_dist z z₀ j).trans_lt hz
      calc dist w (z₀ j) ≤ dist w (z j) + dist (z j) (z₀ j) := dist_triangle _ _ _
        _ < R + R := by linarith
        _ = ε := add_halves ε
    · rw [Function.update_of_ne hjm]
      exact ((dist_le_pi_dist z z₀ j).trans_lt hz).trans (half_lt_self hε)
  have h_circ_mem : ∀ z ∈ Metric.ball z₀ R, ∀ θ : ℝ,
      z m + ↑R * exp (↑θ * I) ∈ Metric.closedBall (z m) R := by
    intro z _ θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  let f_int : Metric.ball z₀ R → ℝ → ℂ := fun p θ =>
    (I / (↑R * exp (↑θ * I))) * f (Function.update p.val m (p.val m + ↑R * exp (↑θ * I)))
  have h_cont_int : Continuous (Function.uncurry f_int) := by
    have h_left : Continuous (fun X : Metric.ball z₀ R × ℝ => I / (↑R * exp (↑X.2 * I))) := by
      have hne : ∀ X : Metric.ball z₀ R × ℝ, (↑R * exp (↑X.2 * I) : ℂ) ≠ 0 :=
        fun X => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
      fun_prop (disch := exact hne)
    have h_inner : Continuous (fun X : Metric.ball z₀ R × ℝ =>
        Function.update X.1.val m (X.1.val m + ↑R * exp (↑X.2 * I))) := by
      refine continuous_pi fun j => ?_
      by_cases hjm : j = m
      · subst hjm
        simp only [Function.update_self]
        exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).add
          (continuous_const.mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
      · simp only [Function.update_of_ne hjm]
        exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have h_right : Continuous (fun X : Metric.ball z₀ R × ℝ =>
        f (Function.update X.1.val m (X.1.val m + ↑R * exp (↑X.2 * I)))) :=
      h_cont.comp_continuous h_inner (fun X =>
        h_upd_mem X.1.val X.1.property _ (h_circ_mem X.1.val X.1.property X.2))
    exact h_left.mul h_right
  let F_int : (Fin N → ℂ) → ℂ := fun z =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (I / (↑R * exp (↑θ * I))) * f (Function.update z m (z m + ↑R * exp (↑θ * I)))
  have h_int_cont : Continuous (fun p : Metric.ball z₀ R => F_int p.val) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h_cont_int 0 (2 * Real.pi)
  have h_int_contAt : ContinuousAt F_int z₀ :=
    (continuousOn_iff_continuous_domRestrict.mpr h_int_cont).continuousAt
      (Metric.ball_mem_nhds z₀ hR)
  have h_mul : ContinuousAt (fun z => (2 * ↑Real.pi * I)⁻¹ * F_int z) z₀ :=
    continuousAt_const.mul h_int_contAt
  refine h_mul.congr ?_
  filter_upwards [Metric.ball_mem_nhds z₀ hR] with z hz
  have h_diff_z : DifferentiableOn ℂ (fun w => f (Function.update z m w))
      (Metric.closedBall (z m) R) := by
    intro w hw
    have hd := h_holo (Function.update z m w) (h_upd_mem z hz w hw)
    have h_fn : (fun w₁ => f (Function.update (Function.update z m w) m w₁)) =
        fun w₁ => f (Function.update z m w₁) := by
      ext w₁
      rw [Function.update_idem]
    rw [h_fn, Function.update_self] at hd
    exact hd.differentiableWithinAt
  exact (partial_deriv_pi_eq_intervalIntegral f z m R hR h_diff_z).symm

lemma hasDerivAt_update_pi {N : ℕ} (y : Fin N → ℂ) (j : Fin N) (u₀ : ℂ) :
    HasDerivAt (fun u : ℂ => Function.update y j u) (Pi.single j (1 : ℂ)) u₀ := by
  classical
  rw [hasDerivAt_pi]
  intro k
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id u₀
  · simp only [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
    exact hasDerivAt_const u₀ (y k)

lemma fderiv_pi_eq_sum_partial {N : ℕ} {g : (Fin N → ℂ) → ℂ} {y : Fin N → ℂ}
    (hg : DifferentiableAt ℂ g y) :
    fderiv ℂ g y = ∑ j : Fin N,
      (ContinuousLinearMap.proj j).smulRight
        (deriv (fun u => g (Function.update y j u)) (y j)) := by
  classical
  ext v
  have hv_sum : v = ∑ j : Fin N, v j • Pi.single j (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  have h_lhs : (fderiv ℂ g y) v = ∑ j : Fin N, v j * (fderiv ℂ g y) (Pi.single j (1 : ℂ)) := by
    conv_lhs => rw [hv_sum]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [h_lhs, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  have hg' : HasFDerivAt g (fderiv ℂ g y) (Function.update y j (y j)) := by
    rw [Function.update_eq_self]
    exact hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (y j) (hasDerivAt_update_pi y j (y j))).deriv.symm

noncomputable def osgoodSplitToCLM (N : ℕ) : (Fin (N + 1) → ℂ) →L[ℂ] ℂ × (Fin N → ℂ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.proj 0)
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ)

noncomputable def osgoodSplitFromCLM (N : ℕ) : ℂ × (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ (Fin N → ℂ))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ (Fin N → ℂ))))

lemma osgoodSplit_from_to {N : ℕ} (z : Fin (N + 1) → ℂ) :
    osgoodSplitFromCLM N (osgoodSplitToCLM N z) = z := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

lemma osgoodSplit_to_from {N : ℕ} (p : ℂ × (Fin N → ℂ)) :
    osgoodSplitToCLM N (osgoodSplitFromCLM N p) = p := by
  ext
  · rfl
  · rename_i j
    change osgoodSplitFromCLM N p j.succ = p.2 j
    simp [osgoodSplitFromCLM]

lemma osgoodSplitFrom_update_zero {N : ℕ} (p : ℂ × (Fin N → ℂ)) (w : ℂ) :
    osgoodSplitFromCLM N (w, p.2) = Function.update (osgoodSplitFromCLM N p) 0 w := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [osgoodSplitFromCLM]
  · intro j
    simp [osgoodSplitFromCLM]

lemma osgoodSplitFrom_update_succ {N : ℕ} (p : ℂ × (Fin N → ℂ)) (j : Fin N) (u : ℂ) :
    osgoodSplitFromCLM N (p.1, Function.update p.2 j u) =
      Function.update (osgoodSplitFromCLM N p) j.succ u := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    rfl
  · intro k
    by_cases hkj : k = j
    · subst hkj
      simp [osgoodSplitFromCLM]
    · have h_succ : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
      simp [osgoodSplitFromCLM, hkj, h_succ]

theorem osgood_nd : ∀ (N : ℕ) {U : Set (Fin N → ℂ)}, IsOpen U →
    ∀ (f : (Fin N → ℂ) → ℂ), ContinuousOn f U →
    (∀ z ∈ U, ∀ m : Fin N, DifferentiableAt ℂ (fun w => f (Function.update z m w)) (z m)) →
    DifferentiableOn ℂ f U
  | 0, U, _hU, f, _h_cont, _h_holo => by
    have hf_const : f = fun _ => f 0 := by
      ext z
      congr 1
      ext i
      exact Fin.elim0 i
    rw [hf_const]
    exact differentiableOn_const (f 0)
  | N + 1, U, hU, f, h_cont, h_holo => by
    intro z₀ hz₀
    let toL := osgoodSplitToCLM N
    let frL := osgoodSplitFromCLM N
    let U' : Set (ℂ × (Fin N → ℂ)) := frL ⁻¹' U
    have hU' : IsOpen U' := hU.preimage frL.continuous
    let f' : ℂ × (Fin N → ℂ) → ℂ := f ∘ frL
    have h_cont' : ContinuousOn f' U' := h_cont.comp frL.continuous.continuousOn (fun _ hp => hp)
    let p₀ := toL z₀
    have hp₀ : p₀ ∈ U' := by
      change frL (toL z₀) ∈ U
      rwa [osgoodSplit_from_to]
    have h_holo_y : ∀ x : ℂ, DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'} := by
      intro x
      have hUx : IsOpen {y : Fin N → ℂ | (x, y) ∈ U'} :=
        hU'.preimage (Continuous.prodMk continuous_const continuous_id)
      have hc_x : ContinuousOn (fun y => f' (x, y)) {y | (x, y) ∈ U'} :=
        h_cont'.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
          (fun _ hy => hy)
      refine osgood_nd N hUx (fun y => f' (x, y)) hc_x ?_
      intro y hy j
      have h_eq_fn : (fun u => f' (x, Function.update y j u)) =
          fun u => f (Function.update (frL (x, y)) j.succ u) := by
        ext u
        dsimp [f']
        rw [osgoodSplitFrom_update_succ (x, y) j u]
      rw [h_eq_fn]
      have h_val : y j = frL (x, y) j.succ := by simp [frL, osgoodSplitFromCLM]
      rw [h_val]
      exact h_holo (frL (x, y)) hy j.succ
    let f₁ : ℂ → (Fin N → ℂ) → ℂ →L[ℂ] ℂ := fun x y =>
      (1 : ℂ →L[ℂ] ℂ).smulRight
        (deriv (fun w => f (Function.update (frL (x, y)) 0 w)) (frL (x, y) 0))
    let f₂ : ℂ → (Fin N → ℂ) → (Fin N → ℂ) →L[ℂ] ℂ := fun x y =>
      ∑ j : Fin N, (ContinuousLinearMap.proj j).smulRight
        (deriv (fun u => f (Function.update (frL (x, y)) j.succ u)) (frL (x, y) j.succ))
    have df₁ : ∀ᶠ p in 𝓝 p₀, HasFDerivAt (fun x => f' (x, p.2)) (f₁ p.1 p.2) p.1 := by
      filter_upwards [hU'.mem_nhds hp₀] with p hp
      have h_eq_fn : (fun x => f' (x, p.2)) =
          fun w => f (Function.update (frL p) 0 w) := by
        ext w
        dsimp [f']
        rw [osgoodSplitFrom_update_zero p w]
      have h_val : p.1 = frL p 0 := by simp [frL, osgoodSplitFromCLM]
      rw [h_eq_fn]
      dsimp [f₁]
      rw [Prod.mk.eta, h_val]
      exact (h_holo (frL p) hp 0).hasDerivAt.hasFDerivAt
    have df₂ : ∀ᶠ p in 𝓝 p₀, HasFDerivAt (fun y => f' (p.1, y)) (f₂ p.1 p.2) p.2 := by
      filter_upwards [hU'.mem_nhds hp₀] with p hp
      have hUx : IsOpen {y : Fin N → ℂ | (p.1, y) ∈ U'} :=
        hU'.preimage (Continuous.prodMk continuous_const continuous_id)
      have hd_at : DifferentiableAt ℂ (fun y => f' (p.1, y)) p.2 :=
        ((h_holo_y p.1) p.2 hp).differentiableAt (hUx.mem_nhds hp)
      have hf_eq := fderiv_pi_eq_sum_partial hd_at
      have h_sum_eq : (∑ j : Fin N, (ContinuousLinearMap.proj j).smulRight
          (deriv (fun u => f' (p.1, Function.update p.2 j u)) (p.2 j))) = f₂ p.1 p.2 := by
        dsimp [f₂]
        rw [Prod.mk.eta]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have h_eq_fn : (fun u => f' (p.1, Function.update p.2 j u)) =
            fun u => f (Function.update (frL p) j.succ u) := by
          ext u
          dsimp [f']
          rw [osgoodSplitFrom_update_succ p j u]
        have h_val : p.2 j = frL p j.succ := by simp [frL, osgoodSplitFromCLM]
        rw [h_eq_fn, h_val]
      rw [← h_sum_eq, ← hf_eq]
      exact hd_at.hasFDerivAt
    have cf₁ : ContinuousAt ↿f₁ p₀ := by
      have hc0 := continuousAt_partial_deriv_pi hU f h_cont 0
        (fun z hz => h_holo z hz 0) (z₀ := frL p₀) hp₀
      have hc_comp : ContinuousAt
          (fun p : ℂ × (Fin N → ℂ) =>
            deriv (fun w => f (Function.update (frL p) 0 w)) (frL p 0)) p₀ :=
        hc0.comp frL.continuous.continuousAt
      have h_smul : Continuous (fun c : ℂ => (1 : ℂ →L[ℂ] ℂ).smulRight c) :=
        (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
      exact h_smul.continuousAt.comp hc_comp
    have cf₂ : ContinuousAt ↿f₂ p₀ := by
      have h_eq_fn : (↿f₂ : ℂ × (Fin N → ℂ) → (Fin N → ℂ) →L[ℂ] ℂ) =
          fun p : ℂ × (Fin N → ℂ) =>
            ∑ j : Fin N, (ContinuousLinearMap.proj j).smulRight
              (deriv (fun u => f (Function.update (frL p) j.succ u)) (frL p j.succ)) := by
        ext p v
        rfl
      rw [h_eq_fn, ContinuousAt]
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      have hcj := continuousAt_partial_deriv_pi hU f h_cont j.succ
        (fun z hz => h_holo z hz j.succ) (z₀ := frL p₀) hp₀
      have hc_comp : ContinuousAt
          (fun p : ℂ × (Fin N → ℂ) =>
            deriv (fun u => f (Function.update (frL p) j.succ u)) (frL p j.succ)) p₀ :=
        hcj.comp frL.continuous.continuousAt
      have h_smul : Continuous
          (fun c : ℂ => (ContinuousLinearMap.proj j : (Fin N → ℂ) →L[ℂ] ℂ).smulRight c) :=
        (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (Fin N → ℂ) ℂ
          (ContinuousLinearMap.proj j)).continuous
      exact (h_smul.continuousAt.comp hc_comp).tendsto
    have h_strict := hasStrictFDerivAt_uncurry_coprod (f := fun x y => f' (x, y)) df₁ df₂ cf₁ cf₂
    have hf'_diff : DifferentiableAt ℂ f' p₀ := h_strict.hasFDerivAt.differentiableAt
    have hf_eq : f = f' ∘ toL := by
      ext z
      dsimp [f', toL, frL]
      rw [osgoodSplit_from_to]
    rw [hf_eq]
    exact (hf'_diff.comp z₀ toL.differentiableAt).differentiableWithinAt

def FlatStrip (N : ℕ) (α : ℝ) (m : Fin N) : Set (Fin N → ℂ) :=
  { z | |(z m).im| < α ∧ ∀ j : Fin N, j ≠ m → (z j).im = 0 }

def Octahedron (N : ℕ) (α : ℝ) : Set (Fin N → ℝ) :=
  { y | ∑ m : Fin N, |y m| < α }

lemma isOpen_Octahedron (N : ℕ) (α : ℝ) : IsOpen (Octahedron N α) := by
  have h_cont : Continuous (fun y : Fin N → ℝ => ∑ m : Fin N, |y m|) :=
    continuous_finsetSum Finset.univ fun m _ => (continuous_apply m).abs
  exact isOpen_Iio.preimage h_cont

lemma convex_Octahedron (N : ℕ) (α : ℝ) : Convex ℝ (Octahedron N α) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  change ∑ m : Fin N, |a * y₁ m + b * y₂ m| < α
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa [Octahedron] using hy₂
  · calc ∑ m : Fin N, |a * y₁ m + b * y₂ m|
        ≤ ∑ m : Fin N, (a * |y₁ m| + b * |y₂ m|) := by
          refine Finset.sum_le_sum fun m _ => ?_
          calc |a * y₁ m + b * y₂ m|
              ≤ |a * y₁ m| + |b * y₂ m| := abs_add_le _ _
            _ = a * |y₁ m| + b * |y₂ m| := by
                rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
      _ = a * (∑ m : Fin N, |y₁ m|) + b * (∑ m : Fin N, |y₂ m|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < a * α + b * α := by
          have h1 : a * (∑ m : Fin N, |y₁ m|) < a * α := mul_lt_mul_of_pos_left hy₁ ha_pos
          have h2 : b * (∑ m : Fin N, |y₂ m|) ≤ b * α := mul_le_mul_of_nonneg_left hy₂.le hb
          linarith
      _ = α := by linear_combination α * hab

noncomputable def fourierTransformND {N : ℕ} (φ : (Fin N → ℝ) → ℂ) (ξ : Fin N → ℝ) : ℂ :=
  ∫ x : Fin N → ℝ, φ x * Complex.exp (-I * ∑ j : Fin N, (x j : ℂ) * (ξ j : ℂ))


end QFT
