import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Math.SCV.DistributionEOW.OrthantBoundary

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff
namespace Distribution
section TemperedEOW

lemma norm_orthantPowerSeries_le_of_sliceCoeff_geom {n : ℕ} (_hn : 0 < n) (g : (Fin n → ℂ) → ℂ)
    {ρ M_star : ℝ} (hρ : 0 < ρ) (hMs_nn : 0 ≤ M_star)
    (h_coeff : ∀ y ∈ orthantBox n ρ, ∀ m : ℕ,
      ‖orthantSliceCoeff g 0 y m‖ ≤ M_star * (4 / 3 : ℝ) ^ m) (m : ℕ) :
    ‖orthantPowerSeries n g ρ m‖ ≤ M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m := by
  dsimp [orthantPowerSeries]
  refine (norm_sum_le Finset.univ _).trans ?_
  cases m with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_zero, mul_one,
      norm_smul, orthantBasisCoeff]
    have hy0_box : (fun _ : Fin n => ρ / 4) ∈ orthantBox n ρ := fun _ => ⟨by linarith, by linarith⟩
    have hc : ‖orthantSliceCoeff g 0 (fun _ => ρ / 4) 0‖ ≤ M_star := by
      simpa using h_coeff _ hy0_box 0
    exact (mul_le_of_le_one_right (norm_nonneg _) (orthantMonomial_norm_le n 0 _)).trans hc
  | succ m =>
    let k := m + 1
    have hk : 0 < k := Nat.succ_pos m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    let M_k : ℝ := M_star * (4 / 3 : ℝ) ^ k
    have hMk_nn : 0 ≤ M_k := by dsimp [M_k]; positivity
    have h_each : ∀ α : Fin k → Fin n,
        ‖orthantBasisCoeff n g ρ 0 k α • orthantMonomial n k α‖ ≤
          M_k * (16 * Real.exp 1 / ρ) ^ k := by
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
              orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖ ≤ (2 : ℝ) ^ k * M_k := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ S : Finset (Fin k), ‖(-1 : ℂ) ^ (k - S.card) *
                orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖
            ≤ ∑ _S : Finset (Fin k), M_k := by
              refine Finset.sum_le_sum fun S _ => ?_
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              exact h_coeff _ (orthantYStep_mem_box hρ hk α S) k
          _ = (2 : ℝ) ^ k * M_k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
        have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
        have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
          rw [← mul_one (k : ℝ), Real.exp_nat_mul]
        rwa [h2] at h1
      have h_alg : ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ * ((2 : ℝ) ^ k * M_k) =
          M_k * (16 / ρ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        have h16 : (16 / ρ) ^ k = (2 : ℝ) ^ k * (8 / ρ) ^ k := by
          rw [← mul_pow]; congr 1; ring
        have h8 : (ρ / (8 * (k : ℝ))) ^ k = ((8 / ρ) ^ k)⁻¹ * ((k : ℝ) ^ k)⁻¹ := by
          rw [← inv_pow, ← inv_pow, ← mul_pow]; congr 1; field_simp [hρ.ne', hk_pos.ne']
        have h8_ne : (8 / ρ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
        have hk_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
        rw [h16, h8]
        field_simp [h_fac_pos.ne', h8_ne, hk_ne]
      calc ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ *
            ‖∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card) *
              orthantSliceCoeff g 0 (orthantYStep n ρ k α S) k‖
          ≤ ((k.factorial : ℝ) * (ρ / (8 * (k : ℝ))) ^ k)⁻¹ * ((2 : ℝ) ^ k * M_k) :=
            mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = M_k * (16 / ρ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := h_alg
        _ ≤ M_k * (16 / ρ) ^ k * (Real.exp 1) ^ k :=
            mul_le_mul_of_nonneg_left h_exp (by positivity)
        _ = M_k * (16 * Real.exp 1 / ρ) ^ k := by
            rw [mul_assoc, ← mul_pow]; congr 2; ring
    have h43_le : (4 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc ∑ α : Fin k → Fin n, ‖orthantBasisCoeff n g ρ 0 k α • orthantMonomial n k α‖
        ≤ ∑ _α : Fin k → Fin n, (M_k * (16 * Real.exp 1 / ρ) ^ k) :=
          Finset.sum_le_sum fun α _ => h_each α
      _ = ((n : ℝ) ^ k) * (M_k * (16 * Real.exp 1 / ρ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ = M_star * ((4 / 3 : ℝ) ^ k * ((16 * Real.exp 1 / ρ) ^ k * (n : ℝ) ^ k)) := by
          dsimp [M_k]; ring
      _ ≤ M_star * ((2 : ℝ) ^ k * ((16 * Real.exp 1 / ρ) ^ k * (n : ℝ) ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ hMs_nn
          exact mul_le_mul_of_nonneg_right h43_le (by positivity)
      _ = M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ k := by
          congr 1
          rw [← mul_pow, ← mul_pow]
          congr 1; ring

lemma orthantEOWCore_of_mollified_seq {n : ℕ} (hn : 0 < n)
    (g_seq : ℕ → (Fin n → ℂ) → ℂ) (g_lim : (Fin n → ℂ) → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : ∀ k, OrthantEOWData n (g_seq k) ρ)
    {N : ℕ} {C_sl : ℝ} (hC_nn : 0 ≤ C_sl)
    (h_bd : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
      ∀ k, ‖orthantSlice (g_seq k) 0 y ζ‖ ≤ C_sl / |ζ.im| ^ N)
    (h_pt_sphere : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
      Filter.Tendsto (fun k => orthantSlice (g_seq k) 0 y ζ)
        Filter.atTop (nhds (orthantSlice g_lim 0 y ζ)))
    (h_pt_pos : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) (ρ / 8) ∩ TubeDomain (PosOrthant n),
      Filter.Tendsto (fun k => g_seq k w) Filter.atTop (nhds (g_lim w)))
    (h_pt_neg : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) (ρ / 8) ∩ TubeDomain (NegOrthant n),
      Filter.Tendsto (fun k => g_seq k w) Filter.atTop (nhds (g_lim w))) :
    OrthantEOWCore n g_lim := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨M_star, hMs_nn, h_coeff_bd, h_coeff_conv⟩ :=
    tendsto_orthantSliceCoeff_of_poly_im_bound g_seq g_lim hρ hdata hC_nn h_bd h_pt_sphere
  have h_basis_conv : ∀ m : ℕ, ∀ α : Fin m → Fin n, ∃ c : ℂ,
      Filter.Tendsto (fun k => orthantBasisCoeff n (g_seq k) ρ 0 m α)
        Filter.atTop (nhds c) := by
    intro m α
    cases m with
    | zero =>
      have hy0_box : (fun _ : Fin n => ρ / 4) ∈ orthantBox n ρ :=
        fun _ => ⟨by linarith, by linarith⟩
      rcases h_coeff_conv _ hy0_box 0 with ⟨c, hc⟩
      exact ⟨c, hc⟩
    | succ m =>
      let m1 := m + 1
      have hm1 : 0 < m1 := Nat.succ_pos m
      have h_each_S : ∀ S : Finset (Fin m1), ∃ c : ℂ,
          Filter.Tendsto
            (fun k => orthantSliceCoeff (g_seq k) 0 (orthantYStep n ρ m1 α S) m1)
            Filter.atTop (nhds c) :=
        fun S => h_coeff_conv _ (orthantYStep_mem_box hρ hm1 α S) m1
      choose cS hcS using h_each_S
      refine ⟨(((m1.factorial : ℂ) * ((ρ / (8 * (m1 : ℝ)) : ℝ) : ℂ) ^ m1)⁻¹ *
        ∑ S : Finset (Fin m1), (-1 : ℂ) ^ (m1 - S.card) * cS S), ?_⟩
      dsimp [orthantBasisCoeff]
      exact (tendsto_finsetSum _ fun S _ => (hcS S).const_mul _).const_mul _
  choose c_lim hc_lim using h_basis_conv
  let P_lim : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ :=
    fun m => ∑ α : Fin m → Fin n, c_lim m α • orthantMonomial n m α
  have hP_seq_norm : ∀ k m : ℕ,
      ‖orthantPowerSeries n (g_seq k) ρ m‖ ≤
        M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m :=
    fun k m => norm_orthantPowerSeries_le_of_sliceCoeff_geom hn (g_seq k) hρ hMs_nn
      (fun y hy q => h_coeff_bd y hy q k) m
  have hP_conv : ∀ m : ℕ,
      Filter.Tendsto (fun k => orthantPowerSeries n (g_seq k) ρ m)
        Filter.atTop (nhds (P_lim m)) := by
    intro m
    dsimp [orthantPowerSeries, P_lim]
    exact tendsto_finsetSum _ fun α _ => (hc_lim m α).smul_const _
  have hP_lim_norm : ∀ m : ℕ,
      ‖P_lim m‖ ≤ M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m := fun m =>
    le_of_tendsto (tendsto_norm.comp (hP_conv m))
      (Filter.Eventually.of_forall fun k => hP_seq_norm k m)
  let r₁ : ℝ := min (ρ / 8) (ρ / (64 * Real.exp 1 * (n : ℝ)))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_ρ8 : r₁ ≤ ρ / 8 := min_le_left _ _
  let r₁_nn : NNReal := ⟨r₁, hr₁_pos.le⟩
  have h_rad_of_bd : ∀ P : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ,
      (∀ m, ‖P m‖ ≤ M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m) →
      (r₁_nn : ENNReal) ≤ P.radius := by
    intro P hP_bd
    refine FormalMultilinearSeries.le_radius_of_bound P M_star fun m => ?_
    have hr_le : (r₁_nn : ℝ) ≤ ρ / (64 * Real.exp 1 * (n : ℝ)) := min_le_right _ _
    have h_prod : (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m * (r₁_nn : ℝ) ^ m ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      have h1 : (32 * Real.exp 1 * (n : ℝ) / ρ) * (r₁_nn : ℝ) ≤
          (32 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (64 * Real.exp 1 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have h2 : (32 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (64 * Real.exp 1 * (n : ℝ))) = 1 / 2 := by
        have he : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [hρ.ne', hn_pos.ne', he]
        ring
      linarith
    calc ‖P m‖ * (r₁_nn : ℝ) ^ m
        ≤ (M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m) * (r₁_nn : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hP_bd m) (pow_nonneg hr₁_pos.le m)
      _ = M_star * ((32 * Real.exp 1 * (n : ℝ) / ρ) ^ m * (r₁_nn : ℝ) ^ m) := by ring
      _ ≤ M_star * 1 := mul_le_mul_of_nonneg_left h_prod hMs_nn
      _ = M_star := mul_one _
  have hr₁_enn : (0 : ENNReal) < (r₁_nn : ENNReal) :=
    ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr₁_pos)
  have hPlim_rad : (r₁_nn : ENNReal) ≤ P_lim.radius := h_rad_of_bd P_lim hP_lim_norm
  let G_lim : (Fin n → ℂ) → ℂ := P_lim.sum
  have hG_series : HasFPowerSeriesOnBall G_lim P_lim 0 r₁_nn :=
    (P_lim.hasFPowerSeriesOnBall (lt_of_lt_of_le hr₁_enn hPlim_rad)).mono hr₁_enn hPlim_rad
  have hG_an : AnalyticOnNhd ℂ G_lim (Metric.ball 0 r₁) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : Fin n → ℂ) r₁_nn := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖z‖ < r₁
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact hG_series.analyticAt_of_mem hze
  have h_sum_tendsto : ∀ w : Fin n → ℂ, ‖w‖ ≤ 3 * r₁ / 4 →
      Filter.Tendsto (fun k => (orthantPowerSeries n (g_seq k) ρ).sum w)
        Filter.atTop (nhds (G_lim w)) := by
    intro w hw
    have hw_le : ‖w‖ ≤ ρ / (64 * Real.exp 1 * (n : ℝ)) := by
      have hr_le : r₁ ≤ ρ / (64 * Real.exp 1 * (n : ℝ)) := min_le_right _ _
      linarith [norm_nonneg w]
    change Filter.Tendsto
      (fun k => ∑' m : ℕ, (orthantPowerSeries n (g_seq k) ρ m) (fun _ => w))
      Filter.atTop (nhds (∑' m : ℕ, (P_lim m) (fun _ => w)))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℕ => M_star * (1 / 2 : ℝ) ^ m)
      (summable_geometric_two.mul_left M_star)
      (fun m => ?_)
      (Filter.Eventually.of_forall fun k m => ?_)
    · let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => Fin n → ℂ) ℂ (fun _ => w)
      exact ev.continuous.tendsto _ |>.comp (hP_conv m)
    · have h_op := ContinuousMultilinearMap.le_opNorm
        (orthantPowerSeries n (g_seq k) ρ m) (fun _ : Fin m => w)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h_op
      have h_prod : (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m * ‖w‖ ^ m ≤ (1 / 2 : ℝ) ^ m := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        have h1 : (32 * Real.exp 1 * (n : ℝ) / ρ) * ‖w‖ ≤
            (32 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (64 * Real.exp 1 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
        have h2 : (32 * Real.exp 1 * (n : ℝ) / ρ) * (ρ / (64 * Real.exp 1 * (n : ℝ))) = 1 / 2 := by
          have he : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
          field_simp [hρ.ne', hn_pos.ne', he]
          ring
        linarith
      calc ‖(orthantPowerSeries n (g_seq k) ρ m) (fun _ => w)‖
          ≤ ‖orthantPowerSeries n (g_seq k) ρ m‖ * ‖w‖ ^ m := h_op
        _ ≤ (M_star * (32 * Real.exp 1 * (n : ℝ) / ρ) ^ m) * ‖w‖ ^ m :=
            mul_le_mul_of_nonneg_right (hP_seq_norm k m) (pow_nonneg (norm_nonneg w) m)
        _ = M_star * ((32 * Real.exp 1 * (n : ℝ) / ρ) ^ m * ‖w‖ ^ m) := by ring
        _ ≤ M_star * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h_prod hMs_nn
  obtain ⟨hW₁_open, hW₁_ne, hW₁_sub, hW₁_norm, hW₂_open, hW₂_ne, hW₂_sub, hW₂_norm⟩ :=
    orthantPosNegOpen_props n hr₁_pos
  have h_eq_k : ∀ k : ℕ,
      EqOn (orthantPowerSeries n (g_seq k) ρ).sum (g_seq k) (orthantPosOpen n r₁) ∧
        EqOn (orthantPowerSeries n (g_seq k) ρ).sum (g_seq k) (orthantNegOpen n r₁) :=
    fun k => orthantPowerSeries_sum_eqOn_posNegOpen hn (g_seq k) hρ hr₁_pos hr₁_ρ8 (hdata k)
      (h_rad_of_bd _ (hP_seq_norm k))
  refine ⟨r₁, hr₁_pos, G_lim, hG_an,
    ⟨orthantPosOpen n r₁, hW₁_open, hW₁_ne, hW₁_sub, fun w hw => ?_⟩,
    ⟨orthantNegOpen n r₁, hW₂_open, hW₂_ne, hW₂_sub, fun w hw => ?_⟩⟩
  · have hw_ρ8 : w ∈ Metric.ball (0 : Fin n → ℂ) (ρ / 8) ∩ TubeDomain (PosOrthant n) :=
      ⟨Metric.ball_subset_ball hr₁_ρ8 (hW₁_sub hw).1, (hW₁_sub hw).2⟩
    have h1 := h_sum_tendsto w (hW₁_norm w hw)
    have h2 : Filter.Tendsto (fun k => (orthantPowerSeries n (g_seq k) ρ).sum w)
        Filter.atTop (nhds (g_lim w)) :=
      (h_pt_pos w hw_ρ8).congr fun k => ((h_eq_k k).1 hw).symm
    exact tendsto_nhds_unique h1 h2
  · have hw_ρ8 : w ∈ Metric.ball (0 : Fin n → ℂ) (ρ / 8) ∩ TubeDomain (NegOrthant n) :=
      ⟨Metric.ball_subset_ball hr₁_ρ8 (hW₂_sub hw).1, (hW₂_sub hw).2⟩
    have h1 := h_sum_tendsto w (hW₂_norm w hw)
    have h2 : Filter.Tendsto (fun k => (orthantPowerSeries n (g_seq k) ρ).sum w)
        Filter.atTop (nhds (g_lim w)) :=
      (h_pt_neg w hw_ρ8).congr fun k => ((h_eq_k k).2 hw).symm
    exact tendsto_nhds_unique h1 h2

theorem local_eow_of_tempered_boundary {n : ℕ} (hn : 0 < n)
    (Ω_n : Opens (Fin n → ℝ))
    (V_plus V_minus : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_minus_open : IsOpen V_minus)
    (h_opposite : V_minus = (fun v => -v) '' V_plus)
    (hV_plus_conv : Convex ℝ V_plus)
    (hV_ne : V_plus.Nonempty)
    (h0_not_mem : (0 : Fin n → ℝ) ∉ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f_plus (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f_minus (TubeDomain V_minus))
    (hf_plus_growth : HasPolynomialTubeGrowth V_plus f_plus)
    (hf_minus_growth : HasPolynomialTubeGrowth V_minus f_minus)
    (U : Opens (Fin n → ℝ)) (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (T_plus : 𝓓'(Ω_n, ℂ)) (hT_plus : HasBoundaryValue Ω_n f_plus V_plus T_plus)
    (T_minus : 𝓓'(Ω_n, ℂ)) (hT_minus : HasBoundaryValue Ω_n f_minus V_minus T_minus)
    (h_match : EqualOn Ω_n T_plus T_minus U hU) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0_cl : (0 : Fin n → ℝ) ∈ closure V_plus := by
    rcases hV_ne with ⟨v, hv⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c : ℝ := ε / (2 * (‖v‖ + 1))
    have hc_pos : 0 < c := by positivity
    refine ⟨fun i => c * v i, hV_plus_cone v hv c hc_pos, ?_⟩
    rw [dist_zero_left]
    have h_norm : ‖fun i : Fin n => c * v i‖ = c * ‖v‖ := by
      change ‖c • v‖ = c * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [h_norm]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have h_disj : Disjoint V_plus V_minus :=
    disjoint_opposite_of_convex_zero_not_mem h_opposite hV_plus_conv h0_not_mem
  have h0_minus : (0 : Fin n → ℝ) ∉ V_minus := by
    rw [h_opposite]
    rintro ⟨u, hu, hu0⟩
    exact h0_not_mem (neg_eq_zero.mp hu0 ▸ hu)
  have hV_minus_cone : ∀ v ∈ V_minus, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V_minus := by
    intro v hv c hc
    rw [h_opposite] at hv ⊢
    rcases hv with ⟨u, hu, rfl⟩
    refine ⟨fun i => c * u i, hV_plus_cone u hu c hc, ?_⟩
    ext i; simp [mul_neg]
  let fg := glueWedgeFun V_plus f_plus f_minus
  have hfg_plus : DifferentiableOn ℂ fg (TubeDomain V_plus) :=
    hf_plus_holo.congr (fun _ hz => glueWedgeFun_eq_plus hz)
  have hfg_minus : DifferentiableOn ℂ fg (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) := by
    rw [← h_opposite]
    exact hf_minus_holo.congr (fun _ hz => glueWedgeFun_eq_minus h_disj h0_minus hz)
  obtain ⟨v, hli, hv⟩ := exists_linearIndependent_mem_open hV_plus_open hV_ne
  let M_v : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v j i
  let Δ_plus : Set (Fin n → ℝ) := orthantSimplex v
  let Δ_minus : Set (Fin n → ℝ) := (fun u => -u) '' Δ_plus
  have hΔp_comp : IsCompact Δ_plus := isCompact_orthantSimplex v
  have hΔp_sub : Δ_plus ⊆ V_plus := orthantSimplex_subset hV_plus_conv hv
  have hΔp_ne : Δ_plus.Nonempty := orthantSimplex_nonempty hn v
  have hΔm_comp : IsCompact Δ_minus := hΔp_comp.image continuous_neg
  have hΔm_sub : Δ_minus ⊆ V_minus := by
    rw [h_opposite]
    exact Set.image_mono hΔp_sub
  have hΔm_ne : Δ_minus.Nonempty := hΔp_ne.image _
  let K_v : ℝ := 1 + ∑ j : Fin n, ‖v j‖
  have hKv_pos : 0 < K_v := by
    dsimp [K_v]
    have : 0 ≤ ∑ j : Fin n, ‖v j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (v j)
    linarith
  have hMv_norm : ∀ u : Fin n → ℝ, ‖M_v.mulVec u‖ ≤ K_v * ‖u‖ := by
    intro u
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKv_pos.le (norm_nonneg u))).mpr fun i => ?_
    dsimp [M_v, Matrix.mulVec, dotProduct]
    calc ‖∑ j : Fin n, v j i * u j‖
        ≤ ∑ j : Fin n, ‖v j i * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖v j‖ * ‖u‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm (v j) i) (norm_le_pi_norm u j)
            (norm_nonneg _) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖v j‖) * ‖u‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K_v * ‖u‖ := mul_le_mul_of_nonneg_right (by dsimp [K_v]; linarith) (norm_nonneg u)
  have h_core_all : ∀ x₀ ∈ (U : Set (Fin n → ℝ)), LocalEOWCore V_plus fg x₀ := by
    intro x₀ hx₀
    rcases (Metric.nhds_basis_closedBall.mem_iff).mp (U.isOpen.mem_nhds hx₀) with
      ⟨r_U, hr_U_pos, hr_U_sub⟩
    let R₀ : ℝ := r_U / 2
    have hR₀_pos : 0 < R₀ := half_pos hr_U_pos
    have h2R₀_sub : Metric.closedBall x₀ (2 * R₀) ⊆ (U : Set (Fin n → ℝ)) := by
      have heq : 2 * R₀ = r_U := by dsimp [R₀]; ring
      rwa [heq]
    let ρ : ℝ := min (1 / (2 * (n : ℝ))) (R₀ / (2 * K_v))
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
    have hnρ_le : (n : ℝ) * ρ ≤ 1 / 2 := by
      have h1 : ρ ≤ 1 / (2 * (n : ℝ)) := min_le_left _ _
      calc (n : ℝ) * ρ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = 1 / 2 := by field_simp [hn_pos.ne']
    have hKv_ρ_le : K_v * ρ ≤ R₀ / 2 := by
      have h1 : ρ ≤ R₀ / (2 * K_v) := min_le_right _ _
      calc K_v * ρ ≤ K_v * (R₀ / (2 * K_v)) := mul_le_mul_of_nonneg_left h1 hKv_pos.le
        _ = R₀ / 2 := by field_simp [hKv_pos.ne']
    let ε_seq : ℕ → ℝ := fun k => min (R₀ / 2) (1 / ((k : ℝ) + 1))
    have hε_pos : ∀ k, 0 < ε_seq k := fun k => lt_min (half_pos hR₀_pos) (by positivity)
    have hε_le : ∀ k, ε_seq k ≤ R₀ / 2 := fun k => min_le_left _ _
    have hε_lim : Filter.Tendsto ε_seq Filter.atTop (nhds 0) := by
      have h_inv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun k => (hε_pos k).le) (fun k => min_le_right _ _) h_inv
    let χ_seq : ℕ → (Fin n → ℝ) → ℝ := fun k => unitMollifier n (hε_pos k)
    have hχ_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ_seq k) := fun k => contDiff_unitMollifier n (hε_pos k)
    have hχ_supp : ∀ k, _root_.HasCompactSupport (χ_seq k) :=
      fun k => hasCompactSupport_unitMollifier n (hε_pos k)
    have hχ_tsupp : ∀ k, tsupport (χ_seq k) ⊆ Metric.closedBall 0 (R₀ / 2) := fun k =>
      (tsupport_unitMollifier_subset n (hε_pos k)).trans
        (Metric.closedBall_subset_closedBall (hε_le k))
    have hR_sub : Metric.closedBall x₀ (R₀ + R₀ / 2) ⊆ (U : Set (Fin n → ℝ)) :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans h2R₀_sub
    let g_seq : ℕ → (Fin n → ℂ) → ℂ := fun k w =>
      if w ∈ TubeDomain (PosOrthant n) then
        tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w)
      else if w ∈ TubeDomain (NegOrthant n) then
        tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w)
      else
        shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k)
          (x₀ + M_v.mulVec fun j => (w j).re)
    have h_pos_neg_disj : ∀ w : Fin n → ℂ,
        w ∈ TubeDomain (PosOrthant n) → w ∉ TubeDomain (NegOrthant n) := by
      intro w hwp hwn
      have hp := hwp ⟨0, hn⟩
      have hm := hwn ⟨0, hn⟩
      linarith
    have hre_map_cb : ∀ w : Fin n → ℂ, ‖w‖ ≤ 2 * ρ →
        (x₀ + M_v.mulVec fun j => (w j).re) ∈ Metric.closedBall x₀ R₀ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hre_norm : ‖fun j : Fin n => (w j).re‖ ≤ 2 * ρ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (w j)).trans ((norm_le_pi_norm w j).trans hw)
      calc ‖M_v.mulVec fun j => (w j).re‖
          ≤ K_v * ‖fun j : Fin n => (w j).re‖ := hMv_norm _
        _ ≤ K_v * (2 * ρ) := mul_le_mul_of_nonneg_left hre_norm hKv_pos.le
        _ = 2 * (K_v * ρ) := by ring
        _ ≤ R₀ := by linarith
    have hdata_seq : ∀ k, OrthantEOWData n (g_seq k) ρ := by
      intro k
      obtain ⟨L_p, hLp_nn, hLp_bd, hBp_cont⟩ :=
        exists_uniform_lipschitz_boundary_tubeConv Ω_n hU hV_plus_open hV_plus_cone
          hf_plus_holo hf_plus_growth hT_plus (hχ_cd k) (hχ_supp k) (half_pos hR₀_pos)
          (hχ_tsupp k) x₀ hR₀_pos hR_sub hΔp_comp hΔp_ne hΔp_sub
      obtain ⟨L_m, hLm_nn, hLm_bd, _hBm_cont⟩ :=
        exists_uniform_lipschitz_boundary_tubeConv Ω_n hU hV_minus_open hV_minus_cone
          hf_minus_holo hf_minus_growth hT_minus (hχ_cd k) (hχ_supp k) (half_pos hR₀_pos)
          (hχ_tsupp k) x₀ hR₀_pos hR_sub hΔm_comp hΔm_ne hΔm_sub
      have h_holo_p : DifferentiableOn ℂ (tubeConv f_plus (χ_seq k) ∘ cAffine M_v x₀)
          (TubeDomain (PosOrthant n)) :=
        (differentiableOn_tubeConv hV_plus_open hf_plus_holo (hχ_cd k).continuous (hχ_supp k)
          ).comp (differentiable_cAffine M_v x₀).differentiableOn
          (fun w hw => cAffine_mem_tube_plus hn hV_plus_conv hV_plus_cone v hv x₀ w hw)
      have h_holo_m : DifferentiableOn ℂ (tubeConv f_minus (χ_seq k) ∘ cAffine M_v x₀)
          (TubeDomain (NegOrthant n)) := by
        refine (differentiableOn_tubeConv hV_minus_open hf_minus_holo
          (hχ_cd k).continuous (hχ_supp k)).comp
          (differentiable_cAffine M_v x₀).differentiableOn fun w hw => ?_
        rw [h_opposite]
        exact cAffine_mem_tube_minus hn hV_plus_conv hV_plus_cone v hv x₀ w hw
      refine ⟨?_, ?_, ?_⟩
      · exact (h_holo_p.mono Set.inter_subset_right).congr fun w hw => by simp [g_seq, hw.2]
      · refine (h_holo_m.mono Set.inter_subset_right).congr fun w hw => ?_
        have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => h_pos_neg_disj w hp hw.2
        simp [g_seq, hnp, hw.2]
      · intro w₀ ⟨hw₀_ball, hw₀_cases⟩
        rcases hw₀_cases with (hwp | hwm) | hw_real
        · have h_open : IsOpen (Metric.ball (0 : Fin n → ℂ) ρ ∩ TubeDomain (PosOrthant n)) :=
            Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant n))
          have h_cwa : ContinuousWithinAt (g_seq k)
              (Metric.ball 0 ρ ∩ TubeDomain (PosOrthant n)) w₀ :=
            ((h_holo_p.continuousOn.mono Set.inter_subset_right).congr
              fun w hw => by simp [g_seq, hw.2]) w₀ ⟨hw₀_ball, hwp⟩
          exact (h_cwa.continuousAt (h_open.mem_nhds ⟨hw₀_ball, hwp⟩)).continuousWithinAt
        · have h_open : IsOpen (Metric.ball (0 : Fin n → ℂ) ρ ∩ TubeDomain (NegOrthant n)) :=
            Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_NegOrthant n))
          have h_cwa : ContinuousWithinAt (g_seq k)
              (Metric.ball 0 ρ ∩ TubeDomain (NegOrthant n)) w₀ :=
            ((h_holo_m.continuousOn.mono Set.inter_subset_right).congr fun w hw => by
              have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => h_pos_neg_disj w hp hw.2
              simp [g_seq, hnp, hw.2]) w₀ ⟨hw₀_ball, hwm⟩
          exact (h_cwa.continuousAt (h_open.mem_nhds ⟨hw₀_ball, hwm⟩)).continuousWithinAt
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          let x_re : (Fin n → ℂ) → (Fin n → ℝ) := fun w => x₀ + M_v.mulVec fun j => (w j).re
          have hxre_cont : Continuous x_re :=
            continuous_const.add
              ((Matrix.mulVecLin M_v).toContinuousLinearMap.continuous.comp
                (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
          have hw₀_cb : x_re w₀ ∈ Metric.closedBall x₀ R₀ := by
            refine hre_map_cb w₀ ?_
            have hlt : ‖w₀‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw₀_ball
            linarith
          have hB_xre_cont : ContinuousWithinAt
              (fun w => shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w))
              (Metric.ball 0 ρ) w₀ :=
            (hBp_cont (x_re w₀) hw₀_cb).comp hxre_cont.continuousWithinAt fun w hw => by
              refine hre_map_cb w ?_
              have hlt : ‖w‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
              linarith
          rcases Metric.continuousWithinAt_iff.mp hB_xre_cont (ε / 2) (half_pos hε) with
            ⟨δ₁, hδ₁, hδ₁_close⟩
          let L_tot : ℝ := L_p + L_m + 1
          have hLt_pos : 0 < L_tot := by dsimp [L_tot]; positivity
          let δ : ℝ := min δ₁ (min (1 / (2 * (n : ℝ))) (ε / (2 * (n : ℝ) * L_tot)))
          have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
          have hgw₀ : g_seq k w₀ =
              shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w₀) := by
            have hnp : w₀ ∉ TubeDomain (PosOrthant n) := fun hp => by
              have h0 : 0 < (w₀ ⟨0, hn⟩).im := hp ⟨0, hn⟩
              rw [hw_real ⟨0, hn⟩] at h0
              exact lt_irrefl 0 h0
            have hnm : w₀ ∉ TubeDomain (NegOrthant n) := fun hm => by
              have h0 : (w₀ ⟨0, hn⟩).im < 0 := hm ⟨0, hn⟩
              rw [hw_real ⟨0, hn⟩] at h0
              exact lt_irrefl 0 h0
            simp [g_seq, hnp, hnm, x_re]
          refine ⟨δ, hδ_pos, fun w ⟨hw_ball, hw_c⟩ hw_dist => ?_⟩
          have hw_δ₁ : dist w w₀ < δ₁ := lt_of_lt_of_le hw_dist (min_le_left _ _)
          have hB_diff : ‖shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k)
              (x_re w) - g_seq k w₀‖ < ε / 2 := by
            rw [hgw₀, ← dist_eq_norm]
            exact hδ₁_close hw_ball hw_δ₁
          have hw_cb : x_re w ∈ Metric.closedBall x₀ R₀ := by
            refine hre_map_cb w ?_
            have hlt : ‖w‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
            linarith
          have him_sum_lt : ∀ sgn : ℝ, |sgn| = 1 →
              ∑ j : Fin n, sgn * (w j).im ≤ (n : ℝ) * dist w w₀ := by
            intro sgn hsgn
            calc ∑ j : Fin n, sgn * (w j).im
                ≤ ∑ j : Fin n, |sgn * (w j).im| := Finset.sum_le_sum fun j _ => le_abs_self _
              _ ≤ ∑ _j : Fin n, dist w w₀ := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul, hsgn, one_mul]
                  have h0 : (w j).im = (w j - w₀ j).im := by simp [hw_real j]
                  have hdist_j : ‖w j - w₀ j‖ ≤ dist w w₀ := by
                    simpa [dist_eq_norm] using dist_le_pi_dist w w₀ j
                  rw [h0]
                  exact (Complex.abs_im_le_norm _).trans hdist_j
              _ = (n : ℝ) * dist w w₀ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases hw_c with (hwp | hwm) | hwr
          · obtain ⟨hS_pos, hθ_mem, hc_eq⟩ := cAffine_posOrthant_decomp hn v x₀ hwp
            let S : ℝ := ∑ j : Fin n, (w j).im
            have hS_le_dist : S ≤ (n : ℝ) * dist w w₀ := by
              simpa [S] using him_sum_lt 1 (by norm_num)
            have hS_lt_δ : S < (n : ℝ) * δ :=
              lt_of_le_of_lt hS_le_dist (mul_lt_mul_of_pos_left hw_dist hn_pos)
            have hS_12 : S ≤ 1 / 2 := by
              have h1 : δ ≤ 1 / (2 * (n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
              have h2 : (n : ℝ) * δ ≤ 1 / 2 := by
                calc (n : ℝ) * δ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
                      mul_le_mul_of_nonneg_left h1 hn_pos.le
                  _ = 1 / 2 := by field_simp [hn_pos.ne']
              linarith
            have hgw : g_seq k w = tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w) := by
              simp [g_seq, hwp]
            have h_lip := hLp_bd (x_re w) hw_cb _ hθ_mem S ⟨hS_pos, hS_12⟩
            rw [← hc_eq] at h_lip
            have hLp_lt : L_p * S < ε / 2 := by
              have h1 : δ ≤ ε / (2 * (n : ℝ) * L_tot) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have h2 : (n : ℝ) * δ ≤ ε / (2 * L_tot) := by
                calc (n : ℝ) * δ ≤ (n : ℝ) * (ε / (2 * (n : ℝ) * L_tot)) :=
                      mul_le_mul_of_nonneg_left h1 hn_pos.le
                  _ = ε / (2 * L_tot) := by field_simp [hn_pos.ne', hLt_pos.ne']
              calc L_p * S ≤ L_p * ((n : ℝ) * δ) := mul_le_mul_of_nonneg_left hS_lt_δ.le hLp_nn
                _ ≤ L_p * (ε / (2 * L_tot)) := mul_le_mul_of_nonneg_left h2 hLp_nn
                _ = (L_p / L_tot) * (ε / 2) := by ring_nf
                _ < 1 * (ε / 2) := by
                    refine mul_lt_mul_of_pos_right ?_ (half_pos hε)
                    rw [div_lt_one hLt_pos]
                    dsimp [L_tot]; linarith
                _ = ε / 2 := one_mul _
            rw [dist_eq_norm, hgw]
            calc ‖tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w) - g_seq k w₀‖
                ≤ ‖tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w) -
                    shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w)‖ +
                  ‖shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w) -
                    g_seq k w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h_lip hLp_lt) hB_diff
              _ = ε := add_halves ε
          · obtain ⟨hS_pos, hθ_mem, hc_eq⟩ := cAffine_negOrthant_decomp hn v x₀ hwm
            let S : ℝ := ∑ j : Fin n, -(w j).im
            have hS_le_dist : S ≤ (n : ℝ) * dist w w₀ := by
              simpa [S] using him_sum_lt (-1) (by norm_num)
            have hS_lt_δ : S < (n : ℝ) * δ :=
              lt_of_le_of_lt hS_le_dist (mul_lt_mul_of_pos_left hw_dist hn_pos)
            have hS_12 : S ≤ 1 / 2 := by
              have h1 : δ ≤ 1 / (2 * (n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
              have h2 : (n : ℝ) * δ ≤ 1 / 2 := by
                calc (n : ℝ) * δ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
                      mul_le_mul_of_nonneg_left h1 hn_pos.le
                  _ = 1 / 2 := by field_simp [hn_pos.ne']
              linarith
            have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => h_pos_neg_disj w hp hwm
            have hgw : g_seq k w = tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w) := by
              simp [g_seq, hnp, hwm]
            have h_lip := hLm_bd (x_re w) hw_cb _ hθ_mem S ⟨hS_pos, hS_12⟩
            rw [← hc_eq, ← shiftedBoundaryEval_eq_of_equalOn Ω_n hU h_match] at h_lip
            have hLm_lt : L_m * S < ε / 2 := by
              have h1 : δ ≤ ε / (2 * (n : ℝ) * L_tot) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have h2 : (n : ℝ) * δ ≤ ε / (2 * L_tot) := by
                calc (n : ℝ) * δ ≤ (n : ℝ) * (ε / (2 * (n : ℝ) * L_tot)) :=
                      mul_le_mul_of_nonneg_left h1 hn_pos.le
                  _ = ε / (2 * L_tot) := by field_simp [hn_pos.ne', hLt_pos.ne']
              calc L_m * S ≤ L_m * ((n : ℝ) * δ) := mul_le_mul_of_nonneg_left hS_lt_δ.le hLm_nn
                _ ≤ L_m * (ε / (2 * L_tot)) := mul_le_mul_of_nonneg_left h2 hLm_nn
                _ = (L_m / L_tot) * (ε / 2) := by ring_nf
                _ < 1 * (ε / 2) := by
                    refine mul_lt_mul_of_pos_right ?_ (half_pos hε)
                    rw [div_lt_one hLt_pos]
                    dsimp [L_tot]; linarith
                _ = ε / 2 := one_mul _
            rw [dist_eq_norm, hgw]
            calc ‖tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w) - g_seq k w₀‖
                ≤ ‖tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w) -
                    shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w)‖ +
                  ‖shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w) -
                    g_seq k w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h_lip hLm_lt) hB_diff
              _ = ε := add_halves ε
          · have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => by
              have h0 : 0 < (w ⟨0, hn⟩).im := hp ⟨0, hn⟩
              rw [hwr ⟨0, hn⟩] at h0
              exact lt_irrefl 0 h0
            have hnm : w ∉ TubeDomain (NegOrthant n) := fun hm => by
              have h0 : (w ⟨0, hn⟩).im < 0 := hm ⟨0, hn⟩
              rw [hwr ⟨0, hn⟩] at h0
              exact lt_irrefl 0 h0
            have hgw : g_seq k w =
                shiftedBoundaryEval Ω_n hU T_plus (χ_seq k) (hχ_cd k) (hχ_tsupp k) (x_re w) := by
              simp [g_seq, hnp, hnm, x_re]
            rw [dist_eq_norm, hgw]
            exact hB_diff.trans (half_lt_self hε)
    rcases hf_plus_growth (Metric.closedBall x₀ (2 * R₀)) Δ_plus
      (isCompact_closedBall _ _) hΔp_comp hΔp_sub with ⟨N_p, C_p, hCp_nn, hCp_bd⟩
    rcases hf_minus_growth (Metric.closedBall x₀ (2 * R₀)) Δ_minus
      (isCompact_closedBall _ _) hΔm_comp hΔm_sub with ⟨N_m, C_m, hCm_nn, hCm_bd⟩
    let N_max : ℕ := max N_p N_m
    let C_sl : ℝ := (C_p + C_m) * (8 / ρ) ^ N_max
    have hCsl_nn : 0 ≤ C_sl := by dsimp [C_sl]; positivity
    have h_sphere_bd : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
        ∀ k, ‖orthantSlice (g_seq k) 0 y ζ‖ ≤ C_sl / |ζ.im| ^ N_max := by
      intro y hy ζ hζ him_ne k
      have hy_pos := orthantBox_subset_posOrthant n hρ_pos hy
      have hy_norm := orthantBox_norm_le hρ_pos hy
      let w : Fin n → ℂ := fun i => (0 : ℂ) + ζ * (y i : ℂ)
      have hζ_norm : ‖ζ‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hw_norm : ‖w‖ ≤ 2 * ρ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        have hyi : |y i| ≤ 3 * ρ / 8 := (norm_le_pi_norm y i).trans hy_norm
        calc ‖(0 : ℂ) + ζ * (y i : ℂ)‖ = ‖ζ‖ * |y i| := by
              rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (5 / 4) * (3 * ρ / 8) := by rw [hζ_norm]; linarith
          _ ≤ 2 * ρ := by linarith
      have hx_cb : (x₀ + M_v.mulVec fun j => (w j).re) ∈ Metric.closedBall x₀ R₀ :=
        hre_map_cb w hw_norm
      have him_abs_le : |ζ.im| ≤ 5 / 4 := (Complex.abs_im_le_norm ζ).trans_eq hζ_norm
      have him_abs_pos : 0 < |ζ.im| := abs_pos.mpr him_ne
      have h_y_sum_ge : ρ / 8 ≤ ∑ j : Fin n, y j :=
        le_trans (hy ⟨0, hn⟩).1
          (Finset.single_le_sum (fun j _ => (hy_pos j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
      have h_y_sum_le : ∑ j : Fin n, y j ≤ (n : ℝ) * (3 * ρ / 8) := by
        calc ∑ j : Fin n, y j ≤ ∑ _j : Fin n, (3 * ρ / 8) :=
              Finset.sum_le_sum fun j _ => (hy j).2
          _ = (n : ℝ) * (3 * ρ / 8) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · have hwm : w ∈ TubeDomain (NegOrthant n) := fun i => by
          dsimp [w]; simp [Complex.mul_im, mul_neg_of_neg_of_pos him_neg (hy_pos i)]
        have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => h_pos_neg_disj w hp hwm
        obtain ⟨hS_pos, hθ_mem, hc_eq⟩ := cAffine_negOrthant_decomp hn v x₀ hwm
        let S : ℝ := ∑ j : Fin n, -(w j).im
        have hS_eq : S = |ζ.im| * ∑ j : Fin n, y j := by
          dsimp [S, w]
          rw [abs_of_neg him_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_im]
        have hS_le1 : S ≤ 1 := by
          rw [hS_eq]
          calc |ζ.im| * ∑ j : Fin n, y j
              ≤ (5 / 4) * ((n : ℝ) * (3 * ρ / 8)) :=
                mul_le_mul him_abs_le h_y_sum_le
                  (Finset.sum_nonneg fun j _ => (hy_pos j).le) (by norm_num)
            _ = (15 / 32) * ((n : ℝ) * ρ) := by ring
            _ ≤ (15 / 32) * (1 / 2) := mul_le_mul_of_nonneg_left hnρ_le (by norm_num)
            _ ≤ 1 := by norm_num
        have hS_ge : (ρ / 8) * |ζ.im| ≤ S := by
          rw [hS_eq, mul_comm]
          exact mul_le_mul_of_nonneg_left h_y_sum_ge him_abs_pos.le
        have hS_le_ρ8 : S ≤ 1 := hS_le1
        have h_slice_eq : orthantSlice (g_seq k) 0 y ζ =
            tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w) := by
          dsimp [orthantSlice]
          change g_seq k w = _
          simp [g_seq, hnp, hwm]
        rw [h_slice_eq]
        have hzs_mem : cAffine M_v x₀ w ∈ TubeDomain V_minus := by
          rw [h_opposite]
          exact cAffine_mem_tube_minus hn hV_plus_conv hV_plus_cone v hv x₀ w hwm
        have hf_int : Integrable (fun t =>
            f_minus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)) volume :=
          ((hf_minus_holo.continuousOn.comp_continuous
            (continuous_pi fun i =>
              continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
            fun t => tube_sub_ofReal_mem hzs_mem t).mul
            (Complex.continuous_ofReal.comp (hχ_cd k).continuous)
            ).integrable_of_hasCompactSupport
            (((hχ_supp k).comp_left Complex.ofReal_zero).mul_left)
        have h_pt_t : ∀ t : Fin n → ℝ,
            ‖f_minus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)‖ ≤
              (C_m / S ^ N_m) * χ_seq k t := by
          intro t
          by_cases hχt : χ_seq k t = 0
          · simp [hχt]
          · have ht_cb : t ∈ Metric.closedBall (0 : Fin n → ℝ) (R₀ / 2) :=
              hχ_tsupp k (subset_tsupport (χ_seq k) hχt)
            have hxt_cb :
                (x₀ + M_v.mulVec fun j => (w j).re) - t ∈ Metric.closedBall x₀ (2 * R₀) := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx_cb ⊢
              rw [Metric.mem_closedBall, dist_zero_right] at ht_cb
              calc ‖(x₀ + M_v.mulVec fun j => (w j).re) - t - x₀‖
                  = ‖((x₀ + M_v.mulVec fun j => (w j).re) - x₀) - t‖ := by abel_nf
                _ ≤ ‖(x₀ + M_v.mulVec fun j => (w j).re) - x₀‖ + ‖t‖ := norm_sub_le _ _
                _ ≤ R₀ + R₀ / 2 := add_le_add hx_cb ht_cb
                _ ≤ 2 * R₀ := by linarith
            have hc_sub : (fun i => cAffine M_v x₀ w i - (t i : ℂ)) =
                fun i => ((((x₀ + M_v.mulVec fun j => (w j).re) - t) i : ℝ) : ℂ) +
                  ((S * (-(∑ j : Fin n, (S⁻¹ * -(w j).im) • v j)) i : ℝ) : ℂ) * Complex.I := by
              change cAffine M_v x₀ w = _ at hc_eq
              rw [hc_eq]
              dsimp [M_v, S]
              ext i; simp; ring_nf
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (nonneg_unitMollifier n (hε_pos k) t), hc_sub]
            exact mul_le_mul_of_nonneg_right
              (hCm_bd _ hxt_cb _ hθ_mem S hS_pos hS_le1) (nonneg_unitMollifier n (hε_pos k) t)
        have h_tc_le : ‖tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w)‖ ≤ C_m / S ^ N_m := by
          calc ‖tubeConv f_minus (χ_seq k) (cAffine M_v x₀ w)‖
              ≤ ∫ t, ‖f_minus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ t, (C_m / S ^ N_m) * χ_seq k t :=
                MeasureTheory.integral_mono hf_int.norm
                  ((integrable_unitMollifier n (hε_pos k)).const_mul _) h_pt_t
            _ = C_m / S ^ N_m := by
                rw [MeasureTheory.integral_const_mul, integral_unitMollifier n (hε_pos k), mul_one]
        have hS_pow : S ^ N_max ≤ S ^ N_m :=
          pow_le_pow_of_le_one hS_pos.le hS_le1 (le_max_right N_p N_m)
        have h1 : C_m / S ^ N_m ≤ C_m / S ^ N_max :=
          div_le_div_of_nonneg_left hCm_nn (pow_pos hS_pos N_max) hS_pow
        have h2 : C_m / S ^ N_max ≤ C_sl / |ζ.im| ^ N_max := by
          have h_ge_pow : ((ρ / 8) * |ζ.im|) ^ N_max ≤ S ^ N_max :=
            pow_le_pow_left₀ (by positivity) hS_ge N_max
          have h_div1 : C_m / S ^ N_max ≤ C_m / ((ρ / 8) * |ζ.im|) ^ N_max :=
            div_le_div_of_nonneg_left hCm_nn (by positivity) h_ge_pow
          have h_alg : C_m / ((ρ / 8) * |ζ.im|) ^ N_max =
              (C_m * (8 / ρ) ^ N_max) / |ζ.im| ^ N_max := by
            rw [mul_pow]
            have hρ8 : (ρ / 8) ^ N_max = ((8 / ρ) ^ N_max)⁻¹ := by
              rw [← inv_pow]; congr 1; field_simp [hρ_pos.ne']
            rw [hρ8]
            have h8_ne : (8 / ρ) ^ N_max ≠ 0 := pow_ne_zero _ (by positivity)
            have him_ne' : |ζ.im| ^ N_max ≠ 0 := pow_ne_zero _ him_abs_pos.ne'
            field_simp [h8_ne, him_ne']
          refine h_div1.trans ?_
          rw [h_alg]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hCp_nn]) (by positivity)) (by positivity)
        exact h_tc_le.trans (h1.trans h2)
      · have hwp : w ∈ TubeDomain (PosOrthant n) := fun i => by
          dsimp [w]; simp [Complex.mul_im, mul_pos him_pos (hy_pos i)]
        obtain ⟨hS_pos, hθ_mem, hc_eq⟩ := cAffine_posOrthant_decomp hn v x₀ hwp
        let S : ℝ := ∑ j : Fin n, (w j).im
        have hS_eq : S = |ζ.im| * ∑ j : Fin n, y j := by
          dsimp [S, w]
          rw [abs_of_pos him_pos, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_im]
        have hS_le1 : S ≤ 1 := by
          rw [hS_eq]
          calc |ζ.im| * ∑ j : Fin n, y j
              ≤ (5 / 4) * ((n : ℝ) * (3 * ρ / 8)) :=
                mul_le_mul him_abs_le h_y_sum_le
                  (Finset.sum_nonneg fun j _ => (hy_pos j).le) (by norm_num)
            _ = (15 / 32) * ((n : ℝ) * ρ) := by ring
            _ ≤ (15 / 32) * (1 / 2) := mul_le_mul_of_nonneg_left hnρ_le (by norm_num)
            _ ≤ 1 := by norm_num
        have hS_ge : (ρ / 8) * |ζ.im| ≤ S := by
          rw [hS_eq, mul_comm]
          exact mul_le_mul_of_nonneg_left h_y_sum_ge him_abs_pos.le
        have h_slice_eq : orthantSlice (g_seq k) 0 y ζ =
            tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w) := by
          dsimp [orthantSlice]
          change g_seq k w = _
          simp [g_seq, hwp]
        rw [h_slice_eq]
        have hzs_mem : cAffine M_v x₀ w ∈ TubeDomain V_plus :=
          cAffine_mem_tube_plus hn hV_plus_conv hV_plus_cone v hv x₀ w hwp
        have hf_int : Integrable (fun t =>
            f_plus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)) volume :=
          ((hf_plus_holo.continuousOn.comp_continuous
            (continuous_pi fun i =>
              continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
            fun t => tube_sub_ofReal_mem hzs_mem t).mul
            (Complex.continuous_ofReal.comp (hχ_cd k).continuous)
            ).integrable_of_hasCompactSupport
            (((hχ_supp k).comp_left Complex.ofReal_zero).mul_left)
        have h_pt_t : ∀ t : Fin n → ℝ,
            ‖f_plus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)‖ ≤
              (C_p / S ^ N_p) * χ_seq k t := by
          intro t
          by_cases hχt : χ_seq k t = 0
          · simp [hχt]
          · have ht_cb : t ∈ Metric.closedBall (0 : Fin n → ℝ) (R₀ / 2) :=
              hχ_tsupp k (subset_tsupport (χ_seq k) hχt)
            have hxt_cb :
                (x₀ + M_v.mulVec fun j => (w j).re) - t ∈ Metric.closedBall x₀ (2 * R₀) := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx_cb ⊢
              rw [Metric.mem_closedBall, dist_zero_right] at ht_cb
              calc ‖(x₀ + M_v.mulVec fun j => (w j).re) - t - x₀‖
                  = ‖((x₀ + M_v.mulVec fun j => (w j).re) - x₀) - t‖ := by abel_nf
                _ ≤ ‖(x₀ + M_v.mulVec fun j => (w j).re) - x₀‖ + ‖t‖ := norm_sub_le _ _
                _ ≤ R₀ + R₀ / 2 := add_le_add hx_cb ht_cb
                _ ≤ 2 * R₀ := by linarith
            have hc_sub : (fun i => cAffine M_v x₀ w i - (t i : ℂ)) =
                fun i => ((((x₀ + M_v.mulVec fun j => (w j).re) - t) i : ℝ) : ℂ) +
                  ((S * (∑ j : Fin n, (S⁻¹ * (w j).im) • v j) i : ℝ) : ℂ) * Complex.I := by
              change cAffine M_v x₀ w = _ at hc_eq
              rw [hc_eq]
              dsimp [M_v, S]
              ext i; simp; ring_nf
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (nonneg_unitMollifier n (hε_pos k) t), hc_sub]
            exact mul_le_mul_of_nonneg_right
              (hCp_bd _ hxt_cb _ hθ_mem S hS_pos hS_le1) (nonneg_unitMollifier n (hε_pos k) t)
        have h_tc_le : ‖tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w)‖ ≤ C_p / S ^ N_p := by
          calc ‖tubeConv f_plus (χ_seq k) (cAffine M_v x₀ w)‖
              ≤ ∫ t, ‖f_plus (fun i => cAffine M_v x₀ w i - (t i : ℂ)) * (χ_seq k t : ℂ)‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ t, (C_p / S ^ N_p) * χ_seq k t :=
                MeasureTheory.integral_mono hf_int.norm
                  ((integrable_unitMollifier n (hε_pos k)).const_mul _) h_pt_t
            _ = C_p / S ^ N_p := by
                rw [MeasureTheory.integral_const_mul, integral_unitMollifier n (hε_pos k), mul_one]
        have hS_pow : S ^ N_max ≤ S ^ N_p :=
          pow_le_pow_of_le_one hS_pos.le hS_le1 (le_max_left N_p N_m)
        have h1 : C_p / S ^ N_p ≤ C_p / S ^ N_max :=
          div_le_div_of_nonneg_left hCp_nn (pow_pos hS_pos N_max) hS_pow
        have h2 : C_p / S ^ N_max ≤ C_sl / |ζ.im| ^ N_max := by
          have h_ge_pow : ((ρ / 8) * |ζ.im|) ^ N_max ≤ S ^ N_max :=
            pow_le_pow_left₀ (by positivity) hS_ge N_max
          have h_div1 : C_p / S ^ N_max ≤ C_p / ((ρ / 8) * |ζ.im|) ^ N_max :=
            div_le_div_of_nonneg_left hCp_nn (by positivity) h_ge_pow
          have h_alg : C_p / ((ρ / 8) * |ζ.im|) ^ N_max =
              (C_p * (8 / ρ) ^ N_max) / |ζ.im| ^ N_max := by
            rw [mul_pow]
            have hρ8 : (ρ / 8) ^ N_max = ((8 / ρ) ^ N_max)⁻¹ := by
              rw [← inv_pow]; congr 1; field_simp [hρ_pos.ne']
            rw [hρ8]
            have h8_ne : (8 / ρ) ^ N_max ≠ 0 := pow_ne_zero _ (by positivity)
            have him_ne' : |ζ.im| ^ N_max ≠ 0 := pow_ne_zero _ him_abs_pos.ne'
            field_simp [h8_ne, him_ne']
          refine h_div1.trans ?_
          rw [h_alg]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hCm_nn]) (by positivity)) (by positivity)
        exact h_tc_le.trans (h1.trans h2)
    have h_pt_pos : ∀ w ∈ TubeDomain (PosOrthant n),
        Filter.Tendsto (fun k => g_seq k w) Filter.atTop
          (nhds ((fg ∘ cAffine M_v x₀) w)) := by
      intro w hwp
      have hz_p : cAffine M_v x₀ w ∈ TubeDomain V_plus :=
        cAffine_mem_tube_plus hn hV_plus_conv hV_plus_cone v hv x₀ w hwp
      have h_fg_eq : (fg ∘ cAffine M_v x₀) w = f_plus (cAffine M_v x₀ w) :=
        glueWedgeFun_eq_plus hz_p
      rw [h_fg_eq]
      exact (tendsto_tubeConv_unitMollifier hV_plus_open hf_plus_holo.continuousOn hz_p
        hε_pos hε_lim).congr fun k => by simp [g_seq, χ_seq, hwp]
    have h_pt_neg : ∀ w ∈ TubeDomain (NegOrthant n),
        Filter.Tendsto (fun k => g_seq k w) Filter.atTop
          (nhds ((fg ∘ cAffine M_v x₀) w)) := by
      intro w hwm
      have hnp : w ∉ TubeDomain (PosOrthant n) := fun hp => h_pos_neg_disj w hp hwm
      have hz_m : cAffine M_v x₀ w ∈ TubeDomain V_minus := by
        rw [h_opposite]
        exact cAffine_mem_tube_minus hn hV_plus_conv hV_plus_cone v hv x₀ w hwm
      have h_fg_eq : (fg ∘ cAffine M_v x₀) w = f_minus (cAffine M_v x₀ w) :=
        glueWedgeFun_eq_minus h_disj h0_minus hz_m
      rw [h_fg_eq]
      exact (tendsto_tubeConv_unitMollifier hV_minus_open hf_minus_holo.continuousOn hz_m
        hε_pos hε_lim).congr fun k => by simp [g_seq, χ_seq, hnp, hwm]
    have h_pt_sphere : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
        Filter.Tendsto (fun k => orthantSlice (g_seq k) 0 y ζ)
          Filter.atTop (nhds (orthantSlice (fg ∘ cAffine M_v x₀) 0 y ζ)) := by
      intro y hy ζ _ him_ne
      have hy_pos := orthantBox_subset_posOrthant n hρ_pos hy
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · exact h_pt_neg (fun i => (0 : ℂ) + ζ * (y i : ℂ)) fun i => by
          simp [Complex.mul_im, mul_neg_of_neg_of_pos him_neg (hy_pos i)]
      · exact h_pt_pos (fun i => (0 : ℂ) + ζ * (y i : ℂ)) fun i => by
          simp [Complex.mul_im, mul_pos him_pos (hy_pos i)]
    have h_orth := orthantEOWCore_of_mollified_seq hn g_seq (fg ∘ cAffine M_v x₀) hρ_pos
      hdata_seq hCsl_nn h_sphere_bd h_pt_sphere
      (fun w hw => h_pt_pos w hw.2) (fun w hw => h_pt_neg w hw.2)
    exact eow_local_core_of_orthant hn V_plus hV_plus_open hV_plus_conv hV_plus_cone fg
      hfg_plus hfg_minus x₀ v hli hv h_orth
  obtain ⟨W, F, hU_W, hF_diff, hF_p, hF_m⟩ :=
    local_eow_epstein_of_core_family V_plus hV_plus_open hV_plus_conv h0_cl fg
      hfg_plus hfg_minus U h_core_all
  refine ⟨W, F, hU_W, hF_diff, ?_, ?_⟩
  · intro z hz
    rw [hF_p hz]
    exact glueWedgeFun_eq_plus hz.2
  · intro z hz
    have hz_opp : z ∈ (W : Set (Fin n → ℂ)) ∩ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) := by
      rwa [← h_opposite]
    rw [hF_m hz_opp]
    exact glueWedgeFun_eq_minus h_disj h0_minus hz.2

end TemperedEOW

end Distribution
