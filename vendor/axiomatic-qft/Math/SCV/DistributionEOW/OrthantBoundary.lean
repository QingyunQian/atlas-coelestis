import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Math.SCV.DistributionEOW.TemperedBridge

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff
namespace Distribution
section TemperedEOW

lemma bumpOfPos_integral_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ u : Fin n → ℝ, (bumpOfPos n hε u : ℝ) := by
  let b := bumpOfPos n hε
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → ℝ) → ℝ) := b.contDiff
  have hb_int : Integrable (b : (Fin n → ℝ) → ℝ) volume :=
    hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have h_ball_sub : Metric.ball (0 : Fin n → ℝ) (ε / 2) ⊆ Metric.closedBall 0 b.rIn :=
    Metric.ball_subset_closedBall
  have h_set_le : ∫ x in Metric.ball (0 : Fin n → ℝ) (ε / 2), (b x : ℝ) ≤ ∫ x, (b x : ℝ) :=
    setIntegral_le_integral hb_int (Filter.Eventually.of_forall fun _ => b.nonneg)
  have h_one : ∀ x ∈ Metric.ball (0 : Fin n → ℝ) (ε / 2), (b x : ℝ) = 1 :=
    fun x hx => b.one_of_mem_closedBall (h_ball_sub hx)
  have h_eq_vol : ∫ x in Metric.ball (0 : Fin n → ℝ) (ε / 2), (b x : ℝ) =
      (volume (Metric.ball (0 : Fin n → ℝ) (ε / 2))).toReal := by
    rw [setIntegral_congr_fun measurableSet_ball h_one, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have h_vol_pos : 0 < (volume (Metric.ball (0 : Fin n → ℝ) (ε / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (half_pos hε)).ne'
      measure_ball_lt_top.ne
  linarith

noncomputable def unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) (t : Fin n → ℝ) : ℝ :=
  (∫ u : Fin n → ℝ, (bumpOfPos n hε u : ℝ))⁻¹ * bumpOfPos n hε t

lemma contDiff_unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (unitMollifier n hε) :=
  contDiff_const.mul (bumpOfPos n hε).contDiff

lemma nonneg_unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) (t : Fin n → ℝ) :
    0 ≤ unitMollifier n hε t :=
  mul_nonneg (inv_nonneg.mpr (bumpOfPos_integral_pos n hε).le) (bumpOfPos n hε).nonneg

lemma tsupport_unitMollifier_subset (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (unitMollifier n hε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro t ht
  have hb_ne : (bumpOfPos n hε t : ℝ) ≠ 0 := fun h0 => ht (by simp [unitMollifier, h0])
  have ht_ball : t ∈ Metric.ball (0 : Fin n → ℝ) ε := by
    have : t ∈ Function.support (bumpOfPos n hε : (Fin n → ℝ) → ℝ) := hb_ne
    rwa [(bumpOfPos n hε).support_eq] at this
  exact Metric.ball_subset_closedBall ht_ball

lemma hasCompactSupport_unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    _root_.HasCompactSupport (unitMollifier n hε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (tsupport_unitMollifier_subset n hε))

lemma integrable_unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (unitMollifier n hε) volume :=
  (contDiff_unitMollifier n hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_unitMollifier n hε)

lemma integral_unitMollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : Fin n → ℝ, unitMollifier n hε t = 1 := by
  dsimp [unitMollifier]
  rw [MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (bumpOfPos_integral_pos n hε).ne'

lemma tendsto_tubeConv_unitMollifier {n : ℕ} {V : Set (Fin n → ℝ)} (hV_open : IsOpen V)
    {f : (Fin n → ℂ) → ℂ} (hf_cont : ContinuousOn f (TubeDomain V))
    {z : Fin n → ℂ} (hz : z ∈ TubeDomain V)
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε_seq k)
    (hε_lim : Filter.Tendsto ε_seq Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => tubeConv f (unitMollifier n (hε_pos k)) z)
      Filter.atTop (nhds (f z)) := by
  have hTV_open : IsOpen (TubeDomain V) := isOpen_TubeDomain hV_open
  let sh : (Fin n → ℝ) → (Fin n → ℂ) := fun t i => z i - (t i : ℂ)
  have hsh_cont : Continuous sh :=
    continuous_pi fun i =>
      continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))
  have hsh0 : sh 0 = z := by ext i; simp [sh]
  have hf_at : ContinuousAt (f ∘ sh) 0 := by
    have h1 : ContinuousAt f (sh 0) := by
      rw [hsh0]
      exact hf_cont.continuousAt (hTV_open.mem_nhds hz)
    exact h1.comp hsh_cont.continuousAt
  rw [Metric.tendsto_atTop]
  intro η hη
  rcases Metric.continuousAt_iff.mp hf_at (η / 2) (half_pos hη) with ⟨δ, hδ, h_close⟩
  rcases (Metric.tendsto_atTop.mp hε_lim) (δ / 2) (half_pos hδ) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hε_lt : ε_seq k < δ := by
    have h1 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at h1
    linarith
  let χ := unitMollifier n (hε_pos k)
  have hχ_int_c : Integrable (fun t => (χ t : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_unitMollifier n (hε_pos k))
  have h_fz_eq : f z = ∫ t, f z * (χ t : ℂ) := by
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
      integral_unitMollifier n (hε_pos k), Complex.ofReal_one, mul_one]
  have hf_int : Integrable (fun t => f (sh t) * (χ t : ℂ)) volume :=
    ((hf_cont.comp_continuous hsh_cont fun t => tube_sub_ofReal_mem hz t).mul
      (Complex.continuous_ofReal.comp (contDiff_unitMollifier n (hε_pos k)).continuous)
      ).integrable_of_hasCompactSupport
      (((hasCompactSupport_unitMollifier n (hε_pos k)).comp_left Complex.ofReal_zero).mul_left)
  rw [dist_eq_norm]
  have h_diff : tubeConv f χ z - f z = ∫ t, (f (sh t) - f z) * (χ t : ℂ) := by
    conv_lhs => rw [h_fz_eq]
    dsimp [tubeConv, sh]
    rw [← MeasureTheory.integral_sub hf_int (hχ_int_c.const_mul (f z))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  rw [h_diff]
  have h_pt : ∀ t : Fin n → ℝ, ‖(f (sh t) - f z) * (χ t : ℂ)‖ ≤ (η / 2) * χ t := by
    intro t
    by_cases hχt : χ t = 0
    · simp [hχt]
    · have ht_supp : t ∈ Metric.closedBall (0 : Fin n → ℝ) (ε_seq k) :=
        tsupport_unitMollifier_subset n (hε_pos k) (subset_tsupport χ hχt)
      have ht_δ : dist t 0 < δ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp ht_supp) hε_lt
      have hf_le : ‖f (sh t) - f z‖ ≤ η / 2 := by
        have hc := h_close ht_δ
        dsimp [Function.comp] at hc
        rw [hsh0, dist_eq_norm] at hc
        exact hc.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg_unitMollifier n (hε_pos k) t)]
      exact mul_le_mul_of_nonneg_right hf_le (nonneg_unitMollifier n (hε_pos k) t)
  calc ‖∫ t, (f (sh t) - f z) * (χ t : ℂ)‖
      ≤ ∫ t, ‖(f (sh t) - f z) * (χ t : ℂ)‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t, (η / 2) * χ t :=
        MeasureTheory.integral_mono
          ((hf_int.sub (hχ_int_c.const_mul (f z))).congr
            (Filter.Eventually.of_forall fun t => by dsimp; ring)).norm
          ((integrable_unitMollifier n (hε_pos k)).const_mul (η / 2)) h_pt
    _ = η / 2 := by
        rw [MeasureTheory.integral_const_mul, integral_unitMollifier n (hε_pos k), mul_one]
    _ < η := half_lt_self hη

noncomputable def shiftedTestFun {n : ℕ} (Ω_n : Opens (Fin n → ℝ))
    {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {r_ψ : ℝ} (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x : Fin n → ℝ) (hx : Metric.closedBall x r_ψ ⊆ (U : Set (Fin n → ℝ))) : 𝓓(Ω_n, ℝ) where
  toFun u := ψ (x - u)
  contDiff' := hψ.comp (contDiff_const.sub contDiff_id)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r_ψ) ?_
    intro u hu
    have hxu : x - u ∈ tsupport ψ := subset_tsupport ψ hu
    have hnorm : ‖x - u‖ ≤ r_ψ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hψ_tsupp hxu
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm
  tsupport_subset' := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall).trans (hx.trans hU)
    intro u hu
    have hxu : x - u ∈ tsupport ψ := subset_tsupport ψ hu
    have hnorm : ‖x - u‖ ≤ r_ψ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hψ_tsupp hxu
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm

lemma tsupport_shiftedTestFun_subset {n : ℕ} (Ω_n : Opens (Fin n → ℝ))
    {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {r_ψ : ℝ} (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x : Fin n → ℝ) (hx : Metric.closedBall x r_ψ ⊆ (U : Set (Fin n → ℝ))) :
    tsupport (fun u => shiftedTestFun Ω_n hU ψ hψ hψ_tsupp x hx u) ⊆ (U : Set (Fin n → ℝ)) := by
  refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hx
  intro u hu
  have hxu : x - u ∈ tsupport ψ := subset_tsupport ψ hu
  have hnorm : ‖x - u‖ ≤ r_ψ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ_tsupp hxu
  simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm

lemma boundaryIntegral_shiftedTestFun {n : ℕ} (Ω_n : Opens (Fin n → ℝ))
    {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (f : (Fin n → ℂ) → ℂ) (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {r_ψ : ℝ} (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x : Fin n → ℝ) (hx : Metric.closedBall x r_ψ ⊆ (U : Set (Fin n → ℝ)))
    (y : Fin n → ℝ) :
    boundaryIntegral Ω_n f (shiftedTestFun Ω_n hU ψ hψ hψ_tsupp x hx) y =
      tubeConv f ψ (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) := by
  change (∫ u : Fin n → ℝ, f (fun i => (u i : ℂ) + (y i : ℂ) * Complex.I) * (ψ (x - u) : ℂ)) =
    ∫ t : Fin n → ℝ, f (fun i => ((x i : ℂ) + (y i : ℂ) * Complex.I) - (t i : ℂ)) * (ψ t : ℂ)
  have h_eq : (fun u : Fin n → ℝ =>
      f (fun i => (u i : ℂ) + (y i : ℂ) * Complex.I) * (ψ (x - u) : ℂ)) =
      fun u => (fun t : Fin n → ℝ =>
        f (fun i => ((x i : ℂ) + (y i : ℂ) * Complex.I) - (t i : ℂ)) * (ψ t : ℂ)) (x - u) := by
    ext u
    congr 2
    ext i
    simp
    ring
  rw [h_eq]
  exact MeasureTheory.integral_sub_left_eq_self
    (fun t : Fin n → ℝ =>
      f (fun i => ((x i : ℂ) + (y i : ℂ) * Complex.I) - (t i : ℂ)) * (ψ t : ℂ)) volume x

noncomputable def shiftedBoundaryEval {n : ℕ} (Ω_n : Opens (Fin n → ℝ))
    {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (T : 𝓓'(Ω_n, ℂ)) (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {r_ψ : ℝ} (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x : Fin n → ℝ) : ℂ :=
  open Classical in
  if hx : Metric.closedBall x r_ψ ⊆ (U : Set (Fin n → ℝ)) then
    T (shiftedTestFun Ω_n hU ψ hψ hψ_tsupp x hx)
  else 0

lemma shiftedBoundaryEval_eq_of_equalOn {n : ℕ} (Ω_n : Opens (Fin n → ℝ))
    {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {T₁ T₂ : 𝓓'(Ω_n, ℂ)} (h_match : EqualOn Ω_n T₁ T₂ U hU)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {r_ψ : ℝ} (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x : Fin n → ℝ) :
    shiftedBoundaryEval Ω_n hU T₁ ψ hψ hψ_tsupp x =
      shiftedBoundaryEval Ω_n hU T₂ ψ hψ hψ_tsupp x := by
  classical
  dsimp [shiftedBoundaryEval]
  split_ifs with hx
  · exact h_match _ (tsupport_shiftedTestFun_subset Ω_n hU ψ hψ hψ_tsupp x hx)
  · rfl

lemma closedBall_shift_subset {n : ℕ} {x₀ x : Fin n → ℝ} {R₀ r_ψ : ℝ}
    (hx : x ∈ Metric.closedBall x₀ R₀)
    {S : Set (Fin n → ℝ)} (hS : Metric.closedBall x₀ (R₀ + r_ψ) ⊆ S) :
    Metric.closedBall x r_ψ ⊆ S := by
  intro u hu
  apply hS
  rw [Metric.mem_closedBall] at hx hu ⊢
  exact (dist_triangle u x x₀).trans (by linarith)

lemma exists_uniform_lipschitz_boundary_tubeConv {n : ℕ}
    (Ω_n : Opens (Fin n → ℝ)) {U : Opens (Fin n → ℝ)} (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {V : Set (Fin n → ℝ)} (hV_open : IsOpen V)
    (hV_cone : ∀ v ∈ V, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (TubeDomain V))
    (hf_growth : HasPolynomialTubeGrowth V f)
    {T : 𝓓'(Ω_n, ℂ)} (hT : HasBoundaryValue Ω_n f V T)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : _root_.HasCompactSupport ψ)
    {r_ψ : ℝ} (_hr_ψ : 0 < r_ψ) (hψ_tsupp : tsupport ψ ⊆ Metric.closedBall 0 r_ψ)
    (x₀ : Fin n → ℝ) {R₀ : ℝ} (_hR₀ : 0 < R₀)
    (hR_sub : Metric.closedBall x₀ (R₀ + r_ψ) ⊆ (U : Set (Fin n → ℝ)))
    {L_dir : Set (Fin n → ℝ)} (hL_comp : IsCompact L_dir) (hL_ne : L_dir.Nonempty)
    (hL_sub : L_dir ⊆ V) :
    ∃ L_lip : ℝ, 0 ≤ L_lip ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, ∀ θ' ∈ L_dir, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖tubeConv f ψ (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I) -
          shiftedBoundaryEval Ω_n hU T ψ hψ hψ_tsupp x‖ ≤ L_lip * s) ∧
      ContinuousOn (shiftedBoundaryEval Ω_n hU T ψ hψ hψ_tsupp) (Metric.closedBall x₀ R₀) := by
  classical
  let K_x : Set (Fin n → ℝ) := Metric.closedBall x₀ (R₀ + r_ψ)
  rcases hf_growth K_x L_dir (isCompact_closedBall _ _) hL_comp hL_sub with ⟨N, C_f, hCf_nn, hCf_bd⟩
  rcases hL_comp.isBounded.exists_norm_le with ⟨M_θ0, hM_θ0⟩
  let M_θ : ℝ := max M_θ0 0
  have hM_θ_nn : 0 ≤ M_θ := le_max_right _ _
  have h_ifd_ex : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ t ∈ Metric.closedBall (0 : Fin n → ℝ) r_ψ, ‖iteratedFDeriv ℝ j ψ t‖ ≤ M_j := by
    intro j
    have hc : Continuous (fun t => ‖iteratedFDeriv ℝ j ψ t‖) :=
      continuous_norm.comp
        (hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
    rcases ((isCompact_closedBall (0 : Fin n → ℝ) r_ψ).image hc).isBounded.exists_norm_le with
      ⟨Mj0, hMj0⟩
    refine ⟨max Mj0 0, le_max_right _ _, fun t ht => ?_⟩
    exact (le_abs_self _).trans ((hMj0 _ ⟨t, ht, rfl⟩).trans (le_max_left _ _))
  choose M_ψ hM_ψ_nn hM_ψ_bd using h_ifd_ex
  let vol_r : ℝ := (volume (Metric.closedBall (0 : Fin n → ℝ) r_ψ)).toReal
  have hvol_nn : 0 ≤ vol_r := ENNReal.toReal_nonneg
  let C_seq : ℕ → ℝ := fun j => C_f * M_ψ j * M_θ ^ j * vol_r
  have hC_seq_nn : ∀ j, 0 ≤ C_seq j := fun j => by
    dsimp [C_seq]
    have := hM_ψ_nn j
    positivity
  have h_ray_bd : ∀ x ∈ Metric.closedBall x₀ R₀, ∀ θ' ∈ L_dir, ∀ j : ℕ,
      ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖tubeConv f (dirDerivIter θ' ψ j)
          (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I)‖ ≤ C_seq j / s ^ N := by
    intro x hx θ' hθ' j s ⟨hs0, hs12⟩
    let z_s : Fin n → ℂ := fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I
    have hzs_mem : z_s ∈ TubeDomain V := by
      change (fun i => (z_s i).im) ∈ V
      have him : (fun i => (z_s i).im) = fun i => s * θ' i := by ext i; simp [z_s]
      rw [him]
      exact hV_cone θ' (hL_sub hθ') s hs0
    have h_int_fn : Integrable (fun t : Fin n → ℝ =>
        f (fun i => z_s i - (t i : ℂ)) * (dirDerivIter θ' ψ j t : ℂ)) volume :=
      ((hf.continuousOn.comp_continuous
        (continuous_pi fun i =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
        fun t => tube_sub_ofReal_mem hzs_mem t).mul
        (Complex.continuous_ofReal.comp (continuous_dirDerivIter θ' hψ j))
        ).integrable_of_hasCompactSupport
        (((hasCompactSupport_dirDerivIter θ' hψ_supp j).comp_left Complex.ofReal_zero).mul_left)
    let bound_t : (Fin n → ℝ) → ℝ :=
      Set.indicator (Metric.closedBall 0 r_ψ)
        (fun _ => (C_f / s ^ N) * (M_ψ j * M_θ ^ j))
    have hbt_int : Integrable bound_t volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)
        (hC := ENNReal.coe_ne_top)).integrable_indicator Metric.isClosed_closedBall.measurableSet
    have h_pt : ∀ t : Fin n → ℝ,
        ‖f (fun i => z_s i - (t i : ℂ)) * (dirDerivIter θ' ψ j t : ℂ)‖ ≤ bound_t t := by
      intro t
      by_cases ht : t ∈ Metric.closedBall (0 : Fin n → ℝ) r_ψ
      · simp only [bound_t, Set.indicator_of_mem ht, norm_mul, Complex.norm_real]
        have hxt : x - t ∈ K_x := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
          rw [Metric.mem_closedBall, dist_zero_right] at ht
          calc ‖x - t - x₀‖ = ‖(x - x₀) - t‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖t‖ := norm_sub_le _ _
            _ ≤ R₀ + r_ψ := add_le_add hx ht
        have hf_eq : (fun i => z_s i - (t i : ℂ)) =
            fun i => (((x - t) i : ℝ) : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I := by
          ext i; simp [z_s]; ring
        rw [hf_eq]
        have h1 : ‖f (fun i => (((x - t) i : ℝ) : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I)‖ ≤
            C_f / s ^ N := hCf_bd (x - t) hxt θ' hθ' s hs0 (by linarith)
        have hθ_le : ‖θ'‖ ≤ M_θ := (hM_θ0 θ' hθ').trans (le_max_left _ _)
        have h2 : ‖dirDerivIter θ' ψ j t‖ ≤ M_ψ j * M_θ ^ j :=
          (norm_dirDerivIter_le θ' ψ j t).trans
            (mul_le_mul (hM_ψ_bd j t ht) (pow_le_pow_left₀ (norm_nonneg θ') hθ_le j)
              (pow_nonneg (norm_nonneg θ') j) (hM_ψ_nn j))
        exact mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hCf_nn (pow_nonneg hs0.le N))
      · have h_not_supp : t ∉ tsupport (dirDerivIter θ' ψ j) := fun hm =>
          ht (hψ_tsupp (tsupport_dirDerivIter_subset θ' ψ j hm))
        have hd0 : dirDerivIter θ' ψ j t = 0 := image_eq_zero_of_notMem_tsupport h_not_supp
        simp [bound_t, ht, hd0]
    calc ‖tubeConv f (dirDerivIter θ' ψ j) z_s‖
        ≤ ∫ t, ‖f (fun i => z_s i - (t i : ℂ)) * (dirDerivIter θ' ψ j t : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t, bound_t t := MeasureTheory.integral_mono h_int_fn.norm hbt_int h_pt
      _ = C_seq j / s ^ N := by
          dsimp [bound_t, C_seq, vol_r]
          rw [MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
            setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul]
          ring
  let L_lip : ℝ := odeLipschitzBound N C_seq
  have hL_nn : 0 ≤ L_lip := odeLipschitzBound_nonneg N hC_seq_nn
  have h_lip_pair : ∀ x ∈ Metric.closedBall x₀ R₀, ∀ θ' ∈ L_dir,
      ∀ t₁ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t₂ ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖tubeConv f ψ (fun i => (x i : ℂ) + ((t₁ * θ' i : ℝ) : ℂ) * Complex.I) -
          tubeConv f ψ (fun i => (x i : ℂ) + ((t₂ * θ' i : ℝ) : ℂ) * Complex.I)‖ ≤
          L_lip * |t₁ - t₂| := by
    intro x hx θ' hθ' t₁ ht₁ t₂ ht₂
    let F_ray : ℕ → ℝ → ℂ := fun j t =>
      tubeConv f (dirDerivIter θ' ψ j)
        (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I)
    have hF0 : ∀ t : ℝ, F_ray 0 t =
        tubeConv f ψ (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I) := by
      intro t
      have hdir0 : dirDerivIter θ' ψ 0 = ψ := by ext u; simp [dirDerivIter]
      dsimp [F_ray]
      rw [hdir0]
    rw [← hF0 t₁, ← hF0 t₂]
    exact ode_poly_singularity_lipschitz hC_seq_nn
      (fun j t ht => hasDerivAt_tubeConv_im_ray hV_open hV_cone hf hψ hψ_supp
        x θ' (hL_sub hθ') j ht.1)
      (h_ray_bd x hx θ' hθ') t₁ ht₁ t₂ ht₂
  have h_to_bv : ∀ x ∈ Metric.closedBall x₀ R₀, ∀ θ' ∈ L_dir, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖tubeConv f ψ (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I) -
        shiftedBoundaryEval Ω_n hU T ψ hψ hψ_tsupp x‖ ≤ L_lip * s := by
    intro x hx θ' hθ' s hs
    have hx_sub : Metric.closedBall x r_ψ ⊆ (U : Set (Fin n → ℝ)) :=
      closedBall_shift_subset hx hR_sub
    have hB_eq : shiftedBoundaryEval Ω_n hU T ψ hψ hψ_tsupp x =
        T (shiftedTestFun Ω_n hU ψ hψ hψ_tsupp x hx_sub) := by
      simp [shiftedBoundaryEval, hx_sub]
    rw [hB_eq]
    let φ_x := shiftedTestFun Ω_n hU ψ hψ hψ_tsupp x hx_sub
    have h_ray_tendsto : Filter.Tendsto (fun t : ℝ => t • θ')
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 V) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => t • θ') := continuous_id.smul continuous_const
        have h0 : (0 : ℝ) • θ' = 0 := zero_smul ℝ θ'
        exact h0 ▸ hc.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hV_cone θ' (hL_sub hθ') t ht
    have h_bv_ray : Filter.Tendsto
        (fun t : ℝ => tubeConv f ψ (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (T φ_x)) := by
      have hc := (hT φ_x).comp h_ray_tendsto
      refine hc.congr fun t => ?_
      dsimp [Function.comp]
      rw [boundaryIntegral_shiftedTestFun Ω_n hU f ψ hψ hψ_tsupp x hx_sub (t • θ')]
      rfl
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
      nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    have h_lhs_lim : Filter.Tendsto
        (fun t : ℝ => ‖tubeConv f ψ (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I) -
          tubeConv f ψ (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I)‖)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ‖tubeConv f ψ (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I) - T φ_x‖) :=
      (tendsto_const_nhds.sub h_bv_ray).norm
    have h_rhs_lim : Filter.Tendsto (fun t : ℝ => L_lip * |s - t|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L_lip * |s - 0|)) := by
      have hc : Continuous (fun t : ℝ => L_lip * |s - t|) :=
        continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))
      exact hc.continuousWithinAt.tendsto
    have h_ev_le : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ‖tubeConv f ψ (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I) -
          tubeConv f ψ (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I)‖ ≤
          L_lip * |s - t| := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht_pos ht_lt
      exact h_lip_pair x hx θ' hθ' s hs t ⟨ht_pos, le_of_lt ht_lt⟩
    have h_res := le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim h_ev_le
    rwa [sub_zero, abs_of_pos hs.1] at h_res
  refine ⟨L_lip, hL_nn, h_to_bv, ?_⟩
  rcases hL_ne with ⟨θ₀, hθ₀⟩
  intro x₁ hx₁
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let s₀ : ℝ := min (1 / 4) (ε / (4 * (L_lip + 1)))
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hs₀_mem : s₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨hs₀_pos, (min_le_left _ _).trans (by norm_num)⟩
  have hs₀_err : L_lip * s₀ ≤ ε / 4 := by
    have h1 : s₀ ≤ ε / (4 * (L_lip + 1)) := min_le_right _ _
    have hL1_ne : L_lip + 1 ≠ 0 := by linarith
    calc L_lip * s₀ ≤ L_lip * (ε / (4 * (L_lip + 1))) := mul_le_mul_of_nonneg_left h1 hL_nn
      _ = (L_lip / (L_lip + 1)) * (ε / 4) := by field_simp [hL1_ne]
      _ ≤ 1 * (ε / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
      _ = ε / 4 := one_mul _
  let h_slice : (Fin n → ℝ) → ℂ := fun x =>
    tubeConv f ψ (fun i => (x i : ℂ) + ((s₀ * θ₀ i : ℝ) : ℂ) * Complex.I)
  have h_slice_cont : Continuous h_slice := by
    have hd := differentiableOn_tubeConv hV_open hf hψ.continuous hψ_supp
    refine hd.continuousOn.comp_continuous
      (continuous_pi fun i =>
        (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const)
      fun x => ?_
    change (fun i => (((x i : ℂ) + ((s₀ * θ₀ i : ℝ) : ℂ) * Complex.I)).im) ∈ V
    have him : (fun i => (((x i : ℂ) + ((s₀ * θ₀ i : ℝ) : ℂ) * Complex.I)).im) =
        fun i => s₀ * θ₀ i := by ext i; simp
    rw [him]
    exact hV_cone θ₀ (hL_sub hθ₀) s₀ hs₀_pos
  rcases Metric.continuousAt_iff.mp (h_slice_cont.continuousAt (x := x₁)) (ε / 4)
    (by positivity) with ⟨δ, hδ, hδ_close⟩
  refine ⟨δ, hδ, fun x₂ hx₂ h_dist => ?_⟩
  rw [dist_eq_norm]
  have hb1 := h_to_bv x₁ hx₁ θ₀ hθ₀ s₀ hs₀_mem
  have hb2 := h_to_bv x₂ hx₂ θ₀ hθ₀ s₀ hs₀_mem
  have hm : ‖h_slice x₂ - h_slice x₁‖ < ε / 4 := by
    simpa [dist_eq_norm] using hδ_close h_dist
  let B := shiftedBoundaryEval Ω_n hU T ψ hψ hψ_tsupp
  calc ‖B x₂ - B x₁‖
      = ‖(B x₂ - h_slice x₂) + (h_slice x₂ - h_slice x₁) + (h_slice x₁ - B x₁)‖ := by abel_nf
    _ ≤ ‖B x₂ - h_slice x₂‖ + ‖h_slice x₂ - h_slice x₁‖ + ‖h_slice x₁ - B x₁‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖h_slice x₂ - B x₂‖ + ‖h_slice x₂ - h_slice x₁‖ + ‖h_slice x₁ - B x₁‖ := by
        rw [norm_sub_rev (B x₂)]
    _ < ε / 4 + ε / 4 + ε / 4 := by dsimp [h_slice, B] at hm ⊢; linarith
    _ < ε := by linarith

def orthantSimplex {n : ℕ} (v : Fin n → (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun α : Fin n → ℝ => ∑ j : Fin n, (α j) • v j) ''
    {α : Fin n → ℝ | (∀ j, 0 ≤ α j) ∧ ∑ j, α j = 1}

lemma isCompact_orthantSimplex {n : ℕ} (v : Fin n → (Fin n → ℝ)) :
    IsCompact (orthantSimplex v) := by
  let S_α : Set (Fin n → ℝ) := {α : Fin n → ℝ | (∀ j, 0 ≤ α j) ∧ ∑ j, α j = 1}
  have hS_eq : S_α =
      (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) ∩ {α | ∑ j, α j = 1} := by
    ext α
    simp only [S_α, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
    refine ⟨fun ⟨hnn, hsum⟩ => ⟨fun j => ⟨hnn j, ?_⟩, hsum⟩,
      fun ⟨hIcc, hsum⟩ => ⟨fun j => (hIcc j).1, hsum⟩⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
  have hS_comp : IsCompact S_α := by
    rw [hS_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have h_lin_cont : Continuous (fun α : Fin n → ℝ => ∑ j : Fin n, (α j) • v j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  exact hS_comp.image h_lin_cont

lemma orthantSimplex_subset {n : ℕ} {V : Set (Fin n → ℝ)} (hV_conv : Convex ℝ V)
    {v : Fin n → (Fin n → ℝ)} (hv : ∀ j, v j ∈ V) :
    orthantSimplex v ⊆ V := by
  rintro _ ⟨α, ⟨hnn, hsum⟩, rfl⟩
  dsimp only
  have hcm : Finset.univ.centerMass α v = ∑ j : Fin n, α j • v j :=
    Finset.centerMass_eq_of_sum_1 Finset.univ v hsum
  rw [← hcm]
  exact hV_conv.centerMass_mem (fun j _ => hnn j) (by linarith) (fun j _ => hv j)

lemma orthantSimplex_nonempty {n : ℕ} (hn : 0 < n) (v : Fin n → (Fin n → ℝ)) :
    (orthantSimplex v).Nonempty := by
  let α₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  refine ⟨∑ j : Fin n, (α₀ j) • v j, ⟨α₀, ⟨?_, ?_⟩, rfl⟩⟩
  · intro j
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [α₀]
    · simp [α₀, hj]
  · simp [α₀]

lemma cAffine_posOrthant_decomp {n : ℕ} (hn : 0 < n)
    (v : Fin n → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    {w : Fin n → ℂ} (hw : w ∈ TubeDomain (PosOrthant n)) :
    let M := Matrix.of fun i j => v j i
    let S : ℝ := ∑ j : Fin n, (w j).im
    let θ' : Fin n → ℝ := ∑ j : Fin n, (S⁻¹ * (w j).im) • v j
    0 < S ∧ θ' ∈ orthantSimplex v ∧
      cAffine M x₀ w = fun i =>
        (((x₀ + M.mulVec fun j => (w j).re) i : ℝ) : ℂ) + ((S * θ' i : ℝ) : ℂ) * Complex.I := by
  intro M S θ'
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hw ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hθ_mem : θ' ∈ orthantSimplex v := by
    refine ⟨fun j => S⁻¹ * (w j).im, ⟨fun j => mul_nonneg (inv_nonneg.mpr hS_pos.le) (hw j).le, ?_⟩,
      rfl⟩
    dsimp [S]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  refine ⟨hS_pos, hθ_mem, ?_⟩
  ext i
  have hre := congr_fun (cAffine_re M x₀ w) i
  have him := congr_fun (cAffine_im M x₀ w) i
  apply Complex.ext
  · simpa using hre
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [him]
    dsimp [M, Matrix.mulVec, dotProduct, θ']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hS_pos.ne']

lemma cAffine_negOrthant_decomp {n : ℕ} (hn : 0 < n)
    (v : Fin n → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    {w : Fin n → ℂ} (hw : w ∈ TubeDomain (NegOrthant n)) :
    let M := Matrix.of fun i j => v j i
    let S : ℝ := ∑ j : Fin n, -(w j).im
    let θ' : Fin n → ℝ := -(∑ j : Fin n, (S⁻¹ * -(w j).im) • v j)
    0 < S ∧ θ' ∈ ((fun u : Fin n → ℝ => -u) '' orthantSimplex v) ∧
      cAffine M x₀ w = fun i =>
        (((x₀ + M.mulVec fun j => (w j).re) i : ℝ) : ℂ) + ((S * θ' i : ℝ) : ℂ) * Complex.I := by
  intro M S θ'
  have hw_neg : ∀ j : Fin n, 0 < -(w j).im := fun j => neg_pos.mpr (hw j)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hw_neg ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ => (hw_neg j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hθ_pos_mem : (∑ j : Fin n, (S⁻¹ * -(w j).im) • v j) ∈ orthantSimplex v := by
    refine ⟨fun j => S⁻¹ * -(w j).im,
      ⟨fun j => mul_nonneg (inv_nonneg.mpr hS_pos.le) (hw_neg j).le, ?_⟩, rfl⟩
    dsimp [S]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  refine ⟨hS_pos, ⟨_, hθ_pos_mem, rfl⟩, ?_⟩
  ext i
  have hre := congr_fun (cAffine_re M x₀ w) i
  have him := congr_fun (cAffine_im M x₀ w) i
  apply Complex.ext
  · simpa using hre
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [him]
    dsimp [M, Matrix.mulVec, dotProduct, θ']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hS_pos.ne']

lemma sphere_sq_sub_eq_mul_im {R : ℝ} (_hR : 0 ≤ R) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) :
    ζ ^ 2 - (R : ℂ) ^ 2 = ζ * (2 * Complex.I * (ζ.im : ℂ)) := by
  have h_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have h_sq : ζ.re ^ 2 + ζ.im ^ 2 = R ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    rw [h_norm, Complex.normSq_apply] at h1
    nlinarith
  apply Complex.ext <;> simp [sq] <;> nlinarith

lemma one_le_norm_sq_sub_five_fourths {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (3 / 4)) :
    1 ≤ ‖z ^ 2 - ((5 / 4 : ℝ) : ℂ) ^ 2‖ := by
  have hz_le : ‖z‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz2_le : ‖z ^ 2‖ ≤ 9 / 16 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hR2 : ‖(((5 / 4 : ℝ) : ℂ) ^ 2)‖ = 25 / 16 := by
    rw [norm_pow, Complex.norm_real]
    norm_num
  have h_rev : ‖(((5 / 4 : ℝ) : ℂ) ^ 2)‖ - ‖z ^ 2‖ ≤ ‖z ^ 2 - ((5 / 4 : ℝ) : ℂ) ^ 2‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  linarith

lemma tendsto_orthantSliceCoeff_of_poly_im_bound {n : ℕ}
    (g_seq : ℕ → (Fin n → ℂ) → ℂ) (g_lim : (Fin n → ℂ) → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdata : ∀ k, OrthantEOWData n (g_seq k) ρ)
    {N : ℕ} {C_sl : ℝ} (hC_nn : 0 ≤ C_sl)
    (h_bd : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
      ∀ k, ‖orthantSlice (g_seq k) 0 y ζ‖ ≤ C_sl / |ζ.im| ^ N)
    (h_pt : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4), ζ.im ≠ 0 →
      Filter.Tendsto (fun k => orthantSlice (g_seq k) 0 y ζ)
        Filter.atTop (nhds (orthantSlice g_lim 0 y ζ))) :
    ∃ M_star : ℝ, 0 ≤ M_star ∧
      (∀ y ∈ orthantBox n ρ, ∀ m : ℕ, ∀ k : ℕ,
        ‖orthantSliceCoeff (g_seq k) 0 y m‖ ≤ M_star * (4 / 3 : ℝ) ^ m) ∧
      (∀ y ∈ orthantBox n ρ, ∀ m : ℕ, ∃ c : ℂ,
        Filter.Tendsto (fun k => orthantSliceCoeff (g_seq k) 0 y m) Filter.atTop (nhds c)) := by
  let Q : ℂ → ℂ := fun ζ => (ζ ^ 2 - ((5 / 4 : ℝ) : ℂ) ^ 2) ^ (N + 1)
  have hQ_diff : Differentiable ℂ Q :=
    ((differentiable_id.pow 2).sub (differentiable_const _)).pow (N + 1)
  let M_Q : ℝ := C_sl * (5 / 2 : ℝ) ^ (N + 1) * (5 / 4 : ℝ)
  have hMQ_nn : 0 ≤ M_Q := by dsimp [M_Q]; positivity
  let M_star : ℝ := (5 / 2) * M_Q
  have hMs_nn : 0 ≤ M_star := by dsimp [M_star]; positivity
  have hQ_sphere_norm : ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4),
      ‖Q ζ‖ = ((5 / 2) * |ζ.im|) ^ (N + 1) := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    dsimp [Q]
    rw [sphere_sq_sub_eq_mul_im (by norm_num) hζ, norm_pow]
    congr 1
    rw [norm_mul, norm_mul, norm_mul, hζ_norm, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs]
    ring
  have hQ_prod_bd : ∀ y ∈ orthantBox n ρ, ∀ k : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4),
      ‖Q ζ * orthantSlice (g_seq k) 0 y ζ‖ ≤ M_Q := by
    intro y hy k ζ hζ
    rw [norm_mul, hQ_sphere_norm ζ hζ]
    by_cases him : ζ.im = 0
    · simp [him, hMQ_nn]
    · have him_pos : 0 < |ζ.im| := abs_pos.mpr him
      have him_le : |ζ.im| ≤ 5 / 4 := by
        have hζ_norm : ‖ζ‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
        exact (Complex.abs_im_le_norm ζ).trans_eq hζ_norm
      have hg_le := h_bd y hy ζ hζ him k
      calc ((5 / 2) * |ζ.im|) ^ (N + 1) * ‖orthantSlice (g_seq k) 0 y ζ‖
          ≤ ((5 / 2) * |ζ.im|) ^ (N + 1) * (C_sl / |ζ.im| ^ N) :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = C_sl * (5 / 2 : ℝ) ^ (N + 1) * |ζ.im| := by
            rw [mul_pow, pow_succ |ζ.im| N]
            field_simp [him_pos.ne']
        _ ≤ M_Q := by
            dsimp [M_Q]
            exact mul_le_mul_of_nonneg_left him_le (by positivity)
  have hQ_prod_pt : ∀ y ∈ orthantBox n ρ, ∀ ζ ∈ Metric.sphere (0 : ℂ) (5 / 4),
      Filter.Tendsto (fun k => Q ζ * orthantSlice (g_seq k) 0 y ζ)
        Filter.atTop (nhds (Q ζ * orthantSlice g_lim 0 y ζ)) := by
    intro y hy ζ hζ
    by_cases him : ζ.im = 0
    · have hQ0 : Q ζ = 0 := by
        rw [← norm_eq_zero, hQ_sphere_norm ζ hζ, him, abs_zero, mul_zero,
          zero_pow (Nat.succ_ne_zero N)]
      simp [hQ0]
    · exact (h_pt y hy ζ hζ him).const_mul (Q ζ)
  have h0_le : ‖(0 : Fin n → ℝ)‖ ≤ ρ / 8 := by rw [norm_zero]; positivity
  have h_disc_conv : ∀ y ∈ orthantBox n ρ,
      (∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (3 / 4),
        ‖orthantSlice (g_seq k) 0 y z‖ ≤ M_star) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (3 / 4), ∃ c : ℂ,
        Filter.Tendsto (fun k => orthantSlice (g_seq k) 0 y z) Filter.atTop (nhds c)) := by
    intro y hy
    have hy_pos := orthantBox_subset_posOrthant n hρ hy
    have hy_norm := orthantBox_norm_le hρ hy
    have h_an : ∀ k, AnalyticOnNhd ℂ (orthantSlice (g_seq k) 0 y) (Metric.ball 0 (3 / 2)) :=
      fun k => orthantSlice_analyticOnNhd n (g_seq k) hρ (hdata k) h0_le hy_pos hy_norm
    have h_cauchy_eq : ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (3 / 4),
        Q z * orthantSlice (g_seq k) 0 y z =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ ζ in C(0, 5 / 4), (ζ - z)⁻¹ • (Q ζ * orthantSlice (g_seq k) 0 y ζ) := by
      intro k z hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) (5 / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hd_cb : DifferentiableOn ℂ (fun ζ => Q ζ * orthantSlice (g_seq k) 0 y ζ)
          (Metric.closedBall 0 (5 / 4)) := by
        refine hQ_diff.differentiableOn.mul ((h_an k).differentiableOn.mono fun ζ hζ => ?_)
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact (((hd_cb.mono closure_ball_subset_closedBall).diffContOnCl
        ).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball).symm
    refine ⟨fun k z hz => ?_, fun z hz => ?_⟩
    · have hQ_ge1 : 1 ≤ ‖Q z‖ := by
        dsimp [Q]; rw [norm_pow]; exact one_le_pow₀ (one_le_norm_sq_sub_five_fourths hz)
      have hz_le : ‖z‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h_int_bd :
          ‖∮ ζ in C(0, 5 / 4), (ζ - z)⁻¹ • (Q ζ * orthantSlice (g_seq k) 0 y ζ)‖ ≤
            2 * Real.pi * (5 / 4) * (2 * M_Q) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun ζ hζ => ?_
        have hζ_norm : ‖ζ‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
        have h_sub_ge : (1 / 2 : ℝ) ≤ ‖ζ - z‖ := by
          have h1 := norm_sub_norm_le ζ z
          linarith
        have h_inv_le : ‖(ζ - z)⁻¹‖ ≤ 2 := by
          rw [norm_inv]
          have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
          rw [← h2]
          exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h_sub_ge
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul h_inv_le (hQ_prod_bd y hy k ζ hζ) (norm_nonneg _) (by norm_num)
      have hQz_le : ‖Q z * orthantSlice (g_seq k) 0 y z‖ ≤ M_star := by
        rw [h_cauchy_eq k z hz, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one]
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, 5 / 4), _‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (5 / 4) * (2 * M_Q)) :=
              mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr h2pi.le)
          _ = M_star := by dsimp [M_star]; field_simp [h2pi.ne']; ring
      calc ‖orthantSlice (g_seq k) 0 y z‖
          = 1 * ‖orthantSlice (g_seq k) 0 y z‖ := (one_mul _).symm
        _ ≤ ‖Q z‖ * ‖orthantSlice (g_seq k) 0 y z‖ :=
            mul_le_mul_of_nonneg_right hQ_ge1 (norm_nonneg _)
        _ = ‖Q z * orthantSlice (g_seq k) 0 y z‖ := (norm_mul _ _).symm
        _ ≤ M_star := hQz_le
    · have hz_ball : z ∈ Metric.ball (0 : ℂ) (5 / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have h_cont_sp : ∀ k : ℕ,
          ContinuousOn (fun ζ => Q ζ * orthantSlice (g_seq k) 0 y ζ)
            (Metric.sphere 0 (5 / 4)) := by
        intro k
        refine hQ_diff.continuous.continuousOn.mul ((h_an k).continuousOn.mono fun ζ hζ => ?_)
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right, hζ]
        norm_num
      have h_lim_Q := tendsto_circleIntegral_cauchy_of_dominated (R := 5 / 4) (by norm_num)
        (fun k ζ => Q ζ * orthantSlice (g_seq k) 0 y ζ)
        (fun ζ => Q ζ * orthantSlice g_lim 0 y ζ)
        (Filter.Eventually.of_forall h_cont_sp) M_Q
        (Filter.Eventually.of_forall (hQ_prod_bd y hy))
        (hQ_prod_pt y hy) hz_ball
      have h_lim_Q' : Filter.Tendsto (fun k => Q z * orthantSlice (g_seq k) 0 y z)
          Filter.atTop
          (nhds ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ ζ in C(0, 5 / 4), (ζ - z)⁻¹ • (Q ζ * orthantSlice g_lim 0 y ζ))) :=
        h_lim_Q.congr fun k => (h_cauchy_eq k z hz).symm
      have hQz_ne : Q z ≠ 0 := by
        have h1 : 1 ≤ ‖Q z‖ := by
          dsimp [Q]; rw [norm_pow]; exact one_le_pow₀ (one_le_norm_sq_sub_five_fourths hz)
        exact norm_ne_zero_iff.mp (by linarith)
      refine ⟨(Q z)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ ζ in C(0, 5 / 4), (ζ - z)⁻¹ • (Q ζ * orthantSlice g_lim 0 y ζ)), ?_⟩
      exact (h_lim_Q'.const_mul (Q z)⁻¹).congr fun k => inv_mul_cancel_left₀ hQz_ne _
  have h_coeff_34 : ∀ y ∈ orthantBox n ρ, ∀ k m : ℕ,
      orthantSliceCoeff (g_seq k) 0 y m =
        (cauchyPowerSeries (orthantSlice (g_seq k) 0 y) 0 (3 / 4) m) (fun _ => 1) := by
    intro y hy k m
    have hy_pos := orthantBox_subset_posOrthant n hρ hy
    have hy_norm := orthantBox_norm_le hρ hy
    have han := orthantSlice_analyticOnNhd n (g_seq k) hρ (hdata k) h0_le hy_pos hy_norm
    have hP54 := orthantSlice_hasFPowerSeriesOnBall n (g_seq k) hρ (hdata k) h0_le hy_pos hy_norm
    have h_coe34 : ((3 / 4 : NNReal) : ℝ) = 3 / 4 := by norm_num
    have hdiff34 : DifferentiableOn ℂ (orthantSlice (g_seq k) 0 y)
        (Metric.closedBall 0 ((3 / 4 : NNReal) : ℝ)) := by
      refine han.differentiableOn.mono fun ζ hζ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, h_coe34] at hζ
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hP34 := hdiff34.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 3 / 4)
    rw [h_coe34] at hP34
    have heq := hP54.hasFPowerSeriesAt.eq_formalMultilinearSeries hP34.hasFPowerSeriesAt
    dsimp [orthantSliceCoeff]
    rw [heq]
  refine ⟨M_star, hMs_nn, fun y hy m k => ?_, fun y hy m => ?_⟩
  · rw [h_coeff_34 y hy k m, cauchyPowerSeries_apply]
    simp only [sub_zero, smul_eq_mul]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int :
        ‖∮ z in C(0, 3 / 4), (1 / z) ^ m * (z⁻¹ * orthantSlice (g_seq k) 0 y z)‖ ≤
          2 * Real.pi * (3 / 4) * ((4 / 3 : ℝ) ^ m * ((4 / 3) * M_star)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun z hz => ?_
      have hz_norm : ‖z‖ = 3 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (3 / 4) := Metric.sphere_subset_closedBall hz
      rw [norm_mul, norm_mul, one_div, norm_pow, norm_inv, hz_norm]
      have h_inv : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
      rw [h_inv]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((h_disc_conv y hy).1 k z hz_cb) (by norm_num)) (by positivity)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, 3 / 4), _‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (3 / 4) * ((4 / 3 : ℝ) ^ m * ((4 / 3) * M_star))) :=
          mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr h2pi.le)
      _ = M_star * (4 / 3 : ℝ) ^ m := by field_simp [h2pi.ne']
  · choose s_lim hs_lim using (h_disc_conv y hy).2
    have h_cm_mem : ∀ θ : ℝ, circleMap (0 : ℂ) (3 / 4) θ ∈ Metric.closedBall 0 (3 / 4) :=
      fun θ => by rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]; norm_num
    let I_fn : ℕ → ℝ → ℂ := fun k θ =>
      deriv (circleMap 0 (3 / 4)) θ *
        ((1 / circleMap 0 (3 / 4) θ) ^ m *
          ((circleMap 0 (3 / 4) θ)⁻¹ * orthantSlice (g_seq k) 0 y (circleMap 0 (3 / 4) θ)))
    let I_lim : ℝ → ℂ := fun θ =>
      deriv (circleMap 0 (3 / 4)) θ *
        ((1 / circleMap 0 (3 / 4) θ) ^ m *
          ((circleMap 0 (3 / 4) θ)⁻¹ * s_lim (circleMap 0 (3 / 4) θ) (h_cm_mem θ)))
    have h_int_lim : Filter.Tendsto
        (fun k => ∫ θ in (0 : ℝ)..(2 * Real.pi), I_fn k θ)
        Filter.atTop (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi), I_lim θ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => M_star * (4 / 3 : ℝ) ^ m) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall fun k => ?_
        have hy_pos := orthantBox_subset_posOrthant n hρ hy
        have hy_norm := orthantBox_norm_le hρ hy
        have han := orthantSlice_analyticOnNhd n (g_seq k) hρ (hdata k) h0_le hy_pos hy_norm
        have h_cm : Continuous (circleMap (0 : ℂ) (3 / 4)) := continuous_circleMap 0 (3 / 4)
        have h_dcm : Continuous (deriv (circleMap (0 : ℂ) (3 / 4))) :=
          continuous_deriv_circleMap' 0 (3 / 4)
        have h_ne : ∀ θ : ℝ, circleMap (0 : ℂ) (3 / 4) θ ≠ 0 := fun θ =>
          norm_ne_zero_iff.mp (by rw [norm_circleMap_zero]; norm_num)
        have h_sl : Continuous (fun θ => orthantSlice (g_seq k) 0 y (circleMap 0 (3 / 4) θ)) :=
          han.continuousOn.comp_continuous h_cm fun θ => by
            rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero]; norm_num
        exact (h_dcm.mul (((continuous_const.div h_cm h_ne).pow m).mul
          ((h_cm.inv₀ h_ne).mul h_sl))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun θ _ => ?_
        dsimp [I_fn]
        rw [deriv_circleMap, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos (by norm_num), norm_mul, norm_mul, one_div, norm_pow, norm_inv,
          norm_circleMap_zero, abs_of_pos (by norm_num)]
        have h_inv : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
        rw [h_inv]
        have hg_le := (h_disc_conv y hy).1 k _ (h_cm_mem θ)
        calc (3 / 4 : ℝ) * ((4 / 3 : ℝ) ^ m *
              ((4 / 3) * ‖orthantSlice (g_seq k) 0 y (circleMap 0 (3 / 4) θ)‖))
            ≤ (3 / 4) * ((4 / 3 : ℝ) ^ m * ((4 / 3) * M_star)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hg_le (by norm_num)) (by positivity)
          _ = M_star * (4 / 3 : ℝ) ^ m := by ring
      · refine Filter.Eventually.of_forall fun θ _ => ?_
        dsimp [I_fn, I_lim]
        exact ((hs_lim (circleMap 0 (3 / 4) θ) (h_cm_mem θ)).const_mul _).const_mul _ |>.const_mul _
    refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), I_lim θ, ?_⟩
    refine (h_int_lim.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr fun k => ?_
    rw [h_coeff_34 y hy k m, cauchyPowerSeries_apply, circleIntegral]
    simp [I_fn, sub_zero, smul_eq_mul]

noncomputable def orthantPosOpen (n : ℕ) (r₁ : ℝ) : Set (Fin n → ℂ) :=
  (fun z : Fin n → ℂ => fun i => (z i).re) ⁻¹' Metric.ball (fun _ => r₁ / 4) (r₁ / 8) ∩
    (fun z : Fin n → ℂ => fun i => (z i).im) ⁻¹' Metric.ball (fun _ => r₁ / 4) (r₁ / 8)

noncomputable def orthantNegOpen (n : ℕ) (r₁ : ℝ) : Set (Fin n → ℂ) :=
  (fun z : Fin n → ℂ => fun i => (z i).re) ⁻¹' Metric.ball (fun _ => r₁ / 4) (r₁ / 8) ∩
    (fun z : Fin n → ℂ => fun i => -(z i).im) ⁻¹' Metric.ball (fun _ => r₁ / 4) (r₁ / 8)

lemma orthantPosNegOpen_props (n : ℕ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    IsOpen (orthantPosOpen n r₁) ∧ (orthantPosOpen n r₁).Nonempty ∧
      orthantPosOpen n r₁ ⊆ Metric.ball 0 r₁ ∩ TubeDomain (PosOrthant n) ∧
      (∀ z ∈ orthantPosOpen n r₁, ‖z‖ ≤ 3 * r₁ / 4) ∧
    IsOpen (orthantNegOpen n r₁) ∧ (orthantNegOpen n r₁).Nonempty ∧
      orthantNegOpen n r₁ ⊆ Metric.ball 0 r₁ ∩ TubeDomain (NegOrthant n) ∧
      (∀ z ∈ orthantNegOpen n r₁, ‖z‖ ≤ 3 * r₁ / 4) := by
  let a : ℝ := r₁ / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : a / 2 = r₁ / 8 := by dsimp [a]; ring
  have hre_c : Continuous (fun z : Fin n → ℂ => fun i => (z i).re) :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have him_c : Continuous (fun z : Fin n → ℂ => fun i => (z i).im) :=
    continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)
  have hnim_c : Continuous (fun z : Fin n → ℂ => fun i => -(z i).im) :=
    continuous_pi fun i => continuous_neg.comp (Complex.continuous_im.comp (continuous_apply i))
  have h1_open : IsOpen (orthantPosOpen n r₁) :=
    (Metric.isOpen_ball.preimage hre_c).inter (Metric.isOpen_ball.preimage him_c)
  have h2_open : IsOpen (orthantNegOpen n r₁) :=
    (Metric.isOpen_ball.preimage hre_c).inter (Metric.isOpen_ball.preimage hnim_c)
  have h1_ne : (orthantPosOpen n r₁).Nonempty := by
    refine ⟨fun _ => (a : ℂ) + Complex.I * (a : ℂ), ?_, ?_⟩
    · rw [Set.mem_preimage]
      convert Metric.mem_ball_self (by positivity : 0 < r₁ / 8) using 1
      ext i; simp [a]
    · rw [Set.mem_preimage]
      convert Metric.mem_ball_self (by positivity : 0 < r₁ / 8) using 1
      ext i; simp [a]
  have h2_ne : (orthantNegOpen n r₁).Nonempty := by
    refine ⟨fun _ => (a : ℂ) - Complex.I * (a : ℂ), ?_, ?_⟩
    · rw [Set.mem_preimage]
      convert Metric.mem_ball_self (by positivity : 0 < r₁ / 8) using 1
      ext i; simp [a]
    · rw [Set.mem_preimage]
      convert Metric.mem_ball_self (by positivity : 0 < r₁ / 8) using 1
      ext i; simp [a]
  have h1_norm : ∀ z ∈ orthantPosOpen n r₁, ‖z‖ ≤ 3 * r₁ / 4 := by
    rintro z ⟨hz_re, hz_im⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hri : |(z i).re - r₁ / 4| < r₁ / 8 := by
      have h1 := (dist_le_pi_dist (fun j => (z j).re) (fun _ => r₁ / 4) i).trans_lt
        (Metric.mem_ball.mp hz_re)
      rw [Real.dist_eq] at h1
      exact h1
    have hii : |(z i).im - r₁ / 4| < r₁ / 8 := by
      have h1 := (dist_le_pi_dist (fun j => (z j).im) (fun _ => r₁ / 4) i).trans_lt
        (Metric.mem_ball.mp hz_im)
      rw [Real.dist_eq] at h1
      exact h1
    rw [abs_lt] at hri hii
    calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
      _ ≤ 3 * r₁ / 8 + 3 * r₁ / 8 :=
          add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 3 * r₁ / 4 := by ring
  have h2_norm : ∀ z ∈ orthantNegOpen n r₁, ‖z‖ ≤ 3 * r₁ / 4 := by
    rintro z ⟨hz_re, hz_im⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hri : |(z i).re - r₁ / 4| < r₁ / 8 := by
      have h1 := (dist_le_pi_dist (fun j => (z j).re) (fun _ => r₁ / 4) i).trans_lt
        (Metric.mem_ball.mp hz_re)
      rw [Real.dist_eq] at h1
      exact h1
    have hii : |-(z i).im - r₁ / 4| < r₁ / 8 := by
      have h1 := (dist_le_pi_dist (fun j => -(z j).im) (fun _ => r₁ / 4) i).trans_lt
        (Metric.mem_ball.mp hz_im)
      rw [Real.dist_eq] at h1
      exact h1
    rw [abs_lt] at hri hii
    calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
      _ ≤ 3 * r₁ / 8 + 3 * r₁ / 8 :=
          add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 3 * r₁ / 4 := by ring
  refine ⟨h1_open, h1_ne, ?_, h1_norm, h2_open, h2_ne, ?_, h2_norm⟩
  · intro z hz
    refine ⟨?_, fun i => ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (h1_norm z hz) (by linarith)
    · have hii : |(z i).im - r₁ / 4| < r₁ / 8 := by
        have h1 := (dist_le_pi_dist (fun j => (z j).im) (fun _ => r₁ / 4) i).trans_lt
          (Metric.mem_ball.mp hz.2)
        rw [Real.dist_eq] at h1
        exact h1
      rw [abs_lt] at hii
      linarith
  · intro z hz
    refine ⟨?_, fun i => ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (h2_norm z hz) (by linarith)
    · have hii : |-(z i).im - r₁ / 4| < r₁ / 8 := by
        have h1 := (dist_le_pi_dist (fun j => -(z j).im) (fun _ => r₁ / 4) i).trans_lt
          (Metric.mem_ball.mp hz.2)
        rw [Real.dist_eq] at h1
        exact h1
      rw [abs_lt] at hii
      linarith

lemma orthantPowerSeries_sum_eqOn_posNegOpen {n : ℕ} (hn : 0 < n) (g : (Fin n → ℂ) → ℂ)
    {ρ r₁ : ℝ} (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hr₁_ρ : r₁ ≤ ρ / 8)
    (hdata : OrthantEOWData n g ρ)
    (h_rad : ENNReal.ofNNReal ⟨r₁, hr₁.le⟩ ≤ (orthantPowerSeries n g ρ).radius) :
    EqOn (orthantPowerSeries n g ρ).sum g (orthantPosOpen n r₁) ∧
      EqOn (orthantPowerSeries n g ρ).sum g (orthantNegOpen n r₁) := by
  let P := orthantPowerSeries n g ρ
  let G := P.sum
  let r₁_nn : NNReal := ⟨r₁, hr₁.le⟩
  have hr₁_enn : (0 : ENNReal) < (r₁_nn : ENNReal) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr₁)
  have hG_series : HasFPowerSeriesOnBall G P 0 r₁_nn :=
    (P.hasFPowerSeriesOnBall (lt_of_lt_of_le hr₁_enn h_rad)).mono hr₁_enn h_rad
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r₁) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : Fin n → ℂ) r₁_nn := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖z‖ < r₁
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact hG_series.analyticAt_of_mem hze
  have hG_real_pos : ∀ y : Fin n → ℝ, y ∈ PosOrthant n → ‖y‖ < r₁ →
      G (fun i => (y i : ℂ)) = g (fun i => (y i : ℂ)) := by
    intro y hy_pos hy_lt
    have hy_38 : ‖y‖ ≤ 3 * ρ / 8 := by linarith
    have hye : (fun i => (y i : ℂ)) ∈ Metric.eball (0 : Fin n → ℂ) r₁_nn := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖fun i => (y i : ℂ)‖ < r₁
      refine (pi_norm_lt_iff hr₁).mpr fun i => ?_
      simpa [Complex.norm_real] using (norm_le_pi_norm y i).trans_lt hy_lt
    have h_sumG := hG_series.hasSum hye
    rw [zero_add] at h_sumG
    have h0_le : ‖(0 : Fin n → ℝ)‖ ≤ ρ / 8 := by rw [norm_zero]; positivity
    have hP_y := orthantSlice_hasFPowerSeriesOnBall n g hρ hdata h0_le hy_pos hy_38
    have h1e : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (5 / 4 : NNReal) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
      change ‖(1 : ℂ)‖ < ((5 / 4 : NNReal) : ℝ)
      have hc : ((5 / 4 : NNReal) : ℝ) = 5 / 4 := by norm_num
      rw [hc, norm_one]; norm_num
    have h_sumg := hP_y.hasSum h1e
    rw [zero_add] at h_sumg
    have hg1 : orthantSlice g 0 y 1 = g (fun i => (y i : ℂ)) := by
      dsimp [orthantSlice]; congr 1; ext i; simp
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
  have h_slice_eq : ∀ x y : Fin n → ℝ,
      x ∈ Metric.ball (fun _ => r₁ / 4) (r₁ / 8) →
      y ∈ Metric.ball (fun _ => r₁ / 4) (r₁ / 8) →
      ∀ ζ ∈ Metric.ball (0 : ℂ) (6 / 5),
        G (fun i => (x i : ℂ) + ζ * (y i : ℂ)) = g (fun i => (x i : ℂ) + ζ * (y i : ℂ)) := by
    intro x y hx_b hy_b
    have hx_bounds : ∀ i : Fin n, r₁ / 8 < x i ∧ |x i| < 3 * r₁ / 8 := by
      intro i
      have hdi : |x i - r₁ / 4| < r₁ / 8 := by
        simpa [Real.dist_eq] using
          (dist_le_pi_dist x (fun _ => r₁ / 4) i).trans_lt (Metric.mem_ball.mp hx_b)
      rw [abs_lt] at hdi ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    have hy_bounds : ∀ i : Fin n, r₁ / 8 < y i ∧ |y i| < 3 * r₁ / 8 := by
      intro i
      have hdi : |y i - r₁ / 4| < r₁ / 8 := by
        simpa [Real.dist_eq] using
          (dist_le_pi_dist y (fun _ => r₁ / 4) i).trans_lt (Metric.mem_ball.mp hy_b)
      rw [abs_lt] at hdi ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    have hx_norm : ‖x‖ ≤ ρ / 8 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]; linarith [(hx_bounds i).2]
    have hy_pos : y ∈ PosOrthant n := fun i => lt_trans (by positivity) (hy_bounds i).1
    have hy_norm : ‖y‖ ≤ 3 * ρ / 8 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]; linarith [(hy_bounds i).2]
    let γ : ℂ → (Fin n → ℂ) := fun ζ i => (x i : ℂ) + ζ * (y i : ℂ)
    have hγ_an : ∀ ζ : ℂ, AnalyticAt ℂ γ ζ := by
      let L : ℂ →L[ℂ] (Fin n → ℂ) :=
        ContinuousLinearMap.pi fun i =>
          (ContinuousLinearMap.id ℂ ℂ).smulRight (y i : ℂ)
      intro ζ
      have heq : γ = fun w => (fun i => (x i : ℂ)) + L w := by ext w i; simp [γ, L]
      rw [heq]
      exact analyticAt_const.add (L.analyticAt ζ)
    have hγ_r1 : ∀ ζ ∈ Metric.ball (0 : ℂ) (6 / 5), γ ζ ∈ Metric.ball (0 : Fin n → ℂ) r₁ := by
      intro ζ hζ
      have hζ_lt : ‖ζ‖ < 6 / 5 := by simpa using hζ
      rw [Metric.mem_ball, dist_zero_right]
      refine (pi_norm_lt_iff hr₁).mpr fun i => ?_
      calc ‖(x i : ℂ) + ζ * (y i : ℂ)‖
          ≤ |x i| + ‖ζ‖ * |y i| := by
            simpa [Complex.norm_real] using norm_add_le (x i : ℂ) (ζ * (y i : ℂ))
        _ < 3 * r₁ / 8 + (6 / 5) * (3 * r₁ / 8) := by
            nlinarith [(hx_bounds i).2, (hy_bounds i).2, abs_nonneg (y i), norm_nonneg ζ]
        _ < r₁ := by linarith
    have hGγ_an : AnalyticOnNhd ℂ (G ∘ γ) (Metric.ball 0 (6 / 5)) :=
      fun ζ hζ => (hG_an (γ ζ) (hγ_r1 ζ hζ)).comp (hγ_an ζ)
    have hgγ_an : AnalyticOnNhd ℂ (g ∘ γ) (Metric.ball 0 (6 / 5)) :=
      (orthantSlice_analyticOnNhd n g hρ hdata hx_norm hy_pos hy_norm).mono
        (Metric.ball_subset_ball (by norm_num))
    have h_real_ev : ∀ᶠ t : ℝ in nhds 0, (G ∘ γ) (t : ℂ) = (g ∘ γ) (t : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 4) (1 / 4) by norm_num)]
        with t ht
      have h_pos_t : (fun i => x i + t * y i) ∈ PosOrthant n := by
        intro i
        have hxi := (hx_bounds i).1
        have hyi := (hy_bounds i).2
        rw [abs_lt] at hyi
        nlinarith [ht.1, ht.2]
      have h_norm_t : ‖fun i => x i + t * y i‖ < r₁ := by
        refine (pi_norm_lt_iff hr₁).mpr fun i => ?_
        rw [Real.norm_eq_abs]
        have hxi := (hx_bounds i).2
        have hyi := (hy_bounds i).2
        have ht_abs : |t| < 1 / 4 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
        calc |x i + t * y i| ≤ |x i| + |t| * |y i| := by
              simpa [abs_mul] using abs_add_le (x i) (t * y i)
          _ < 3 * r₁ / 8 + (1 / 4) * (3 * r₁ / 8) := by nlinarith [abs_nonneg (y i)]
          _ < r₁ := by linarith
      have hγ_t : γ (t : ℂ) = fun i => ((x i + t * y i : ℝ) : ℂ) := by ext i; simp [γ]
      dsimp [Function.comp]
      rw [hγ_t]
      exact hG_real_pos _ h_pos_t h_norm_t
    have h_ev0 := Analysis.analytic_nhds_eq_of_real_eq_1D (G ∘ γ) (g ∘ γ) 0
      (hGγ_an 0 (by simp)) (hgγ_an 0 (by simp)) h_real_ev
    exact hGγ_an.eqOn_of_preconnected_of_eventuallyEq hgγ_an
      (convex_ball (0 : ℂ) (6 / 5)).isPreconnected (by simp) h_ev0
  refine ⟨fun z ⟨hz_re, hz_im⟩ => ?_, fun z ⟨hz_re, hz_im⟩ => ?_⟩
  · have hz_eq : z = fun i => (((z i).re : ℂ) + Complex.I * ((z i).im : ℂ)) := by
      ext i; exact (Complex.re_add_im (z i)).symm.trans (by ring_nf)
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    exact h_slice_eq (fun i => (z i).re) (fun i => (z i).im) hz_re hz_im Complex.I
      (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num)
  · have hz_eq : z = fun i => (((z i).re : ℂ) + (-Complex.I) * ((-(z i).im : ℝ) : ℂ)) := by
      ext i; push_cast; exact (Complex.re_add_im (z i)).symm.trans (by ring_nf)
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    exact h_slice_eq (fun i => (z i).re) (fun i => -(z i).im) hz_re hz_im (-Complex.I)
      (by rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_I]; norm_num)


end TemperedEOW

end Distribution
