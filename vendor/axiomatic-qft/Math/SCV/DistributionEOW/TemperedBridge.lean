import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Math.SCV.DistributionEOW.BoundaryValue

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff
namespace Distribution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
variable (Ω : Opens E)
variable {n : ℕ} (V_plus : Set (Fin n → ℝ)) (Ω_n : Opens (Fin n → ℝ))
open Finset

section TemperedBridge

open scoped ContDiff

noncomputable def contDiffSupportedInToSchwartzLM (K : Compacts E) :
    𝓓_{K}(E, ℝ) →ₗ[ℝ] SchwartzMap E ℂ where
  toFun f :=
    (f.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp f.contDiff)
  map_add' f g := by
    ext x
    change (((f + g) x : ℝ) : ℂ) = (f x : ℂ) + (g x : ℂ)
    simp
  map_smul' c f := by
    ext x
    change (((c • f) x : ℝ) : ℂ) = c • (f x : ℂ)
    simp [Complex.real_smul]

omit [FiniteDimensional ℝ E] in
lemma contDiffSupportedInToSchwartzLM_bound (K : Compacts E) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℝ)) (x : E),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (contDiffSupportedInToSchwartzLM K f) x‖ ≤
        C * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m f := by
  rcases K.isCompact.isBounded.subset_closedBall (0 : E) with ⟨R, hR⟩
  let M : ℝ := max R 0
  have hM_nonneg : 0 ≤ M := le_max_right R 0
  let C : ℝ := M ^ k * ‖Complex.ofRealCLM‖
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, ?_⟩
  intro f x
  have h_coe : ⇑(contDiffSupportedInToSchwartzLM K f) = Complex.ofRealCLM ∘ ⇑f := rfl
  rw [h_coe]
  have h_fderiv : iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ ⇑f) x =
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m (⇑f) x) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left f.contDiff.contDiffAt (mod_cast le_top)
  rw [h_fderiv]
  by_cases hx : x ∈ (K : Set E)
  · have hx_norm : ‖x‖ ≤ M := by
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      exact hxR.trans (le_max_left R 0)
    have h_pow : ‖x‖ ^ k ≤ M ^ k := pow_le_pow_left₀ (norm_nonneg x) hx_norm k
    have h_op : ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m (⇑f) x)‖ ≤
        ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ m (⇑f) x‖ :=
      Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
    have h_sem : ‖iteratedFDeriv ℝ m (⇑f) x‖ ≤
        ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m f :=
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
    calc
      ‖x‖ ^ k * ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m (⇑f) x)‖
          ≤ M ^ k * (‖Complex.ofRealCLM‖ * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m f) := by
            refine mul_le_mul h_pow (h_op.trans ?_) (norm_nonneg _) (pow_nonneg hM_nonneg k)
            exact mul_le_mul_of_nonneg_left h_sem (norm_nonneg _)
      _ = C * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m f := by
            dsimp [C]; ring
  · have hx_compl : x ∈ (K : Set E)ᶜ := hx
    have h0 : Complex.ofRealCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (⇑f) x) = 0 := by
      rw [f.iteratedFDeriv_zero_on_compl hx_compl]
      ext v
      simp
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hC_nonneg (apply_nonneg (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m) f)

omit [FiniteDimensional ℝ E] in
lemma continuous_contDiffSupportedInToSchwartzLM (K : Compacts E) :
    Continuous (contDiffSupportedInToSchwartzLM K) := by
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
    (schwartz_withSeminorms ℝ E ℂ)
    (contDiffSupportedInToSchwartzLM K) ?_
  rintro ⟨k, m⟩
  rcases contDiffSupportedInToSchwartzLM_bound K k m with ⟨C, hC_nonneg, h_bound⟩
  refine ⟨{m}, ⟨C, hC_nonneg⟩, fun f => ?_⟩
  simp only [SchwartzMap.schwartzSeminormFamily_apply, Seminorm.comp_apply, Finset.sup_singleton]
  exact SchwartzMap.seminorm_le_bound ℝ k m (contDiffSupportedInToSchwartzLM K f)
    (mul_nonneg hC_nonneg (apply_nonneg (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K m) f))
    (h_bound f)

noncomputable def testFunctionToSchwartzCLM (Ω : Opens E) :
    𝓓(Ω, ℝ) →L[ℝ] SchwartzMap E ℂ :=
  TestFunction.mkCLM ℝ
    (fun φ => (φ.hasCompactSupport'.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff'))
    (fun f g => by ext x; simp)
    (fun c f => by ext x; simp [Complex.real_smul])
    (fun K hK => by
      have h_eq : ((fun φ : 𝓓(Ω, ℝ) =>
          (φ.hasCompactSupport'.comp_left Complex.ofReal_zero).toSchwartzMap
            (Complex.ofRealCLM.contDiff.comp φ.contDiff')) ∘
          TestFunction.ofSupportedIn hK) = contDiffSupportedInToSchwartzLM K := by
        ext f x
        rfl
      rw [h_eq]
      exact continuous_contDiffSupportedInToSchwartzLM K)

omit [FiniteDimensional ℝ E] in
@[simp]
lemma testFunctionToSchwartzCLM_apply (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    testFunctionToSchwartzCLM Ω φ x = (φ x : ℂ) :=
  rfl

omit [FiniteDimensional ℝ E] in
lemma tsupport_testFunctionToSchwartzCLM_subset (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    tsupport (fun x => testFunctionToSchwartzCLM Ω φ x) ⊆ tsupport (fun x => φ x) := by
  apply closure_mono
  intro x hx
  simp only [Function.mem_support, ne_eq, testFunctionToSchwartzCLM_apply,
    Complex.ofReal_eq_zero] at hx ⊢
  exact hx

noncomputable def temperedToDistribution (Ω : Opens E)
    (T : TemperedDistribution E ℂ) : 𝓓'(Ω, ℂ) where
  toFun φ := T (testFunctionToSchwartzCLM Ω φ)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    rw [map_smul]
    have h_smul : c • testFunctionToSchwartzCLM Ω f =
        (c : ℂ) • testFunctionToSchwartzCLM Ω f := by
      ext x
      simp [Complex.real_smul]
    rw [h_smul, map_smul, Complex.real_smul]
    rfl
  cont := T.cont.comp (testFunctionToSchwartzCLM Ω).cont

omit [FiniteDimensional ℝ E] in
@[simp]
lemma temperedToDistribution_apply (Ω : Opens E)
    (T : TemperedDistribution E ℂ) (φ : 𝓓(Ω, ℝ)) :
    temperedToDistribution Ω T φ = T (testFunctionToSchwartzCLM Ω φ) :=
  rfl

omit [FiniteDimensional ℝ E] in
lemma temperedToDistribution_add (Ω : Opens E)
    (T₁ T₂ : TemperedDistribution E ℂ) :
    temperedToDistribution Ω (T₁ + T₂) =
      temperedToDistribution Ω T₁ + temperedToDistribution Ω T₂ := by
  ext φ
  rfl

omit [FiniteDimensional ℝ E] in
lemma temperedToDistribution_sub (Ω : Opens E)
    (T₁ T₂ : TemperedDistribution E ℂ) :
    temperedToDistribution Ω (T₁ - T₂) =
      temperedToDistribution Ω T₁ - temperedToDistribution Ω T₂ := by
  ext φ
  rfl

omit [FiniteDimensional ℝ E] in
lemma temperedToDistribution_smul (Ω : Opens E)
    (c : ℂ) (T : TemperedDistribution E ℂ) :
    temperedToDistribution Ω (c • T) = smulComplex Ω c (temperedToDistribution Ω T) := by
  ext φ
  rfl

lemma equalOn_temperedToDistribution_of_schwartz_eq
    {Ω_n : Opens (Fin n → ℝ)} {U : Opens (Fin n → ℝ)}
    (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {T₁ T₂ : TemperedDistribution (Fin n → ℝ) ℂ}
    (h_eq : ∀ ψ : SchwartzMap (Fin n → ℝ) ℂ,
      tsupport (fun x => ψ x) ⊆ (U : Set (Fin n → ℝ)) → T₁ ψ = T₂ ψ) :
    EqualOn Ω_n (temperedToDistribution Ω_n T₁) (temperedToDistribution Ω_n T₂) U hU := by
  intro φ hφ
  rw [temperedToDistribution_apply, temperedToDistribution_apply]
  exact h_eq (testFunctionToSchwartzCLM Ω_n φ)
    ((tsupport_testFunctionToSchwartzCLM_subset Ω_n φ).trans hφ)

end TemperedBridge

end Distribution

namespace Distribution

section TemperedEOW

theorem local_eow_of_continuous_boundary {n : ℕ} (hn : 0 < n)
    (Ω_n : Opens (Fin n → ℝ))
    (V_plus V_minus : Set (Fin n → ℝ))
    (h_opposite : V_minus = (fun y => -y) '' V_plus)
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_conv : Convex ℝ V_plus)
    (hV_ne : V_plus.Nonempty)
    (h0_not_mem : (0 : Fin n → ℝ) ∉ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V_plus)
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f_plus (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f_minus (TubeDomain V_minus))
    (U : Opens (Fin n → ℝ)) (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    (hf_plus_cont : ContinuousOn f_plus (TubeDomain V_plus ∪ realWindow (U : Set (Fin n → ℝ))))
    (hf_minus_cont : ContinuousOn f_minus (TubeDomain V_minus ∪ realWindow (U : Set (Fin n → ℝ))))
    (T_plus : 𝓓'(Ω_n, ℂ)) (hT_plus : HasBoundaryValue Ω_n f_plus V_plus T_plus)
    (T_minus : 𝓓'(Ω_n, ℂ)) (hT_minus : HasBoundaryValue Ω_n f_minus V_minus T_minus)
    (h_match : EqualOn Ω_n T_plus T_minus U hU) :
    ∃ (W : Opens (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin n → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin n → ℂ)) ∩ TubeDomain V_minus) := by
  have h0 : (0 : Fin n → ℝ) ∈ closure V_plus := by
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
  have hV_minus_open : IsOpen V_minus := h_opposite ▸ isOpen_neg_image hV_plus_open
  have h_eq_U : ∀ x ∈ U, f_plus (fun i => (x i : ℂ)) = f_minus (fun i => (x i : ℂ)) :=
    eqOn_boundary_of_hasBoundaryValue_equalOn hU h_opposite h0
      hf_plus_cont hf_minus_cont hT_plus hT_minus h_match
  let fg := glueWedgeFun V_plus f_plus f_minus
  have hfg_cont :
      ContinuousOn fg (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U) := by
    rw [← h_opposite]
    exact continuousOn_glueWedgeFun hV_plus_open hV_minus_open h_disj h0_minus
      hf_plus_cont hf_minus_cont h_eq_U
  have hfg_plus : DifferentiableOn ℂ fg (TubeDomain V_plus) :=
    hf_plus_holo.congr (fun _ hz => glueWedgeFun_eq_plus hz)
  have hfg_minus : DifferentiableOn ℂ fg (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)) := by
    rw [← h_opposite]
    exact hf_minus_holo.congr (fun _ hz => glueWedgeFun_eq_minus h_disj h0_minus hz)
  have h_ext_all : ∀ x ∈ (U : Set (Fin n → ℝ)),
      ∃ N ∈ nhds (fun i => (x i : ℂ)), ∃ G : (Fin n → ℂ) → ℂ,
        IsOpen N ∧ DifferentiableOn ℂ G N ∧
        EqOn G f_plus (N ∩ TubeDomain V_plus) ∧
        EqOn G f_minus (N ∩ TubeDomain V_minus) := by
    intro x hx
    rcases QFT.eow_local_exists_pos_dim hn V_plus U hV_plus_open hV_plus_conv hV_plus_cone
      hV_ne U.isOpen fg hfg_cont hfg_plus hfg_minus x hx with
      ⟨r_x, hr_x_pos, _hr_sub, Fx, hFx_an, hFx_eq⟩
    let B := Metric.ball (fun i => (x i : ℂ)) r_x
    refine ⟨B, Metric.ball_mem_nhds _ hr_x_pos, Fx, Metric.isOpen_ball,
      hFx_an.differentiableOn, ?_, ?_⟩
    · intro z hz
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U :=
        Or.inl (Or.inl hz.2)
      rw [hFx_eq ⟨hz.1, hz_wedge⟩]
      exact glueWedgeFun_eq_plus hz.2
    · intro z hz
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U := by
        rw [← h_opposite]
        exact Or.inl (Or.inr hz.2)
      rw [hFx_eq ⟨hz.1, hz_wedge⟩]
      exact glueWedgeFun_eq_minus h_disj h0_minus hz.2
  let data : ∀ x ∈ (U : Set (Fin n → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x :=
    fun x hx => localEpsteinData_of_nhds_extension V_plus V_minus f_plus f_minus x
      (h_ext_all x hx)
  exact local_eow_epstein_of_data_family V_plus V_minus hV_plus_open h0 f_plus f_minus U data

def HasPolynomialTubeGrowth {n : ℕ} (V : Set (Fin n → ℝ)) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ (K L : Set (Fin n → ℝ)), IsCompact K → IsCompact L → L ⊆ V →
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x ∈ K, ∀ y ∈ L, ∀ s : ℝ, 0 < s → s ≤ 1 →
        ‖f (fun i => (x i : ℂ) + ((s * y i : ℝ) : ℂ) * Complex.I)‖ ≤ C / s ^ N

lemma HasPolynomialTubeGrowth.mono {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)} {f : (Fin n → ℂ) → ℂ}
    (h : HasPolynomialTubeGrowth V₂ f) (hsub : V₁ ⊆ V₂) :
    HasPolynomialTubeGrowth V₁ f :=
  fun K L hK hL hLV => h K L hK hL (hLV.trans hsub)

lemma HasPolynomialTubeGrowth.const_mul {n : ℕ} {V : Set (Fin n → ℝ)} {f : (Fin n → ℂ) → ℂ}
    (c : ℂ) (h : HasPolynomialTubeGrowth V f) :
    HasPolynomialTubeGrowth V (fun z => c * f z) := by
  intro K L hK hL hLV
  rcases h K L hK hL hLV with ⟨N, C, hC_nn, hbd⟩
  refine ⟨N, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC_nn, fun x hx y hy s hs0 hs1 => ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbd x hx y hy s hs0 hs1) (norm_nonneg c)

lemma ode_step_pow_ge_two {F G : ℝ → ℂ} {k : ℕ} {M₀ A : ℝ} (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A)
    (h_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Complex.I * G t) t)
    (h_half : ‖F (1 / 2)‖ ≤ M₀)
    (hG_bd : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖G s‖ ≤ A / s ^ (k + 2)) :
    ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F t‖ ≤ (M₀ + A) / t ^ (k + 1) := by
  intro t ⟨ht0, ht12⟩
  let g : ℝ → ℂ := fun u => F (1 / 2 - u)
  let g' : ℝ → ℂ := fun u => -(Complex.I * G (1 / 2 - u))
  let B : ℝ → ℝ := fun u => M₀ + A / ((k + 1 : ℕ) : ℝ) * ((1 / 2 - u) ^ (k + 1))⁻¹
  let B' : ℝ → ℝ := fun u => A / (1 / 2 - u) ^ (k + 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2 - t)) := by
    intro u hu
    have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ((h_deriv _ h_in).continuousAt.comp (continuous_const.sub continuous_id).continuousAt
      ).continuousWithinAt
  have hg_deriv : ∀ u ∈ Set.Ico 0 (1 / 2 - t), HasDerivWithinAt g (g' u) (Set.Ici u) u := by
    intro u hu
    have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
    have hc : HasDerivAt g (g' u) u :=
      (HasDerivAt.scomp u (h_deriv _ h_in) h_sub).congr_deriv (by simp [g'])
    exact hc.hasDerivWithinAt
  have hB_deriv : ∀ u ∈ Set.Icc 0 (1 / 2 - t), HasDerivAt B (B' u) u := by
    intro u hu
    have h_pos : 0 < 1 / 2 - u := by linarith [hu.2]
    have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
    have h_pow := h_sub.pow (k + 1)
    have h_inv := h_pow.inv (pow_ne_zero (k + 1) h_pos.ne')
    have h_sc := (h_inv.const_mul (A / ((k + 1 : ℕ) : ℝ))).const_add M₀
    refine h_sc.congr_deriv ?_
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    dsimp [B']
    rw [div_mul_div_comm]
    have h_ne1 : (1 / 2 - u) ^ (k + 1) ≠ 0 := pow_ne_zero _ h_pos.ne'
    have h_ne2 : (1 / 2 - u) ^ (k + 2) ≠ 0 := pow_ne_zero _ h_pos.ne'
    rw [div_eq_div_iff (mul_ne_zero hk1_ne (pow_ne_zero 2 h_ne1)) h_ne2]
    simp only [pow_succ]
    ring
  have ha : ‖g 0‖ ≤ B 0 := by
    dsimp [g, B]
    rw [sub_zero]
    have h_nn : 0 ≤ A / ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    linarith [h_half]
  have h_le := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hg_cont hg_deriv ha
    (fun u hu => (hB_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hB_deriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
    (fun u hu => by
      dsimp [g', B']
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
      exact hG_bd (1 / 2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (show (1 / 2 - t : ℝ) ∈ Set.Icc 0 (1 / 2 - t) from ⟨by linarith, le_rfl⟩)
  have h_gt : g (1 / 2 - t) = F t := by dsimp [g]; ring_nf
  have h_Bt : B (1 / 2 - t) ≤ (M₀ + A) / t ^ (k + 1) := by
    dsimp [B]
    have h_sub_eq : 1 / 2 - (1 / 2 - t) = t := by ring
    rw [h_sub_eq]
    have ht_pow_pos : 0 < t ^ (k + 1) := pow_pos ht0 (k + 1)
    have ht_pow_le : t ^ (k + 1) ≤ 1 := pow_le_one₀ ht0.le (by linarith)
    have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h1 : M₀ ≤ M₀ / t ^ (k + 1) := by
      rw [le_div_iff₀ ht_pow_pos]
      nlinarith
    have h2 : A / ((k + 1 : ℕ) : ℝ) * (t ^ (k + 1))⁻¹ ≤ A / t ^ (k + 1) := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (div_le_self hA hk1_ge) ht_pow_pos.le
    rw [add_div]
    linarith
  rw [h_gt] at h_le
  exact h_le.trans h_Bt

lemma ode_step_one_to_const {F₁ F₂ F₃ : ℝ → ℂ} {M₁ M₂ A : ℝ}
    (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hA : 0 ≤ A)
    (h_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F₁ (Complex.I * F₂ t) t)
    (h_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F₂ (Complex.I * F₃ t) t)
    (h_half1 : ‖F₁ (1 / 2)‖ ≤ M₁)
    (h_half2 : ‖F₂ (1 / 2)‖ ≤ M₂)
    (hF₃_bd : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F₃ s‖ ≤ A / s) :
    ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F₁ t‖ ≤ M₁ + 2 * (M₂ + 2 * A) := by
  have hF₂_sqrt : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F₂ t‖ ≤ (M₂ + 2 * A) / Real.sqrt t := by
    intro t ⟨ht0, ht12⟩
    let g : ℝ → ℂ := fun u => F₂ (1 / 2 - u)
    let g' : ℝ → ℂ := fun u => -(Complex.I * F₃ (1 / 2 - u))
    let B : ℝ → ℝ := fun u => M₂ + 2 * A * (Real.sqrt (1 / 2 - u))⁻¹
    let B' : ℝ → ℝ := fun u => A / ((1 / 2 - u) * Real.sqrt (1 / 2 - u))
    have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2 - t)) := by
      intro u hu
      have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact ((h_d2 _ h_in).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have hg_deriv : ∀ u ∈ Set.Ico 0 (1 / 2 - t), HasDerivWithinAt g (g' u) (Set.Ici u) u := by
      intro u hu
      have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
      have hc : HasDerivAt g (g' u) u :=
        (HasDerivAt.scomp u (h_d2 _ h_in) h_sub).congr_deriv (by simp [g'])
      exact hc.hasDerivWithinAt
    have hB_deriv : ∀ u ∈ Set.Icc 0 (1 / 2 - t), HasDerivAt B (B' u) u := by
      intro u hu
      have h_pos : 0 < 1 / 2 - u := by linarith [hu.2]
      have h_sq_pos : 0 < Real.sqrt (1 / 2 - u) := Real.sqrt_pos.mpr h_pos
      have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
      have h_sq := (Real.hasDerivAt_sqrt h_pos.ne').comp u h_sub
      have h_inv := h_sq.inv h_sq_pos.ne'
      have h_sc := (h_inv.const_mul (2 * A)).const_add M₂
      refine h_sc.congr_deriv ?_
      dsimp [B']
      rw [Real.sq_sqrt h_pos.le]
      field_simp [h_pos.ne', h_sq_pos.ne']
    have ha : ‖g 0‖ ≤ B 0 := by
      dsimp [g, B]
      rw [sub_zero]
      have h_nn : 0 ≤ 2 * A * (Real.sqrt (1 / 2))⁻¹ := by positivity
      linarith [h_half2]
    have h_le := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      hg_cont hg_deriv ha
      (fun u hu => (hB_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hB_deriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
      (fun u hu => by
        dsimp [g', B']
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
        have hs_pos : 0 < 1 / 2 - u := by linarith [hu.2]
        have hs_le : 1 / 2 - u ≤ 1 / 2 := by linarith [hu.1]
        have h_sq_le : Real.sqrt (1 / 2 - u) ≤ 1 :=
          Real.sqrt_le_one.mpr (by linarith)
        have h1 := hF₃_bd (1 / 2 - u) ⟨hs_pos, hs_le⟩
        have h2 : A / (1 / 2 - u) ≤ A / ((1 / 2 - u) * Real.sqrt (1 / 2 - u)) := by
          rw [div_le_div_iff₀ hs_pos (by positivity)]
          have h_m : (1 / 2 - u) * Real.sqrt (1 / 2 - u) ≤ 1 / 2 - u :=
            mul_le_of_le_one_right hs_pos.le h_sq_le
          exact mul_le_mul_of_nonneg_left h_m hA
        exact h1.trans h2)
      (show (1 / 2 - t : ℝ) ∈ Set.Icc 0 (1 / 2 - t) from ⟨by linarith, le_rfl⟩)
    have h_gt : g (1 / 2 - t) = F₂ t := by dsimp [g]; ring_nf
    rw [h_gt] at h_le
    refine h_le.trans ?_
    dsimp [B]
    have h_sub_eq : 1 / 2 - (1 / 2 - t) = t := by ring
    rw [h_sub_eq]
    have h_sq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have h_sq_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    rw [add_div, div_eq_mul_inv (2 * A)]
    have hM2_le : M₂ ≤ M₂ / Real.sqrt t := by
      rw [le_div_iff₀ h_sq_pos]
      nlinarith
    linarith
  intro t ⟨ht0, ht12⟩
  let A₁ : ℝ := M₂ + 2 * A
  have hA₁ : 0 ≤ A₁ := by positivity
  let g : ℝ → ℂ := fun u => F₁ (1 / 2 - u)
  let g' : ℝ → ℂ := fun u => -(Complex.I * F₂ (1 / 2 - u))
  let B : ℝ → ℝ := fun u => M₁ + 2 * A₁ * (1 - Real.sqrt (1 / 2 - u))
  let B' : ℝ → ℝ := fun u => A₁ / Real.sqrt (1 / 2 - u)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2 - t)) := by
    intro u hu
    have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ((h_d1 _ h_in).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hg_deriv : ∀ u ∈ Set.Ico 0 (1 / 2 - t), HasDerivWithinAt g (g' u) (Set.Ici u) u := by
    intro u hu
    have h_in : (1 / 2 - u : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
    have hc : HasDerivAt g (g' u) u :=
      (HasDerivAt.scomp u (h_d1 _ h_in) h_sub).congr_deriv (by simp [g'])
    exact hc.hasDerivWithinAt
  have hB_deriv : ∀ u ∈ Set.Icc 0 (1 / 2 - t), HasDerivAt B (B' u) u := by
    intro u hu
    have h_pos : 0 < 1 / 2 - u := by linarith [hu.2]
    have h_sq_pos : 0 < Real.sqrt (1 / 2 - u) := Real.sqrt_pos.mpr h_pos
    have h_sub : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 / 2 : ℝ)
    have h_sq := (Real.hasDerivAt_sqrt h_pos.ne').comp u h_sub
    have h_one_sub := h_sq.const_sub (1 : ℝ)
    have h_sc := (h_one_sub.const_mul (2 * A₁)).const_add M₁
    refine h_sc.congr_deriv ?_
    dsimp [B']
    field_simp [h_sq_pos.ne']
  have ha : ‖g 0‖ ≤ B 0 := by
    dsimp [g, B]
    rw [sub_zero]
    have h_sq_le : Real.sqrt (1 / 2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have h_nn : 0 ≤ 2 * A₁ * (1 - Real.sqrt (1 / 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h_sq_le)
    linarith [h_half1]
  have h_le := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hg_cont hg_deriv ha
    (fun u hu => (hB_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hB_deriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
    (fun u hu => by
      dsimp [g', B']
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
      exact hF₂_sqrt (1 / 2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (show (1 / 2 - t : ℝ) ∈ Set.Icc 0 (1 / 2 - t) from ⟨by linarith, le_rfl⟩)
  have h_gt : g (1 / 2 - t) = F₁ t := by dsimp [g]; ring_nf
  rw [h_gt] at h_le
  refine h_le.trans ?_
  dsimp [B]
  have h_sq_nn : 0 ≤ Real.sqrt (1 / 2 - (1 / 2 - t)) := Real.sqrt_nonneg _
  nlinarith

def odeReduceBound : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, C, m => C (m + 2)
  | k + 1, C, m => odeReduceBound k (fun j => (2 : ℝ) ^ (k + 2) * C j + C (j + 1)) m

lemma odeReduceBound_nonneg (k : ℕ) {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) (m : ℕ) :
    0 ≤ odeReduceBound k C m := by
  induction k generalizing C m with
  | zero => exact hC (m + 2)
  | succ k ih =>
    exact ih (fun j => add_nonneg (mul_nonneg (by positivity) (hC j)) (hC (j + 1))) m

lemma ode_reduce_to_inv_t (k : ℕ) {F : ℕ → ℝ → ℂ} {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j)
    (h_deriv : ∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F j) (Complex.I * F (j + 1) t) t)
    (h_init : ∀ j, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F j s‖ ≤ C j / s ^ (k + 1)) :
    ∀ m, ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F (m + 2) t‖ ≤ odeReduceBound k C m / t := by
  induction k generalizing C with
  | zero =>
    intro m t ht
    simpa [odeReduceBound, pow_one] using h_init (m + 2) t ht
  | succ k ih =>
    have h_step_all : ∀ j, ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖F j t‖ ≤ ((2 : ℝ) ^ (k + 2) * C j + C (j + 1)) / t ^ (k + 1) := by
      intro j t ht
      have h_half : ‖F j (1 / 2)‖ ≤ (2 : ℝ) ^ (k + 2) * C j := by
        have h1 := h_init j (1 / 2) ⟨by norm_num, le_rfl⟩
        have h_eq : C j / (1 / 2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 2) * C j := by
          rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
        rwa [h_eq] at h1
      exact ode_step_pow_ge_two (mul_nonneg (by positivity) (hC j)) (hC (j + 1))
        (h_deriv j) h_half (h_init (j + 1)) t ht
    intro m t ht
    exact ih (fun j => add_nonneg (mul_nonneg (by positivity) (hC j)) (hC (j + 1)))
      h_step_all m t ht

def odeLipschitzBound (N : ℕ) (C : ℕ → ℝ) : ℝ :=
  match N with
  | 0 => C 1
  | k + 1 =>
    (2 : ℝ) ^ (k + 1) * C 1 +
      2 * ((2 : ℝ) ^ (k + 1) * C 2 + 2 * odeReduceBound k C 1)

lemma odeLipschitzBound_nonneg (N : ℕ) {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) :
    0 ≤ odeLipschitzBound N C := by
  cases N with
  | zero => exact hC 1
  | succ k =>
    dsimp [odeLipschitzBound]
    have hb := odeReduceBound_nonneg k hC 1
    have hc1 := hC 1
    have hc2 := hC 2
    positivity

lemma ode_poly_singularity_lipschitz {N : ℕ} {F : ℕ → ℝ → ℂ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j)
    (h_deriv : ∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F j) (Complex.I * F (j + 1) t) t)
    (h_bd : ∀ j, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F j s‖ ≤ C j / s ^ N) :
    ∀ t₁ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t₂ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖F 0 t₁ - F 0 t₂‖ ≤ odeLipschitzBound N C * |t₁ - t₂| := by
  have hF1_bd : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖F 1 t‖ ≤ odeLipschitzBound N C := by
    cases N with
    | zero =>
      intro t ht
      simpa [odeLipschitzBound, pow_zero, div_one] using h_bd 1 t ht
    | succ k =>
      have hF3_inv : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ‖F 3 t‖ ≤ odeReduceBound k C 1 / t :=
        ode_reduce_to_inv_t k hC h_deriv h_bd 1
      have h_half1 : ‖F 1 (1 / 2)‖ ≤ (2 : ℝ) ^ (k + 1) * C 1 := by
        have h1 := h_bd 1 (1 / 2) ⟨by norm_num, le_rfl⟩
        have h_eq : C 1 / (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * C 1 := by
          rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
        rwa [h_eq] at h1
      have h_half2 : ‖F 2 (1 / 2)‖ ≤ (2 : ℝ) ^ (k + 1) * C 2 := by
        have h2 := h_bd 2 (1 / 2) ⟨by norm_num, le_rfl⟩
        have h_eq : C 2 / (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * C 2 := by
          rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
        rwa [h_eq] at h2
      intro t ht
      exact ode_step_one_to_const
        (mul_nonneg (by positivity) (hC 1))
        (mul_nonneg (by positivity) (hC 2))
        (odeReduceBound_nonneg k hC 1)
        (h_deriv 1) (h_deriv 2) h_half1 h_half2 hF3_inv t ht
  intro t₁ ht₁ t₂ ht₂
  have h_conv : Convex ℝ (Set.Ioc (0 : ℝ) (1 / 2)) := convex_Ioc 0 (1 / 2)
  have h_dw : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (F 0) (Complex.I * F 1 s) (Set.Ioc 0 (1 / 2)) s := by
    intro s hs
    exact (h_deriv 0 s ⟨hs.1, by linarith [hs.2]⟩).hasDerivWithinAt
  have h_nb : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖Complex.I * F 1 s‖ ≤ odeLipschitzBound N C := by
    intro s hs
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hF1_bd s hs
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    h_conv.norm_image_sub_le_of_norm_hasDerivWithin_le h_dw h_nb ht₂ ht₁

lemma clm_pi_eq_sum_proj {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) :
    L = ∑ i : Fin n, (L (Pi.single i 1)) • ContinuousLinearMap.proj (R := ℂ) i := by
  ext w
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hw : w = ∑ i : Fin n, (w i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma continuousOn_fderiv_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  intro z₀ hz₀
  rcases (Metric.nhds_basis_closedBall.mem_iff).mp (hU.mem_nhds hz₀) with ⟨r₀, hr₀_pos, hr₀_sub⟩
  let δ : ℝ := r₀ / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h3δ_sub : Metric.closedBall z₀ (3 * δ) ⊆ U := by
    have heq : 3 * δ = r₀ := by dsimp [δ]; ring
    rwa [heq]
  have hf_cont_3δ : ContinuousOn f (Metric.closedBall z₀ (3 * δ)) := hf.continuousOn.mono h3δ_sub
  rcases ((isCompact_closedBall z₀ (3 * δ)).image_of_continuousOn
    hf_cont_3δ).isBounded.exists_norm_le with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ w ∈ Metric.closedBall z₀ (3 * δ), ‖f w‖ ≤ M := fun w hw =>
    (hM₀ (f w) ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have h_coord_cont : ∀ i : Fin n,
      ContinuousOn (fun z => fderiv ℂ f z (Pi.single i 1)) (Metric.closedBall z₀ δ) := by
    intro i
    let e_i : Fin n → ℂ := Pi.single i 1
    have he_norm : ‖e_i‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      by_cases hij : j = i
      · subst hij; simp [e_i]
      · simp [e_i, hij]
    have h_in_3δ : ∀ z ∈ Metric.closedBall z₀ δ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ,
        z + ζ • e_i ∈ Metric.closedBall z₀ (3 * δ) := by
      intro z hz ζ hζ
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      calc ‖z + ζ • e_i - z₀‖
          = ‖(z - z₀) + ζ • e_i‖ := by abel_nf
        _ ≤ ‖z - z₀‖ + ‖ζ • e_i‖ := norm_add_le _ _
        _ = ‖z - z₀‖ + ‖ζ‖ * ‖e_i‖ := by rw [norm_smul]
        _ ≤ δ + δ * 1 := by nlinarith [norm_nonneg ζ, norm_nonneg e_i]
        _ ≤ 3 * δ := by linarith
    let δ_nn : NNReal := ⟨δ, hδ.le⟩
    have hδ_nn_pos : (0 : NNReal) < δ_nn := NNReal.coe_pos.mp hδ
    have h_eq : ∀ z ∈ Metric.closedBall z₀ δ, fderiv ℂ f z e_i =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            deriv (circleMap 0 δ) θ *
              ((1 / circleMap 0 δ θ) ^ 1 *
                ((circleMap 0 δ θ)⁻¹ * f (z + circleMap 0 δ θ • e_i))) := by
      intro z hz
      have hz_U : z ∈ U := h3δ_sub (Metric.closedBall_subset_closedBall (by linarith) hz)
      have hdf_z : HasFDerivAt f (fderiv ℂ f z) z :=
        (hf.differentiableAt (hU.mem_nhds hz_U)).hasFDerivAt
      have hd_line : HasDerivAt (fun ζ : ℂ => z + ζ • e_i) e_i 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e_i).const_add z
      have hz0 : z + (0 : ℂ) • e_i = z := by simp
      have hdf_z0 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • e_i) := hz0.symm ▸ hdf_z
      have hd1 : HasDerivAt (fun ζ : ℂ => f (z + ζ • e_i)) (fderiv ℂ f z e_i) 0 :=
        hdf_z0.comp_hasDerivAt 0 hd_line
      have hdiff_on : DifferentiableOn ℂ (fun ζ : ℂ => f (z + ζ • e_i))
          (Metric.closedBall 0 (δ_nn : ℝ)) := by
        refine hf.comp ?_ fun ζ hζ => h3δ_sub (h_in_3δ z hz ζ hζ)
        exact (differentiable_const z).add (differentiable_id.smul_const e_i) |>.differentiableOn
      have hP := hdiff_on.hasFPowerSeriesOnBall hδ_nn_pos
      have hd2 := hP.hasFPowerSeriesAt.hasDerivAt
      have h_u := hd1.unique hd2
      rw [h_u, cauchyPowerSeries_apply, circleIntegral]
      simp only [sub_zero, smul_eq_mul]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      rfl
    refine ContinuousOn.congr ?_ h_eq
    refine continuousOn_const.mul ?_
    let G : (Fin n → ℂ) → ℝ → ℂ := fun z θ =>
      deriv (circleMap 0 δ) θ *
        ((1 / circleMap 0 δ θ) ^ 1 *
          ((circleMap 0 δ θ)⁻¹ * f (z + circleMap 0 δ θ • e_i)))
    have h_cm : Continuous (circleMap (0 : ℂ) δ) := continuous_circleMap 0 δ
    have h_dcm : Continuous (deriv (circleMap (0 : ℂ) δ)) := by
      have hd : deriv (circleMap (0 : ℂ) δ) = fun θ => circleMap 0 δ θ * Complex.I := by
        ext θ; exact deriv_circleMap 0 δ θ
      rw [hd]
      exact h_cm.mul continuous_const
    have h_ne : ∀ θ : ℝ, circleMap (0 : ℂ) δ θ ≠ 0 := fun θ =>
      norm_ne_zero_iff.mp (by rw [norm_circleMap_zero, abs_of_pos hδ]; exact hδ.ne')
    have h_cm_mem : ∀ θ : ℝ, circleMap (0 : ℂ) δ θ ∈ Metric.closedBall (0 : ℂ) δ := fun θ => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hδ]
    have hG_cont_θ : ∀ z ∈ Metric.closedBall z₀ δ, Continuous (G z) := by
      intro z hz
      have h_fθ : Continuous (fun θ : ℝ => f (z + circleMap 0 δ θ • e_i)) :=
        hf_cont_3δ.comp_continuous (continuous_const.add (h_cm.smul continuous_const))
          (fun θ => h_in_3δ z hz _ (h_cm_mem θ))
      exact h_dcm.mul (((continuous_const.div h_cm h_ne).pow 1).mul ((h_cm.inv₀ h_ne).mul h_fθ))
    have h_fin_ioc : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => M / δ)
      (fun z hz => (hG_cont_θ z hz).aestronglyMeasurable)
      (fun z hz => Filter.Eventually.of_forall fun θ => ?_)
      (integrableOn_const (hs := h_fin_ioc.ne))
      (Filter.Eventually.of_forall fun θ => ?_)
    · change ‖G z θ‖ ≤ M / δ
      dsimp [G]
      rw [deriv_circleMap, norm_mul, norm_mul, norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hδ, norm_mul, norm_mul, one_div, pow_one, norm_inv,
        norm_circleMap_zero, abs_of_pos hδ]
      have hf_le : ‖f (z + circleMap 0 δ θ • e_i)‖ ≤ M := hM_bd _ (h_in_3δ z hz _ (h_cm_mem θ))
      calc δ * (δ⁻¹ * (δ⁻¹ * ‖f (z + circleMap 0 δ θ • e_i)‖))
          ≤ δ * (δ⁻¹ * (δ⁻¹ * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
            exact mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr hδ.le)
        _ = M / δ := by field_simp [hδ.ne']
    · refine continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul ?_))
      exact hf_cont_3δ.comp (continuous_id.add continuous_const).continuousOn
        (fun z hz => h_in_3δ z hz _ (h_cm_mem θ))
  have h_sum_cont : ContinuousOn
      (fun z => ∑ i : Fin n, (fderiv ℂ f z (Pi.single i 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)
      (Metric.closedBall z₀ δ) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    let p_i : (Fin n → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
    exact (((ContinuousLinearMap.id ℂ ℂ).smulRight p_i).continuous.comp_continuousOn
      (h_coord_cont i)).congr fun z _ => by ext v; simp [p_i]
  have h_fderiv_cont : ContinuousOn (fderiv ℂ f) (Metric.closedBall z₀ δ) :=
    h_sum_cont.congr fun z _ => clm_pi_eq_sum_proj (fderiv ℂ f z)
  exact (h_fderiv_cont.continuousAt (Metric.closedBall_mem_nhds z₀ hδ)).continuousWithinAt

noncomputable def tubeConv {n : ℕ} (f : (Fin n → ℂ) → ℂ) (ψ : (Fin n → ℝ) → ℝ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ t : Fin n → ℝ, f (fun i => z i - (t i : ℂ)) * (ψ t : ℂ)

lemma tube_sub_ofReal_mem {n : ℕ} {V : Set (Fin n → ℝ)} {z : Fin n → ℂ}
    (hz : z ∈ TubeDomain V) (t : Fin n → ℝ) :
    (fun i => z i - (t i : ℂ)) ∈ TubeDomain V := by
  change (fun i => (z i - (t i : ℂ)).im) ∈ V
  have him : (fun i => (z i - (t i : ℂ)).im) = fun i => (z i).im := by
    ext i; simp
  rw [him]
  exact hz

lemma differentiableOn_tubeConv {n : ℕ} {V : Set (Fin n → ℝ)} (hV_open : IsOpen V)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (TubeDomain V))
    {ψ : (Fin n → ℝ) → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : _root_.HasCompactSupport ψ) :
    DifferentiableOn ℂ (tubeConv f ψ) (TubeDomain V) := by
  have hTV_open : IsOpen (TubeDomain V) := isOpen_TubeDomain hV_open
  have hdf_cont : ContinuousOn (fderiv ℂ f) (TubeDomain V) :=
    continuousOn_fderiv_of_differentiableOn hTV_open hf
  intro z₀ hz₀
  rcases (Metric.nhds_basis_closedBall.mem_iff).mp (hTV_open.mem_nhds hz₀) with
    ⟨r₀, hr₀_pos, hr₀_sub⟩
  let δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀_pos
  have hδ_sub : Metric.closedBall z₀ δ ⊆ TubeDomain V :=
    (Metric.closedBall_subset_closedBall (half_le_self hr₀_pos.le)).trans hr₀_sub
  let K_t : Set (Fin n → ℝ) := tsupport ψ
  have hKt_comp : IsCompact K_t := hψ_supp
  have hKt_meas : MeasurableSet K_t := isClosed_tsupport ψ |>.measurableSet
  have hKt_fin : volume K_t < ⊤ := hKt_comp.measure_lt_top
  let shiftMap : (Fin n → ℂ) × (Fin n → ℝ) → (Fin n → ℂ) :=
    fun p i => p.1 i - (p.2 i : ℂ)
  have hshift_cont : Continuous shiftMap :=
    continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd))
  let K_prod := Metric.closedBall z₀ δ ×ˢ K_t
  have hKprod_comp : IsCompact K_prod := (isCompact_closedBall z₀ δ).prod hKt_comp
  have hKimg_sub : shiftMap '' K_prod ⊆ TubeDomain V := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, _⟩, rfl⟩
    exact tube_sub_ofReal_mem (hδ_sub hz) t
  rcases ((hKprod_comp.image hshift_cont).image_of_continuousOn
    (hdf_cont.mono hKimg_sub)).isBounded.exists_norm_le with ⟨M_df0, hM_df0⟩
  rcases (hKt_comp.image hψ_cont).isBounded.exists_norm_le with ⟨M_ψ0, hM_ψ0⟩
  let M_df : ℝ := max M_df0 0
  let M_ψ : ℝ := max M_ψ0 0
  let F : (Fin n → ℂ) → (Fin n → ℝ) → ℂ := fun z t => f (fun i => z i - (t i : ℂ)) * (ψ t : ℂ)
  let F' : (Fin n → ℂ) → (Fin n → ℝ) → ((Fin n → ℂ) →L[ℂ] ℂ) :=
    fun z t => (ψ t : ℂ) • fderiv ℂ f (fun i => z i - (t i : ℂ))
  let bound : (Fin n → ℝ) → ℝ := Set.indicator K_t (fun _ => M_ψ * M_df)
  have h_bound_int : Integrable bound volume :=
    (integrableOn_const (hs := hKt_fin.ne) (hC := ENNReal.coe_ne_top)).integrable_indicator hKt_meas
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ, AEStronglyMeasurable (F z) volume := by
    intro z hz
    have hz_TV : z ∈ TubeDomain V := hδ_sub (Metric.ball_subset_closedBall hz)
    have h1 : Continuous (fun t : Fin n → ℝ => f (fun i => z i - (t i : ℂ))) :=
      hf.continuousOn.comp_continuous
        (continuous_pi fun i =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
        (fun t => tube_sub_ofReal_mem hz_TV t)
    exact (h1.mul (Complex.continuous_ofReal.comp hψ_cont)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume := by
    have h1 : Continuous (fun t : Fin n → ℝ => f (fun i => z₀ i - (t i : ℂ))) :=
      hf.continuousOn.comp_continuous
        (continuous_pi fun i =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
        (fun t => tube_sub_ofReal_mem hz₀ t)
    exact (h1.mul (Complex.continuous_ofReal.comp hψ_cont)).integrable_of_hasCompactSupport
      ((hψ_supp.comp_left Complex.ofReal_zero).mul_left)
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have h1 : Continuous (fun t : Fin n → ℝ => fderiv ℂ f (fun i => z₀ i - (t i : ℂ))) :=
      hdf_cont.comp_continuous
        (continuous_pi fun i =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
        (fun t => tube_sub_ofReal_mem hz₀ t)
    exact ((Complex.continuous_ofReal.comp hψ_cont).smul h1).aestronglyMeasurable
  have h_fderiv : HasFDerivAt (tubeConv f ψ) (∫ t, F' z₀ t) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds z₀ hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hF_meas)
      hF_int
      hF'_meas
      (Filter.Eventually.of_forall fun t z hz => by
        by_cases ht : t ∈ K_t
        · change ‖F' z t‖ ≤ bound t
          simp only [F', bound, Set.indicator_of_mem ht, norm_smul, Complex.norm_real]
          have hz_cb : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
          have hψ_le : ‖ψ t‖ ≤ M_ψ := (hM_ψ0 (ψ t) ⟨t, ht, rfl⟩).trans (le_max_left _ _)
          have hdf_le : ‖fderiv ℂ f (fun i => z i - (t i : ℂ))‖ ≤ M_df :=
            (hM_df0 _ ⟨_, ⟨(z, t), ⟨hz_cb, ht⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)
          exact mul_le_mul hψ_le hdf_le (norm_nonneg _) (le_max_right _ _)
        · change ‖F' z t‖ ≤ bound t
          have hψ0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport ht
          have hF'0 : F' z t = 0 := by
            ext v
            simp [F', hψ0]
          rw [hF'0, norm_zero]
          exact Set.indicator_apply_nonneg fun _ =>
            mul_nonneg (le_max_right _ _) (le_max_right _ _))
      h_bound_int
      (Filter.Eventually.of_forall fun t z hz => by
        have hz_TV : z ∈ TubeDomain V := hδ_sub (Metric.ball_subset_closedBall hz)
        have hw_TV : (fun i => z i - (t i : ℂ)) ∈ TubeDomain V := tube_sub_ofReal_mem hz_TV t
        have hdf_w : HasFDerivAt f (fderiv ℂ f (fun i => z i - (t i : ℂ)))
            (fun i => z i - (t i : ℂ)) :=
          (hf.differentiableAt (hTV_open.mem_nhds hw_TV)).hasFDerivAt
        have h_sub_fderiv : HasFDerivAt (fun w : Fin n → ℂ => fun i => w i - (t i : ℂ))
            (ContinuousLinearMap.id ℂ (Fin n → ℂ)) z := by
          have heq : (fun w : Fin n → ℂ => fun i => w i - (t i : ℂ)) =
              fun w => w - fun i => (t i : ℂ) := by ext w i; rfl
          rw [heq]
          exact (hasFDerivAt_id z).sub_const _
        have h_comp := hdf_w.comp z h_sub_fderiv
        have h_mul := h_comp.mul_const (ψ t : ℂ)
        simpa [F, F', ContinuousLinearMap.comp_id, smul_eq_mul, mul_comm] using h_mul)
  exact h_fderiv.differentiableAt.differentiableWithinAt

noncomputable def dirDerivIter {n : ℕ} (θ' : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (m : ℕ) (u : Fin n → ℝ) : ℝ :=
  iteratedFDeriv ℝ m ψ u (fun _ : Fin m => θ')

lemma continuous_dirDerivIter {n : ℕ} (θ' : Fin n → ℝ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (m : ℕ) :
    Continuous (dirDerivIter θ' ψ m) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → ℝ) ℝ (fun _ => θ')
  exact ev.continuous.comp
    (hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))

lemma tsupport_dirDerivIter_subset {n : ℕ} (θ' : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℝ) (m : ℕ) :
    tsupport (dirDerivIter θ' ψ m) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro u hu
  by_contra h_not
  have h_ev : ψ =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h_not] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have h_ifd : iteratedFDeriv ℝ m ψ u = 0 := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h_ev m).self_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  apply hu
  dsimp [dirDerivIter]
  rw [h_ifd]
  simp

lemma hasCompactSupport_dirDerivIter {n : ℕ} (θ' : Fin n → ℝ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ_supp : _root_.HasCompactSupport ψ) (m : ℕ) :
    _root_.HasCompactSupport (dirDerivIter θ' ψ m) :=
  HasCompactSupport.of_support_subset_isCompact hψ_supp
    (subset_tsupport _ |>.trans (tsupport_dirDerivIter_subset θ' ψ m))

lemma norm_dirDerivIter_le {n : ℕ} (θ' : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (m : ℕ) (u : Fin n → ℝ) :
    ‖dirDerivIter θ' ψ m u‖ ≤ ‖iteratedFDeriv ℝ m ψ u‖ * ‖θ'‖ ^ m := by
  dsimp [dirDerivIter]
  have h := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m ψ u) (fun _ : Fin m => θ')
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

lemma hasDerivAt_tubeConv_im_ray {n : ℕ} {V : Set (Fin n → ℝ)} (hV_open : IsOpen V)
    (hV_cone : ∀ v ∈ V, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (TubeDomain V))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : _root_.HasCompactSupport ψ)
    (x θ' : Fin n → ℝ) (hθ' : θ' ∈ V) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun t : ℝ => tubeConv f (dirDerivIter θ' ψ m)
        (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I))
      (Complex.I * tubeConv f (dirDerivIter θ' ψ (m + 1))
        (fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I)) s := by
  have hTV_open : IsOpen (TubeDomain V) := isOpen_TubeDomain hV_open
  let G_m := tubeConv f (dirDerivIter θ' ψ m)
  have hGm_diff : DifferentiableOn ℂ G_m (TubeDomain V) :=
    differentiableOn_tubeConv hV_open hf (continuous_dirDerivIter θ' hψ m)
      (hasCompactSupport_dirDerivIter θ' hψ_supp m)
  let z_s : Fin n → ℂ := fun i => (x i : ℂ) + ((s * θ' i : ℝ) : ℂ) * Complex.I
  have hzs_mem : z_s ∈ TubeDomain V := by
    change (fun i => (z_s i).im) ∈ V
    have him : (fun i => (z_s i).im) = fun i => s * θ' i := by
      ext i; simp [z_s]
    rw [him]
    exact hV_cone θ' hθ' s hs
  have hdf_zs : HasFDerivAt G_m (fderiv ℂ G_m z_s) z_s :=
    (hGm_diff.differentiableAt (hTV_open.mem_nhds hzs_mem)).hasFDerivAt
  let θ_c : Fin n → ℂ := fun i => (θ' i : ℂ)
  have hd_im_line : HasDerivAt
      (fun t : ℝ => fun i : Fin n => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I)
      (Complex.I • θ_c) s := by
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun t : ℝ => ((t * θ' i : ℝ) : ℂ)) (θ' i : ℂ) s := by
      have hr : HasDerivAt (fun t : ℝ => t * θ' i) (1 * θ' i) s :=
        (hasDerivAt_id s).mul_const (θ' i)
      rw [one_mul] at hr
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
    have h2 := (h1.mul_const Complex.I).const_add (x i : ℂ)
    simpa [θ_c, mul_comm Complex.I] using h2
  have hd_im : HasDerivAt
      (fun t : ℝ => G_m (fun i => (x i : ℂ) + ((t * θ' i : ℝ) : ℂ) * Complex.I))
      (Complex.I * fderiv ℂ G_m z_s θ_c) s := by
    have hc := (hdf_zs.restrictScalars ℝ).comp_hasDerivAt s hd_im_line
    rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hc
  let γ_re : ℝ → (Fin n → ℂ) := fun r i => z_s i + ((r * θ' i : ℝ) : ℂ)
  have hd_re_line : HasDerivAt γ_re θ_c 0 := by
    rw [hasDerivAt_pi]
    intro i
    have hr : HasDerivAt (fun r : ℝ => r * θ' i) (1 * θ' i) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (θ' i)
    rw [one_mul] at hr
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_add (z_s i)
    simpa [γ_re, θ_c] using hc
  have hγ0 : γ_re 0 = z_s := by ext i; simp [γ_re]
  have hd_re1 : HasDerivAt (fun r : ℝ => G_m (γ_re r)) (fderiv ℂ G_m z_s θ_c) 0 := by
    have hdf0 : HasFDerivAt G_m (fderiv ℂ G_m z_s) (γ_re 0) := hγ0.symm ▸ hdf_zs
    exact (hdf0.restrictScalars ℝ).comp_hasDerivAt 0 hd_re_line
  have h_shift_eq : ∀ r : ℝ, G_m (γ_re r) =
      ∫ u : Fin n → ℝ, f (fun i => z_s i - (u i : ℂ)) *
        (dirDerivIter θ' ψ m (u + r • θ') : ℂ) := by
    intro r
    dsimp [G_m, tubeConv]
    have h_congr : (fun t : Fin n → ℝ => f (fun i => γ_re r i - (t i : ℂ)) *
        (dirDerivIter θ' ψ m t : ℂ)) =
        fun t => f (fun i => z_s i - ((t - r • θ') i : ℂ)) *
          (dirDerivIter θ' ψ m ((t - r • θ') + r • θ') : ℂ) := by
      ext t
      rw [sub_add_cancel]
      congr 2
      ext i
      simp [γ_re]
      ring
    rw [h_congr]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun u => f (fun i => z_s i - (u i : ℂ)) * (dirDerivIter θ' ψ m (u + r • θ') : ℂ)) (r • θ')
  rcases hψ_supp.isBounded.subset_closedBall (0 : Fin n → ℝ) with ⟨R_ψ, hR_ψ⟩
  let R_u : ℝ := max R_ψ 0 + ‖θ'‖ + 1
  have hRu_pos : 0 < R_u := by dsimp [R_u]; positivity
  let K_u : Set (Fin n → ℝ) := Metric.closedBall 0 R_u
  have hKu_meas : MeasurableSet K_u := Metric.isClosed_closedBall.measurableSet
  have hKu_fin : volume K_u < ⊤ := measure_closedBall_lt_top
  have h_supp_u : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, ∀ u : Fin n → ℝ,
      u ∉ K_u → u + r • θ' ∉ tsupport ψ := by
    intro r hr u hu h_mem
    apply hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h_ur : ‖u + r • θ'‖ ≤ max R_ψ 0 := by
      have h1 : ‖u + r • θ'‖ ≤ R_ψ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_ψ h_mem
      exact h1.trans (le_max_left _ _)
    have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
    calc ‖u‖ = ‖(u + r • θ') - r • θ'‖ := by abel_nf
      _ ≤ ‖u + r • θ'‖ + ‖r • θ'‖ := norm_sub_le _ _
      _ = ‖u + r • θ'‖ + |r| * ‖θ'‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ max R_ψ 0 + 1 * ‖θ'‖ := by nlinarith [norm_nonneg θ']
      _ ≤ R_u := by dsimp [R_u]; linarith
  have hf_u_cont : Continuous (fun u : Fin n → ℝ => f (fun i => z_s i - (u i : ℂ))) :=
    hf.continuousOn.comp_continuous
      (continuous_pi fun i =>
        continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i)))
      (fun u => tube_sub_ofReal_mem hzs_mem u)
  rcases ((isCompact_closedBall (0 : Fin n → ℝ) R_u).image hf_u_cont).isBounded.exists_norm_le with
    ⟨M_fu0, hM_fu0⟩
  let M_fu : ℝ := max M_fu0 0
  let d_norm : ℝ × (Fin n → ℝ) → ℝ := fun p => ‖dirDerivIter θ' ψ (m + 1) (p.2 + p.1 • θ')‖
  have hd_cont : Continuous d_norm :=
    continuous_norm.comp ((continuous_dirDerivIter θ' hψ (m + 1)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const)))
  rcases ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Fin n → ℝ) R_u) |>.image hd_cont).isBounded.exists_norm_le with
    ⟨M_d0, hM_d0⟩
  let M_d : ℝ := max M_d0 0
  let H : ℝ → (Fin n → ℝ) → ℂ := fun r u =>
    f (fun i => z_s i - (u i : ℂ)) * (dirDerivIter θ' ψ m (u + r • θ') : ℂ)
  let H' : ℝ → (Fin n → ℝ) → ℂ := fun r u =>
    f (fun i => z_s i - (u i : ℂ)) * (dirDerivIter θ' ψ (m + 1) (u + r • θ') : ℂ)
  let bound_u : (Fin n → ℝ) → ℝ := Set.indicator K_u (fun _ => M_fu * M_d)
  have hbu_int : Integrable bound_u volume :=
    (integrableOn_const (hs := hKu_fin.ne) (hC := ENNReal.coe_ne_top)).integrable_indicator hKu_meas
  have hH_meas : ∀ j (r : ℝ), AEStronglyMeasurable
      (fun u => f (fun i => z_s i - (u i : ℂ)) * (dirDerivIter θ' ψ j (u + r • θ') : ℂ)) volume :=
    fun j r => (hf_u_cont.mul (Complex.continuous_ofReal.comp
      ((continuous_dirDerivIter θ' hψ j).comp
        (continuous_id.add continuous_const)))).aestronglyMeasurable
  have hH0_int : Integrable (H 0) volume := by
    have h_eq : H 0 = fun u => f (fun i => z_s i - (u i : ℂ)) * (dirDerivIter θ' ψ m u : ℂ) := by
      ext u; simp [H]
    rw [h_eq]
    exact (hf_u_cont.mul (Complex.continuous_ofReal.comp (continuous_dirDerivIter θ' hψ m))
      ).integrable_of_hasCompactSupport
      (((hasCompactSupport_dirDerivIter θ' hψ_supp m).comp_left Complex.ofReal_zero).mul_left)
  have hd_re2_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := H') (bound := bound_u) (s := Set.Ioo (-1 : ℝ) 1)
    (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1))
    (Filter.Eventually.of_forall fun r => hH_meas m r)
    hH0_int
    (hH_meas (m + 1) 0)
    (Filter.Eventually.of_forall fun u r hr => by
      by_cases hu : u ∈ K_u
      · change ‖H' r u‖ ≤ bound_u u
        simp only [H', bound_u, Set.indicator_of_mem hu, norm_mul, Complex.norm_real]
        have hr_cc : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
        have h1 : ‖f (fun i => z_s i - (u i : ℂ))‖ ≤ M_fu :=
          (hM_fu0 _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
        have h2 : ‖dirDerivIter θ' ψ (m + 1) (u + r • θ')‖ ≤ M_d :=
          (le_abs_self _).trans ((hM_d0 _ ⟨(r, u), ⟨hr_cc, hu⟩, rfl⟩).trans (le_max_left _ _))
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      · change ‖H' r u‖ ≤ bound_u u
        have h_not : u + r • θ' ∉ tsupport (dirDerivIter θ' ψ (m + 1)) := fun hm =>
          h_supp_u r hr u hu (tsupport_dirDerivIter_subset θ' ψ (m + 1) hm)
        have hd0 : dirDerivIter θ' ψ (m + 1) (u + r • θ') = 0 :=
          image_eq_zero_of_notMem_tsupport h_not
        simp [H', bound_u, hu, hd0])
    hbu_int
    (Filter.Eventually.of_forall fun u r _ => by
      have hd_sh := QFT.hasDerivAt_iteratedFDeriv_shift hψ u (-θ') m r
      have h_fn : (fun t : ℝ => iteratedFDeriv ℝ m ψ (u - t • -θ') (fun _ => - -θ')) =
          fun t => dirDerivIter θ' ψ m (u + t • θ') := by
        ext t
        simp [dirDerivIter, sub_neg_eq_add]
      have h_val : iteratedFDeriv ℝ (m + 1) ψ (u - r • -θ') (fun _ => - -θ') =
          dirDerivIter θ' ψ (m + 1) (u + r • θ') := by
        simp [dirDerivIter, sub_neg_eq_add]
      rw [h_fn, h_val] at hd_sh
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd_sh).const_mul
        (f (fun i => z_s i - (u i : ℂ))))).2
  have h_H'_zero : (∫ u, H' 0 u) = tubeConv f (dirDerivIter θ' ψ (m + 1)) z_s := by
    simp [H', tubeConv]
  rw [h_H'_zero] at hd_re2_raw
  have h_eq_fn : (fun r : ℝ => G_m (γ_re r)) = fun r => ∫ u, H r u := by
    ext r; exact h_shift_eq r
  rw [h_eq_fn] at hd_re1
  have h_eq_deriv : fderiv ℂ G_m z_s θ_c = tubeConv f (dirDerivIter θ' ψ (m + 1)) z_s :=
    hd_re1.unique hd_re2_raw
  rwa [h_eq_deriv] at hd_im

noncomputable def bumpOfPos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Fin n → ℝ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩


end TemperedEOW

end Distribution
