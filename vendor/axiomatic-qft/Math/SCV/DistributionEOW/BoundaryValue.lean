import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery
import Math.SCV.DistributionEOW.EpsteinLocal

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff
namespace Distribution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
variable (Ω : Opens E)
variable {n : ℕ} (V_plus : Set (Fin n → ℝ)) (Ω_n : Opens (Fin n → ℝ))
open Finset

section BoundaryValueAPI

lemma EqualOn.refl {Ω_n : Opens (Fin n → ℝ)} (T : 𝓓'(Ω_n, ℂ))
    (U : Opens (Fin n → ℝ)) (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n) :
    EqualOn Ω_n T T U hU :=
  fun _ _ => rfl

lemma EqualOn.symm {Ω_n : Opens (Fin n → ℝ)} {T₁ T₂ : 𝓓'(Ω_n, ℂ)}
    {U : Opens (Fin n → ℝ)} {hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n}
    (h : EqualOn Ω_n T₁ T₂ U hU) :
    EqualOn Ω_n T₂ T₁ U hU :=
  fun φ hφ => (h φ hφ).symm

lemma EqualOn.trans {Ω_n : Opens (Fin n → ℝ)} {T₁ T₂ T₃ : 𝓓'(Ω_n, ℂ)}
    {U : Opens (Fin n → ℝ)} {hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n}
    (h₁₂ : EqualOn Ω_n T₁ T₂ U hU) (h₂₃ : EqualOn Ω_n T₂ T₃ U hU) :
    EqualOn Ω_n T₁ T₃ U hU :=
  fun φ hφ => (h₁₂ φ hφ).trans (h₂₃ φ hφ)

lemma EqualOn.mono {Ω_n : Opens (Fin n → ℝ)} {T₁ T₂ : 𝓓'(Ω_n, ℂ)}
    {U₁ U₂ : Opens (Fin n → ℝ)}
    {hU₁ : (U₁ : Set (Fin n → ℝ)) ⊆ Ω_n} {hU₂ : (U₂ : Set (Fin n → ℝ)) ⊆ Ω_n}
    (hsub : (U₁ : Set (Fin n → ℝ)) ⊆ (U₂ : Set (Fin n → ℝ)))
    (h : EqualOn Ω_n T₁ T₂ U₂ hU₂) :
    EqualOn Ω_n T₁ T₂ U₁ hU₁ :=
  fun φ hφ => h φ (hφ.trans hsub)

lemma equalOn_iff_vanishesOn_sub {Ω_n : Opens (Fin n → ℝ)}
    (T₁ T₂ : 𝓓'(Ω_n, ℂ)) (U : Opens (Fin n → ℝ)) (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n) :
    EqualOn Ω_n T₁ T₂ U hU ↔ VanishesOn Ω_n (T₁ - T₂) U hU := by
  constructor
  · intro h φ hφ
    change T₁ φ - T₂ φ = 0
    exact sub_eq_zero.mpr (h φ hφ)
  · intro h φ hφ
    have h0 : T₁ φ - T₂ φ = 0 := h φ hφ
    exact sub_eq_zero.mp h0

lemma integrable_boundaryIntegrand_of_continuousOn
    {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)} {f : (Fin n → ℂ) → ℂ}
    (hf : ContinuousOn f (TubeDomain V)) (φ : 𝓓(Ω_n, ℝ))
    {y : Fin n → ℝ} (hy : y ∈ V) :
    Integrable
      (fun x : Fin n → ℝ => f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ))
      volume := by
  let emb : (Fin n → ℝ) → (Fin n → ℂ) := fun x i => (x i : ℂ) + (y i : ℂ) * Complex.I
  have hemb_cont : Continuous emb := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
  have hemb_mem : ∀ x : Fin n → ℝ, emb x ∈ TubeDomain V := by
    intro x
    change (fun i => (emb x i).im) ∈ V
    have him : (fun i => (emb x i).im) = y := by
      ext i
      simp [emb]
    rw [him]
    exact hy
  have hf_cont : Continuous (fun x => f (emb x)) :=
    hf.comp_continuous hemb_cont hemb_mem
  have hφ_cont : Continuous (fun x : Fin n → ℝ => (φ x : ℂ)) :=
    Complex.continuous_ofReal.comp φ.contDiff'.continuous
  have hφ_supp : _root_.HasCompactSupport (fun x : Fin n → ℝ => (φ x : ℂ)) :=
    φ.hasCompactSupport'.comp_left Complex.ofReal_zero
  exact (hf_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left

lemma HasBoundaryValue.zero (Ω_n : Opens (Fin n → ℝ)) (V : Set (Fin n → ℝ)) :
    HasBoundaryValue Ω_n 0 V 0 := by
  intro φ
  have h_eq : boundaryIntegral Ω_n 0 φ = fun _ => 0 := by
    ext y
    simp [boundaryIntegral]
  rw [h_eq]
  exact tendsto_const_nhds

lemma HasBoundaryValue.neg {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℂ) → ℂ} {T : 𝓓'(Ω_n, ℂ)}
    (h : HasBoundaryValue Ω_n f V T) :
    HasBoundaryValue Ω_n (-f) V (-T) := by
  intro φ
  have h_eq : boundaryIntegral Ω_n (-f) φ = fun y => -boundaryIntegral Ω_n f φ y := by
    ext y
    dsimp [boundaryIntegral]
    simp_rw [neg_mul]
    exact integral_neg _
  rw [h_eq]
  exact (h φ).neg

noncomputable def smulComplex (Ω : Opens E) (c : ℂ) (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  Distribution.mapCLM (ContinuousLinearMap.mul ℝ ℂ c) T

omit [FiniteDimensional ℝ E] in
@[simp]
lemma smulComplex_apply (Ω : Opens E) (c : ℂ) (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℝ)) :
    smulComplex Ω c T φ = c * T φ :=
  rfl

lemma HasBoundaryValue.const_mul {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)}
    {f : (Fin n → ℂ) → ℂ} {T : 𝓓'(Ω_n, ℂ)} (c : ℂ)
    (h : HasBoundaryValue Ω_n f V T) :
    HasBoundaryValue Ω_n (fun z => c * f z) V (smulComplex Ω_n c T) := by
  intro φ
  have h_eq : boundaryIntegral Ω_n (fun z => c * f z) φ =
      fun y => c * boundaryIntegral Ω_n f φ y := by
    ext y
    dsimp [boundaryIntegral]
    simp_rw [mul_assoc]
    exact integral_const_mul c _
  rw [h_eq]
  exact (h φ).const_mul c

lemma HasBoundaryValue.add {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)}
    {f₁ f₂ : (Fin n → ℂ) → ℂ} {T₁ T₂ : 𝓓'(Ω_n, ℂ)}
    (hf₁ : ContinuousOn f₁ (TubeDomain V)) (hf₂ : ContinuousOn f₂ (TubeDomain V))
    (h₁ : HasBoundaryValue Ω_n f₁ V T₁) (h₂ : HasBoundaryValue Ω_n f₂ V T₂) :
    HasBoundaryValue Ω_n (f₁ + f₂) V (T₁ + T₂) := by
  intro φ
  have h_ev : boundaryIntegral Ω_n (f₁ + f₂) φ =ᶠ[nhdsWithin 0 V]
      fun y => boundaryIntegral Ω_n f₁ φ y + boundaryIntegral Ω_n f₂ φ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    dsimp [boundaryIntegral]
    simp_rw [add_mul]
    exact integral_add
      (integrable_boundaryIntegrand_of_continuousOn hf₁ φ hy)
      (integrable_boundaryIntegrand_of_continuousOn hf₂ φ hy)
  exact ((h₁ φ).add (h₂ φ)).congr' h_ev.symm

lemma HasBoundaryValue.sub {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)}
    {f₁ f₂ : (Fin n → ℂ) → ℂ} {T₁ T₂ : 𝓓'(Ω_n, ℂ)}
    (hf₁ : ContinuousOn f₁ (TubeDomain V)) (hf₂ : ContinuousOn f₂ (TubeDomain V))
    (h₁ : HasBoundaryValue Ω_n f₁ V T₁) (h₂ : HasBoundaryValue Ω_n f₂ V T₂) :
    HasBoundaryValue Ω_n (f₁ - f₂) V (T₁ - T₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add hf₁ hf₂.neg h₂.neg

lemma HasBoundaryValue.unique {Ω_n : Opens (Fin n → ℝ)} {V : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ closure V)
    {f : (Fin n → ℂ) → ℂ} {T₁ T₂ : 𝓓'(Ω_n, ℂ)}
    (h₁ : HasBoundaryValue Ω_n f V T₁) (h₂ : HasBoundaryValue Ω_n f V T₂) :
    T₁ = T₂ := by
  have : (nhdsWithin (0 : Fin n → ℝ) V).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0
  ext φ
  exact tendsto_nhds_unique (h₁ φ) (h₂ φ)

lemma closure_neg_zero_mem {V : Set (Fin n → ℝ)} (h0 : (0 : Fin n → ℝ) ∈ closure V) :
    (0 : Fin n → ℝ) ∈ closure ((fun y : Fin n → ℝ => -y) '' V) := by
  rw [Metric.mem_closure_iff] at h0 ⊢
  intro ε hε
  obtain ⟨u, hu, hdist⟩ := h0 ε hε
  refine ⟨-u, ⟨u, hu, rfl⟩, ?_⟩
  simpa [dist_eq_norm] using hdist

noncomputable def restrictDistribution {Ω₁ Ω₂ : Opens E} (_h : (Ω₁ : Set E) ⊆ (Ω₂ : Set E))
    (T : 𝓓'(Ω₂, ℂ)) : 𝓓'(Ω₁, ℂ) where
  toFun φ := T (TestFunction.monoCLM ℝ φ)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by simp
  cont := T.cont.comp (TestFunction.monoCLM ℝ).cont

omit [FiniteDimensional ℝ E] in
@[simp]
lemma restrictDistribution_apply {Ω₁ Ω₂ : Opens E} (h : (Ω₁ : Set E) ⊆ (Ω₂ : Set E))
    (T : 𝓓'(Ω₂, ℂ)) (φ : 𝓓(Ω₁, ℝ)) :
    restrictDistribution h T φ = T (TestFunction.monoCLM ℝ φ) :=
  rfl

lemma HasBoundaryValue.restrict {Ω₁ Ω₂ : Opens (Fin n → ℝ)}
    (h : (Ω₁ : Set (Fin n → ℝ)) ⊆ (Ω₂ : Set (Fin n → ℝ)))
    {V : Set (Fin n → ℝ)} {f : (Fin n → ℂ) → ℂ} {T : 𝓓'(Ω₂, ℂ)}
    (hT : HasBoundaryValue Ω₂ f V T) :
    HasBoundaryValue Ω₁ f V (restrictDistribution h T) := by
  intro φ
  have h_ord : Ω₁ ≤ Ω₂ := h
  have h_coe : ∀ x, (TestFunction.monoCLM ℝ φ : 𝓓(Ω₂, ℝ)) x = φ x := by
    intro x
    simp [h_ord]
  have h_eq : boundaryIntegral Ω₁ f φ = boundaryIntegral Ω₂ f (TestFunction.monoCLM ℝ φ) := by
    ext y
    dsimp [boundaryIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [h_coe x]
  rw [h_eq, restrictDistribution_apply]
  exact hT (TestFunction.monoCLM ℝ φ)

def realWindow (S : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  { z : Fin n → ℂ | (fun i => (z i).re) ∈ S ∧ (fun i => (z i).im) = 0 }

noncomputable def ofLocallyIntegrableOn (Ω : Opens (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℂ) : 𝓓'(Ω, ℂ) where
  toFun φ := TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g φ
  map_add' := map_add _
  map_smul' := map_smul _
  cont := (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g).cont

lemma ofLocallyIntegrableOn_apply {Ω : Opens (Fin n → ℝ)} {g : (Fin n → ℝ) → ℂ}
    (hg : LocallyIntegrableOn g Ω volume) (φ : 𝓓(Ω, ℝ)) :
    ofLocallyIntegrableOn Ω g φ = ∫ x, g x * (φ x : ℂ) := by
  change TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g φ = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (φ x : ℝ) • g x = g x * (φ x : ℂ)
  rw [Complex.real_smul, mul_comm]

lemma compact_wedge_uniform_bound
    {Ω_n : Opens (Fin n → ℝ)} {V_plus : Set (Fin n → ℝ)}
    {f : (Fin n → ℂ) → ℂ}
    (hf : ContinuousOn f (TubeDomain V_plus ∪ realWindow (Ω_n : Set (Fin n → ℝ))))
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ (Ω_n : Set (Fin n → ℝ))) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ y ∈ V_plus, ‖y‖ < δ → ∀ x ∈ K,
      ‖f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I)‖ ≤ M := by
  classical
  let S := TubeDomain V_plus ∪ realWindow (Ω_n : Set (Fin n → ℝ))
  by_cases hK_ne : K.Nonempty
  · have h_pt : ∀ x ∈ K, ∃ δ > 0, ∀ z ∈ S,
        dist z (fun i => (x i : ℂ)) < 2 * δ → ‖f z‖ ≤ ‖f (fun i => (x i : ℂ))‖ + 1 := by
      intro x hx
      have hxS : (fun i => (x i : ℂ)) ∈ S := by
        right
        refine ⟨?_, ?_⟩
        · simpa using hK_sub hx
        · ext i; simp
      have h_cont_at := Metric.continuousWithinAt_iff.mp (hf (fun i => (x i : ℂ)) hxS) 1 zero_lt_one
      rcases h_cont_at with ⟨r, hr_pos, hr⟩
      refine ⟨r / 2, half_pos hr_pos, ?_⟩
      intro z hzS hz_dist
      have hz_r : dist z (fun i => (x i : ℂ)) < r := by linarith
      have h_d := hr hzS hz_r
      rw [dist_eq_norm] at h_d
      have h_tri := norm_sub_norm_le (f z) (f (fun i => (x i : ℂ)))
      linarith
    let δ : (Fin n → ℝ) → ℝ := fun x => if hx : x ∈ K then Classical.choose (h_pt x hx) else 1
    have hδ_pos : ∀ x ∈ K, 0 < δ x := by
      intro x hx
      simpa [δ, hx] using (Classical.choose_spec (h_pt x hx)).1
    have hδ_bound : ∀ x (hx : x ∈ K), ∀ z ∈ S,
        dist z (fun i => (x i : ℂ)) < 2 * δ x → ‖f z‖ ≤ ‖f (fun i => (x i : ℂ))‖ + 1 := by
      intro x hx
      simpa [δ, hx] using (Classical.choose_spec (h_pt x hx)).2
    obtain ⟨t, ht_sub, ht_cover⟩ := hK_comp.elim_nhds_subcover
      (fun p => Metric.ball p (δ p))
      (fun p hp => Metric.ball_mem_nhds p (hδ_pos p hp))
    have ht_ne : t.Nonempty := by
      rcases hK_ne with ⟨x₀, hx₀⟩
      have hx₀_mem := ht_cover hx₀
      rw [mem_iUnion₂] at hx₀_mem
      rcases hx₀_mem with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let δ₀ : ℝ := t.inf' ht_ne δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff ht_ne).mpr (fun p hp => hδ_pos p (ht_sub p hp))
    let M₀ : ℝ := t.sup' ht_ne (fun p => ‖f (fun i => (p i : ℂ))‖ + 1)
    have hM₀_nonneg : 0 ≤ M₀ := by
      rcases ht_ne with ⟨p₀, hp₀⟩
      have h0 : 0 ≤ ‖f (fun i => (p₀ i : ℂ))‖ + 1 := by positivity
      exact h0.trans (Finset.le_sup' (fun p : Fin n → ℝ => ‖f (fun i => (p i : ℂ))‖ + 1) hp₀)
    refine ⟨δ₀, hδ₀_pos, M₀, hM₀_nonneg, ?_⟩
    intro y hy hynorm x hx
    have hx_cov := ht_cover hx
    rw [mem_iUnion₂] at hx_cov
    rcases hx_cov with ⟨p, hp_t, hx_ball⟩
    let z : Fin n → ℂ := fun i => (x i : ℂ) + (y i : ℂ) * Complex.I
    have hzS : z ∈ S := by
      left
      change (fun i => (z i).im) ∈ V_plus
      have him : (fun i => (z i).im) = y := by ext i; simp [z]
      rw [him]
      exact hy
    have hz_dist : dist z (fun i => (p i : ℂ)) < 2 * δ p := by
      rw [dist_eq_norm]
      have h_le := norm_real_add_I_sub_le x p y
      have hxp : ‖x - p‖ < δ p := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx_ball
      have hy_le : δ₀ ≤ δ p := Finset.inf'_le δ hp_t
      linarith
    have h_le_p := hδ_bound p (ht_sub p hp_t) z hzS hz_dist
    exact h_le_p.trans (Finset.le_sup' (fun q : Fin n → ℝ => ‖f (fun i => (q i : ℂ))‖ + 1) hp_t)
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, zero_lt_one, 0, le_rfl, ?_⟩
    intro _ _ _ x hx
    rw [hK_ne] at hx
    exact False.elim hx

lemma hasBoundaryValue_of_continuousOn
    (Ω_n : Opens (Fin n → ℝ)) (V_plus : Set (Fin n → ℝ))
    (f : (Fin n → ℂ) → ℂ)
    (hf : ContinuousOn f (TubeDomain V_plus ∪ realWindow (Ω_n : Set (Fin n → ℝ)))) :
    HasBoundaryValue Ω_n f V_plus
      (ofLocallyIntegrableOn Ω_n (fun x => f (fun i => (x i : ℂ)))) := by
  let f₀ : (Fin n → ℝ) → ℂ := fun x => f (fun i => (x i : ℂ))
  have hf₀_cont : ContinuousOn f₀ Ω_n := by
    have hemb : Continuous (fun x : Fin n → ℝ => fun i => (x i : ℂ)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    refine hf.comp hemb.continuousOn ?_
    intro x hx
    right
    exact ⟨by simpa using hx, by ext i; simp⟩
  have hf₀_loc : LocallyIntegrableOn f₀ Ω_n volume :=
    hf₀_cont.locallyIntegrableOn Ω_n.isOpen.measurableSet
  have hf_tube : ContinuousOn f (TubeDomain V_plus) :=
    hf.mono (subset_union_left.trans le_rfl)
  intro φ
  rw [ofLocallyIntegrableOn_apply hf₀_loc φ]
  obtain ⟨δ, hδ_pos, M, hM_nonneg, hM_bound⟩ :=
    compact_wedge_uniform_bound hf φ.hasCompactSupport' φ.tsupport_subset'
  let bound : (Fin n → ℝ) → ℝ := fun x => M * ‖φ x‖
  have h_bound_cont : Continuous bound :=
    continuous_const.mul φ.contDiff'.continuous.norm
  have h_bound_supp : _root_.HasCompactSupport bound :=
    (φ.hasCompactSupport'.norm).mul_left
  have h_bound_int : Integrable bound volume :=
    h_bound_cont.integrable_of_hasCompactSupport h_bound_supp
  have h_ev_mem : ∀ᶠ y in nhdsWithin (0 : Fin n → ℝ) V_plus, y ∈ V_plus ∧ ‖y‖ < δ := by
    have h1 : V_plus ∈ nhdsWithin (0 : Fin n → ℝ) V_plus := self_mem_nhdsWithin
    have h2 : Metric.ball (0 : Fin n → ℝ) δ ∈ nhdsWithin (0 : Fin n → ℝ) V_plus :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, by simpa [dist_eq_norm] using Metric.mem_ball.mp hy2⟩
  refine tendsto_boundaryIntegral_of_dominated V_plus Ω_n f f₀ φ bound h_bound_int ?_ ?_ ?_
  · filter_upwards [h_ev_mem] with y hy
    exact (integrable_boundaryIntegrand_of_continuousOn hf_tube φ hy.1).aestronglyMeasurable
  · filter_upwards [h_ev_mem] with y hy
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport (fun z => φ z)
    · calc
        ‖f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ)‖
            = ‖f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I)‖ * ‖(φ x : ℂ)‖ := norm_mul _ _
        _ = ‖f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I)‖ * ‖φ x‖ := by
            rw [Complex.norm_real]
        _ ≤ M * ‖φ x‖ :=
            mul_le_mul_of_nonneg_right (hM_bound y hy.1 hy.2 x hx) (norm_nonneg _)
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [bound, hφ0]
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport (fun z => φ z)
    · have hxΩ : x ∈ (Ω_n : Set (Fin n → ℝ)) := φ.tsupport_subset' hx
      let S := TubeDomain V_plus ∪ realWindow (Ω_n : Set (Fin n → ℝ))
      have hxS : (fun i => (x i : ℂ)) ∈ S := by
        right
        exact ⟨by simpa using hxΩ, by ext i; simp⟩
      let emb_x : (Fin n → ℝ) → (Fin n → ℂ) := fun y i => (x i : ℂ) + (y i : ℂ) * Complex.I
      have hemb_cont : Continuous emb_x := by
        apply continuous_pi
        intro i
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)
      have hemb_0 : emb_x 0 = (fun i => (x i : ℂ)) := by ext i; simp [emb_x]
      have hemb_maps : MapsTo emb_x V_plus S := by
        intro y hy
        left
        change (fun i => (emb_x y i).im) ∈ V_plus
        have him : (fun i => (emb_x y i).im) = y := by ext i; simp [emb_x]
        rw [him]
        exact hy
      have h_lim_f : Filter.Tendsto (fun y => f (emb_x y))
          (nhdsWithin 0 V_plus) (nhds (f₀ x)) := by
        have h_cwa : ContinuousWithinAt f S (emb_x 0) := by
          rw [hemb_0]
          exact hf (fun i => (x i : ℂ)) hxS
        have h_comp := h_cwa.tendsto.comp
          (hemb_cont.continuousWithinAt.tendsto_nhdsWithin hemb_maps)
        rw [hemb_0] at h_comp
        exact h_comp
      exact h_lim_f.mul_const (φ x : ℂ)
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h_zero : (fun y : Fin n → ℝ =>
          f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ)) = fun _ => 0 := by
        ext y
        simp [hφ0]
      rw [h_zero, hφ0, Complex.ofReal_zero, mul_zero]
      exact tendsto_const_nhds

lemma eqOn_zero_of_integral_testFunction_eq_zero
    {Ω_n : Opens (Fin n → ℝ)} {U : Opens (Fin n → ℝ)}
    (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {g : (Fin n → ℝ) → ℂ} (hg_cont : ContinuousOn g U)
    (h_int : ∀ φ : 𝓓(Ω_n, ℝ), tsupport (fun x => φ x) ⊆ U → ∫ x, g x * (φ x : ℂ) = 0) :
    EqOn g 0 U := by
  have hg_loc : LocallyIntegrableOn g U volume :=
    hg_cont.locallyIntegrableOn U.isOpen.measurableSet
  have h_ae : ∀ᵐ x ∂volume, x ∈ (U : Set (Fin n → ℝ)) → g x = 0 := by
    refine U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc ?_
    intro ψ hψ_diff hψ_comp hψ_supp
    let φ : 𝓓(Ω_n, ℝ) := ⟨ψ, hψ_diff, hψ_comp, hψ_supp.trans hU⟩
    have h_eq : (∫ x, ψ x • g x) = ∫ x, g x * (φ x : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change ψ x • g x = g x * (ψ x : ℂ)
      rw [Complex.real_smul, mul_comm]
    rw [h_eq]
    exact h_int φ hψ_supp
  intro x₀ hx₀
  by_contra hne
  have hg_at : ContinuousAt g x₀ := hg_cont.continuousAt (U.isOpen.mem_nhds hx₀)
  have hpos : 0 < ‖g x₀‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  have h_nhds : {x | dist (g x) (g x₀) < ‖g x₀‖ / 2} ∩ (U : Set (Fin n → ℝ)) ∈ nhds x₀ :=
    Filter.inter_mem (Metric.continuousAt_iff'.mp hg_at _ hpos) (U.isOpen.mem_nhds hx₀)
  rcases Metric.mem_nhds_iff.mp h_nhds with ⟨r, hr_pos, hr_sub⟩
  have h_null : volume (Metric.ball x₀ r) = 0 := by
    refine measure_mono_null (fun x hx => ?_) ((ae_iff).mp h_ae)
    rcases hr_sub hx with ⟨hx_dist, hx_U⟩
    change dist (g x) (g x₀) < ‖g x₀‖ / 2 at hx_dist
    intro h_imp
    have hgx0 : g x = 0 := h_imp hx_U
    rw [hgx0, dist_zero_left] at hx_dist
    linarith
  have h_ne_zero : volume (Metric.ball x₀ r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr_pos)
  exact h_ne_zero h_null

lemma integrable_mul_testFunction_of_continuousOn
    {Ω_n : Opens (Fin n → ℝ)} {U : Opens (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℂ} (hg_cont : ContinuousOn g U)
    (φ : 𝓓(Ω_n, ℝ)) (hφ : tsupport (fun x => φ x) ⊆ U) :
    Integrable (fun x : Fin n → ℝ => g x * (φ x : ℂ)) volume := by
  have hφ_cont : Continuous (fun x : Fin n → ℝ => (φ x : ℂ)) :=
    Complex.continuous_ofReal.comp φ.contDiff'.continuous
  have h_prod_cont : Continuous (fun x : Fin n → ℝ => g x * (φ x : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ (U : Set (Fin n → ℝ))
    · exact (hg_cont.continuousAt (U.isOpen.mem_nhds hxU)).mul hφ_cont.continuousAt
    · have hx_not : x ∉ tsupport (fun z => φ z) := fun hx_supp => hxU (hφ hx_supp)
      have h_compl_open : IsOpen ((tsupport (fun z => φ z))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl
      have h_ev : (fun y : Fin n → ℝ => g y * (φ y : ℂ)) =ᶠ[nhds x] 0 := by
        filter_upwards [h_compl_open.mem_nhds hx_not] with y hy
        have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hφy]
      exact continuousAt_const.congr h_ev.symm
  have hφ_supp : _root_.HasCompactSupport (fun x : Fin n → ℝ => (φ x : ℂ)) :=
    φ.hasCompactSupport'.comp_left Complex.ofReal_zero
  exact h_prod_cont.integrable_of_hasCompactSupport hφ_supp.mul_left

lemma eqOn_of_equalOn_continuousOn
    {Ω_n : Opens (Fin n → ℝ)} {U : Opens (Fin n → ℝ)}
    (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {g₁ g₂ : (Fin n → ℝ) → ℂ}
    (hg₁_loc : LocallyIntegrableOn g₁ Ω_n volume)
    (hg₂_loc : LocallyIntegrableOn g₂ Ω_n volume)
    (hg₁_cont : ContinuousOn g₁ U) (hg₂_cont : ContinuousOn g₂ U)
    (h_eq : EqualOn Ω_n (ofLocallyIntegrableOn Ω_n g₁) (ofLocallyIntegrableOn Ω_n g₂) U hU) :
    EqOn g₁ g₂ U := by
  have h_diff_zero : EqOn (g₁ - g₂) 0 U := by
    refine eqOn_zero_of_integral_testFunction_eq_zero hU (hg₁_cont.sub hg₂_cont) ?_
    intro φ hφ
    have h12 := h_eq φ hφ
    rw [ofLocallyIntegrableOn_apply hg₁_loc φ, ofLocallyIntegrableOn_apply hg₂_loc φ] at h12
    have h_sub : (∫ x, (g₁ - g₂) x * (φ x : ℂ)) =
        (∫ x, g₁ x * (φ x : ℂ)) - (∫ x, g₂ x * (φ x : ℂ)) := by
      simp_rw [Pi.sub_apply, sub_mul]
      exact integral_sub
        (integrable_mul_testFunction_of_continuousOn hg₁_cont φ hφ)
        (integrable_mul_testFunction_of_continuousOn hg₂_cont φ hφ)
    rw [h_sub, h12, sub_self]
  intro x hx
  exact sub_eq_zero.mp (h_diff_zero hx)

lemma eqOn_boundary_of_hasBoundaryValue_equalOn
    {Ω_n : Opens (Fin n → ℝ)} {U : Opens (Fin n → ℝ)}
    (hU : (U : Set (Fin n → ℝ)) ⊆ Ω_n)
    {V_plus V_minus : Set (Fin n → ℝ)}
    (h_opposite : V_minus = (fun y => -y) '' V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    {f_plus f_minus : (Fin n → ℂ) → ℂ}
    (hf_plus_cont : ContinuousOn f_plus (TubeDomain V_plus ∪ realWindow (U : Set (Fin n → ℝ))))
    (hf_minus_cont : ContinuousOn f_minus (TubeDomain V_minus ∪ realWindow (U : Set (Fin n → ℝ))))
    {T_plus T_minus : 𝓓'(Ω_n, ℂ)}
    (hT_plus : HasBoundaryValue Ω_n f_plus V_plus T_plus)
    (hT_minus : HasBoundaryValue Ω_n f_minus V_minus T_minus)
    (h_match : EqualOn Ω_n T_plus T_minus U hU) :
    ∀ x ∈ U, f_plus (fun i => (x i : ℂ)) = f_minus (fun i => (x i : ℂ)) := by
  have h0_minus : (0 : Fin n → ℝ) ∈ closure V_minus := by
    rw [h_opposite]
    exact closure_neg_zero_mem h0
  let g_plus : (Fin n → ℝ) → ℂ := fun x => f_plus (fun i => (x i : ℂ))
  let g_minus : (Fin n → ℝ) → ℂ := fun x => f_minus (fun i => (x i : ℂ))
  have hg_plus_cont : ContinuousOn g_plus U := by
    refine hf_plus_cont.comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn ?_
    intro x hx
    right
    exact ⟨by simpa using hx, by ext i; simp⟩
  have hg_minus_cont : ContinuousOn g_minus U := by
    refine hf_minus_cont.comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn ?_
    intro x hx
    right
    exact ⟨by simpa using hx, by ext i; simp⟩
  have h_bv_p1 : HasBoundaryValue U f_plus V_plus (restrictDistribution hU T_plus) :=
    hT_plus.restrict hU
  have h_bv_p2 : HasBoundaryValue U f_plus V_plus (ofLocallyIntegrableOn U g_plus) :=
    hasBoundaryValue_of_continuousOn U V_plus f_plus hf_plus_cont
  have h_eq_p : restrictDistribution hU T_plus = ofLocallyIntegrableOn U g_plus :=
    HasBoundaryValue.unique h0 h_bv_p1 h_bv_p2
  have h_bv_m1 : HasBoundaryValue U f_minus V_minus (restrictDistribution hU T_minus) :=
    hT_minus.restrict hU
  have h_bv_m2 : HasBoundaryValue U f_minus V_minus (ofLocallyIntegrableOn U g_minus) :=
    hasBoundaryValue_of_continuousOn U V_minus f_minus hf_minus_cont
  have h_eq_m : restrictDistribution hU T_minus = ofLocallyIntegrableOn U g_minus :=
    HasBoundaryValue.unique h0_minus h_bv_m1 h_bv_m2
  have h_eq_U : EqualOn U (ofLocallyIntegrableOn U g_plus) (ofLocallyIntegrableOn U g_minus)
      U subset_rfl := by
    intro φ _hφ
    rw [← h_eq_p, ← h_eq_m, restrictDistribution_apply, restrictDistribution_apply]
    have h_ord : U ≤ Ω_n := hU
    have h_fn : (fun x => (TestFunction.monoCLM ℝ φ : 𝓓(Ω_n, ℝ)) x) = fun x => φ x := by
      ext x
      simp [h_ord]
    refine h_match (TestFunction.monoCLM ℝ φ) ?_
    rw [h_fn]
    exact φ.tsupport_subset'
  exact eqOn_of_equalOn_continuousOn subset_rfl
    (hg_plus_cont.locallyIntegrableOn U.isOpen.measurableSet)
    (hg_minus_cont.locallyIntegrableOn U.isOpen.measurableSet)
    hg_plus_cont hg_minus_cont h_eq_U

end BoundaryValueAPI

section TotallyRealAndConcreteEOW

lemma analyticOnNhd_eqOn_zero_polydisc_step
    {F : (Fin n → ℂ) → ℂ} {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (fun i => (x₀ i : ℂ)) r))
    (hF_real : ∀ x ∈ Metric.ball x₀ r, F (fun i => (x i : ℂ)) = 0) :
    ∀ m : ℕ, m ≤ n → ∀ z ∈ Metric.ball (fun i => (x₀ i : ℂ)) r,
      (∀ i : Fin n, m ≤ i.1 → (z i).im = 0) → F z = 0 := by
  intro m hm
  induction m with
  | zero =>
    intro z hz hz_im
    let x : Fin n → ℝ := fun i => (z i).re
    have hx_ball : x ∈ Metric.ball x₀ r := re_mem_ball_of_mem_ball x₀ r z hz
    have hzx : (fun i => (x i : ℂ)) = z := by
      ext i
      exact Complex.ext rfl (hz_im i (Nat.zero_le i.1)).symm
    rw [← hzx]
    exact hF_real x hx_ball
  | succ m ih =>
    have hm_lt : m < n := hm
    let idx : Fin n := ⟨m, hm_lt⟩
    intro z hz hz_im
    let D : Set ℂ := Metric.ball (x₀ idx : ℂ) r
    let upd : ℂ → (Fin n → ℂ) := fun w => Function.update z idx w
    have hupd_diff : Differentiable ℂ upd := by
      rw [differentiable_pi]
      intro i
      by_cases hi : i = idx
      · subst hi
        simp [upd]
      · simp [upd, hi]
    have hupd_maps : ∀ w ∈ D, upd w ∈ Metric.ball (fun i => (x₀ i : ℂ)) r := by
      intro w hw
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz ⊢
      intro i
      by_cases hi : i = idx
      · subst hi
        simpa [upd] using Metric.mem_ball.mp hw
      · simpa [upd, hi] using hz i
    let g : ℂ → ℂ := fun w => F (upd w)
    have hg_diff : DifferentiableOn ℂ g D :=
      hF.differentiableOn.comp hupd_diff.differentiableOn hupd_maps
    have hg_an : AnalyticOnNhd ℂ g D := hg_diff.analyticOnNhd Metric.isOpen_ball
    have hD_conn : IsPreconnected D := (convex_ball (x₀ idx : ℂ) r).isPreconnected
    have hc_mem : (x₀ idx : ℂ) ∈ D := Metric.mem_ball_self hr
    have hg_freq : ∃ᶠ w in nhdsWithin (x₀ idx : ℂ) {(x₀ idx : ℂ)}ᶜ, g w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨O, hO_open, hcO, hOV⟩
      rcases Metric.isOpen_iff.mp hO_open (x₀ idx : ℂ) hcO with ⟨δ, hδ_pos, hδO⟩
      let ε : ℝ := min (r / 2) (δ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
      let t : ℝ := x₀ idx + ε
      let w₀ : ℂ := (t : ℂ)
      have hw₀_O : w₀ ∈ O := by
        apply hδO
        rw [Metric.mem_ball, dist_eq_norm]
        have h_eq : w₀ - (x₀ idx : ℂ) = (ε : ℂ) := by simp [w₀, t]
        rw [h_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
        have hle : ε ≤ δ / 2 := min_le_right _ _
        linarith
      have hw₀_ne : w₀ ≠ (x₀ idx : ℂ) := by
        intro h_eq
        have h_re : t = x₀ idx := by simpa [w₀] using congrArg Complex.re h_eq
        linarith
      have hw₀_V : w₀ ∈ V := hOV ⟨hw₀_O, hw₀_ne⟩
      have hw₀_D : w₀ ∈ D := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h_eq : w₀ - (x₀ idx : ℂ) = (ε : ℂ) := by simp [w₀, t]
        rw [h_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
        have hle : ε ≤ r / 2 := min_le_left _ _
        linarith
      have hg_w₀ : g w₀ = 0 := by
        refine ih (Nat.le_of_succ_le hm) (upd w₀) (hupd_maps w₀ hw₀_D) ?_
        intro i hi_ge
        by_cases hi : i = idx
        · subst hi
          simp [upd, w₀]
        · have hi_ne : i.1 ≠ m := fun hval => hi (Fin.ext hval)
          have hi_succ : m + 1 ≤ i.1 := Nat.succ_le_of_lt (lt_of_le_of_ne hi_ge hi_ne.symm)
          simpa [upd, hi] using hz_im i hi_succ
      exact ⟨w₀, hw₀_V, hg_w₀⟩
    have hg_zero : EqOn g 0 D :=
      hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_conn hc_mem hg_freq
    have hz_idx_D : z idx ∈ D := by
      rw [Metric.mem_ball]
      exact (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hz) idx
    have h_upd_self : upd (z idx) = z := Function.update_eq_self idx z
    have h_res := hg_zero hz_idx_D
    dsimp [g] at h_res
    rwa [h_upd_self] at h_res

theorem analyticOnNhd_eqOn_zero_of_real_open
    {F : (Fin n → ℂ) → ℂ} {W : Set (Fin n → ℂ)}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hF : AnalyticOnNhd ℂ F W)
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : ∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W)
    (hF_real : ∀ x ∈ U, F (fun i => (x i : ℂ)) = 0) :
    EqOn F 0 W := by
  rcases hU_ne with ⟨x₀, hx₀⟩
  let z₀ : Fin n → ℂ := fun i => (x₀ i : ℂ)
  have hz₀_W : z₀ ∈ W := hU_sub x₀ hx₀
  rcases Metric.isOpen_iff.mp hU_open x₀ hx₀ with ⟨r₁, hr₁_pos, hr₁_sub⟩
  rcases Metric.isOpen_iff.mp hW_open z₀ hz₀_W with ⟨r₂, hr₂_pos, hr₂_sub⟩
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have h_ball_W : Metric.ball z₀ r ⊆ W :=
    (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hr₂_sub
  have h_ball_U : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hF_ball : AnalyticOnNhd ℂ F (Metric.ball z₀ r) := hF.mono h_ball_W
  have hF_real_ball : ∀ x ∈ Metric.ball x₀ r, F (fun i => (x i : ℂ)) = 0 :=
    fun x hx => hF_real x (h_ball_U hx)
  have h_step := analyticOnNhd_eqOn_zero_polydisc_step hr_pos hF_ball hF_real_ball n le_rfl
  have h_ev : F =ᶠ[nhds z₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
    exact h_step z hz (fun i hi => absurd hi (not_le_of_gt i.2))
  exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn hz₀_W h_ev

theorem analyticOnNhd_eqOn_of_real_open
    {F₁ F₂ : (Fin n → ℂ) → ℂ} {W : Set (Fin n → ℂ)}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hF₁ : AnalyticOnNhd ℂ F₁ W) (hF₂ : AnalyticOnNhd ℂ F₂ W)
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : ∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W)
    (h_real : ∀ x ∈ U, F₁ (fun i => (x i : ℂ)) = F₂ (fun i => (x i : ℂ))) :
    EqOn F₁ F₂ W := by
  have h_zero : EqOn (F₁ - F₂) 0 W :=
    analyticOnNhd_eqOn_zero_of_real_open hW_open hW_conn (hF₁.sub hF₂) hU_open hU_ne hU_sub
      (fun x hx => sub_eq_zero.mpr (h_real x hx))
  intro z hz
  exact sub_eq_zero.mp (h_zero hz)

noncomputable def localEpsteinData_of_nhds_extension
    (V_plus V_minus : Set (Fin n → ℝ))
    (f_plus f_minus : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℝ)
    (h_ext : ∃ N ∈ nhds (fun i => (x i : ℂ)), ∃ G : (Fin n → ℂ) → ℂ,
      IsOpen N ∧ DifferentiableOn ℂ G N ∧
      EqOn G f_plus (N ∩ TubeDomain V_plus) ∧
      EqOn G f_minus (N ∩ TubeDomain V_minus)) :
    LocalEpsteinData V_plus V_minus f_plus f_minus x := by
  let N := Classical.choose h_ext
  have hN_spec := Classical.choose_spec h_ext
  let hN_mem := hN_spec.1
  let G := Classical.choose hN_spec.2
  have hG_spec := Classical.choose_spec hN_spec.2
  have h_ex_r : ∃ r > 0, Metric.ball (fun i => (x i : ℂ)) r ⊆ N :=
    Metric.mem_nhds_iff.mp hN_mem
  let r := Classical.choose h_ex_r
  have hr_spec := Classical.choose_spec h_ex_r
  refine ⟨r, hr_spec.1, G, hG_spec.2.1.mono hr_spec.2, ?_, ?_⟩
  · exact hG_spec.2.2.1.mono (inter_subset_inter_left _ hr_spec.2)
  · exact hG_spec.2.2.2.mono (inter_subset_inter_left _ hr_spec.2)

lemma disjoint_opposite_of_convex_zero_not_mem
    {V_plus V_minus : Set (Fin n → ℝ)}
    (h_opposite : V_minus = (fun y => -y) '' V_plus)
    (hV_conv : Convex ℝ V_plus)
    (h0_not : (0 : Fin n → ℝ) ∉ V_plus) :
    Disjoint V_plus V_minus := by
  rw [Set.disjoint_left]
  intro y hy_p hy_m
  rw [h_opposite] at hy_m
  rcases hy_m with ⟨u, hu_p, rfl⟩
  have h_mid : (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u ∈ V_plus :=
    hV_conv hy_p hu_p (by positivity) (by positivity) (by norm_num)
  have h_zero : (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u = 0 := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply]
  rw [h_zero] at h_mid
  exact h0_not h_mid

noncomputable def glueWedgeFun
    (V_plus : Set (Fin n → ℝ)) (f_plus f_minus : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  open Classical in
  if z ∈ TubeDomain V_plus then f_plus z
  else if (fun i => (z i).im) = 0 then f_plus z
  else f_minus z

lemma glueWedgeFun_eq_plus {V_plus : Set (Fin n → ℝ)} {f_plus f_minus : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hz : z ∈ TubeDomain V_plus) :
    glueWedgeFun V_plus f_plus f_minus z = f_plus z := by
  simp [glueWedgeFun, hz]

lemma glueWedgeFun_eq_real {V_plus : Set (Fin n → ℝ)} {f_plus f_minus : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hz : (fun i => (z i).im) = 0) :
    glueWedgeFun V_plus f_plus f_minus z = f_plus z := by
  unfold glueWedgeFun
  split_ifs <;> rfl

lemma glueWedgeFun_eq_minus {V_plus V_minus : Set (Fin n → ℝ)}
    (h_disj : Disjoint V_plus V_minus) (h0_minus : (0 : Fin n → ℝ) ∉ V_minus)
    {f_plus f_minus : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hz : z ∈ TubeDomain V_minus) :
    glueWedgeFun V_plus f_plus f_minus z = f_minus z := by
  have hz_not_p : z ∉ TubeDomain V_plus :=
    Set.disjoint_left.mp h_disj.symm hz
  have hz_im_ne : (fun i => (z i).im) ≠ 0 := by
    intro h0
    have : (fun i => (z i).im) ∈ V_minus := hz
    rw [h0] at this
    exact h0_minus this
  simp [glueWedgeFun, hz_not_p, hz_im_ne]

lemma continuousOn_glueWedgeFun
    {V_plus V_minus U : Set (Fin n → ℝ)}
    (hV_plus_open : IsOpen V_plus) (hV_minus_open : IsOpen V_minus)
    (h_disj : Disjoint V_plus V_minus) (h0_minus : (0 : Fin n → ℝ) ∉ V_minus)
    {f_plus f_minus : (Fin n → ℂ) → ℂ}
    (hf_plus_cont : ContinuousOn f_plus (TubeDomain V_plus ∪ realWindow U))
    (hf_minus_cont : ContinuousOn f_minus (TubeDomain V_minus ∪ realWindow U))
    (h_eq_U : ∀ x ∈ U, f_plus (fun i => (x i : ℂ)) = f_minus (fun i => (x i : ℂ))) :
    ContinuousOn (glueWedgeFun V_plus f_plus f_minus) (WedgeDomain V_plus V_minus U) := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hz with (hz_pm | hz_real)
  · rcases hz_pm with (hz_p | hz_m)
    · have h_open_p : IsOpen (TubeDomain V_plus) := isOpen_TubeDomain hV_plus_open
      rcases Metric.isOpen_iff.mp h_open_p z hz_p with ⟨r₁, hr₁_pos, hr₁_sub⟩
      have h_cwa := Metric.continuousWithinAt_iff.mp
        (hf_plus_cont z (Or.inl hz_p)) ε hε
      rcases h_cwa with ⟨r₂, hr₂_pos, hr₂⟩
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_⟩
      intro w _hw hw_dist
      have hw_p : w ∈ TubeDomain V_plus :=
        hr₁_sub (Metric.mem_ball.mpr (hw_dist.trans_le (min_le_left _ _)))
      rw [glueWedgeFun_eq_plus hw_p, glueWedgeFun_eq_plus hz_p]
      exact hr₂ (Or.inl hw_p) (hw_dist.trans_le (min_le_right _ _))
    · have h_open_m : IsOpen (TubeDomain V_minus) := isOpen_TubeDomain hV_minus_open
      rcases Metric.isOpen_iff.mp h_open_m z hz_m with ⟨r₁, hr₁_pos, hr₁_sub⟩
      have h_cwa := Metric.continuousWithinAt_iff.mp
        (hf_minus_cont z (Or.inl hz_m)) ε hε
      rcases h_cwa with ⟨r₂, hr₂_pos, hr₂⟩
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_⟩
      intro w _hw hw_dist
      have hw_m : w ∈ TubeDomain V_minus :=
        hr₁_sub (Metric.mem_ball.mpr (hw_dist.trans_le (min_le_left _ _)))
      rw [glueWedgeFun_eq_minus h_disj h0_minus hw_m,
          glueWedgeFun_eq_minus h_disj h0_minus hz_m]
      exact hr₂ (Or.inl hw_m) (hw_dist.trans_le (min_le_right _ _))
  · have hz_rw : z ∈ realWindow U := hz_real
    have hz_eq_re : (fun i => (((z i).re : ℝ) : ℂ)) = z := by
      ext i
      have him : (z i).im = 0 := congrFun hz_real.2 i
      exact Complex.ext rfl him.symm
    have hz_pm_eq : f_plus z = f_minus z := by
      rw [← hz_eq_re]
      exact h_eq_U (fun i => (z i).re) hz_real.1
    rcases Metric.continuousWithinAt_iff.mp (hf_plus_cont z (Or.inr hz_rw)) ε hε with
      ⟨r₁, hr₁_pos, hr₁⟩
    rcases Metric.continuousWithinAt_iff.mp (hf_minus_cont z (Or.inr hz_rw)) ε hε with
      ⟨r₂, hr₂_pos, hr₂⟩
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_⟩
    intro w hw hw_dist
    rw [glueWedgeFun_eq_real hz_real.2]
    rcases hw with ((hw_p | hw_m) | hw_r)
    · rw [glueWedgeFun_eq_plus hw_p]
      exact hr₁ (Or.inl hw_p) (hw_dist.trans_le (min_le_left _ _))
    · rw [glueWedgeFun_eq_minus h_disj h0_minus hw_m, hz_pm_eq]
      exact hr₂ (Or.inl hw_m) (hw_dist.trans_le (min_le_right _ _))
    · rw [glueWedgeFun_eq_real hw_r.2]
      exact hr₁ (Or.inr hw_r) (hw_dist.trans_le (min_le_left _ _))

theorem local_eow_1d_of_continuous_boundary
    (Ω_1 : Opens (Fin 1 → ℝ))
    (V_plus V_minus : Set (Fin 1 → ℝ))
    (h_opposite : V_minus = (fun y => -y) '' V_plus)
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_conv : Convex ℝ V_plus)
    (hV_ne : V_plus.Nonempty)
    (h0_not_mem : (0 : Fin 1 → ℝ) ∉ V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ c : ℝ, c > 0 → (fun i => c * v i) ∈ V_plus)
    (f_plus f_minus : (Fin 1 → ℂ) → ℂ)
    (hf_plus_holo : DifferentiableOn ℂ f_plus (TubeDomain V_plus))
    (hf_minus_holo : DifferentiableOn ℂ f_minus (TubeDomain V_minus))
    (U : Opens (Fin 1 → ℝ)) (hU : (U : Set (Fin 1 → ℝ)) ⊆ Ω_1)
    (hf_plus_cont : ContinuousOn f_plus (TubeDomain V_plus ∪ realWindow (U : Set (Fin 1 → ℝ))))
    (hf_minus_cont : ContinuousOn f_minus (TubeDomain V_minus ∪ realWindow (U : Set (Fin 1 → ℝ))))
    (T_plus : 𝓓'(Ω_1, ℂ)) (hT_plus : HasBoundaryValue Ω_1 f_plus V_plus T_plus)
    (T_minus : 𝓓'(Ω_1, ℂ)) (hT_minus : HasBoundaryValue Ω_1 f_minus V_minus T_minus)
    (h_match : EqualOn Ω_1 T_plus T_minus U hU) :
    ∃ (W : Opens (Fin 1 → ℂ)) (F : (Fin 1 → ℂ) → ℂ),
      (∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W) ∧
      DifferentiableOn ℂ F (W : Set (Fin 1 → ℂ)) ∧
      EqOn F f_plus ((W : Set (Fin 1 → ℂ)) ∩ TubeDomain V_plus) ∧
      EqOn F f_minus ((W : Set (Fin 1 → ℂ)) ∩ TubeDomain V_minus) := by
  have h0 : (0 : Fin 1 → ℝ) ∈ closure V_plus := by
    rcases hV_ne with ⟨v, hv⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c : ℝ := ε / (2 * (‖v‖ + 1))
    have hc_pos : 0 < c := by positivity
    refine ⟨fun i => c * v i, hV_plus_cone v hv c hc_pos, ?_⟩
    rw [dist_zero_left]
    have h_norm : ‖fun i : Fin 1 => c * v i‖ = c * ‖v‖ := by
      change ‖c • v‖ = c * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [h_norm]
    have h_lt : c * ‖v‖ < ε := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    exact h_lt
  have h_disj : Disjoint V_plus V_minus :=
    disjoint_opposite_of_convex_zero_not_mem h_opposite hV_plus_conv h0_not_mem
  have h0_minus : (0 : Fin 1 → ℝ) ∉ V_minus := by
    rw [h_opposite]
    rintro ⟨u, hu, hu0⟩
    have hu_zero : u = 0 := neg_eq_zero.mp hu0
    rw [hu_zero] at hu
    exact h0_not_mem hu
  have hV_minus_open : IsOpen V_minus := by
    rw [h_opposite]
    exact isOpen_neg_image hV_plus_open
  have h_eq_U : ∀ x ∈ U, f_plus (fun i => (x i : ℂ)) = f_minus (fun i => (x i : ℂ)) :=
    eqOn_boundary_of_hasBoundaryValue_equalOn hU h_opposite h0
      hf_plus_cont hf_minus_cont hT_plus hT_minus h_match
  let fg := glueWedgeFun V_plus f_plus f_minus
  have hfg_cont :
      ContinuousOn fg (WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U) := by
    rw [← h_opposite]
    exact continuousOn_glueWedgeFun hV_plus_open hV_minus_open h_disj h0_minus
      hf_plus_cont hf_minus_cont h_eq_U
  have hfg_plus : DifferentiableOn ℂ fg (TubeDomain V_plus) :=
    hf_plus_holo.congr (fun _ hz => glueWedgeFun_eq_plus hz)
  have hfg_minus : DifferentiableOn ℂ fg (TubeDomain ((fun v : Fin 1 → ℝ => -v) '' V_plus)) := by
    rw [← h_opposite]
    exact hf_minus_holo.congr (fun _ hz => glueWedgeFun_eq_minus h_disj h0_minus hz)
  have h_ext_all : ∀ x ∈ (U : Set (Fin 1 → ℝ)),
      ∃ N ∈ nhds (fun i => (x i : ℂ)), ∃ G : (Fin 1 → ℂ) → ℂ,
        IsOpen N ∧ DifferentiableOn ℂ G N ∧
        EqOn G f_plus (N ∩ TubeDomain V_plus) ∧
        EqOn G f_minus (N ∩ TubeDomain V_minus) := by
    intro x hx
    rcases Metric.isOpen_iff.mp U.isOpen x hx with ⟨r₁, hr₁_pos, hr₁_sub⟩
    rcases exists_local_analytic_extension_cauchy_1d V_plus U hV_plus_open hV_plus_cone
      hV_ne U.isOpen fg hfg_cont hfg_plus hfg_minus x hx r₁ hr₁_pos hr₁_sub with
      ⟨Fx, hFx_an, hFx_eq⟩
    rcases hFx_an.eventually_analyticAt.exists_mem with ⟨N₀, hN₀_nhds, hN₀⟩
    rcases Metric.mem_nhds_iff.mp hN₀_nhds with ⟨r₂, hr₂_pos, hr₂_sub⟩
    let ρ : ℝ := min r₁ r₂
    have hρ_pos : 0 < ρ := lt_min hr₁_pos hr₂_pos
    let B := Metric.ball (fun i => (x i : ℂ)) ρ
    have hB_diff : DifferentiableOn ℂ Fx B := by
      intro z hz
      have hzN₀ : z ∈ N₀ := hr₂_sub (Metric.ball_subset_ball (min_le_right r₁ r₂) hz)
      exact (hN₀ z hzN₀).differentiableAt.differentiableWithinAt
    refine ⟨B, Metric.ball_mem_nhds _ hρ_pos, Fx, Metric.isOpen_ball, hB_diff, ?_, ?_⟩
    · intro z hz
      have hz_r₁ : z ∈ Metric.ball (fun i => (x i : ℂ)) r₁ :=
        Metric.ball_subset_ball (min_le_left r₁ r₂) hz.1
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U :=
        Or.inl (Or.inl hz.2)
      rw [hFx_eq ⟨hz_r₁, hz_wedge⟩]
      exact glueWedgeFun_eq_plus hz.2
    · intro z hz
      have hz_r₁ : z ∈ Metric.ball (fun i => (x i : ℂ)) r₁ :=
        Metric.ball_subset_ball (min_le_left r₁ r₂) hz.1
      have hz_wedge : z ∈ WedgeDomain V_plus ((fun v : Fin 1 → ℝ => -v) '' V_plus) U := by
        rw [← h_opposite]
        exact Or.inl (Or.inr hz.2)
      rw [hFx_eq ⟨hz_r₁, hz_wedge⟩]
      exact glueWedgeFun_eq_minus h_disj h0_minus hz.2
  let data : ∀ x ∈ (U : Set (Fin 1 → ℝ)), LocalEpsteinData V_plus V_minus f_plus f_minus x :=
    fun x hx => localEpsteinData_of_nhds_extension V_plus V_minus f_plus f_minus x
      (h_ext_all x hx)
  exact local_eow_epstein_of_data_family V_plus V_minus hV_plus_open h0 f_plus f_minus U data

lemma local_eow_unique_on_preconnected
    {V_plus : Set (Fin n → ℝ)} (hV_plus_open : IsOpen V_plus)
    (h0 : (0 : Fin n → ℝ) ∈ closure V_plus)
    {f_plus : (Fin n → ℂ) → ℂ}
    {W : Set (Fin n → ℂ)} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    {U : Set (Fin n → ℝ)} (hU_ne : U.Nonempty)
    (hU_sub : ∀ x ∈ U, (fun i => (x i : ℂ)) ∈ W)
    {F₁ F₂ : (Fin n → ℂ) → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ W) (hF₂ : AnalyticOnNhd ℂ F₂ W)
    (h₁ : EqOn F₁ f_plus (W ∩ TubeDomain V_plus))
    (h₂ : EqOn F₂ f_plus (W ∩ TubeDomain V_plus)) :
    EqOn F₁ F₂ W := by
  rcases hU_ne with ⟨x₀, hx₀⟩
  have hz₀_W : (fun i => (x₀ i : ℂ)) ∈ W := hU_sub x₀ hx₀
  rcases Metric.isOpen_iff.mp hW_open _ hz₀_W with ⟨r, hr_pos, hr_sub⟩
  have h_ne : (Metric.ball (fun i => (x₀ i : ℂ)) r ∩
      Metric.ball (fun i => (x₀ i : ℂ)) r ∩ TubeDomain V_plus).Nonempty :=
    inter_balls_tube_nonempty_of_mem_inter_real V_plus h0 x₀ x₀ r r x₀
      ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩
  rcases h_ne with ⟨w₀, hw₀_b, hw₀_t⟩
  have hw₀_W : w₀ ∈ W := hr_sub hw₀_b.1
  have h_open_inter : IsOpen (W ∩ TubeDomain V_plus) :=
    hW_open.inter (isOpen_TubeDomain hV_plus_open)
  have h_ev : F₁ =ᶠ[nhds w₀] F₂ := by
    filter_upwards [h_open_inter.mem_nhds ⟨hw₀_W, hw₀_t⟩] with z hz
    rw [h₁ hz, h₂ hz]
  exact hF₁.eqOn_of_preconnected_of_eventuallyEq hF₂ hW_conn hw₀_W h_ev

end TotallyRealAndConcreteEOW


end Distribution
