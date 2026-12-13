import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped Topology BigOperators
open Filter Complex

namespace QFT

noncomputable section

def spacetimeFlatLinearEquivC (n : ℕ) :
    (Fin n → Fin 4 → ℂ) ≃ₗ[ℂ] (Fin (n * 4) → ℂ) where
  toFun z p := z (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w i μ := w (finProdFinEquiv (i, μ))
  left_inv z := by
    ext i μ
    simp
  right_inv w := by
    ext p
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

noncomputable def spacetimeFlatCLE_C (n : ℕ) :
    (Fin n → Fin 4 → ℂ) ≃L[ℂ] (Fin (n * 4) → ℂ) :=
  (spacetimeFlatLinearEquivC n).toContinuousLinearEquiv

@[simp]
lemma spacetimeFlatCLE_C_apply (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin (n * 4)) :
    spacetimeFlatCLE_C n z p = z (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

@[simp]
lemma spacetimeFlatCLE_C_symm_apply (n : ℕ) (w : Fin (n * 4) → ℂ) (i : Fin n) (μ : Fin 4) :
    (spacetimeFlatCLE_C n).symm w i μ = w (finProdFinEquiv (i, μ)) := rfl

noncomputable def flattenCfgToCLM (n : ℕ) : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin (n * 4) → ℂ) :=
  (spacetimeFlatCLE_C n).toContinuousLinearMap

noncomputable def flattenCfgFromCLM (n : ℕ) : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  (spacetimeFlatCLE_C n).symm.toContinuousLinearMap

lemma flattenCfgToCLM_apply (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin (n * 4)) :
    flattenCfgToCLM n z p = z (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 :=
  rfl

lemma flattenCfgFromCLM_apply (n : ℕ) (w : Fin (n * 4) → ℂ) (i : Fin n) (μ : Fin 4) :
    flattenCfgFromCLM n w i μ = w (finProdFinEquiv (i, μ)) :=
  rfl

@[simp]
lemma flattenCfgFrom_to (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    flattenCfgFromCLM n (flattenCfgToCLM n z) = z :=
  (spacetimeFlatCLE_C n).symm_apply_apply z

@[simp]
lemma flattenCfgTo_from (n : ℕ) (w : Fin (n * 4) → ℂ) :
    flattenCfgToCLM n (flattenCfgFromCLM n w) = w :=
  (spacetimeFlatCLE_C n).apply_symm_apply w

def IsHolomorphicExtensionDomainC {m : ℕ} (D Ω : Set (Fin m → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧
    ∀ f : (Fin m → ℂ) → ℂ, DifferentiableOn ℂ f D →
      ∃ F : (Fin m → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ Set.EqOn F f D

def IsAnalyticExtensionDomainC {m : ℕ} (D Ω : Set (Fin m → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧
    ∀ f : (Fin m → ℂ) → ℂ, AnalyticOnNhd ℂ f D →
      ∃ F : (Fin m → ℂ) → ℂ, AnalyticOnNhd ℂ F Ω ∧ Set.EqOn F f D

def IsDomainOfHolomorphyC {m : ℕ} (D : Set (Fin m → ℂ)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ ∀ Ω : Set (Fin m → ℂ),
    IsHolomorphicExtensionDomainC D Ω → Ω = D

lemma isHolomorphicExtensionDomainC_self {m : ℕ} {D : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) :
    IsHolomorphicExtensionDomainC D D :=
  ⟨hD_open, hD_conn, Set.Subset.rfl, fun f hf => ⟨f, hf, fun _ _ => rfl⟩⟩

lemma isAnalyticExtensionDomainC_self {m : ℕ} {D : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) :
    IsAnalyticExtensionDomainC D D :=
  ⟨hD_open, hD_conn, Set.Subset.rfl, fun f hf => ⟨f, hf, fun _ _ => rfl⟩⟩

private lemma differentiableOnC_eqOn_zero_of_convex {m : ℕ} {S W : Set (Fin m → ℂ)}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    {g : (Fin m → ℂ) → ℂ} (hg : DifferentiableOn ℂ g S)
    (hW_open : IsOpen W) (hWS : W ⊆ S) (hW_ne : W.Nonempty)
    (hgW : Set.EqOn g 0 W) : Set.EqOn g 0 S := by
  obtain ⟨w, hw⟩ := hW_ne
  intro p hp
  let φ : ℂ → Fin m → ℂ := fun t => w + t • (p - w)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_const w).add (differentiable_id.smul_const (p - w))
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ0 : φ 0 = w := by simp [φ]
  have hφ1 : φ 1 = p := by simp [φ]
  let T : Set ℂ := φ ⁻¹' S
  have hT_open : IsOpen T := hS_open.preimage hφ_cont
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have h_aff : φ (a • t₁ + b • t₂) = a • φ t₁ + b • φ t₂ := by
      ext i
      simp only [φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      calc w i + ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i - w i)
          = 1 * w i + ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i - w i) := by ring
        _ = ((a : ℂ) + (b : ℂ)) * w i +
              ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i - w i) := by rw [habC]
        _ = (a : ℂ) * (w i + t₁ * (p i - w i)) +
              (b : ℂ) * (w i + t₂ * (p i - w i)) := by ring
    change φ (a • t₁ + b • t₂) ∈ S
    rw [h_aff]
    exact hS_conv ht₁ ht₂ ha hb hab
  have h_an : AnalyticOnNhd ℂ (g ∘ φ) T :=
    (hg.comp hφ_diff.differentiableOn (fun _ ht => ht)).analyticOnNhd hT_open
  have h0T : (0 : ℂ) ∈ T := by
    change φ 0 ∈ S
    rw [hφ0]
    exact hWS hw
  have h1T : (1 : ℂ) ∈ T := by
    change φ 1 ∈ S
    rw [hφ1]
    exact hp
  have h_ev : (g ∘ φ) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hWn : W ∈ 𝓝 (φ 0) := by
      rw [hφ0]
      exact hW_open.mem_nhds hw
    filter_upwards [hφ_cont.continuousAt.preimage_mem_nhds hWn] with t ht
    exact hgW ht
  have h_zero := h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hT_conv.isPreconnected h0T h_ev
  simpa [Function.comp, hφ1] using h_zero h1T

lemma differentiableOnC_eqOn_zero_of_isPreconnected {m : ℕ} {Ω W : Set (Fin m → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    {g : (Fin m → ℂ) → ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ω) (hW_ne : W.Nonempty)
    (hgW : Set.EqOn g 0 W) : Set.EqOn g 0 Ω := by
  let U : Set (Fin m → ℂ) :=
    { z | ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ Ω ∧ Set.EqOn g 0 (Metric.ball z r) }
  let V : Set (Fin m → ℂ) := { z ∈ Ω | z ∉ U }
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨r, hr, hsub, hzero⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    exact ⟨δ, hδ_pos, hδ_sub.trans hsub, hzero.mono hδ_sub⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hzU⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine ⟨r, hr, fun y hy => ⟨hr_sub hy, fun hyU => ?_⟩⟩
    obtain ⟨δ, hδ_pos, _, hy_zero⟩ := hyU
    let B : Set (Fin m → ℂ) := Metric.ball z r ∩ Metric.ball y δ
    have hB_open : IsOpen B := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hB_ne : B.Nonempty := ⟨y, hy, Metric.mem_ball_self hδ_pos⟩
    have h_ball_zero : Set.EqOn g 0 (Metric.ball z r) :=
      differentiableOnC_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball z r)
        (hg.mono hr_sub) hB_open Set.inter_subset_left hB_ne
        (hy_zero.mono Set.inter_subset_right)
    exact hzU ⟨r, hr, hr_sub, h_ball_zero⟩
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun _ hzU hzV => hzV.2 hzU
  have hΩ_sub : Ω ⊆ U ∪ V := fun z hzΩ =>
    (Classical.em (z ∈ U)).elim Or.inl fun hzU => Or.inr ⟨hzΩ, hzU⟩
  have hΩU_ne : (Ω ∩ U).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open w₀ hw₀
    refine ⟨w₀, hW_sub hw₀, r₀, hr₀, hr₀_sub.trans hW_sub, hgW.mono hr₀_sub⟩
  have hΩ_U : Ω ⊆ U :=
    hΩ_pre.subset_left_of_subset_union hU_open hV_open hUV_disj hΩ_sub hΩU_ne
  intro z hz
  obtain ⟨r, hr, _, hzero⟩ := hΩ_U hz
  exact hzero (Metric.mem_ball_self hr)

theorem holomorphicExtensionC_unique {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_sub : D ⊆ Ω)
    {f F₁ F₂ : (Fin m → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ Ω) (hF₂ : DifferentiableOn ℂ F₂ Ω)
    (h₁ : Set.EqOn F₁ f D) (h₂ : Set.EqOn F₂ f D) :
    Set.EqOn F₁ F₂ Ω := by
  have h_zero : Set.EqOn (fun z => F₁ z - F₂ z) 0 Ω := by
    refine differentiableOnC_eqOn_zero_of_isPreconnected hΩ_open hΩ_pre (hF₁.sub hF₂)
      hD_open hD_sub hD_ne ?_
    intro z hz
    simp [(h₁ hz).trans (h₂ hz).symm]
  intro z hz
  exact sub_eq_zero.mp (h_zero hz)

theorem isHolomorphicExtensionDomainC_trans {m : ℕ} {D Ω₁ Ω₂ : Set (Fin m → ℂ)}
    (h₁ : IsHolomorphicExtensionDomainC D Ω₁)
    (h₂ : IsHolomorphicExtensionDomainC Ω₁ Ω₂) :
    IsHolomorphicExtensionDomainC D Ω₂ := by
  refine ⟨h₂.1, h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, ?_⟩
  intro f hf
  obtain ⟨F₁, hF₁_diff, hF₁_eq⟩ := h₁.2.2.2 f hf
  obtain ⟨F₂, hF₂_diff, hF₂_eq⟩ := h₂.2.2.2 F₁ hF₁_diff
  exact ⟨F₂, hF₂_diff, fun z hz => (hF₂_eq (h₁.2.2.1 hz)).trans (hF₁_eq hz)⟩

end

end QFT
