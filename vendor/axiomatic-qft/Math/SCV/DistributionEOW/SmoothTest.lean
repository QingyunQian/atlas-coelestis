import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Math.SCV.Analysis
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.Tannery

open Set TopologicalSpace ContinuousLinearMap QFT MeasureTheory Metric Complex Analysis
open scoped Distributions Manifold NNReal ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
variable (Ω : Opens E)

def VanishesOn (T : 𝓓'(Ω, F)) (U : Opens E) (_ : (U : Set E) ⊆ (Ω : Set E)) : Prop :=
  ∀ f : 𝓓(Ω, ℝ), tsupport (fun x => f x) ⊆ (U : Set E) → T f = 0

def support (T : 𝓓'(Ω, F)) : Set E :=
  (Ω : Set E) \ ⋃ (U : Opens E) (hU : (U : Set E) ⊆ (Ω : Set E))
    (_ : VanishesOn Ω T U hU), (U : Set E)

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma compl_support_eq (T : 𝓓'(Ω, F)) :
    (Ω : Set E) \ Distribution.support Ω T =
    ⋃ (U : Opens E) (hU : (U : Set E) ⊆ (Ω : Set E)) (_ : VanishesOn Ω T U hU), (U : Set E) := by
  rw [Distribution.support]
  have h_sub : (⋃ (U : Opens E) (hU : (U : Set E) ⊆ (Ω : Set E))
      (_ : VanishesOn Ω T U hU), (U : Set E)) ⊆ (Ω : Set E) := by
    intro x hx
    simp only [mem_iUnion] at hx
    rcases hx with ⟨U, hU, _, hxU⟩
    exact hU hxU
  exact sdiff_sdiff_cancel_left h_sub

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma isOpen_compl_support (T : 𝓓'(Ω, F)) : IsOpen ((Ω : Set E) \ Distribution.support Ω T) := by
  rw [compl_support_eq]
  apply isOpen_iUnion
  intro U
  apply isOpen_iUnion
  intro _
  apply isOpen_iUnion
  intro _
  exact U.isOpen

def HasCompactSupport (T : 𝓓'(Ω, F)) : Prop :=
  IsCompact (Distribution.support Ω T)

def VanishIndex (T : 𝓓'(Ω, F)) :=
  { U : Opens E // ∃ (hU : (U : Set E) ⊆ (Ω : Set E)), VanishesOn Ω T U hU }

def VanishCover (T : 𝓓'(Ω, F)) (i : VanishIndex Ω T) : Set E :=
  (i.1 : Set E)

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma isOpen_VanishCover (T : 𝓓'(Ω, F)) (i : VanishIndex Ω T) : IsOpen (VanishCover Ω T i) :=
  i.1.isOpen

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma iUnion_VanishCover_eq (T : 𝓓'(Ω, F)) :
    ⋃ i : VanishIndex Ω T, VanishCover Ω T i = (Ω : Set E) \ Distribution.support Ω T := by
  rw [compl_support_eq]
  ext x
  simp only [VanishCover, mem_iUnion]
  constructor
  · rintro ⟨⟨U, hU, hV⟩, hx⟩
    exact ⟨U, hU, hV, hx⟩
  · rintro ⟨U, hU, hV, hx⟩
    exact ⟨⟨U, hU, hV⟩, hx⟩

noncomputable def pouTestFunc (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x)))
    (i : VanishIndex Ω T) : 𝓓(Ω, ℝ) :=
  {
    toFun := fun x => p i x * f x
    contDiff' := ContDiff.mul (ContMDiff.contDiff (p i).contMDiff) f.contDiff'
    hasCompactSupport' := by
      apply HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport'
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      apply subset_closure
      simp only [Function.mem_support, ne_eq]
      intro h_f
      exact hx (by rw [show f x = 0 from h_f, mul_zero])
    tsupport_subset' := by
      calc
        tsupport (fun x => p i x * f x) ⊆ tsupport (fun x => f x) := by
          apply closure_mono
          intro x hx
          simp only [Function.mem_support, ne_eq] at hx
          simp only [Function.mem_support, ne_eq]
          intro h_f
          exact hx (by rw [show f x = 0 from h_f, mul_zero])
        _ ⊆ (Ω : Set E) := f.tsupport_subset'
  }

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma pouTestFunc_tsupport_subset (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x)))
    (hp_sub : p.IsSubordinate (VanishCover Ω T)) (i : VanishIndex Ω T) :
    tsupport (fun x => (pouTestFunc Ω T f p i) x) ⊆ VanishCover Ω T i := by
  calc
    tsupport (fun x => p i x * f x) ⊆ tsupport (p i) := by
      apply closure_mono
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      simp only [Function.mem_support, ne_eq]
      intro h_p
      exact hx (by rw [show p i x = 0 from h_p, zero_mul])
    _ ⊆ VanishCover Ω T i := hp_sub i

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma pouTestFunc_eval_zero (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x)))
    (hp_sub : p.IsSubordinate (VanishCover Ω T)) (i : VanishIndex Ω T) :
    T (pouTestFunc Ω T f p i) = 0 := by
  have h_supp := pouTestFunc_tsupport_subset Ω T f p hp_sub i
  have h_ex := i.2
  rcases h_ex with ⟨hU, h_vanish⟩
  exact h_vanish (pouTestFunc Ω T f p i) h_supp

noncomputable def POUFinset (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x))) :
    Finset (VanishIndex Ω T) :=
  (p.locallyFinite.finite_nonempty_inter_compact f.hasCompactSupport').toFinset

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma pou_sum_eq (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x))) (x : E) :
    ∑ i ∈ POUFinset Ω T f p, p i x * f x = f x := by
  by_cases hf : f x = 0
  · rw [hf]
    simp only [mul_zero, Finset.sum_const_zero]
  · have hx_supp : x ∈ tsupport (fun x => f x) := subset_closure hf
    have h_sum1 := p.sum_eq_one hx_supp
    have h_finsum : ∑ᶠ i, p i x = ∑ i ∈ POUFinset Ω T f p, p i x := by
      apply finsum_eq_sum_of_support_subset
      intro i hi
      have h_nonempty : (Function.support (p i) ∩ tsupport (fun x => f x)).Nonempty :=
        ⟨x, ⟨hi, hx_supp⟩⟩
      have h_mem : i ∈ POUFinset Ω T f p := by
        simp only [POUFinset, Finite.mem_toFinset, mem_ofPred_eq]
        exact h_nonempty
      exact h_mem
    rw [h_finsum] at h_sum1
    calc
      ∑ i ∈ POUFinset Ω T f p, p i x * f x = (∑ i ∈ POUFinset Ω T f p, p i x) * f x := by
        rw [Finset.sum_mul]
      _ = 1 * f x := by rw [h_sum1]
      _ = f x := by rw [one_mul]

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma pou_sum_eq_testFunc (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (p : SmoothPartitionOfUnity (VanishIndex Ω T) 𝓘(ℝ, E) E (tsupport (fun x => f x))) :
    ∑ i ∈ POUFinset Ω T f p, pouTestFunc Ω T f p i = f := by
  ext x
  have h_sum : (∑ i ∈ POUFinset Ω T f p, pouTestFunc Ω T f p i) x =
      ∑ i ∈ POUFinset Ω T f p, (pouTestFunc Ω T f p i) x := by
    simp
  rw [h_sum]
  exact pou_sum_eq Ω T f p x

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma vanishing_on_disjoint_support (T : 𝓓'(Ω, F)) (f : 𝓓(Ω, ℝ))
    (h_disj : tsupport (fun x => f x) ⊆ (Ω : Set E) \ Distribution.support Ω T) : T f = 0 := by
  have h_K_closed : IsClosed (tsupport (fun x => f x)) := isClosed_closure
  have h_cov : tsupport (fun x => f x) ⊆ ⋃ i : VanishIndex Ω T, VanishCover Ω T i := by
    rw [iUnion_VanishCover_eq]
    exact h_disj
  rcases SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) h_K_closed
    (VanishCover Ω T) (isOpen_VanishCover Ω T) h_cov with ⟨p, hp_sub⟩
  have h_decomp := pou_sum_eq_testFunc Ω T f p
  rw [← h_decomp]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact pouTestFunc_eval_zero Ω T f p hp_sub i

noncomputable def applySmoothFun (T : 𝓓'(Ω, F)) (_ : HasCompactSupport Ω T)
    (ψ : E → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V : Opens E) (_ : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (_ : ∀ x ∈ (V : Set E), χ x = 1) : 𝓓(Ω, ℝ) :=
  {
    toFun := fun x => χ.toFun x * ψ x
    contDiff' := by
      exact ContDiff.mul χ.contDiff' hψ
    hasCompactSupport' := by
      apply HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport'
      intro x hx
      apply subset_closure
      intro h
      apply hx
      dsimp only
      have h_toFun : χ.toFun x = 0 := h
      rw [h_toFun, zero_mul]
    tsupport_subset' := by
      calc
        tsupport (fun x => χ.toFun x * ψ x) ⊆ tsupport χ := by
          apply closure_mono
          intro x hx h
          apply hx
          dsimp only
          have h_toFun : χ.toFun x = 0 := h
          rw [h_toFun, zero_mul]
        _ ⊆ Ω := χ.tsupport_subset'
  }

noncomputable def applySmooth (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (ψ : E → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) : F :=
  T (applySmoothFun Ω T hT ψ hψ V hV χ hχ_one)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_indep (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (ψ : E → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V₁ V₂ : Opens E)
    (hV₁ : Distribution.support Ω T ⊆ (V₁ : Set E))
    (hV₂ : Distribution.support Ω T ⊆ (V₂ : Set E))
    (χ₁ χ₂ : 𝓓(Ω, ℝ))
    (hχ₁ : ∀ x ∈ (V₁ : Set E), χ₁ x = 1)
    (hχ₂ : ∀ x ∈ (V₂ : Set E), χ₂ x = 1) :
    applySmooth Ω T hT ψ hψ V₁ hV₁ χ₁ hχ₁ = applySmooth Ω T hT ψ hψ V₂ hV₂ χ₂ hχ₂ := by
  let F₁ := applySmoothFun Ω T hT ψ hψ V₁ hV₁ χ₁ hχ₁
  let F₂ := applySmoothFun Ω T hT ψ hψ V₂ hV₂ χ₂ hχ₂
  have h_eq : T F₁ - T F₂ = 0 := by
    rw [← map_sub T F₁ F₂]
    apply vanishing_on_disjoint_support
    let S := {x : E | χ₁.toFun x * ψ x - χ₂.toFun x * ψ x ≠ 0}
    have hS : S ⊆ (V₁ : Set E)ᶜ ∪ (V₂ : Set E)ᶜ := by
      intro x hx
      have hx_prop : χ₁.toFun x * ψ x - χ₂.toFun x * ψ x ≠ 0 := hx
      by_contra h
      simp only [mem_union, mem_compl_iff] at h
      push Not at h
      have h1 := hχ₁ x h.1
      have h2 := hχ₂ x h.2
      have h_eval : χ₁.toFun x * ψ x - χ₂.toFun x * ψ x = 1 * ψ x - 1 * ψ x := by
        rw [show χ₁.toFun x = 1 from h1, show χ₂.toFun x = 1 from h2]
      rw [h_eval, sub_self] at hx_prop
      exact hx_prop rfl
    have h_closed : IsClosed ((V₁ : Set E)ᶜ ∪ (V₂ : Set E)ᶜ) := by
      apply IsClosed.union
      · exact V₁.isOpen.isClosed_compl
      · exact V₂.isOpen.isClosed_compl
    have h_closure : closure S ⊆ (V₁ : Set E)ᶜ ∪ (V₂ : Set E)ᶜ := closure_minimal hS h_closed
    have h_subset_Ω : closure S ⊆ (Ω : Set E) := by
      calc
        closure S ⊆ closure (Function.support (fun x => χ₁.toFun x) ∪
          Function.support (fun x => χ₂.toFun x)) := by
          apply closure_mono
          intro x hx
          have hx_prop : χ₁.toFun x * ψ x - χ₂.toFun x * ψ x ≠ 0 := hx
          have h_not_zero : χ₁.toFun x ≠ 0 ∨ χ₂.toFun x ≠ 0 := by
            by_contra h_both
            push Not at h_both
            rw [h_both.1, h_both.2] at hx_prop
            rw [sub_self] at hx_prop
            exact hx_prop rfl
          simp only [mem_union, Function.mem_support, ne_eq]
          exact h_not_zero
        _ = tsupport (fun x => χ₁.toFun x) ∪ tsupport (fun x => χ₂.toFun x) := by
          rw [closure_union]
          rfl
        _ ⊆ (Ω : Set E) := by
          apply union_subset
          · exact χ₁.tsupport_subset'
          · exact χ₂.tsupport_subset'
    intro x hx
    simp only [mem_sdiff]
    refine ⟨h_subset_Ω hx, ?_⟩
    intro hx_supp
    have h_in_union := h_closure hx
    simp only [mem_union, mem_compl_iff] at h_in_union
    cases h_in_union with
    | inl h1 => exact h1 (hV₁ hx_supp)
    | inr h2 => exact h2 (hV₂ hx_supp)
  exact sub_eq_zero.mp h_eq

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_congr (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (f g : E → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (h_eq : ∀ x, f x = g x)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT f hf V hV χ hχ_one = applySmooth Ω T hT g hg V hV χ hχ_one := by
  dsimp [applySmooth]
  congr 1
  ext x
  dsimp [applySmoothFun]
  rw [h_eq x]

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_zero (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT (fun _ => 0) contDiff_const V hV χ hχ_one = 0 := by
  dsimp [applySmooth]
  have h_zero : applySmoothFun Ω T hT (fun _ => 0) contDiff_const V hV χ hχ_one = 0 := by
    ext x
    dsimp [applySmoothFun]
    exact mul_zero (χ.toFun x)
  rw [h_zero]
  exact map_zero T

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_add (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (f g : E → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT (fun x => f x + g x) (hf.add hg) V hV χ hχ_one =
      applySmooth Ω T hT f hf V hV χ hχ_one + applySmooth Ω T hT g hg V hV χ hχ_one := by
  dsimp [applySmooth]
  have h_add : applySmoothFun Ω T hT (fun x => f x + g x) (hf.add hg) V hV χ hχ_one =
      applySmoothFun Ω T hT f hf V hV χ hχ_one + applySmoothFun Ω T hT g hg V hV χ hχ_one := by
    ext x
    dsimp [applySmoothFun]
    exact mul_add (χ.toFun x) (f x) (g x)
  rw [h_add]
  exact map_add T _ _

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_sub (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (f g : E → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT (fun x => f x - g x) (hf.sub hg) V hV χ hχ_one =
      applySmooth Ω T hT f hf V hV χ hχ_one - applySmooth Ω T hT g hg V hV χ hχ_one := by
  dsimp [applySmooth]
  have h_sub : applySmoothFun Ω T hT (fun x => f x - g x) (hf.sub hg) V hV χ hχ_one =
      applySmoothFun Ω T hT f hf V hV χ hχ_one - applySmoothFun Ω T hT g hg V hV χ hχ_one := by
    ext x
    dsimp [applySmoothFun]
    exact mul_sub (χ.toFun x) (f x) (g x)
  rw [h_sub]
  exact map_sub T _ _

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_smul (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (c : ℝ) (f : E → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT (fun x => c * f x) (contDiff_const.mul hf) V hV χ hχ_one =
      c • applySmooth Ω T hT f hf V hV χ hχ_one := by
  dsimp [applySmooth]
  have h_smul : applySmoothFun Ω T hT (fun x => c * f x) (contDiff_const.mul hf) V hV χ hχ_one =
      c • applySmoothFun Ω T hT f hf V hV χ hχ_one := by
    ext x
    dsimp [applySmoothFun]
    change χ.toFun x * (c * f x) = c * (χ.toFun x * f x)
    ring
  rw [h_smul]
  exact map_smul T c _

omit [FiniteDimensional ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma applySmooth_sum {ι : Type*} (s : Finset ι)
    (T : 𝓓'(Ω, F)) (hT : HasCompactSupport Ω T)
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (f i))
    (hsum : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ i ∈ s, f i x))
    (V : Opens E) (hV : Distribution.support Ω T ⊆ (V : Set E))
    (χ : 𝓓(Ω, ℝ)) (hχ_one : ∀ x ∈ (V : Set E), χ x = 1) :
    applySmooth Ω T hT (fun x => ∑ i ∈ s, f i x) hsum V hV χ hχ_one =
      ∑ i ∈ s, applySmooth Ω T hT (f i) (hf i) V hV χ hχ_one := by
  dsimp [applySmooth]
  have h_sum_fun : applySmoothFun Ω T hT (fun x => ∑ i ∈ s, f i x) hsum V hV χ hχ_one =
      ∑ i ∈ s, applySmoothFun Ω T hT (f i) (hf i) V hV χ hχ_one := by
    ext x
    dsimp [applySmoothFun]
    rw [Finset.mul_sum]
    exact (_root_.sum_apply s (fun i => applySmoothFun Ω T hT (f i) (hf i) V hV χ hχ_one) x).symm
  rw [h_sum_fun]
  exact map_sum T (fun i => applySmoothFun Ω T hT (f i) (hf i) V hV χ hχ_one) s

variable {n : ℕ} (V_plus : Set (Fin n → ℝ)) (Ω_n : Opens (Fin n → ℝ))

noncomputable def boundaryIntegral (f : (Fin n → ℂ) → ℂ) (φ : 𝓓(Ω_n, ℝ)) (y : Fin n → ℝ) : ℂ :=
  ∫ (x : Fin n → ℝ), f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ)

def HasBoundaryValue (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℝ)) (T : 𝓓'(Ω_n, ℂ)) : Prop :=
  ∀ φ : 𝓓(Ω_n, ℝ), Filter.Tendsto (boundaryIntegral Ω_n f φ) (nhdsWithin 0 V) (nhds (T φ))

lemma boundary_limit_exists (f : (Fin n → ℂ) → ℂ) (T : 𝓓'(Ω_n, ℂ))
    (h_bval : HasBoundaryValue Ω_n f V_plus T) (φ : 𝓓(Ω_n, ℝ)) :
    ∃ (c : ℂ), Filter.Tendsto (boundaryIntegral Ω_n f φ) (nhdsWithin 0 V_plus) (nhds c) :=
  ⟨T φ, h_bval φ⟩

noncomputable def BoundaryValueDistribution
    (f : (Fin n → ℂ) → ℂ)
    (h_bval : ∃ T : 𝓓'(Ω_n, ℂ), HasBoundaryValue Ω_n f V_plus T) : 𝓓'(Ω_n, ℂ) :=
  Classical.choose h_bval

lemma boundaryValueDistribution_spec
    (f : (Fin n → ℂ) → ℂ)
    (h_bval : ∃ T : 𝓓'(Ω_n, ℂ), HasBoundaryValue Ω_n f V_plus T) :
    HasBoundaryValue Ω_n f V_plus (BoundaryValueDistribution V_plus Ω_n f h_bval) :=
  Classical.choose_spec h_bval

lemma tendsto_boundaryIntegral_of_dominated
    (f : (Fin n → ℂ) → ℂ)
    (f₀ : (Fin n → ℝ) → ℂ)
    (φ : 𝓓(Ω_n, ℝ))
    (bound : (Fin n → ℝ) → ℝ)
    (h_bound_integrable : Integrable bound volume)
    (h_f_meas : ∀ᶠ y in nhdsWithin 0 V_plus,
      AEStronglyMeasurable
        (fun x => f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ)) volume)
    (h_bound : ∀ᶠ y in nhdsWithin 0 V_plus, ∀ᵐ x ∂volume,
      ‖f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ)‖ ≤ bound x)
    (h_tendsto : ∀ᵐ x ∂volume,
      Filter.Tendsto (fun y => f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ))
        (nhdsWithin 0 V_plus) (nhds (f₀ x * (φ x : ℂ)))) :
    Filter.Tendsto (boundaryIntegral Ω_n f φ) (nhdsWithin 0 V_plus)
      (nhds (∫ x, f₀ x * (φ x : ℂ))) :=
  tendsto_integral_boundary V_plus
    (fun y x => f (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) * (φ x : ℂ))
    (fun x => f₀ x * (φ x : ℂ))
    bound h_bound_integrable h_f_meas h_bound h_tendsto

lemma distribution_compact_bound
    (T : 𝓓'(Ω_n, ℂ)) (K : Compacts (Fin n → ℝ)) (hK : (K : Set (Fin n → ℝ)) ⊆ Ω_n) :
    ∃ (s : Finset ℕ) (C : ℝ≥0), ∀ (f : 𝓓_{K}(Fin n → ℝ, ℝ)),
      ‖T (TestFunction.ofSupportedIn hK f)‖ ≤
        (C : ℝ) * (s.sup (ContDiffMapSupportedIn.seminorm ℝ (Fin n → ℝ) ℝ ⊤ K) f) := by
  let TK : 𝓓_{K}(Fin n → ℝ, ℝ) →L[ℝ] ℂ :=
    (T : 𝓓(Ω_n, ℝ) →L[ℝ] ℂ).comp (TestFunction.ofSupportedInCLM ℝ hK)
  let q : Seminorm ℝ 𝓓_{K}(Fin n → ℝ, ℝ) :=
    (normSeminorm ℝ ℂ).comp TK.toLinearMap
  have hq_cont : Continuous q := by
    dsimp [q]
    exact continuous_norm.comp TK.continuous
  have hp := ContDiffMapSupportedIn.withSeminorms ℝ (Fin n → ℝ) ℝ (⊤ : ℕ∞) K
  rcases Seminorm.bound_of_continuous hp q hq_cont with ⟨s, C, _, h_le⟩
  refine ⟨s, C, ?_⟩
  intro f
  have h_eval := h_le f
  dsimp [q] at h_eval
  exact h_eval

lemma distribution_iteratedFDeriv_bound
    (T : 𝓓'(Ω_n, ℂ)) (K : Compacts (Fin n → ℝ)) (hK : (K : Set (Fin n → ℝ)) ⊆ Ω_n) :
    ∃ (s : Finset ℕ) (C : ℝ≥0), ∀ (f : 𝓓_{K}(Fin n → ℝ, ℝ)) (B : ℝ) (_ : 0 ≤ B),
      (∀ i ∈ s, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (⇑f) x‖ ≤ B) →
      ‖T (TestFunction.ofSupportedIn hK f)‖ ≤ (C : ℝ) * B := by
  rcases distribution_compact_bound Ω_n T K hK with ⟨s, C, h_bound⟩
  refine ⟨s, C, ?_⟩
  intro f B hB h_deriv_bound
  have h_sup : (s.sup (ContDiffMapSupportedIn.seminorm ℝ (Fin n → ℝ) ℝ ⊤ K)) f ≤ B := by
    rw [Seminorm.finset_sup_apply]
    have h_le_nn : (s.sup fun i => ⟨(ContDiffMapSupportedIn.seminorm ℝ (Fin n → ℝ) ℝ ⊤ K i) f,
        apply_nonneg (ContDiffMapSupportedIn.seminorm ℝ (Fin n → ℝ) ℝ ⊤ K i) f⟩) ≤
          (⟨B, hB⟩ : ℝ≥0) := by
      apply Finset.sup_le
      intro i hi
      have h_real : (ContDiffMapSupportedIn.seminorm ℝ (Fin n → ℝ) ℝ ⊤ K i) f ≤ B := by
        rw [ContDiffMapSupportedIn.seminorm_le_iff (𝕜 := ℝ) hB i f]
        intro _ x hx
        exact h_deriv_bound i hi x hx
      exact h_real
    exact h_le_nn
  have h_mul := mul_le_mul_of_nonneg_left h_sup (NNReal.coe_nonneg C)
  exact (h_bound f).trans h_mul

def applySmoothSupportedIn (T : 𝓓'(Ω_n, ℂ)) (_ : HasCompactSupport Ω_n T)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V : Opens (Fin n → ℝ)) (_ : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (_ : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    𝓓_{K}(Fin n → ℝ, ℝ) where
  toFun := fun x => χ.toFun x * ψ x
  contDiff' := ContDiff.mul χ.contDiff' hψ
  zero_on_compl' := by
    intro x hx
    have h_not_tsupp : x ∉ tsupport χ := hx
    have h_zero : χ.toFun x = 0 := by
      by_contra h_ne
      exact h_not_tsupp (subset_tsupport χ h_ne)
    dsimp only
    rw [h_zero, zero_mul]
    rfl

lemma ofSupportedIn_applySmoothSupportedIn (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    TestFunction.ofSupportedIn (K := K) χ.tsupport_subset'
      (applySmoothSupportedIn Ω_n T hT ψ hψ V hV χ hχ_one) =
      applySmoothFun Ω_n T hT ψ hψ V hV χ hχ_one := by
  ext x
  rfl

lemma applySmooth_bound
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∃ (s : Finset ℕ) (C : ℝ≥0), ∀ (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
      (B : ℝ) (_ : 0 ≤ B),
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * ψ y) x‖ ≤ B) →
      ‖applySmooth Ω_n T hT ψ hψ V hV χ hχ_one‖ ≤ (C : ℝ) * B := by
  let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
  rcases distribution_iteratedFDeriv_bound Ω_n T K χ.tsupport_subset' with ⟨s, C, h_bound⟩
  refine ⟨s, C, ?_⟩
  intro ψ hψ B hB h_deriv
  dsimp [applySmooth]
  rw [← ofSupportedIn_applySmoothSupportedIn Ω_n T hT ψ hψ V hV χ hχ_one]
  exact h_bound (applySmoothSupportedIn Ω_n T hT ψ hψ V hV χ hχ_one) B hB h_deriv

noncomputable def applySmoothComplex (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (ψ : (Fin n → ℝ) → ℂ) (hψ_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).re))
    (hψ_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).im))
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) : ℂ :=
  let ψ_re := fun x => (ψ x).re
  let ψ_im := fun x => (ψ x).im
  applySmooth Ω_n T hT ψ_re hψ_re V hV χ hχ_one +
    Complex.I * applySmooth Ω_n T hT ψ_im hψ_im V hV χ hχ_one

lemma applySmoothComplex_bound
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    let K : Compacts (Fin n → ℝ) := ⟨tsupport χ, χ.hasCompactSupport'⟩
    ∃ (s : Finset ℕ) (C : ℝ≥0), ∀ (ψ : (Fin n → ℝ) → ℂ)
      (hψ_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).re))
      (hψ_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).im))
      (B : ℝ) (_ : 0 ≤ B),
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (ψ y).re) x‖ ≤ B) →
      (∀ i ∈ s, ∀ x ∈ (K : Set (Fin n → ℝ)),
        ‖iteratedFDeriv ℝ i (fun y => χ.toFun y * (ψ y).im) x‖ ≤ B) →
      ‖applySmoothComplex Ω_n T hT ψ hψ_re hψ_im V hV χ hχ_one‖ ≤ (2 * (C : ℝ)) * B := by
  rcases applySmooth_bound Ω_n T hT V hV χ hχ_one with ⟨s, C, h_bound⟩
  refine ⟨s, C, ?_⟩
  intro ψ hψ_re hψ_im B hB h_re h_im
  dsimp [applySmoothComplex]
  have h_norm := norm_add_le (applySmooth Ω_n T hT (fun x => (ψ x).re) hψ_re V hV χ hχ_one)
    (Complex.I * applySmooth Ω_n T hT (fun x => (ψ x).im) hψ_im V hV χ hχ_one)
  have h_I : ‖Complex.I * applySmooth Ω_n T hT (fun x => (ψ x).im) hψ_im V hV χ hχ_one‖ =
      ‖applySmooth Ω_n T hT (fun x => (ψ x).im) hψ_im V hV χ hχ_one‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [h_I] at h_norm
  have h1 := h_bound (fun x => (ψ x).re) hψ_re B hB h_re
  have h2 := h_bound (fun x => (ψ x).im) hψ_im B hB h_im
  linarith

lemma applySmoothComplex_add (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (f g : (Fin n → ℝ) → ℂ)
    (hf_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).re))
    (hf_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).im))
    (hg_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).re))
    (hg_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).im)) :
    applySmoothComplex Ω_n T hT (fun x => f x + g x) (hf_re.add hg_re) (hf_im.add hg_im)
      V hV χ hχ_one =
      applySmoothComplex Ω_n T hT f hf_re hf_im V hV χ hχ_one +
      applySmoothComplex Ω_n T hT g hg_re hg_im V hV χ hχ_one := by
  dsimp [applySmoothComplex]
  rw [applySmooth_add Ω_n T hT (fun x => (f x).re) (fun x => (g x).re) hf_re hg_re V hV χ hχ_one]
  rw [applySmooth_add Ω_n T hT (fun x => (f x).im) (fun x => (g x).im) hf_im hg_im V hV χ hχ_one]
  ring

lemma applySmoothComplex_sub (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (f g : (Fin n → ℝ) → ℂ)
    (hf_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).re))
    (hf_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).im))
    (hg_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).re))
    (hg_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).im)) :
    applySmoothComplex Ω_n T hT (fun x => f x - g x) (hf_re.sub hg_re) (hf_im.sub hg_im)
      V hV χ hχ_one =
      applySmoothComplex Ω_n T hT f hf_re hf_im V hV χ hχ_one -
      applySmoothComplex Ω_n T hT g hg_re hg_im V hV χ hχ_one := by
  dsimp [applySmoothComplex]
  rw [applySmooth_sub Ω_n T hT (fun x => (f x).re) (fun x => (g x).re) hf_re hg_re V hV χ hχ_one]
  rw [applySmooth_sub Ω_n T hT (fun x => (f x).im) (fun x => (g x).im) hf_im hg_im V hV χ hχ_one]
  ring

lemma applySmoothComplex_sub_sub
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (f₁ f₂ f₃ : (Fin n → ℝ) → ℂ)
    (hf₁_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₁ x).re))
    (hf₁_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₁ x).im))
    (hf₂_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₂ x).re))
    (hf₂_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₂ x).im))
    (hf₃_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₃ x).re))
    (hf₃_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f₃ x).im)) :
    applySmoothComplex Ω_n T hT (fun x => f₁ x - f₂ x - f₃ x)
      (((hf₁_re.sub hf₂_re).sub hf₃_re)) (((hf₁_im.sub hf₂_im).sub hf₃_im)) V hV χ hχ_one =
      applySmoothComplex Ω_n T hT f₁ hf₁_re hf₁_im V hV χ hχ_one -
      applySmoothComplex Ω_n T hT f₂ hf₂_re hf₂_im V hV χ hχ_one -
      applySmoothComplex Ω_n T hT f₃ hf₃_re hf₃_im V hV χ hχ_one := by
  have h1 := applySmoothComplex_sub Ω_n T hT V hV χ hχ_one (fun x => f₁ x - f₂ x) f₃
    (hf₁_re.sub hf₂_re) (hf₁_im.sub hf₂_im) hf₃_re hf₃_im
  have h2 := applySmoothComplex_sub Ω_n T hT V hV χ hχ_one f₁ f₂ hf₁_re hf₁_im hf₂_re hf₂_im
  rw [h1, h2]

lemma applySmoothComplex_const_mul
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (c : ℂ) (ψ : (Fin n → ℝ) → ℂ)
    (hψ_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).re))
    (hψ_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).im))
    (hcψ_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (c * ψ x).re))
    (hcψ_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (c * ψ x).im)) :
    applySmoothComplex Ω_n T hT (fun x => c * ψ x) hcψ_re hcψ_im V hV χ hχ_one =
    c * applySmoothComplex Ω_n T hT ψ hψ_re hψ_im V hV χ hχ_one := by
  dsimp [applySmoothComplex]
  have h_re_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => c.re * (ψ x).re - c.im * (ψ x).im) :=
    (contDiff_const.mul hψ_re).sub (contDiff_const.mul hψ_im)
  have h_im_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => c.re * (ψ x).im + c.im * (ψ x).re) :=
    (contDiff_const.mul hψ_im).add (contDiff_const.mul hψ_re)
  have h1 : applySmooth Ω_n T hT (fun x => (c * ψ x).re) hcψ_re V hV χ hχ_one =
      applySmooth Ω_n T hT (fun x => c.re * (ψ x).re - c.im * (ψ x).im)
        h_re_diff V hV χ hχ_one := by
    apply applySmooth_congr Ω_n T hT _ _ _ _ (fun x => by simp [Complex.mul_re])
  have h2 : applySmooth Ω_n T hT (fun x => (c * ψ x).im) hcψ_im V hV χ hχ_one =
      applySmooth Ω_n T hT (fun x => c.re * (ψ x).im + c.im * (ψ x).re)
        h_im_diff V hV χ hχ_one := by
    apply applySmooth_congr Ω_n T hT _ _ _ _ (fun x => by simp [Complex.mul_im])
  rw [h1, h2]
  rw [applySmooth_sub Ω_n T hT _ _ (contDiff_const.mul hψ_re) (contDiff_const.mul hψ_im)
    V hV χ hχ_one]
  rw [applySmooth_add Ω_n T hT _ _ (contDiff_const.mul hψ_im) (contDiff_const.mul hψ_re)
    V hV χ hχ_one]
  rw [applySmooth_smul Ω_n T hT c.re _ hψ_re V hV χ hχ_one]
  rw [applySmooth_smul Ω_n T hT c.im _ hψ_im V hV χ hχ_one]
  rw [applySmooth_smul Ω_n T hT c.re _ hψ_im V hV χ hχ_one]
  rw [applySmooth_smul Ω_n T hT c.im _ hψ_re V hV χ hχ_one]
  simp only [Complex.real_smul]
  conv_rhs =>
    rw [show c = (c.re : ℂ) + (c.im : ℂ) * Complex.I from (Complex.re_add_im c).symm]
  have h_I_sq := Complex.I_sq
  linear_combination
    -((c.im : ℂ) * applySmooth Ω_n T hT (fun x => (ψ x).im) hψ_im V hV χ hχ_one) * h_I_sq

lemma applySmoothComplex_zero
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    applySmoothComplex Ω_n T hT (fun _ => 0) contDiff_const contDiff_const V hV χ hχ_one = 0 := by
  dsimp [applySmoothComplex]
  have h := applySmooth_zero Ω_n T hT V hV χ hχ_one
  rw [h]
  simp

open Finset

lemma applySmoothComplex_sum {ι : Type*} (s : Finset ι)
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (f : ι → (Fin n → ℝ) → ℂ)
    (hf_re : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f i x).re))
    (hf_im : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f i x).im))
    (hsum_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (∑ i ∈ s, f i x).re))
    (hsum_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (∑ i ∈ s, f i x).im))
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    applySmoothComplex Ω_n T hT (fun x => ∑ i ∈ s, f i x) hsum_re hsum_im V hV χ hχ_one =
      ∑ i ∈ s, applySmoothComplex Ω_n T hT (f i) (hf_re i) (hf_im i) V hV χ hχ_one := by
  dsimp [applySmoothComplex]
  have h_re_eq : (fun x => (∑ i ∈ s, f i x).re) = fun x => ∑ i ∈ s, (f i x).re := by
    ext x
    simp only [Complex.re_sum]
  have h_im_eq : (fun x => (∑ i ∈ s, f i x).im) = fun x => ∑ i ∈ s, (f i x).im := by
    ext x
    simp only [Complex.im_sum]
  have h_re_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ i ∈ s, (f i x).re) := by
    apply ContDiff.sum
    intro i _
    exact hf_re i
  have h_im_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ i ∈ s, (f i x).im) := by
    apply ContDiff.sum
    intro i _
    exact hf_im i
  have h1 : applySmooth Ω_n T hT (fun x => (∑ i ∈ s, f i x).re) hsum_re V hV χ hχ_one =
      ∑ i ∈ s, applySmooth Ω_n T hT (fun x => (f i x).re) (hf_re i) V hV χ hχ_one := by
    rw [applySmooth_congr Ω_n T hT _ _ hsum_re h_re_diff (congrFun h_re_eq) V hV χ hχ_one]
    exact applySmooth_sum Ω_n s T hT (fun i x => (f i x).re) hf_re h_re_diff V hV χ hχ_one
  have h2 : applySmooth Ω_n T hT (fun x => (∑ i ∈ s, f i x).im) hsum_im V hV χ hχ_one =
      ∑ i ∈ s, applySmooth Ω_n T hT (fun x => (f i x).im) (hf_im i) V hV χ hχ_one := by
    rw [applySmooth_congr Ω_n T hT _ _ hsum_im h_im_diff (congrFun h_im_eq) V hV χ hχ_one]
    exact applySmooth_sum Ω_n s T hT (fun i x => (f i x).im) hf_im h_im_diff V hV χ hχ_one
  rw [h1, h2]
  rw [mul_sum, ← sum_add_distrib]

lemma applySmoothComplex_congr (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (f g : (Fin n → ℝ) → ℂ)
    (hf_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).re))
    (hf_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (f x).im))
    (hg_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).re))
    (hg_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (g x).im))
    (h_eq : ∀ x, f x = g x)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    applySmoothComplex Ω_n T hT f hf_re hf_im V hV χ hχ_one =
      applySmoothComplex Ω_n T hT g hg_re hg_im V hV χ hχ_one := by
  dsimp [applySmoothComplex]
  have h_re : applySmooth Ω_n T hT (fun x => (f x).re) hf_re V hV χ hχ_one =
      applySmooth Ω_n T hT (fun x => (g x).re) hg_re V hV χ hχ_one :=
    applySmooth_congr Ω_n T hT _ _ hf_re hg_re (fun x => by rw [h_eq x]) V hV χ hχ_one
  have h_im : applySmooth Ω_n T hT (fun x => (f x).im) hf_im V hV χ hχ_one =
      applySmooth Ω_n T hT (fun x => (g x).im) hg_im V hV χ hχ_one :=
    applySmooth_congr Ω_n T hT _ _ hf_im hg_im (fun x => by rw [h_eq x]) V hV χ hχ_one
  rw [h_re, h_im]

lemma x_i_smooth (i : Fin n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) => (x i : ℂ)) := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) => x i) :=
    contDiff_pi.mp contDiff_id i
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (y : ℝ) => (y : ℂ)) :=
    ContinuousLinearMap.contDiff Complex.ofRealCLM
  exact h2.comp h1

lemma exp_izx_smooth (z : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))) := by
  apply ContDiff.cexp
  apply ContDiff.mul
  · exact contDiff_const
  · apply ContDiff.sum
    intro i _
    apply ContDiff.mul
    · exact contDiff_const
    · exact x_i_smooth i

lemma exp_izx_re_smooth (z : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => (Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))).re) := by
  exact Complex.reCLM.contDiff.comp (exp_izx_smooth z)

lemma exp_izx_im_smooth (z : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => (Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))).im) := by
  exact Complex.imCLM.contDiff.comp (exp_izx_smooth z)

lemma x_mul_exp_izx_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => (x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))) :=
  (x_i_smooth k).mul (exp_izx_smooth z)

lemma x_mul_exp_izx_re_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => ((x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))).re) :=
  Complex.reCLM.contDiff.comp (x_mul_exp_izx_smooth z k)

lemma x_mul_exp_izx_im_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun (x : Fin n → ℝ) => ((x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))).im) :=
  Complex.imCLM.contDiff.comp (x_mul_exp_izx_smooth z k)

noncomputable def FourierLaplaceDeriv (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (k : Fin n) (z : Fin n → ℂ) : ℂ :=
  let x_e_izx := fun (x : Fin n → ℝ) =>
    (x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))
  (-Complex.I) * applySmoothComplex Ω_n T hT x_e_izx (x_mul_exp_izx_re_smooth z k)
    (x_mul_exp_izx_im_smooth z k) V hV χ hχ_one

noncomputable def FourierLaplaceTotalDeriv (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) (z : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ k, (ContinuousLinearMap.proj k).smulRight (FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z)

lemma FourierLaplaceTotalDeriv_apply (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) (z : Fin n → ℂ)
    (h : Fin n → ℂ) :
    FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z h =
      ∑ k, h k * FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z := by
  dsimp [FourierLaplaceTotalDeriv]
  simp only [_root_.sum_apply, smulRight_apply, proj_apply, smul_eq_mul]

noncomputable def FourierLaplaceTransform (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) (z : Fin n → ℂ) : ℂ :=
  let e_izx := fun (x : Fin n → ℝ) => Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))
  applySmoothComplex Ω_n T hT e_izx (exp_izx_re_smooth z) (exp_izx_im_smooth z) V hV χ hχ_one

lemma fourier_diff_zero (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (hn : n = 0) :
    Differentiable ℂ (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) := by
  intro z
  have h_subsingleton : Subsingleton (Fin n → ℂ) := by
    subst hn
    infer_instance
  have h_const : ∀ w : Fin n → ℂ, w = z := fun w => Subsingleton.elim w z
  have h_eq : (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) =
      fun _ => FourierLaplaceTransform Ω_n T hT V hV χ hχ_one z := by
    ext w
    rw [h_const w]
  rw [h_eq]
  exact differentiableAt_const _

lemma applySmooth_empty_support (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (h_supp : Distribution.support Ω_n T = ∅)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    applySmooth Ω_n T hT ψ hψ V hV χ hχ_one = 0 := by
  dsimp [applySmooth]
  apply vanishing_on_disjoint_support
  intro x hx
  simp only [h_supp, sdiff_empty]
  exact (applySmoothFun Ω_n T hT ψ hψ V hV χ hχ_one).tsupport_subset' hx

lemma applySmoothComplex_empty_support (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (h_supp : Distribution.support Ω_n T = ∅)
    (ψ : (Fin n → ℝ) → ℂ)
    (hψ_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).re))
    (hψ_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (ψ x).im))
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) :
    applySmoothComplex Ω_n T hT ψ hψ_re hψ_im V hV χ hχ_one = 0 := by
  dsimp [applySmoothComplex]
  rw [applySmooth_empty_support Ω_n T hT h_supp _ hψ_re V hV χ hχ_one]
  rw [applySmooth_empty_support Ω_n T hT h_supp _ hψ_im V hV χ hχ_one]
  simp

lemma fourier_laplace_empty_support (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (h_supp : Distribution.support Ω_n T = ∅)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1) (z : Fin n → ℂ) :
    HasFDerivAt (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one)
      (FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z) z := by
  have h_flt : (FourierLaplaceTransform Ω_n T hT V hV χ hχ_one) = fun _ => 0 := by
    ext w
    dsimp [FourierLaplaceTransform]
    exact applySmoothComplex_empty_support Ω_n T hT h_supp _ _ _ V hV χ hχ_one
  have h_deriv : FourierLaplaceTotalDeriv Ω_n T hT V hV χ hχ_one z = 0 := by
    ext h
    rw [FourierLaplaceTotalDeriv_apply]
    have h_k : ∀ k, FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z = 0 := by
      intro k
      dsimp [FourierLaplaceDeriv]
      rw [applySmoothComplex_empty_support Ω_n T hT h_supp _ _ _ V hV χ hχ_one]
      ring
    simp [h_k]
  rw [h_flt, h_deriv]
  exact hasFDerivAt_const (𝕜 := ℂ) 0 z

noncomputable def expTaylorRem (z h : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (∑ i, (z i + h i) * (x i : ℂ))) -
  Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) -
  (∑ k, h k * ((-Complex.I * (x k : ℂ)) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))))

lemma expTaylorRem_zero (z : Fin n → ℂ) (x : Fin n → ℝ) :
    expTaylorRem z 0 x = 0 := by
  dsimp [expTaylorRem]
  simp

lemma expTaylorRem_factor (z h : Fin n → ℂ) (x : Fin n → ℝ) :
    expTaylorRem z h x =
      Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) *
        (Complex.exp (-Complex.I * (∑ i, h i * (x i : ℂ))) - 1 -
          (-Complex.I * (∑ i, h i * (x i : ℂ)))) := by
  dsimp [expTaylorRem]
  have h_add : (-Complex.I * (∑ i, (z i + h i) * (x i : ℂ))) =
      (-Complex.I * (∑ i, z i * (x i : ℂ))) + (-Complex.I * (∑ i, h i * (x i : ℂ))) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  rw [h_add, Complex.exp_add]
  have h_sum :
      (∑ k, h k * ((-Complex.I * (x k : ℂ)) *
        Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))) =
      Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) *
        (-Complex.I * (∑ i, h i * (x i : ℂ))) := by
    calc ∑ k, h k * ((-Complex.I * (x k : ℂ)) *
          Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))
      _ = ∑ k, (Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) * -Complex.I) *
            (h k * (x k : ℂ)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) * -Complex.I) *
            (∑ k, h k * (x k : ℂ)) := by
        rw [← Finset.mul_sum]
      _ = Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))) *
            (-Complex.I * (∑ i, h i * (x i : ℂ))) := by
        ring
  rw [h_sum]
  ring

lemma exp_two_rem (u : ℂ) :
    ‖Complex.exp u - 1 - u‖ ≤ ‖u‖^2 * Real.exp ‖u‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 2
  have h_sum : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ)) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [h_sum] at h
  have h_eq : Complex.exp u - (1 + u) = Complex.exp u - 1 - u := by ring
  rw [h_eq] at h
  exact h

lemma expTaylorRem_smooth (z h : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) => expTaylorRem z h x) := by
  dsimp [expTaylorRem]
  apply ContDiff.sub
  · apply ContDiff.sub
    · exact exp_izx_smooth (z + h)
    · exact exp_izx_smooth z
  · apply ContDiff.sum
    intro k _
    apply ContDiff.mul
    · exact contDiff_const
    · apply ContDiff.mul
      · apply ContDiff.mul
        · exact contDiff_const
        · exact x_i_smooth k
      · exact exp_izx_smooth z

lemma expTaylorRem_re_smooth (z h : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) => (expTaylorRem z h x).re) :=
  Complex.reCLM.contDiff.comp (expTaylorRem_smooth z h)

lemma expTaylorRem_im_smooth (z h : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) => (expTaylorRem z h x).im) :=
  Complex.imCLM.contDiff.comp (expTaylorRem_smooth z h)

lemma norm_re_iteratedFDeriv_le (i : ℕ) (f : (Fin n → ℝ) → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ i (fun y => (f y).re) x‖ ≤ ‖iteratedFDeriv ℝ i f x‖ := by
  have h_comp : (fun y => (f y).re) = Complex.reCLM ∘ f := rfl
  rw [h_comp]
  have h_diff : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x := hf.contDiffAt
  have h_le : (i : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.reCLM h_diff h_le]
  have h_le :=
    ContinuousLinearMap.norm_compContinuousMultilinearMap_le Complex.reCLM
      (iteratedFDeriv ℝ i f x)
  have h_norm : ‖Complex.reCLM‖ = 1 := Complex.reCLM_norm
  calc ‖Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ i f x)‖
    _ ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ i f x‖ := h_le
    _ = 1 * ‖iteratedFDeriv ℝ i f x‖ := by rw [h_norm]
    _ = ‖iteratedFDeriv ℝ i f x‖ := one_mul _

lemma norm_im_iteratedFDeriv_le (i : ℕ) (f : (Fin n → ℝ) → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ i (fun y => (f y).im) x‖ ≤ ‖iteratedFDeriv ℝ i f x‖ := by
  have h_comp : (fun y => (f y).im) = Complex.imCLM ∘ f := rfl
  rw [h_comp]
  have h_diff : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x := hf.contDiffAt
  have h_le : (i : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.imCLM h_diff h_le]
  have h_le :=
    ContinuousLinearMap.norm_compContinuousMultilinearMap_le Complex.imCLM
      (iteratedFDeriv ℝ i f x)
  have h_norm : ‖Complex.imCLM‖ = 1 := Complex.imCLM_norm
  calc ‖Complex.imCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ i f x)‖
    _ ≤ ‖Complex.imCLM‖ * ‖iteratedFDeriv ℝ i f x‖ := h_le
    _ = 1 * ‖iteratedFDeriv ℝ i f x‖ := by rw [h_norm]
    _ = ‖iteratedFDeriv ℝ i f x‖ := one_mul _

lemma chi_mul_rem_smooth (Ω_n : Opens (Fin n → ℝ)) (χ : 𝓓(Ω_n, ℝ)) (z h : Fin n → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (χ.toFun y : ℂ) * expTaylorRem z h y) := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (χ.toFun y : ℂ)) := by
    have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ.toFun := χ.contDiff' (n := ⊤)
    exact (ContinuousLinearMap.contDiff Complex.ofRealCLM).comp hχ
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (expTaylorRem z h) :=
    expTaylorRem_smooth z h
  exact h1.mul h2

noncomputable def deriv_k_term (z : Fin n → ℂ) (k : Fin n) (x : Fin n → ℝ) : ℂ :=
  (-Complex.I * (x k : ℂ)) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))

lemma deriv_k_term_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => deriv_k_term z k x) := by
  dsimp [deriv_k_term]
  apply ContDiff.mul
  · apply ContDiff.mul
    · exact contDiff_const
    · exact x_i_smooth k
  · exact exp_izx_smooth z

lemma deriv_k_term_re_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (deriv_k_term z k x).re) :=
  Complex.reCLM.contDiff.comp (deriv_k_term_smooth z k)

lemma deriv_k_term_im_smooth (z : Fin n → ℂ) (k : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (deriv_k_term z k x).im) :=
  Complex.imCLM.contDiff.comp (deriv_k_term_smooth z k)

lemma fourier_laplace_deriv_eq
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (z : Fin n → ℂ) (k : Fin n) :
    FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z =
    applySmoothComplex Ω_n T hT (deriv_k_term z k)
      (deriv_k_term_re_smooth z k) (deriv_k_term_im_smooth z k) V hV χ hχ_one := by
  dsimp [FourierLaplaceDeriv]
  have h_re : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) =>
      (-Complex.I * ((x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))).re) :=
    Complex.reCLM.contDiff.comp
      ((contDiff_const (c := -Complex.I)).mul (x_mul_exp_izx_smooth z k))
  have h_im : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun (x : Fin n → ℝ) =>
      (-Complex.I * ((x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))).im) :=
    Complex.imCLM.contDiff.comp
      ((contDiff_const (c := -Complex.I)).mul (x_mul_exp_izx_smooth z k))
  have h_const := applySmoothComplex_const_mul Ω_n T hT V hV χ hχ_one (-Complex.I)
    (fun (x : Fin n → ℝ) => (x k : ℂ) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ))))
    (x_mul_exp_izx_re_smooth z k) (x_mul_exp_izx_im_smooth z k)
    h_re h_im
  rw [← h_const]
  apply applySmoothComplex_congr Ω_n T hT _ _ h_re h_im
    (deriv_k_term_re_smooth z k) (deriv_k_term_im_smooth z k) (fun x => by
    dsimp [deriv_k_term]
    ring)

lemma fourier_laplace_deriv_term
    (T : 𝓓'(Ω_n, ℂ)) (hT : HasCompactSupport Ω_n T)
    (V : Opens (Fin n → ℝ)) (hV : Distribution.support Ω_n T ⊆ (V : Set (Fin n → ℝ)))
    (χ : 𝓓(Ω_n, ℝ)) (hχ_one : ∀ x ∈ (V : Set (Fin n → ℝ)), χ x = 1)
    (z : Fin n → ℂ) (k : Fin n) (c : ℂ) :
    c * FourierLaplaceDeriv Ω_n T hT V hV χ hχ_one k z =
    applySmoothComplex Ω_n T hT (fun x => c * deriv_k_term z k x)
      (Complex.reCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
      (Complex.imCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
      V hV χ hχ_one := by
  rw [fourier_laplace_deriv_eq]
  have h_const := applySmoothComplex_const_mul Ω_n T hT V hV χ hχ_one c
    (deriv_k_term z k) (deriv_k_term_re_smooth z k) (deriv_k_term_im_smooth z k)
    (Complex.reCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
    (Complex.imCLM.contDiff.comp (contDiff_const.mul (deriv_k_term_smooth z k)))
  rw [h_const]


end Distribution
