import QFT.Wightman.Framework
import QFT.Wightman.ExtendedTube
import Math.SCV.DistributionEOW
import Math.SCV.HolomorphicExtension
import QFT.Wightman.BHW.SpinorContinuation

namespace QFT
open Geometry Geometry.MatrixAnalysis
open Complex Topology Filter Set
open scoped Matrix MatrixNormed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open MeasureTheory

lemma sigma_pt_mul_self (R : HolomorphicLorentzRep ι) :
    R.σ (-1, 1) * R.σ (-1, 1) = 1 := by
  rw [← map_mul]
  have h : ((-1 : SL2C), (1 : SL2C)) * ((-1 : SL2C), (1 : SL2C)) = 1 := by
    ext1 <;> simp
  rw [h, map_one]

lemma sum_prod_sigma_pt_involution (R : HolomorphicLorentzRep ι)
    (n : ℕ) (F : (Fin n → ι) → ℂ) (α : Fin n → ι) :
    (∑ β : Fin n → ι, (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) *
      (∑ γ : Fin n → ι, (∏ i : Fin n, R.σ (-1, 1) (β i) (γ i)) * F γ)) = F α := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h_orth : ∀ γ : Fin n → ι,
      (∑ β : Fin n → ι,
        (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) *
        (∏ i : Fin n, R.σ (-1, 1) (β i) (γ i))) =
      if α = γ then 1 else 0 := by
    intro γ
    simp_rw [← Finset.prod_mul_distrib]
    have h_sum_prod := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
      (fun i b => R.σ (-1, 1) (α i) b * R.σ (-1, 1) b (γ i))).symm
    rw [Fintype.piFinset_univ] at h_sum_prod
    rw [h_sum_prod]
    have h_entry : ∀ i : Fin n,
        (∑ b : ι, R.σ (-1, 1) (α i) b * R.σ (-1, 1) b (γ i)) =
          (1 : Matrix ι ι ℂ) (α i) (γ i) := by
      intro i
      have h_sq := congrFun (congrFun (sigma_pt_mul_self R) (α i)) (γ i)
      simpa [Matrix.mul_apply] using h_sq
    simp_rw [h_entry]
    by_cases h : α = γ
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ γ i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  have h_term : ∀ γ : Fin n → ι,
      (∑ β : Fin n → ι,
        (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) *
        (∏ i : Fin n, R.σ (-1, 1) (β i) (γ i)) * F γ) =
      (if α = γ then 1 else 0) * F γ := by
    intro γ
    rw [← Finset.sum_mul, h_orth γ]
  simp_rw [h_term]
  simp

theorem entire_H_rev_of_tube_pct (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E)
    (h_pct : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n →
      E.H n α (-(z ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) z)
    (n : ℕ) (α : Fin n → ι) (w : Fin n → Fin 4 → ℂ) :
    E.H n α w = η ^ (n * (n - 1) / 2) * E.H n (α ∘ Fin.rev) (w ∘ Fin.rev) := by
  let negRevCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => -(z ∘ Fin.rev)
        map_add' := fun x y => by ext i μ; simp [add_comm]
        map_smul' := fun c x => by ext i μ; simp }
  have hlhs : AnalyticOnNhd ℂ (fun z => E.H n α (negRevCLM z)) Set.univ := fun z _ =>
    (h_entire n α (negRevCLM z)).comp (negRevCLM.analyticAt z)
  have hrhs : AnalyticOnNhd ℂ
      (fun z => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) z) Set.univ :=
    fun z _ => analyticAt_const.mul
      (fintype_sum_analyticAt _ z (fun β => analyticAt_const.mul (h_entire n (β ∘ Fin.rev) z)))
  let z₀ := tubeBasePoint n
  have hz₀ : z₀ ∈ forward_tube_n n := tubeBasePoint_mem_forward_tube_n n
  have h_ev : (fun z => E.H n α (negRevCLM z)) =ᶠ[𝓝 z₀]
      (fun z => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) z) := by
    filter_upwards [(forward_tube_n_isOpen n).mem_nhds hz₀] with z hz
    exact h_pct n α z hz
  have h_all := hlhs.eqOn_of_preconnected_of_eventuallyEq hrhs isPreconnected_univ
    (Set.mem_univ z₀) h_ev (Set.mem_univ (-(w ∘ Fin.rev)))
  dsimp [negRevCLM] at h_all
  rw [neg_rev_involutive n w] at h_all
  rw [h_all]
  congr 1
  have h_expand : ∀ β : Fin n → ι,
      E.H n (β ∘ Fin.rev) (-(w ∘ Fin.rev)) =
        ∑ γ : Fin n → ι, (∏ i, R.σ (-1, 1) (β i) (γ i)) * E.H n (γ ∘ Fin.rev) (w ∘ Fin.rev) := by
    intro β
    rw [entire_H_neg_eq_sum_sigma_pt R W E h_entire h_cov n (w ∘ Fin.rev) (β ∘ Fin.rev),
        sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun γ => E.H n γ (w ∘ Fin.rev)) β]
  simp_rw [h_expand]
  exact sum_prod_sigma_pt_involution R n (fun γ => E.H n (γ ∘ Fin.rev) (w ∘ Fin.rev)) α

def TubePTScalar (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι} (E : TubeExtension W) :
    Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n →
    ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n β z = E.H n α z

lemma tubePTScalar_of_sigma_pt_eq_one (R : HolomorphicLorentzRep ι)
    (hσ : R.σ (-1, 1) = 1) {W : WightmanFamily ι} (E : TubeExtension W) :
    TubePTScalar R E := by
  intro n α z _hz
  rw [hσ]
  have h_prod : ∀ β : Fin n → ι,
      (∏ i : Fin n, (1 : Matrix ι ι ℂ) (α i) (β i)) = if α = β then 1 else 0 := by
    intro β
    by_cases h : α = β
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  simp_rw [h_prod, ite_mul, one_mul, zero_mul]
  simp

lemma tubePTScalar_of_sigma_pt_eq_neg_one_fermion (R : HolomorphicLorentzRep ι)
    (hσ : R.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix ι ι ℂ))
    (hε : R.HasSpinParity (-1))
    {W : WightmanFamily ι} (E : TubeExtension W) (h_cov : TubeCovariant R E) :
    TubePTScalar R E := by
  intro n α z hz
  have h_prod : ∀ β : Fin n → ι,
      (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) = if α = β then (-1 : ℂ) ^ n else 0 := by
    intro β
    rw [hσ]
    by_cases h : α = β
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])
  simp_rw [h_prod, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Even.neg_one_pow hn, one_mul]
  · rw [tube_eq_zero_of_odd_fermion R W E h_cov hε n hn z hz α, mul_zero]

lemma tubePTScalar_trivialRep {W : WightmanFamily Unit} (E : TubeExtension W) :
    TubePTScalar trivialRep E :=
  tubePTScalar_of_sigma_pt_eq_one trivialRep rfl E

lemma tubePTScalar_leftWeylRep {W : WightmanFamily (Fin 2)} (E : TubeExtension W)
    (h_cov : TubeCovariant leftWeylRep E) :
    TubePTScalar leftWeylRep E :=
  tubePTScalar_of_sigma_pt_eq_neg_one_fermion leftWeylRep
    (by
      change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      simp [Matrix.SpecialLinearGroup.coe_neg])
    leftWeylRep_spinParity E h_cov

theorem analyticOnNhd_univ_eq_of_schwartz_integral_eq
    (n : ℕ) {G₁ G₂ : (Fin n → Fin 4 → ℂ) → ℂ}
    (hG₁ : AnalyticOnNhd ℂ G₁ Set.univ) (hG₂ : AnalyticOnNhd ℂ G₂ Set.univ)
    (h_int : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      (∫ x : Fin n → Fin 4 → ℝ, G₁ (coeReal n x) * f x) =
        ∫ x : Fin n → Fin 4 → ℝ, G₂ (coeReal n x) * f x)
    (z : Fin n → Fin 4 → ℂ) :
    G₁ z = G₂ z := by
  let F₁ : (Fin (n * 4) → ℂ) → ℂ := fun w => G₁ ((spacetimeFlatCLE_C n).symm w)
  let F₂ : (Fin (n * 4) → ℂ) → ℂ := fun w => G₂ ((spacetimeFlatCLE_C n).symm w)
  have hF₁_an : AnalyticOnNhd ℂ F₁ Set.univ := fun w _ =>
    (hG₁ _ (Set.mem_univ _)).comp ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  have hF₂_an : AnalyticOnNhd ℂ F₂ Set.univ := fun w _ =>
    (hG₂ _ (Set.mem_univ _)).comp ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  have hF₁_cont : Continuous F₁ :=
    continuous_iff_continuousAt.mpr (fun w => (hF₁_an w (Set.mem_univ w)).continuousAt)
  have hF₂_cont : Continuous F₂ :=
    continuous_iff_continuousAt.mpr (fun w => (hF₂_an w (Set.mem_univ w)).continuousAt)
  let g₁ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₁ (fun p => (u p : ℂ))
  let g₂ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₂ (fun p => (u p : ℂ))
  have hg₁_cont : Continuous g₁ :=
    hF₁_cont.comp (continuous_pi fun p => Complex.continuous_ofReal.comp (continuous_apply p))
  have hg₂_cont : Continuous g₂ :=
    hF₂_cont.comp (continuous_pi fun p => Complex.continuous_ofReal.comp (continuous_apply p))
  let Ω_top : TopologicalSpace.Opens (Fin (n * 4) → ℝ) := ⊤
  have hg₁_loc : LocallyIntegrableOn g₁ Ω_top volume :=
    hg₁_cont.continuousOn.locallyIntegrableOn Ω_top.isOpen.measurableSet
  have hg₂_loc : LocallyIntegrableOn g₂ Ω_top volume :=
    hg₂_cont.continuousOn.locallyIntegrableOn Ω_top.isOpen.measurableSet
  have h_eq_dist : Distribution.EqualOn Ω_top
      (Distribution.ofLocallyIntegrableOn Ω_top g₁)
      (Distribution.ofLocallyIntegrableOn Ω_top g₂) Ω_top subset_rfl := by
    intro φ _hφ
    rw [Distribution.ofLocallyIntegrableOn_apply hg₁_loc,
        Distribution.ofLocallyIntegrableOn_apply hg₂_loc,
        ← integral_comp_spacetimeFlatCLE n, ← integral_comp_spacetimeFlatCLE n]
    let f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
      schwartzFlatCLM n (Distribution.testFunctionToSchwartzCLM Ω_top φ)
    have h1 : (∫ x : Fin n → Fin 4 → ℝ,
        g₁ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) =
        ∫ x : Fin n → Fin 4 → ℝ, G₁ (coeReal n x) * f x := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₁, F₁, f]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      rw [h_symm]
    have h2 : (∫ x : Fin n → Fin 4 → ℝ,
        g₂ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) =
        ∫ x : Fin n → Fin 4 → ℝ, G₂ (coeReal n x) * f x := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₂, F₂, f]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      rw [h_symm]
    rw [h1, h2]
    exact h_int f
  have h_real_eq : EqOn g₁ g₂ (Ω_top : Set (Fin (n * 4) → ℝ)) :=
    Distribution.eqOn_of_equalOn_continuousOn subset_rfl
      hg₁_loc hg₂_loc hg₁_cont.continuousOn hg₂_cont.continuousOn h_eq_dist
  have h_all : EqOn F₁ F₂ Set.univ :=
    Distribution.analyticOnNhd_eqOn_of_real_open isOpen_univ isPreconnected_univ
      hF₁_an hF₂_an isOpen_univ ⟨0, Set.mem_univ 0⟩ (fun _ _ => Set.mem_univ _)
      (fun u _ => h_real_eq (Set.mem_univ u))
  have hz := h_all (Set.mem_univ (spacetimeFlatCLE_C n z))
  dsimp [F₁, F₂] at hz
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hz

noncomputable def schwartzCutoffFun (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (k : ℕ) (x : Fin n → Fin 4 → ℝ) : ℂ :=
  vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • x) * f x

lemma schwartzCutoffFun_hasCompactSupport (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ) :
    HasCompactSupport (schwartzCutoffFun n f k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk_pos
  let e : (Fin n → Fin 4 → ℝ) ≃ₜ (Fin n → Fin 4 → ℝ) :=
    { toFun := fun x => (((k : ℝ) + 1)⁻¹) • x
      invFun := fun x => ((k : ℝ) + 1) • x
      left_inv := fun x => by dsimp; rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
      right_inv := fun x => by dsimp; rw [smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
      continuous_toFun := (continuous_const (y := (((k : ℝ) + 1)⁻¹))).smul continuous_id
      continuous_invFun := (continuous_const (y := ((k : ℝ) + 1))).smul continuous_id }
  have h_bump : HasCompactSupport
      (fun x : Fin n → Fin 4 → ℝ => vladimirov_cutoff_bump_schwartz n x) :=
    ((vladimirovCutoffBump n 1 Real.zero_lt_one).hasCompactSupport).comp_left Complex.ofReal_zero
  have h_comp : HasCompactSupport
      (fun x : Fin n → Fin 4 → ℝ =>
        vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • x)) :=
    h_bump.comp_homeomorph e
  exact h_comp.mul_right

lemma schwartzCutoffFun_contDiff (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (schwartzCutoffFun n f k) := by
  have h_scale : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin n → Fin 4 → ℝ => (((k : ℝ) + 1)⁻¹) • x) :=
    (contDiff_const (c := (((k : ℝ) + 1)⁻¹))).smul contDiff_id
  exact ((vladimirov_cutoff_bump_schwartz n).smooth ⊤ |>.comp h_scale).mul (f.smooth ⊤)

noncomputable def schwartzCutoffSeq (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (schwartzCutoffFun_hasCompactSupport n f k).toSchwartzMap (schwartzCutoffFun_contDiff n f k)

@[simp]
lemma schwartzCutoffSeq_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (k : ℕ) (x : Fin n → Fin 4 → ℝ) :
    schwartzCutoffSeq n f k x =
      vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • x) * f x := rfl

lemma schwartzCutoffSeq_hasCompactSupport (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ) :
    HasCompactSupport (schwartzCutoffSeq n f k : (Fin n → Fin 4 → ℝ) → ℂ) :=
  schwartzCutoffFun_hasCompactSupport n f k

lemma norm_iteratedFDeriv_cutoffDiff_le (n : ℕ) (k i : ℕ) (x : Fin n → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ i
      (fun y : Fin n → Fin 4 → ℝ =>
        vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) - 1) x‖ ≤
      SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) + 1 := by
  let r : ℝ := ((k : ℝ) + 1)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h_le := SchwartzMap.norm_le_seminorm ℝ (vladimirov_cutoff_bump_schwartz n) (r • x)
    calc ‖vladimirov_cutoff_bump_schwartz n (r • x) - 1‖
        ≤ ‖vladimirov_cutoff_bump_schwartz n (r • x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖vladimirov_cutoff_bump_schwartz n (r • x)‖ + 1 := by simp
      _ ≤ SchwartzMap.seminorm ℝ 0 0 (vladimirov_cutoff_bump_schwartz n) + 1 := by linarith
  | succ j =>
    have h_smooth : ContDiff ℝ (j + 1 : ℕ)
        (vladimirov_cutoff_bump_schwartz n : (Fin n → Fin 4 → ℝ) → ℂ) :=
      ((vladimirov_cutoff_bump_schwartz n).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
    have h_const : ContDiff ℝ (j + 1 : ℕ) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) :=
      contDiff_const
    have h_comp_smooth : ContDiff ℝ (j + 1 : ℕ)
        (fun y : Fin n → Fin 4 → ℝ => vladimirov_cutoff_bump_schwartz n (r • y)) :=
      h_smooth.comp ((contDiff_const (c := r)).smul contDiff_id)
    have h_sub : iteratedFDeriv ℝ (j + 1)
        (fun y : Fin n → Fin 4 → ℝ => vladimirov_cutoff_bump_schwartz n (r • y) - 1) x =
        iteratedFDeriv ℝ (j + 1)
          (fun y : Fin n → Fin 4 → ℝ => vladimirov_cutoff_bump_schwartz n (r • y)) x -
          iteratedFDeriv ℝ (j + 1) (fun _ : Fin n → Fin 4 → ℝ => (1 : ℂ)) x :=
      iteratedFDeriv_sub_apply h_comp_smooth.contDiffAt h_const.contDiffAt
    rw [h_sub, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (1 : ℂ), Pi.zero_apply, sub_zero]
    have h_scale := congrFun (iteratedFDeriv_comp_const_smul r h_smooth) x
    rw [h_scale, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr_nonneg]
    have h_pow : r ^ (j + 1) ≤ 1 := pow_le_one₀ hr_nonneg hr_le_one
    have h_sem := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
      (vladimirov_cutoff_bump_schwartz n) (j + 1) (r • x)
    have h_prod :
        r ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) (vladimirov_cutoff_bump_schwartz n) (r • x)‖ ≤
          1 * SchwartzMap.seminorm ℝ 0 (j + 1) (vladimirov_cutoff_bump_schwartz n) :=
      mul_le_mul h_pow h_sem (norm_nonneg _) zero_le_one
    linarith

theorem schwartzCutoffSeq_tendsto (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Tendsto (schwartzCutoffSeq n f) Filter.atTop (𝓝 f) := by
  have h_sub : Tendsto (fun k => schwartzCutoffSeq n f k - f) Filter.atTop (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0]
    rintro ⟨l, m⟩ ε hε
    let C : ℝ := ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) *
        (SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) + 1) *
        SchwartzMap.seminorm ℝ (l + 1) (m - i) f
    have hC_nonneg : 0 ≤ C := by
      refine Finset.sum_nonneg (fun i _ => ?_)
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (apply_nonneg _ _) zero_le_one))
        (apply_nonneg _ _)
    have h_bound_k : ∀ k : ℕ,
        SchwartzMap.seminorm ℝ l m (schwartzCutoffSeq n f k - f) ≤
          C * (((k : ℝ) + 1)⁻¹) := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine SchwartzMap.seminorm_le_bound ℝ l m (schwartzCutoffSeq n f k - f)
        (mul_nonneg hC_nonneg (inv_nonneg.mpr hk_pos.le)) (fun x => ?_)
      by_cases hx : ‖x‖ < (k : ℝ) + 1
      · have h_ev :
            ((schwartzCutoffSeq n f k - f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
              (Fin n → Fin 4 → ℝ) → ℂ) =ᶠ[𝓝 x]
              (fun _ => (0 : ℂ)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show x ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) ((k : ℝ) + 1) by
              simpa [Metric.mem_ball, dist_zero_right] using hx)] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hy_ball : (((k : ℝ) + 1)⁻¹) • y ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hk_pos), inv_mul_lt_iff₀ hk_pos, mul_one]
            exact hy
          have h_one : vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) = 1 := by
            change ((vladimirovCutoffBump n 1 Real.zero_lt_one
              ((((k : ℝ) + 1)⁻¹) • y) : ℝ) : ℂ) = 1
            rw [vladimirov_cutoff_bump_one_of_mem_ball_gen n 1 le_rfl _ hy_ball]
            simp
          change schwartzCutoffSeq n f k y - f y = 0
          rw [schwartzCutoffSeq_apply, h_one, one_mul, sub_self]
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h_ev m).eq_of_nhds,
            iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg hC_nonneg (inv_nonneg.mpr hk_pos.le)
      · push Not at hx
        let g : (Fin n → Fin 4 → ℝ) → ℂ :=
          fun y => vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) - 1
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
          have h_scale : ContDiff ℝ (⊤ : ℕ∞)
              (fun y : Fin n → Fin 4 → ℝ => (((k : ℝ) + 1)⁻¹) • y) :=
            (contDiff_const (c := (((k : ℝ) + 1)⁻¹))).smul contDiff_id
          exact ((vladimirov_cutoff_bump_schwartz n).smooth ⊤ |>.comp h_scale).sub contDiff_const
        have h_fn_eq :
            ((schwartzCutoffSeq n f k - f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
              (Fin n → Fin 4 → ℝ) → ℂ) =
            fun y => g y * f y := by
          ext y
          change vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) * f y - f y =
            (vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) - 1) * f y
          ring
        rw [h_fn_eq]
        have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
          (f := g) (g := (f : (Fin n → Fin 4 → ℝ) → ℂ)) (n := m) (N := (⊤ : ℕ∞))
          hg_smooth (f.smooth ⊤) x (WithTop.coe_le_coe.mpr le_top)
        have h_norm_pow : ‖x‖ ^ l ≤ (((k : ℝ) + 1)⁻¹) * ‖x‖ ^ (l + 1) := by
          rw [le_inv_mul_iff₀ hk_pos]
          have h_mul : ((k : ℝ) + 1) * ‖x‖ ^ l ≤ ‖x‖ * ‖x‖ ^ l :=
            mul_le_mul_of_nonneg_right hx (pow_nonneg (norm_nonneg x) l)
          rwa [pow_succ']
        calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ m (fun y => g y * f y) x‖
            ≤ ((((k : ℝ) + 1)⁻¹) * ‖x‖ ^ (l + 1)) *
                ∑ i ∈ Finset.range (m + 1),
                  (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
                    ‖iteratedFDeriv ℝ (m - i) (f : (Fin n → Fin 4 → ℝ) → ℂ) x‖ :=
              mul_le_mul h_norm_pow h_leib (norm_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hk_pos.le) (pow_nonneg (norm_nonneg x) (l + 1)))
          _ = (((k : ℝ) + 1)⁻¹) *
                ∑ i ∈ Finset.range (m + 1),
                  (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
                    (‖x‖ ^ (l + 1) *
                      ‖iteratedFDeriv ℝ (m - i) (f : (Fin n → Fin 4 → ℝ) → ℂ) x‖) := by
              rw [mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => by ring)
          _ ≤ (((k : ℝ) + 1)⁻¹) * C := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_))
                (inv_nonneg.mpr hk_pos.le)
              have h_gi := norm_iteratedFDeriv_cutoffDiff_le n k i x
              have h_fi := SchwartzMap.le_seminorm ℝ (l + 1) (m - i) f x
              have h1 : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ ≤
                  (m.choose i : ℝ) *
                    (SchwartzMap.seminorm ℝ 0 i (vladimirov_cutoff_bump_schwartz n) + 1) :=
                mul_le_mul_of_nonneg_left h_gi (Nat.cast_nonneg _)
              exact mul_le_mul h1 h_fi
                (mul_nonneg (pow_nonneg (norm_nonneg x) (l + 1)) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _)
                  (add_nonneg (apply_nonneg _ _) zero_le_one))
          _ = C * (((k : ℝ) + 1)⁻¹) := mul_comm _ _
    have h_lim : Tendsto (fun k : ℕ => C * (((k : ℝ) + 1)⁻¹)) Filter.atTop (𝓝 0) := by
      have h_inv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul h_inv
    filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with k hk
    rw [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
    exact (h_bound_k k).trans_lt hk
  simpa using h_sub.add (tendsto_const_nhds (x := f))

lemma sl2c_isUnit (A : SL2C) : IsUnit A.1 := by
  rw [Matrix.isUnit_iff_isUnit_det, A.2]
  exact isUnit_one

lemma vec_to_spinor_lorentzOfSL2C_coe (A : SL2C) (v : Fin 4 → ℝ) :
    vec_to_spinor (fun μ => ((lorentzOfSL2C A).mulVec v μ : ℂ)) =
      A.1 * vec_to_spinor (fun μ => (v μ : ℂ)) * star A.1 := by
  rw [lorentzOfSL2C_mulVec_coe A v]
  have h_act : spinorPhi (A, sl2c_conj A) • (fun μ => (v μ : ℂ)) =
      spinor_action A.1 (sl2c_conj A).1 (fun μ => (v μ : ℂ)) :=
    spinorPhi_matrix_mulVec A (sl2c_conj A) (fun μ => (v μ : ℂ))
  rw [h_act]
  dsimp [spinor_action]
  rw [vec_to_spinor_right_inv]
  have h_conj : (sl2c_conj A).1ᵀ = star A.1 := by
    ext i j
    simp [sl2c_conj]
  rw [h_conj]

lemma spinorPhi_real_im_eq (A : SL2C) (w : Fin 4 → ℂ) :
    (fun μ => ((spinorPhi (A, sl2c_conj A) • w) μ).im) =
      (lorentzOfSL2C A).mulVec (fun μ => (w μ).im) := by
  ext μ
  have h_map := (lorentzOfSL2C_map A).symm
  change (((spinorPhi (A, sl2c_conj A)).val.val.mulVec w) μ).im =
    ((lorentzOfSL2C A).mulVec (fun ν => (w ν).im)) μ
  rw [h_map]
  simp [Matrix.mulVec, dotProduct, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

theorem spinorPhi_real_preserves_forward_tube_n (n : ℕ) (A : SL2C)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n := by
  intro i hi
  have h_im :
      (fun μ =>
        -(((spinorPhi (A, sl2c_conj A) • z) i -
          (spinorPhi (A, sl2c_conj A) • z) ⟨i.val + 1, hi⟩) μ).im) =
      (lorentzOfSL2C A).mulVec
        (fun μ => -((z i - z ⟨i.val + 1, hi⟩) μ).im) := by
    ext μ
    have h1 := congrFun (spinorPhi_real_im_eq A (z i)) μ
    have h2 := congrFun (spinorPhi_real_im_eq A (z ⟨i.val + 1, hi⟩)) μ
    simp only [Pi.sub_apply, Complex.sub_im]
    change -(((spinorPhi (A, sl2c_conj A) • z i) μ).im -
        ((spinorPhi (A, sl2c_conj A) • z ⟨i.val + 1, hi⟩) μ).im) =
      ((lorentzOfSL2C A).mulVec (fun ν => -((z i ν).im - (z ⟨i.val + 1, hi⟩ ν).im))) μ
    rw [h1, h2]
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  change (fun k =>
      -(((spinorPhi (A, sl2c_conj A) • z) i -
        (spinorPhi (A, sl2c_conj A) • z) ⟨i.val + 1, hi⟩) k).im) ∈
    forward_light_cone
  rw [h_im]
  exact lorentzOfSL2C_preserves_forward_light_cone A (hz i hi)

theorem spinorPhi_real_mem_forward_tube_n_iff (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) :
    spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n ↔ z ∈ forward_tube_n n := by
  constructor
  · intro hAz
    have h_inv := spinorPhi_real_preserves_forward_tube_n n A⁻¹ hAz
    have h_conj_inv : sl2c_conj A⁻¹ = (sl2c_conj A)⁻¹ := map_inv sl2cConjHom A
    have h_inv_phi : spinorPhi (A⁻¹, sl2c_conj A⁻¹) = (spinorPhi (A, sl2c_conj A))⁻¹ := by
      rw [h_conj_inv]
      exact map_inv spinorPhi (A, sl2c_conj A)
    have h_smul : spinorPhi (A⁻¹, sl2c_conj A⁻¹) • (spinorPhi (A, sl2c_conj A) • z) = z := by
      rw [h_inv_phi]
      exact inv_smul_smul (spinorPhi (A, sl2c_conj A)) z
    rwa [h_smul] at h_inv
  · exact spinorPhi_real_preserves_forward_tube_n n A

lemma tubeCovariant_apply (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (α : Fin n → ι) :
    E.H n α (spinorPhi (A, sl2c_conj A) • z) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * E.H n β z :=
  h_cov n A z hz (spinorPhi_real_preserves_forward_tube_n n A hz) α

lemma wightman_lorentz_cov_of_tubeCovariant_compactSupport
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (A : SL2C)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ))
    (α : Fin n → ι) :
    W n α (schwartzLorentzCLM n A⁻¹ f) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * W n β f := by
  let v₀ : Fin 4 → ℝ := unit_time_vector
  have hv₀ : v₀ ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let v' : Fin 4 → ℝ := (lorentzOfSL2C A).mulVec v₀
  have hv' : v' ∈ forward_light_cone := lorentzOfSL2C_preserves_forward_light_cone A hv₀
  have hb_lhs := E.boundary n α (schwartzLorentzCLM n A⁻¹ f) v' hv'
  have hb_rhs : Tendsto
      (fun t : ℝ => ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) *
        ∫ x : Fin n → Fin 4 → ℝ,
          E.H n β (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v₀ k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0)
      (𝓝 (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * W n β f)) :=
    tendsto_finsetSum Finset.univ
      (fun β _ => (E.boundary n β f v₀ hv₀).const_mul (∏ i, R.rep A (α i) (β i)))
  have h_ev :
      (fun t : ℝ => ∫ y : Fin n → Fin 4 → ℝ,
        E.H n α (fun i k => (y i k : ℂ) + Complex.I * ((t * (i : ℕ) * v' k : ℝ) : ℂ)) *
          schwartzLorentzCLM n A⁻¹ f y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) *
        ∫ x : Fin n → Fin 4 → ℝ,
          E.H n β (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v₀ k : ℝ) : ℂ)) * f x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let line₀ : (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
      fun x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v₀ k : ℝ) : ℂ)
    have h_line₀_cont : Continuous line₀ := by
      refine continuous_pi (fun i => continuous_pi (fun k => ?_))
      exact (Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_apply i))).add
        continuous_const
    have h_line₀_mem : ∀ x, line₀ x ∈ forward_tube_n n :=
      fun x => line_mem_forward_tube n x v₀ hv₀ t ht
    have h_int_β : ∀ β : Fin n → ι,
        Integrable (fun x : Fin n → Fin 4 → ℝ => E.H n β (line₀ x) * f x) volume := by
      intro β
      have h_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => E.H n β (line₀ x) * f x) := by
        refine (continuous_iff_continuousAt.mpr (fun x => ?_)).mul f.continuous
        exact ((E.analytic n β).continuousOn.continuousAt
          ((forward_tube_n_isOpen n).mem_nhds (h_line₀_mem x))).comp h_line₀_cont.continuousAt
      exact h_cont.integrable_of_hasCompactSupport hf_supp.mul_left
    have h_mp := measurePreserving_lorentzEquiv_n n A
    have h_emb := (lorentzEquiv n A).toHomeomorph.measurableEmbedding
    rw [← h_mp.integral_comp h_emb
      (fun y : Fin n → Fin 4 → ℝ =>
        E.H n α (fun i k => (y i k : ℂ) + Complex.I * ((t * (i : ℕ) * v' k : ℝ) : ℂ)) *
          schwartzLorentzCLM n A⁻¹ f y)]
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← integral_finsetSum Finset.univ
      (fun β _ => (h_int_β β).const_mul (∏ i, R.rep A (α i) (β i)))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only [Function.comp_def]
    have h_line_eq :
        (fun i k => ((lorentzEquiv n A x) i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * v' k : ℝ) : ℂ)) =
        spinorPhi (A, sl2c_conj A) • line₀ x := by
      ext i k
      have h_re := congrFun (lorentzOfSL2C_mulVec_coe A (x i)) k
      have h_im := congrFun (lorentzOfSL2C_mulVec_coe A v₀) k
      change (((lorentzOfSL2C A).mulVec (x i) k : ℂ) +
          Complex.I * ((t * (i : ℕ) * v' k : ℝ) : ℂ)) =
        ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (line₀ x i)) k
      have h_lin :
          line₀ x i =
            (fun μ => (x i μ : ℂ)) +
              (Complex.I * ((t * (i : ℕ) : ℝ) : ℂ)) • (fun μ => (v₀ μ : ℂ)) := by
        ext μ
        dsimp [line₀]
        push_cast
        ring
      rw [h_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
      change (((lorentzOfSL2C A).mulVec (x i) k : ℂ) +
          Complex.I * ((t * (i : ℕ) * v' k : ℝ) : ℂ)) =
        (spinorPhi (A, sl2c_conj A) • (fun μ => (x i μ : ℂ))) k +
          (Complex.I * ((t * (i : ℕ) : ℝ) : ℂ)) *
            (spinorPhi (A, sl2c_conj A) • (fun μ => (v₀ μ : ℂ))) k
      rw [← h_re, ← h_im]
      dsimp [v']
      push_cast
      ring
    have h_rel : schwartzLorentzCLM n A⁻¹ f (lorentzEquiv n A x) = f x :=
      schwartzLorentz_rel n A f x
    rw [h_line_eq, h_rel, tubeCovariant_apply R E h_cov n A (line₀ x) (h_line₀_mem x) α,
        Finset.sum_mul]
    refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb_lhs.congr' h_ev) hb_rhs

theorem wightman_lorentz_cov_of_tubeCovariant
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (A : SL2C)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (α : Fin n → ι) :
    W n α (schwartzLorentzCLM n A⁻¹ f) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * W n β f := by
  have h_seq := schwartzCutoffSeq_tendsto n f
  have h_lhs : Tendsto
      (fun k : ℕ => W n α (schwartzLorentzCLM n A⁻¹ (schwartzCutoffSeq n f k)))
      Filter.atTop
      (𝓝 (W n α (schwartzLorentzCLM n A⁻¹ f))) :=
    ((W n α).continuous.tendsto _).comp
      ((schwartzLorentzCLM n A⁻¹).continuous.tendsto f |>.comp h_seq)
  have h_rhs : Tendsto
      (fun k : ℕ => ∑ β : Fin n → ι,
        (∏ i, R.rep A (α i) (β i)) * W n β (schwartzCutoffSeq n f k))
      Filter.atTop
      (𝓝 (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * W n β f)) :=
    tendsto_finsetSum Finset.univ
      (fun β _ => (((W n β).continuous.tendsto f).comp h_seq).const_mul (∏ i, R.rep A (α i) (β i)))
  have h_eq :
      (fun k : ℕ => W n α (schwartzLorentzCLM n A⁻¹ (schwartzCutoffSeq n f k))) =
      (fun k : ℕ => ∑ β : Fin n → ι,
        (∏ i, R.rep A (α i) (β i)) * W n β (schwartzCutoffSeq n f k)) := by
    ext k
    exact wightman_lorentz_cov_of_tubeCovariant_compactSupport R W E h_cov n A
      (schwartzCutoffSeq n f k) (schwartzCutoffSeq_hasCompactSupport n f k) α
  exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)

omit [Fintype ι] [DecidableEq ι] in
lemma wightman_translationInvariant_of_tube_shift {W : WightmanFamily ι}
    (E : TubeExtension W)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    W n α f' = W n α f := by
  have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  have hb_lhs := E.boundary n α f' unit_time_vector hv
  have hb_rhs := E.boundary n α f unit_time_vector hv
  have h_ev :
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (fun i k => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f' x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (fun i k => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h_shift := (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : Fin n → Fin 4 → ℝ =>
        E.H n α (fun i k => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f' x)
      (fun _ : Fin n => a)).symm
    rw [h_shift]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    have h_line_add :
        (fun (i : Fin n) (k : Fin 4) => (((x + fun _ : Fin n => a) i k : ℝ) : ℂ) +
          Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) =
        fun i : Fin n => (fun k : Fin 4 => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) + (fun k => (a k : ℂ)) := by
      ext i k
      simp [Pi.add_apply]
      ring
    rw [h_line_add,
        h_trans n α _ (fun k => (a k : ℂ)) (line_mem_forward_tube n x unit_time_vector hv t ht),
        show (x + fun _ : Fin n => a) = (fun i => x i + a) from rfl,
        hf' x]
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb_lhs.congr' h_ev) hb_rhs

theorem poincareCovariant_of_tubeCovariant_general
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z) :
    PoincareCovariant R W := by
  intro n a A f f' hf' α
  have h_shift : ∀ y : Fin n → Fin 4 → ℝ,
      f' (fun i => y i + a) = schwartzLorentzCLM n A⁻¹ f y := by
    intro y
    have h_rel := hf' (lorentzEquiv n A⁻¹ y)
    have h_act : (fun i => poincareAct a A (lorentzEquiv n A⁻¹ y i)) =
        fun i => y i + a := by
      ext i μ
      have h_mul : lorentzEquiv n A (lorentzEquiv n A⁻¹ y) = y :=
        (lorentzEquiv n A).apply_symm_apply y
      have hi : (lorentzOfSL2C A).mulVec (lorentzEquiv n A⁻¹ y i) μ = y i μ :=
        congrFun (congrFun h_mul i) μ
      dsimp [poincareAct]
      rw [hi]
    rw [h_act] at h_rel
    exact h_rel
  rw [wightman_translationInvariant_of_tube_shift E h_trans n α a
        (schwartzLorentzCLM n A⁻¹ f) f' h_shift,
      wightman_lorentz_cov_of_tubeCovariant R W E h_cov n A f α]

lemma forward_tube_n_of_le_one {n : ℕ} (hn : n ≤ 1) (z : Fin n → Fin 4 → ℂ) :
    z ∈ forward_tube_n n := by
  intro i hi
  omega

lemma forward_tube_subset_extended_tube_n (n : ℕ) :
    forward_tube_n n ⊆ extended_tube_n n := by
  intro z hz
  dsimp [extended_tube_n]
  rw [Set.mem_iUnion]
  exact ⟨1, z, hz, one_smul _ z⟩

lemma extended_tube_n_smul_iff (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) :
    Λ • z ∈ extended_tube_n n ↔ z ∈ extended_tube_n n := by
  constructor
  · intro h
    dsimp [extended_tube_n] at h ⊢
    rw [Set.mem_iUnion] at h ⊢
    rcases h with ⟨Λ₀, w, hw, hw_eq⟩
    dsimp at hw_eq
    refine ⟨Λ⁻¹ * Λ₀, w, hw, ?_⟩
    calc (Λ⁻¹ * Λ₀) • w = Λ⁻¹ • (Λ₀ • w) := mul_smul _ _ _
      _ = Λ⁻¹ • (Λ • z) := by rw [hw_eq]
      _ = z := inv_smul_smul Λ z
  · intro h
    dsimp [extended_tube_n] at h ⊢
    rw [Set.mem_iUnion] at h ⊢
    rcases h with ⟨Λ₀, w, hw, hw_eq⟩
    dsimp at hw_eq
    refine ⟨Λ * Λ₀, w, hw, ?_⟩
    calc (Λ * Λ₀) • w = Λ • (Λ₀ • w) := mul_smul _ _ _
      _ = Λ • z := by rw [hw_eq]

lemma rev_mem_extended_tube_n_of_mem (n : ℕ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n n) :
    (z ∘ Fin.rev) ∈ extended_tube_n n := by
  dsimp [extended_tube_n] at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨Λ, w, hw, rfl⟩
  change Λ • (w ∘ Fin.rev) ∈ extended_tube_n n
  rw [extended_tube_n_smul_iff]
  exact rev_mem_extended_tube_n n w hw

lemma neg_mem_extended_tube_n_of_mem (n : ℕ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n n) :
    -z ∈ extended_tube_n n := by
  rw [← spinorPhi_neg_one_one_smul n z, extended_tube_n_smul_iff]
  exact hz

lemma neg_rev_mem_extended_tube_n_of_mem (n : ℕ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n n) :
    -(z ∘ Fin.rev) ∈ extended_tube_n n :=
  neg_mem_extended_tube_n_of_mem n (rev_mem_extended_tube_n_of_mem n hz)

lemma coeReal_mem_extended_tube_of_mem_jost_points (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ jost_points_n n) :
    coeReal n x ∈ extended_tube_n n := by
  by_cases hn : n ≤ 1
  · exact forward_tube_subset_extended_tube_n n (forward_tube_n_of_le_one hn (coeReal n x))
  · exact (jost_theorem n x (Nat.lt_of_not_ge hn)).mp hx

open Classical in
noncomputable def spinor_H_ext (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  if hz : z ∈ extended_tube_n n then
    let Λ := Classical.choose (Set.mem_iUnion.mp hz)
    let w := Classical.choose (Classical.choose_spec (Set.mem_iUnion.mp hz))
    let g := Classical.choose (spinorPhi_surjective Λ)
    ∑ β : Fin n → ι, Tm R n g α β * E.H n β w
  else 0

lemma spinor_H_ext_eq_zero_of_notMem (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∉ extended_tube_n n) :
    spinor_H_ext R W E n α z = 0 := by
  dsimp [spinor_H_ext]
  exact dite_eq_right hz

lemma spinor_H_ext_eq_of_mem_orbit (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (α : Fin n → ι) (g : SL2C × SL2C)
    {z w : Fin n → Fin 4 → ℂ} (hw : w ∈ forward_tube_n n)
    (h_eq : z = spinorPhi g • w) :
    spinor_H_ext R W E n α z = ∑ β : Fin n → ι, Tm R n g α β * E.H n β w := by
  have hz : z ∈ extended_tube_n n := by
    dsimp [extended_tube_n]
    rw [Set.mem_iUnion]
    exact ⟨spinorPhi g, w, hw, h_eq.symm⟩
  dsimp [spinor_H_ext]
  rw [dite_eq_left hz]
  let h_ex_Λ := Set.mem_iUnion.mp hz
  let Λ_c := Classical.choose h_ex_Λ
  let h_ex_w := Classical.choose_spec h_ex_Λ
  let w_c := Classical.choose h_ex_w
  have hw_c : w_c ∈ forward_tube_n n := (Classical.choose_spec h_ex_w).1
  have hz_c : z = Λ_c • w_c := (Classical.choose_spec h_ex_w).2.symm
  let g_c := Classical.choose (spinorPhi_surjective Λ_c)
  have hg_c : spinorPhi g_c = Λ_c := Classical.choose_spec (spinorPhi_surjective Λ_c)
  have h_rel : spinorPhi (g_c⁻¹ * g) • w = w_c := by
    calc spinorPhi (g_c⁻¹ * g) • w
        = (spinorPhi g_c)⁻¹ • (spinorPhi g • w) := by
          rw [map_mul, map_inv]
          exact mul_smul (spinorPhi g_c)⁻¹ (spinorPhi g) w
      _ = Λ_c⁻¹ • z := by rw [hg_c, ← h_eq]
      _ = Λ_c⁻¹ • (Λ_c • w_c) := by rw [hz_c]
      _ = w_c := inv_smul_smul Λ_c w_c
  have h_ccov := complex_covariance_of_real R W E h_cov
  have h_step : ∀ γ : Fin n → ι,
      E.H n γ w_c = ∑ β : Fin n → ι, Tm R n (g_c⁻¹ * g) γ β * E.H n β w := by
    intro γ
    have h_trans_mem : spinorPhi ((g_c⁻¹ * g).1, (g_c⁻¹ * g).2) • w ∈ forward_tube_n n := by
      rwa [Prod.mk.eta, h_rel]
    have hc := h_ccov n (g_c⁻¹ * g).1 (g_c⁻¹ * g).2 w hw h_trans_mem γ
    rw [Prod.mk.eta, h_rel] at hc
    exact hc
  change (∑ γ : Fin n → ι, Tm R n g_c α γ * E.H n γ w_c) =
    ∑ β : Fin n → ι, Tm R n g α β * E.H n β w
  simp_rw [h_step, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have h_mul := (Tm_mul R n g_c (g_c⁻¹ * g) α β).symm
  rw [mul_inv_cancel_left] at h_mul
  calc (∑ γ : Fin n → ι, Tm R n g_c α γ * (Tm R n (g_c⁻¹ * g) γ β * E.H n β w))
      = (∑ γ : Fin n → ι, Tm R n g_c α γ * Tm R n (g_c⁻¹ * g) γ β) * E.H n β w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun γ _ => by ring)
    _ = Tm R n g α β * E.H n β w := by rw [h_mul]

lemma spinor_H_ext_eq_on_forward_tube (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    spinor_H_ext R W E n α z = E.H n α z := by
  have h_eq : z = spinorPhi 1 • z := by
    rw [map_one]
    exact (one_smul SpecialSpecialComplexLorentzGroup z).symm
  rw [spinor_H_ext_eq_of_mem_orbit R W E h_cov n α 1 hz h_eq]
  simp_rw [Tm_one, ite_mul, one_mul, zero_mul]
  simp

theorem spinor_H_ext_complexCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (g : SL2C × SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    spinor_H_ext R W E n α (spinorPhi g • z) =
      ∑ β : Fin n → ι, (∏ i, R.σ g (α i) (β i)) * spinor_H_ext R W E n β z := by
  by_cases hz : z ∈ extended_tube_n n
  · have hz_copy := hz
    dsimp [extended_tube_n] at hz_copy
    rw [Set.mem_iUnion] at hz_copy
    rcases hz_copy with ⟨Λ₀, w, hw, hw_eq⟩
    dsimp at hw_eq
    obtain ⟨g₀, rfl⟩ := spinorPhi_surjective Λ₀
    have hz_eq : z = spinorPhi g₀ • w := hw_eq.symm
    have hgz_eq : spinorPhi g • z = spinorPhi (g * g₀) • w := by
      rw [hz_eq, map_mul]
      exact (mul_smul (spinorPhi g) (spinorPhi g₀) w).symm
    rw [spinor_H_ext_eq_of_mem_orbit R W E h_cov n α (g * g₀) hw hgz_eq]
    have hβ : ∀ β : Fin n → ι,
        spinor_H_ext R W E n β z = ∑ γ : Fin n → ι, Tm R n g₀ β γ * E.H n γ w :=
      fun β => spinor_H_ext_eq_of_mem_orbit R W E h_cov n β g₀ hw hz_eq
    simp_rw [hβ, show ∀ β, (∏ i, R.σ g (α i) (β i)) = Tm R n g α β from fun _ => rfl,
      Tm_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun γ _ => by ring))
  · have hgz : spinorPhi g • z ∉ extended_tube_n n := by
      rwa [extended_tube_n_smul_iff]
    rw [spinor_H_ext_eq_zero_of_notMem R W E n α hgz]
    simp_rw [spinor_H_ext_eq_zero_of_notMem R W E n _ hz, mul_zero, Finset.sum_const_zero]

theorem spinor_H_ext_analyticOnNhd (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOnNhd ℂ (spinor_H_ext R W E n α) (extended_tube_n n) := by
  intro z hz
  dsimp [extended_tube_n] at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨Λ, z_in, hz_in, hz_eq⟩
  dsimp at hz_eq
  obtain ⟨g, rfl⟩ := spinorPhi_surjective Λ
  let L : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => (spinorPhi g)⁻¹ • w
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          exact smul_comm _ _ _ }
  have hLz : L z = z_in := by
    change (spinorPhi g)⁻¹ • z = z_in
    rw [← hz_eq]
    exact inv_smul_smul (spinorPhi g) z_in
  let F : (Fin n → Fin 4 → ℂ) → ℂ :=
    fun w => ∑ β : Fin n → ι, Tm R n g α β * E.H n β (L w)
  have hF_an : AnalyticAt ℂ F z := by
    refine fintype_sum_analyticAt _ z (fun β => analyticAt_const.mul ?_)
    have hH_an : AnalyticAt ℂ (E.H n β) (L z) := by
      rw [hLz]
      exact (E.analytic n β).analyticAt ((forward_tube_n_isOpen n).mem_nhds hz_in)
    exact hH_an.comp (L.analyticAt z)
  have h_open_inv : L ⁻¹' (forward_tube_n n) ∈ 𝓝 z := by
    apply L.continuous.tendsto
    rw [hLz]
    exact (forward_tube_n_isOpen n).mem_nhds hz_in
  have h_eq_near : F =ᶠ[𝓝 z] spinor_H_ext R W E n α := by
    filter_upwards [h_open_inv] with w hw
    have hw_in : L w ∈ forward_tube_n n := hw
    have hw_eq : w = spinorPhi g • L w := (smul_inv_smul (spinorPhi g) w).symm
    exact (spinor_H_ext_eq_of_mem_orbit R W E h_cov n α g hw_in hw_eq).symm
  exact hF_an.congr h_eq_near

theorem spinor_H_ext_analytic (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (spinor_H_ext R W E n α) (extended_tube_n n) :=
  (spinor_H_ext_analyticOnNhd R W E h_cov n α).analyticOn

omit [Fintype ι] [DecidableEq ι] in
theorem spinor_bhw_uniqueness (W : WightmanFamily ι) (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι)
    (H₁ H₂ : (Fin n → Fin 4 → ℂ) → ℂ)
    (h₁_an : AnalyticOn ℂ H₁ (extended_tube_n n))
    (h₁_eq : ∀ z ∈ forward_tube_n n, H₁ z = E.H n α z)
    (h₂_an : AnalyticOn ℂ H₂ (extended_tube_n n))
    (h₂_eq : ∀ z ∈ forward_tube_n n, H₂ z = E.H n α z) :
    Set.EqOn H₁ H₂ (extended_tube_n n) :=
  bhw_uniqueness n (E.H n α) H₁ H₂ h₁_an h₁_eq h₂_an h₂_eq

theorem spinor_bhw_theorem (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) :
    ∃! H_ext : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ,
      (∀ n α, AnalyticOn ℂ (H_ext n α) (extended_tube_n n)) ∧
      (∀ n (g : SL2C × SL2C) z α,
        H_ext n α (spinorPhi g • z) =
          ∑ β : Fin n → ι, (∏ i, R.σ g (α i) (β i)) * H_ext n β z) ∧
      (∀ n α, ∀ z ∈ forward_tube_n n, H_ext n α z = E.H n α z) ∧
      (∀ n α, ∀ z ∉ extended_tube_n n, H_ext n α z = 0) := by
  refine ⟨spinor_H_ext R W E,
    ⟨fun n α => spinor_H_ext_analytic R W E h_cov n α,
     fun n g z α => spinor_H_ext_complexCovariant R W E h_cov n g z α,
     fun n α _ hz => spinor_H_ext_eq_on_forward_tube R W E h_cov n α hz,
     fun n α _ hz => spinor_H_ext_eq_zero_of_notMem R W E n α hz⟩, ?_⟩
  intro H' hH'
  funext n α z
  by_cases hz : z ∈ extended_tube_n n
  · exact (spinor_bhw_uniqueness W E n α (H' n α) (spinor_H_ext R W E n α)
      (hH'.1 n α) (hH'.2.2.1 n α)
      (spinor_H_ext_analytic R W E h_cov n α)
      (fun w hw => spinor_H_ext_eq_on_forward_tube R W E h_cov n α hw) hz)
  · rw [hH'.2.2.2 n α z hz, spinor_H_ext_eq_zero_of_notMem R W E n α hz]

def ExtendedTubeWeakLocality (η : ℂ)
    (H_ext : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι), ∀ z ∈ extended_tube_n n,
    H_ext n α z = η ^ (n * (n - 1) / 2) * H_ext n (α ∘ Fin.rev) (z ∘ Fin.rev)

def TubePCT (η : ℂ) (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι), ∀ z ∈ forward_tube_n n,
    E.H n α (-(z ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) z

lemma W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ))
    (hf_ext : ∀ x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ),
      coeReal n x ∈ extended_tube_n n) :
    W n α f = ∫ x : Fin n → Fin 4 → ℝ, spinor_H_ext R W E n α (coeReal n x) * f x := by
  let v := unit_time_vector
  have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let line : ℝ → (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
    fun t x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)
  have hline_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2) := by
    refine continuous_pi (fun i => continuous_pi (fun k => ?_))
    have h1 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => (p.2 i k : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply k).comp
        ((continuous_apply i).comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) =>
        Complex.I * ((p.1 * (i : ℕ) * v k : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.mul continuous_const).mul continuous_const))
    exact h1.add h2
  let K : Set (Fin n → Fin 4 → ℝ) := tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)
  have h_maps : Set.MapsTo (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) (extended_tube_n n) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    dsimp only at ht hx ⊢
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 : line 0 x = coeReal n x := by
        ext i k
        simp [line, coeReal]
      rw [h0]
      exact hf_ext x hx
    · exact forward_tube_subset_extended_tube_n n (line_mem_forward_tube n x v hv t ht_pos)
  have hH_contOn : ContinuousOn (spinor_H_ext R W E n α) (extended_tube_n n) :=
    (spinor_H_ext_analyticOnNhd R W E h_cov n α).continuousOn
  have h_norm_contOn : ContinuousOn
      (fun p : ℝ × (Fin n → Fin 4 → ℝ) => ‖spinor_H_ext R W E n α (line p.1 p.2)‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    continuous_norm.comp_continuousOn (hH_contOn.comp hline_cont.continuousOn h_maps)
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hf_supp
  rcases hS_comp.bddAbove_image h_norm_contOn with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
      ‖spinor_H_ext R W E n α (line t x)‖ ≤ M := by
    intro t ht x hx
    exact (hM₀ ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left M₀ 0)
  have h_dom : Tendsto
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, E.H n α (line t x) * f x)
      (𝓝[>] 0)
      (𝓝 (∫ x : Fin n → Fin 4 → ℝ, spinor_H_ext R W E n α (coeReal n x) * f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => M * ‖f x‖) ?_ ?_ (f.integrable.norm.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have ht_cont : Continuous (fun x => line t x) :=
        hline_cont.comp (continuous_const.prodMk continuous_id)
      have h_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => E.H n α (line t x) * f x) := by
        refine (continuous_iff_continuousAt.mpr (fun x => ?_)).mul f.continuous
        exact ((E.analytic n α).continuousOn.continuousAt
          ((forward_tube_n_isOpen n).mem_nhds (line_mem_forward_tube n x v hv t ht))).comp
          ht_cont.continuousAt
      exact h_cont.aestronglyMeasurable
    · have h_nhds : Metric.ball (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        Filter.inter_mem
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
          self_mem_nhdsWithin
      filter_upwards [h_nhds] with t ⟨ht_ball, ht_pos⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
        exact ⟨le_of_lt ht_pos, le_of_lt (abs_lt.mp ht_lt).2⟩
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ K
      · have h_eq_H : E.H n α (line t x) = spinor_H_ext R W E n α (line t x) :=
          (spinor_H_ext_eq_on_forward_tube R W E h_cov n α
            (line_mem_forward_tube n x v hv t ht_pos)).symm
        rw [h_eq_H, norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_bound t ht_Icc x hx) (norm_nonneg (f x))
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx]
    · refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ K
      · have h0_eq : line 0 x = coeReal n x := by
          ext i k
          simp [line, coeReal]
        have h_contAt : ContinuousAt (spinor_H_ext R W E n α) (line 0 x) := by
          rw [h0_eq]
          exact hH_contOn.continuousAt ((extended_tube_is_open n).mem_nhds (hf_ext x hx))
        have ht_line : Continuous (fun t : ℝ => line t x) :=
          hline_cont.comp (continuous_id.prodMk continuous_const)
        have h_lim0 : Tendsto
            (fun t : ℝ => spinor_H_ext R W E n α (line t x) * f x)
            (𝓝[>] 0)
            (𝓝 (spinor_H_ext R W E n α (coeReal n x) * f x)) := by
          have ht_at : ContinuousAt (fun t : ℝ => line t x) 0 := ht_line.continuousAt
          have h1 := ((h_contAt.tendsto.comp ht_at.tendsto).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul_const (f x)
          rwa [h0_eq] at h1
        refine h_lim0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n α
          (line_mem_forward_tube n x v hv t ht)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx]
  have h_bdy := E.boundary n α f v hv
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_bdy h_dom

lemma mem_tsupport_of_comp_continuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Zero Z] {g : Y → Z} {h : X → Y} (hh : Continuous h) {x : X}
    (hx : x ∈ tsupport (fun a => g (h a))) :
    h x ∈ tsupport g := by
  have h_sub : tsupport (fun a => g (h a)) ⊆ h ⁻¹' tsupport g :=
    closure_minimal (fun a ha => subset_tsupport g ha) (isClosed_tsupport g |>.preimage hh)
  exact h_sub hx

lemma isPreconnected_flat_extended_tube (n : ℕ) :
    IsPreconnected ((spacetimeFlatCLE_C n).symm ⁻¹' extended_tube_n n) := by
  have h_img : spacetimeFlatCLE_C n '' extended_tube_n n =
      (spacetimeFlatCLE_C n).symm ⁻¹' extended_tube_n n := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    · intro hw
      exact ⟨(spacetimeFlatCLE_C n).symm w, hw, ContinuousLinearEquiv.apply_symm_apply _ w⟩
  rw [← h_img]
  exact (extended_tube_is_connected n).isPreconnected.image _
    (spacetimeFlatCLE_C n).continuous.continuousOn

lemma spinor_H_ext_rev_eq_of_jost_locality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (c : ℂ)
    (h_jost_loc : ∀ (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n n →
      (∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) →
      W n α f = c * W n (α ∘ Fin.rev) f')
    (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    spinor_H_ext R W E n α z = c * spinor_H_ext R W E n (α ∘ Fin.rev) (z ∘ Fin.rev) := by
  let U_flat : Set (Fin (n * 4) → ℂ) := (spacetimeFlatCLE_C n).symm ⁻¹' extended_tube_n n
  have hU_open : IsOpen U_flat :=
    (extended_tube_is_open n).preimage (spacetimeFlatCLE_C n).symm.continuous
  have hU_preconn : IsPreconnected U_flat := isPreconnected_flat_extended_tube n
  let revCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => w ∘ Fin.rev
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let gCLM : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    revCLM.comp (spacetimeFlatCLE_C n).symm.toContinuousLinearMap
  let F₁ : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => spinor_H_ext R W E n α ((spacetimeFlatCLE_C n).symm w)
  let F₂ : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => c * spinor_H_ext R W E n (α ∘ Fin.rev) (gCLM w)
  have hF₁_an : AnalyticOnNhd ℂ F₁ U_flat := fun w hw =>
    (spinor_H_ext_analyticOnNhd R W E h_cov n α ((spacetimeFlatCLE_C n).symm w) hw).comp
      ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  have hF₂_an : AnalyticOnNhd ℂ F₂ U_flat := fun w hw =>
    analyticAt_const.mul ((spinor_H_ext_analyticOnNhd R W E h_cov n (α ∘ Fin.rev) (gCLM w)
      (rev_mem_extended_tube_n_of_mem n hw)).comp (gCLM.analyticAt w))
  have h_real_mem : ∀ u ∈ (jostBallFlatOpens n : Set (Fin (n * 4) → ℝ)),
      (fun p => (u p : ℂ)) ∈ U_flat := by
    intro u hu
    change (spacetimeFlatCLE_C n).symm (fun p => (u p : ℂ)) ∈ extended_tube_n n
    rw [spacetimeFlatCLE_C_symm_ofReal]
    exact coeReal_mem_extended_tube_of_mem_jost_points n
      (symm_mem_jost_points_of_mem_jostBallFlat n hu)
  let g₁ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₁ (fun p => (u p : ℂ))
  let g₂ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₂ (fun p => (u p : ℂ))
  have h_emb_cont : Continuous (fun u : Fin (n * 4) → ℝ => (fun p => (u p : ℂ))) :=
    continuous_pi (fun p => Complex.continuous_ofReal.comp (continuous_apply p))
  have hg₁_contOn : ContinuousOn g₁ (jostBallFlatOpens n) :=
    hF₁_an.continuousOn.comp h_emb_cont.continuousOn h_real_mem
  have hg₂_contOn : ContinuousOn g₂ (jostBallFlatOpens n) :=
    hF₂_an.continuousOn.comp h_emb_cont.continuousOn h_real_mem
  have hg₁_loc : LocallyIntegrableOn g₁ (jostBallFlatOpens n) volume :=
    hg₁_contOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
  have hg₂_loc : LocallyIntegrableOn g₂ (jostBallFlatOpens n) volume :=
    hg₂_contOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
  have h_eq_dist : Distribution.EqualOn (jostBallFlatOpens n)
      (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₁)
      (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₂)
      (jostBallFlatOpens n) subset_rfl := by
    intro φ _hφ
    rw [Distribution.ofLocallyIntegrableOn_apply hg₁_loc,
        Distribution.ofLocallyIntegrableOn_apply hg₂_loc,
        ← integral_comp_spacetimeFlatCLE n, ← integral_comp_spacetimeFlatCLE n]
    let ψ := Distribution.testFunctionToSchwartzCLM (jostBallFlatOpens n) φ
    let f := schwartzFlatCLM n ψ
    let f' := schwartzRevCLM n f
    have hψ_supp : HasCompactSupport (fun u => ψ u) :=
      φ.hasCompactSupport'.comp_left Complex.ofReal_zero
    have hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hasCompactSupport_schwartzFlatCLM n hψ_supp
    have hf'_supp : HasCompactSupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hasCompactSupport_schwartzRevCLM n hf_supp
    have hψ_tsupp : tsupport (fun u => ψ u) ⊆ jostBallFlatOpens n := by
      refine (closure_mono (fun u hu => ?_)).trans φ.tsupport_subset'
      intro h0
      apply hu
      have h0' : φ u = 0 := h0
      change (φ u : ℂ) = 0
      rw [h0', Complex.ofReal_zero]
    have hf_jost_tsupp : ∀ x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ),
        x ∈ jost_points_n n := by
      intro x hx
      have hu : spacetimeFlatCLE n x ∈ jostBallFlatOpens n :=
        hψ_tsupp (mem_tsupport_of_comp_continuous (spacetimeFlatCLE n).continuous hx)
      have h_symm := symm_mem_jost_points_of_mem_jostBallFlat n hu
      rwa [ContinuousLinearEquiv.symm_apply_apply] at h_symm
    have hf_ext : ∀ x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n x ∈ extended_tube_n n :=
      fun x hx => coeReal_mem_extended_tube_of_mem_jost_points n (hf_jost_tsupp x hx)
    have hf'_ext : ∀ y ∈ tsupport (f' : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n y ∈ extended_tube_n n := by
      intro y hy
      have hy_rev : revCLE n y ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (revCLE n).continuous hy
      have h_rev_mem := rev_mem_extended_tube_n_of_mem n (hf_ext (revCLE n y) hy_rev)
      have h_coe : ((coeReal n (revCLE n y)) ∘ Fin.rev) = coeReal n y := by
        ext i k
        simp [coeReal, revCLE_apply, Fin.rev_rev]
      rwa [h_coe] at h_rev_mem
    have h_int₁ : (∫ x : Fin n → Fin 4 → ℝ,
        g₁ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) = W n α f := by
      rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
        R W E h_cov n α f hf_supp hf_ext]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₁, F₁, f, ψ]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      rw [h_symm]
    have h_int₂ : (∫ x : Fin n → Fin 4 → ℝ,
        g₂ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) =
        c * W n (α ∘ Fin.rev) f' := by
      rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
        R W E h_cov n (α ∘ Fin.rev) f' hf'_supp hf'_ext,
        ← integral_comp_rev n (fun y : Fin n → Fin 4 → ℝ =>
          spinor_H_ext R W E n (α ∘ Fin.rev) (coeReal n y) * f' y),
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₂, F₂, gCLM, revCLM, f', f, ψ]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      have h_coe_rev : (coeReal n x ∘ Fin.rev) = coeReal n (fun i => x (Fin.rev i)) := rfl
      have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
        ext i μ
        simp [Fin.rev_rev]
      rw [h_symm, h_coe_rev, h_inv_x, mul_assoc]
    rw [h_int₁, h_int₂]
    refine h_jost_loc α f f' hf_jost_tsupp (fun x => ?_)
    dsimp [f']
    congr 1
    ext i μ
    simp [Fin.rev_rev]
  have h_real_eq : EqOn g₁ g₂ (jostBallFlatOpens n) :=
    Distribution.eqOn_of_equalOn_continuousOn subset_rfl
      hg₁_loc hg₂_loc hg₁_contOn hg₂_contOn h_eq_dist
  have h_all : EqOn F₁ F₂ U_flat :=
    Distribution.analyticOnNhd_eqOn_of_real_open hU_open hU_preconn hF₁_an hF₂_an
      (jostBallFlatOpens n).isOpen (jostBallFlatOpens_nonempty n) h_real_mem h_real_eq
  have hz_mem : spacetimeFlatCLE_C n z ∈ U_flat := by
    change (spacetimeFlatCLE_C n).symm (spacetimeFlatCLE_C n z) ∈ extended_tube_n n
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have h_eval := h_all hz_mem
  dsimp [F₁, F₂, gCLM, revCLM] at h_eval
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h_eval

theorem extendedTubeWeakLocality_of_weakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hloc : WeakLocality η W) :
    ExtendedTubeWeakLocality η (spinor_H_ext R W E) :=
  fun n α _ hz => spinor_H_ext_rev_eq_of_jost_locality R W E h_cov n
    (η ^ (n * (n - 1) / 2)) (hloc n) α hz

theorem tubePCT_iff_extendedTubeWeakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) :
    TubePCT η R E ↔ ExtendedTubeWeakLocality η (spinor_H_ext R W E) := by
  constructor
  · intro hpct n α w hw
    let revCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z => z ∘ Fin.rev
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hlhs_an : AnalyticOn ℂ (spinor_H_ext R W E n α) (extended_tube_n n) :=
      spinor_H_ext_analytic R W E h_cov n α
    have hrhs_an : AnalyticOn ℂ
        (fun z => η ^ (n * (n - 1) / 2) *
          spinor_H_ext R W E n (α ∘ Fin.rev) (z ∘ Fin.rev))
        (extended_tube_n n) := by
      have h_nhd : AnalyticOnNhd ℂ
          (fun z => η ^ (n * (n - 1) / 2) *
            spinor_H_ext R W E n (α ∘ Fin.rev) (revCLM z))
          (extended_tube_n n) := fun z hz =>
        analyticAt_const.mul ((spinor_H_ext_analyticOnNhd R W E h_cov n (α ∘ Fin.rev) (revCLM z)
          (rev_mem_extended_tube_n_of_mem n hz)).comp (revCLM.analyticAt z))
      exact h_nhd.analyticOn
    have h_eqOn : Set.EqOn (spinor_H_ext R W E n α)
        (fun z => η ^ (n * (n - 1) / 2) *
          spinor_H_ext R W E n (α ∘ Fin.rev) (z ∘ Fin.rev))
        (extended_tube_n n) := by
      refine scv_identity_theorem n (extended_tube_n n) (extended_tube_is_open n)
        (extended_tube_is_connected n) _ _ hlhs_an hrhs_an
        (forward_tube_n n) (forward_tube_n_isOpen n) (forward_tube_n_nonempty n)
        (forward_tube_subset_extended_tube_n n) (fun u hu => ?_)
      let z := -(u ∘ Fin.rev)
      have hz : z ∈ forward_tube_n n := neg_rev_mem_forward_tube_n n u hu
      have hu_eq : -(z ∘ Fin.rev) = u := neg_rev_involutive n u
      have h_rev_u : (u ∘ Fin.rev) = spinorPhi ((-1 : SL2C), (1 : SL2C)) • z := by
        rw [spinorPhi_neg_one_one_smul]
        ext i k
        simp [z]
      rw [h_rev_u, spinor_H_ext_eq_on_forward_tube R W E h_cov n α hu,
          ← hu_eq, hpct n α z hz,
          spinor_H_ext_complexCovariant R W E h_cov n (-1, 1) z (α ∘ Fin.rev)]
      simp_rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n _ hz]
      rw [sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => E.H n β z) α]
    exact h_eqOn hw
  · intro hexloc n α z hz
    have h_nr : -(z ∘ Fin.rev) ∈ forward_tube_n n := neg_rev_mem_forward_tube_n n z hz
    have h_rev_nr : ((-(z ∘ Fin.rev)) ∘ Fin.rev) = spinorPhi ((-1 : SL2C), (1 : SL2C)) • z := by
      rw [spinorPhi_neg_one_one_smul]
      ext i k
      simp [Fin.rev_rev]
    rw [← spinor_H_ext_eq_on_forward_tube R W E h_cov n α h_nr,
        hexloc n α (-(z ∘ Fin.rev)) (forward_tube_subset_extended_tube_n n h_nr),
        h_rev_nr,
        spinor_H_ext_complexCovariant R W E h_cov n (-1, 1) z (α ∘ Fin.rev)]
    simp_rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n _ hz]
    rw [sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => E.H n β z) α]

theorem tubePCT_of_weakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hloc : WeakLocality η W) :
    TubePCT η R E :=
  (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mpr
    (extendedTubeWeakLocality_of_weakLocality R W E h_cov hloc)

theorem tubeWeakLocality_of_weakLocality_general (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (h_pt : TubePTScalar R E) (hloc : WeakLocality η W) :
    TubeWeakLocality η E := by
  intro n α z hz
  rw [tubePCT_of_weakLocality R W E h_cov hloc n α z hz,
      ← sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => E.H n β z) α,
      h_pt n (α ∘ Fin.rev) z hz]

theorem tubePCT_of_tubeWeakLocality_general (R : HolomorphicLorentzRep ι)
    {W : WightmanFamily ι} {η : ℂ} (E : TubeExtension W)
    (h_pt : TubePTScalar R E) (h_tloc : TubeWeakLocality η E) :
    TubePCT η R E := by
  intro n α z hz
  rw [h_tloc n α z hz,
      ← sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => E.H n β z) α,
      h_pt n (α ∘ Fin.rev) z hz]

lemma wightman_pct_of_tubePCT_compactSupport (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (hpct : TubePCT η R E)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :
    W n α f =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) * W n (β ∘ Fin.rev) (schwartzPCTCLM n f) := by
  let v := unit_time_vector
  have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let f' := schwartzPCTCLM n f
  have hf'_supp : HasCompactSupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) :=
    hf_supp.comp_homeomorph (pctCLE n).toHomeomorph
  have hb_lhs := E.boundary n α f v hv
  have hb_rhs : Tendsto
      (fun t : ℝ => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) *
          ∫ x : Fin n → Fin 4 → ℝ,
            E.H n (β ∘ Fin.rev)
              (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f' x)
      (𝓝[>] 0)
      (𝓝 (η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) * W n (β ∘ Fin.rev) f')) :=
    (tendsto_finsetSum Finset.univ (fun β _ =>
      (E.boundary n (β ∘ Fin.rev) f' v hv).const_mul
        (∏ i, R.σ (-1, 1) (α i) (β i)))).const_mul (η ^ (n * (n - 1) / 2))
  have h_ev :
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =ᶠ[
          𝓝[>] (0 : ℝ)]
      (fun t : ℝ => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) *
          ∫ x : Fin n → Fin 4 → ℝ,
            E.H n (β ∘ Fin.rev)
              (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f' x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let line : (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
      fun x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)
    have h_line_cont : Continuous line := by
      refine continuous_pi (fun i => continuous_pi (fun k => ?_))
      exact (Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_apply i))).add
        continuous_const
    have h_int_β : ∀ β : Fin n → ι,
        Integrable (fun x : Fin n → Fin 4 → ℝ =>
          E.H n (β ∘ Fin.rev) (line x) * f' x) volume := by
      intro β
      have h_cont : Continuous (fun x : Fin n → Fin 4 → ℝ =>
          E.H n (β ∘ Fin.rev) (line x) * f' x) := by
        refine (continuous_iff_continuousAt.mpr (fun x => ?_)).mul f'.continuous
        exact ((E.analytic n (β ∘ Fin.rev)).continuousOn.continuousAt
          ((forward_tube_n_isOpen n).mem_nhds (line_mem_forward_tube n x v hv t ht))).comp
          h_line_cont.continuousAt
      exact h_cont.integrable_of_hasCompactSupport hf'_supp.mul_left
    have h_comp := (integral_comp_pct n
      (fun x : Fin n → Fin 4 → ℝ => E.H n α (line x) * f x)).symm
    change (∫ x : Fin n → Fin 4 → ℝ, E.H n α (line x) * f x) =
      ∫ x : Fin n → Fin 4 → ℝ, E.H n α (line (pctCLE n x)) * f' x at h_comp
    rw [h_comp]
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← integral_finsetSum Finset.univ
          (fun β _ => (h_int_β β).const_mul (∏ i, R.σ (-1, 1) (α i) (β i))),
        ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    have h_shift_eq :
        line (pctCLE n x) =
          fun i : Fin n => (-(line x ∘ Fin.rev)) i +
            fun k : Fin 4 => Complex.I * ((t * ((n - 1 : ℕ) : ℝ) * v k : ℝ) : ℂ) := by
      ext i k
      have h_rev : ((Fin.rev i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (i : ℕ) := by
        have h_eq : (Fin.rev i : ℕ) = n - 1 - (i : ℕ) := by
          rw [Fin.val_rev]
          omega
        rw [h_eq, Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt)]
      dsimp only [line, pctCLE_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply]
      rw [h_rev]
      push_cast
      ring
    have h_nr_mem : -(line x ∘ Fin.rev) ∈ forward_tube_n n :=
      neg_rev_mem_forward_tube_n n (line x) (line_mem_forward_tube n x v hv t ht)
    dsimp only
    rw [h_shift_eq,
        h_trans n α (-(line x ∘ Fin.rev))
          (fun k : Fin 4 => Complex.I * ((t * ((n - 1 : ℕ) : ℝ) * v k : ℝ) : ℂ)) h_nr_mem,
        hpct n α (line x) (line_mem_forward_tube n x v hv t ht),
        mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb_lhs.congr' h_ev) hb_rhs

theorem wightman_pct_of_tubePCT_general (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (hpct : TubePCT η R E)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z) :
    WightmanPCT η R W := by
  intro n α f f' hf'
  have hf'_eq : f' = schwartzPCTCLM n f := by
    ext x
    have h_inv := hf' (pctCLE n x)
    have h_pct_inv : (fun i => -(pctCLE n x) (Fin.rev i)) = x := pctCLE_involutive n x
    rw [h_pct_inv] at h_inv
    exact h_inv
  rw [hf'_eq]
  have h_seq := schwartzCutoffSeq_tendsto n f
  have h_lhs : Tendsto (fun k : ℕ => W n α (schwartzCutoffSeq n f k))
      Filter.atTop (𝓝 (W n α f)) :=
    ((W n α).continuous.tendsto f).comp h_seq
  have h_rhs : Tendsto
      (fun k : ℕ => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) *
            W n (β ∘ Fin.rev) (schwartzPCTCLM n (schwartzCutoffSeq n f k)))
      Filter.atTop
      (𝓝 (η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) * W n (β ∘ Fin.rev) (schwartzPCTCLM n f))) :=
    (tendsto_finsetSum Finset.univ (fun β _ =>
      (((W n (β ∘ Fin.rev)).continuous.tendsto _).comp
        (((schwartzPCTCLM n).continuous.tendsto f).comp h_seq)).const_mul
        (∏ i, R.σ (-1, 1) (α i) (β i)))).const_mul (η ^ (n * (n - 1) / 2))
  have h_eq :
      (fun k : ℕ => W n α (schwartzCutoffSeq n f k)) =
      (fun k : ℕ => η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) *
            W n (β ∘ Fin.rev) (schwartzPCTCLM n (schwartzCutoffSeq n f k))) := by
    ext k
    exact wightman_pct_of_tubePCT_compactSupport R W E hpct h_trans n α
      (schwartzCutoffSeq n f k) (schwartzCutoffSeq_hasCompactSupport n f k)
  exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)

theorem tubePCT_of_wightmanPCT (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : WightmanPCT η R W) :
    TubePCT η R E := by
  intro n α z hz
  let U_flat : Set (Fin (n * 4) → ℂ) := (spacetimeFlatCLE_C n).symm ⁻¹' extended_tube_n n
  have hU_open : IsOpen U_flat :=
    (extended_tube_is_open n).preimage (spacetimeFlatCLE_C n).symm.continuous
  have hU_preconn : IsPreconnected U_flat := isPreconnected_flat_extended_tube n
  let negRevCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => -(w ∘ Fin.rev)
        map_add' := fun x y => by ext i μ; simp [add_comm]
        map_smul' := fun c x => by ext i μ; simp }
  let pCLM : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    negRevCLM.comp (spacetimeFlatCLE_C n).symm.toContinuousLinearMap
  let F₁ : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => spinor_H_ext R W E n α ((spacetimeFlatCLE_C n).symm w)
  let F₂ : (Fin (n * 4) → ℂ) → ℂ :=
    fun w => η ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * spinor_H_ext R W E n (β ∘ Fin.rev) (pCLM w)
  have hF₁_an : AnalyticOnNhd ℂ F₁ U_flat := fun w hw =>
    (spinor_H_ext_analyticOnNhd R W E h_cov n α ((spacetimeFlatCLE_C n).symm w) hw).comp
      ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  have hF₂_an : AnalyticOnNhd ℂ F₂ U_flat := fun w hw =>
    analyticAt_const.mul (fintype_sum_analyticAt _ w (fun β =>
      analyticAt_const.mul ((spinor_H_ext_analyticOnNhd R W E h_cov n (β ∘ Fin.rev) (pCLM w)
        (neg_rev_mem_extended_tube_n_of_mem n hw)).comp (pCLM.analyticAt w))))
  have h_real_mem : ∀ u ∈ (jostBallFlatOpens n : Set (Fin (n * 4) → ℝ)),
      (fun p => (u p : ℂ)) ∈ U_flat := by
    intro u hu
    change (spacetimeFlatCLE_C n).symm (fun p => (u p : ℂ)) ∈ extended_tube_n n
    rw [spacetimeFlatCLE_C_symm_ofReal]
    exact coeReal_mem_extended_tube_of_mem_jost_points n
      (symm_mem_jost_points_of_mem_jostBallFlat n hu)
  let g₁ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₁ (fun p => (u p : ℂ))
  let g₂ : (Fin (n * 4) → ℝ) → ℂ := fun u => F₂ (fun p => (u p : ℂ))
  have h_emb_cont : Continuous (fun u : Fin (n * 4) → ℝ => (fun p => (u p : ℂ))) :=
    continuous_pi (fun p => Complex.continuous_ofReal.comp (continuous_apply p))
  have hg₁_contOn : ContinuousOn g₁ (jostBallFlatOpens n) :=
    hF₁_an.continuousOn.comp h_emb_cont.continuousOn h_real_mem
  have hg₂_contOn : ContinuousOn g₂ (jostBallFlatOpens n) :=
    hF₂_an.continuousOn.comp h_emb_cont.continuousOn h_real_mem
  have hg₁_loc : LocallyIntegrableOn g₁ (jostBallFlatOpens n) volume :=
    hg₁_contOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
  have hg₂_loc : LocallyIntegrableOn g₂ (jostBallFlatOpens n) volume :=
    hg₂_contOn.locallyIntegrableOn (jostBallFlatOpens n).isOpen.measurableSet
  have h_eq_dist : Distribution.EqualOn (jostBallFlatOpens n)
      (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₁)
      (Distribution.ofLocallyIntegrableOn (jostBallFlatOpens n) g₂)
      (jostBallFlatOpens n) subset_rfl := by
    intro φ _hφ
    rw [Distribution.ofLocallyIntegrableOn_apply hg₁_loc,
        Distribution.ofLocallyIntegrableOn_apply hg₂_loc,
        ← integral_comp_spacetimeFlatCLE n, ← integral_comp_spacetimeFlatCLE n]
    let ψ := Distribution.testFunctionToSchwartzCLM (jostBallFlatOpens n) φ
    let f := schwartzFlatCLM n ψ
    let f' := schwartzPCTCLM n f
    have hψ_supp : HasCompactSupport (fun u => ψ u) :=
      φ.hasCompactSupport'.comp_left Complex.ofReal_zero
    have hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hasCompactSupport_schwartzFlatCLM n hψ_supp
    have hf'_supp : HasCompactSupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hf_supp.comp_homeomorph (pctCLE n).toHomeomorph
    have hψ_tsupp : tsupport (fun u => ψ u) ⊆ jostBallFlatOpens n := by
      refine (closure_mono (fun u hu => ?_)).trans φ.tsupport_subset'
      intro h0
      apply hu
      have h0' : φ u = 0 := h0
      change (φ u : ℂ) = 0
      rw [h0', Complex.ofReal_zero]
    have hf_ext : ∀ x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n x ∈ extended_tube_n n := by
      intro x hx
      have hu : spacetimeFlatCLE n x ∈ jostBallFlatOpens n :=
        hψ_tsupp (mem_tsupport_of_comp_continuous (spacetimeFlatCLE n).continuous hx)
      have h_symm := symm_mem_jost_points_of_mem_jostBallFlat n hu
      rw [ContinuousLinearEquiv.symm_apply_apply] at h_symm
      exact coeReal_mem_extended_tube_of_mem_jost_points n h_symm
    have hf'_ext : ∀ y ∈ tsupport (f' : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n y ∈ extended_tube_n n := by
      intro y hy
      have hy_pct : pctCLE n y ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (pctCLE n).continuous hy
      have h_nr_mem := neg_rev_mem_extended_tube_n_of_mem n (hf_ext (pctCLE n y) hy_pct)
      have h_coe : -((coeReal n (pctCLE n y)) ∘ Fin.rev) = coeReal n y := by
        ext i k
        simp [coeReal, pctCLE_apply, Fin.rev_rev]
      rwa [h_coe] at h_nr_mem
    have h_int₁ : (∫ x : Fin n → Fin 4 → ℝ,
        g₁ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) = W n α f := by
      rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
        R W E h_cov n α f hf_supp hf_ext]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₁, F₁, f, ψ]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      rw [h_symm]
    have h_int_β : ∀ β : Fin n → ι,
        Integrable (fun x : Fin n → Fin 4 → ℝ =>
          spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n x ∘ Fin.rev)) * f x) volume := by
      intro β
      have h_maps_K : Set.MapsTo
          (fun x : Fin n → Fin 4 → ℝ => -(coeReal n x ∘ Fin.rev))
          (tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) (extended_tube_n n) :=
        fun x hx => neg_rev_mem_extended_tube_n_of_mem n (hf_ext x hx)
      have h_coe_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => -(coeReal n x ∘ Fin.rev)) := by
        refine continuous_pi (fun i => continuous_pi (fun k => ?_))
        exact (Complex.continuous_ofReal.comp
          ((continuous_apply k).comp (continuous_apply (Fin.rev i)))).neg
      have h_contOn : ContinuousOn
          (fun x : Fin n → Fin 4 → ℝ =>
            spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n x ∘ Fin.rev)) * f x)
          (tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :=
        (((spinor_H_ext_analyticOnNhd R W E h_cov n (β ∘ Fin.rev)).continuousOn.comp
          h_coe_cont.continuousOn h_maps_K).mul f.continuous.continuousOn)
      have h_cont : Continuous
          (fun x : Fin n → Fin 4 → ℝ =>
            spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n x ∘ Fin.rev)) * f x) := by
        refine continuous_iff_continuousAt.mpr (fun x => ?_)
        by_cases hx : x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)
        · have hH_at : ContinuousAt (spinor_H_ext R W E n (β ∘ Fin.rev))
              (-(coeReal n x ∘ Fin.rev)) :=
            (spinor_H_ext_analyticOnNhd R W E h_cov n (β ∘ Fin.rev)).continuousOn.continuousAt
              ((extended_tube_is_open n).mem_nhds (h_maps_K hx))
          have hc_at : ContinuousAt (fun y : Fin n → Fin 4 → ℝ => -(coeReal n y ∘ Fin.rev)) x :=
            h_coe_cont.continuousAt
          have hcomp_at : ContinuousAt
              (fun y : Fin n → Fin 4 → ℝ =>
                spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n y ∘ Fin.rev))) x :=
            hH_at.tendsto.comp hc_at.tendsto
          exact hcomp_at.mul f.continuous.continuousAt
        · have h_zero :
              (fun y : Fin n → Fin 4 → ℝ =>
                spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n y ∘ Fin.rev)) * f y) =ᶠ[𝓝 x]
              fun _ => 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
            rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
          exact continuousAt_const.congr h_zero.symm
      exact h_cont.integrable_of_hasCompactSupport hf_supp.mul_left
    have h_int₂ : (∫ x : Fin n → Fin 4 → ℝ,
        g₂ (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * W n (β ∘ Fin.rev) f' := by
      have h_each : ∀ β : Fin n → ι,
          W n (β ∘ Fin.rev) f' =
            ∫ x : Fin n → Fin 4 → ℝ,
              spinor_H_ext R W E n (β ∘ Fin.rev) (-(coeReal n x ∘ Fin.rev)) * f x := by
        intro β
        rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
              R W E h_cov n (β ∘ Fin.rev) f' hf'_supp hf'_ext,
            ← integral_comp_pct n (fun y : Fin n → Fin 4 → ℝ =>
              spinor_H_ext R W E n (β ∘ Fin.rev) (coeReal n y) * f' y)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        dsimp [f']
        have h_coe : coeReal n (fun i => -x (Fin.rev i)) = -(coeReal n x ∘ Fin.rev) := by
          ext i k
          simp [coeReal]
        have h_inv_x : (fun i : Fin n => -(-x (Fin.rev (Fin.rev i)))) = x := by
          ext i k
          simp [Fin.rev_rev]
        rw [h_coe, h_inv_x]
      simp_rw [h_each, ← MeasureTheory.integral_const_mul]
      rw [← integral_finsetSum Finset.univ
            (fun β _ => (h_int_β β).const_mul (∏ i, R.σ (-1, 1) (α i) (β i))),
          ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp [g₂, F₂, pCLM, negRevCLM, f, ψ]
      have h_symm :
          ((spacetimeFlatCLE_C n).symm fun p =>
            (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
            coeReal n x :=
        (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
      rw [h_symm, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
    rw [h_int₁, h_int₂]
    refine hpct n α f f' (fun x => ?_)
    dsimp [f']
    congr 1
    ext i k
    simp [Fin.rev_rev]
  have h_real_eq : EqOn g₁ g₂ (jostBallFlatOpens n) :=
    Distribution.eqOn_of_equalOn_continuousOn subset_rfl
      hg₁_loc hg₂_loc hg₁_contOn hg₂_contOn h_eq_dist
  have h_all : EqOn F₁ F₂ U_flat :=
    Distribution.analyticOnNhd_eqOn_of_real_open hU_open hU_preconn hF₁_an hF₂_an
      (jostBallFlatOpens n).isOpen (jostBallFlatOpens_nonempty n) h_real_mem h_real_eq
  have h_nr : -(z ∘ Fin.rev) ∈ forward_tube_n n := neg_rev_mem_forward_tube_n n z hz
  have h_mem : spacetimeFlatCLE_C n (-(z ∘ Fin.rev)) ∈ U_flat := by
    change (spacetimeFlatCLE_C n).symm (spacetimeFlatCLE_C n (-(z ∘ Fin.rev))) ∈ extended_tube_n n
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact forward_tube_subset_extended_tube_n n h_nr
  have h_eval := h_all h_mem
  dsimp [F₁, F₂, pCLM, negRevCLM] at h_eval
  rw [ContinuousLinearEquiv.symm_apply_apply, neg_rev_involutive n z,
      spinor_H_ext_eq_on_forward_tube R W E h_cov n α h_nr] at h_eval
  simp_rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n _ hz] at h_eval
  exact h_eval

theorem tubePCT_iff_wightmanPCT_general (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z) :
    TubePCT η R E ↔ WightmanPCT η R W :=
  ⟨fun hpct => wightman_pct_of_tubePCT_general R W E hpct h_trans,
   tubePCT_of_wightmanPCT R W E h_cov⟩

theorem wightman_pct_of_weakLocality_general (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E)
    (h_trans : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
      z ∈ forward_tube_n n → E.H n α (fun i => z i + a) = E.H n α z)
    (hloc : WeakLocality η W) :
    WightmanPCT η R W :=
  wightman_pct_of_tubePCT_general R W E
    (tubePCT_of_weakLocality R W E h_cov hloc) h_trans

theorem entire_weakLocality_of_tubePCT (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E) :
    WeakLocality η W := by
  intro n α f f' _hf_jost hf'
  have hf'_eq : f' = schwartzRevCLM n f := by
    ext x
    have h_inv := hf' (revCLE n x)
    have h_rev_inv : (fun i => (revCLE n x) (Fin.rev i)) = x := revCLE_involutive n x
    rw [h_rev_inv] at h_inv
    exact h_inv
  rw [hf'_eq]
  have h_compact : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) →
      W n α g = η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) (schwartzRevCLM n g) := by
    intro g hg_supp
    rw [entire_W_eq_integral_of_hasCompactSupport E h_entire n α g hg_supp,
        entire_W_eq_integral_of_hasCompactSupport E h_entire n (α ∘ Fin.rev)
          (schwartzRevCLM n g) (hasCompactSupport_schwartzRevCLM n hg_supp),
        ← integral_comp_rev n (fun y : Fin n → Fin 4 → ℝ =>
          E.H n (α ∘ Fin.rev) (coeReal n y) * schwartzRevCLM n g y),
        ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    have h_rev := entire_H_rev_of_tube_pct R W E h_entire h_cov hpct n α (coeReal n x)
    have h_coe_rev : (coeReal n x ∘ Fin.rev) = coeReal n (fun i => x (Fin.rev i)) := rfl
    have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
      ext i k
      simp [Fin.rev_rev]
    dsimp [schwartzRevCLM_apply]
    rw [h_rev, h_coe_rev, h_inv_x, mul_assoc]
  have h_seq := schwartzCutoffSeq_tendsto n f
  have h_lhs : Tendsto (fun k : ℕ => W n α (schwartzCutoffSeq n f k))
      Filter.atTop (𝓝 (W n α f)) :=
    ((W n α).continuous.tendsto f).comp h_seq
  have h_rhs : Tendsto
      (fun k : ℕ => η ^ (n * (n - 1) / 2) *
        W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzCutoffSeq n f k)))
      Filter.atTop
      (𝓝 (η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) (schwartzRevCLM n f))) :=
    (((W n (α ∘ Fin.rev)).continuous.tendsto _).comp
      (((schwartzRevCLM n).continuous.tendsto f).comp h_seq)).const_mul (η ^ (n * (n - 1) / 2))
  have h_eq :
      (fun k : ℕ => W n α (schwartzCutoffSeq n f k)) =
      (fun k : ℕ => η ^ (n * (n - 1) / 2) *
        W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzCutoffSeq n f k))) := by
    ext k
    exact h_compact (schwartzCutoffSeq n f k) (schwartzCutoffSeq_hasCompactSupport n f k)
  exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)

theorem entire_tubePCT_iff_weakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) :
    TubePCT η R E ↔ WeakLocality η W :=
  ⟨entire_weakLocality_of_tubePCT R W E h_entire h_cov,
   tubePCT_of_weakLocality R W E h_cov⟩

theorem isEmpty_starStructure_leftWeylRep : IsEmpty (StarStructure leftWeylRep) := by
  refine ⟨fun S => ?_⟩
  have h := S.intertwine (-1) 1
  have hL : leftWeylRep.σ (-1, 1) = -1 := by
    change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = -1
    simp [Matrix.SpecialLinearGroup.coe_neg]
  have hR : (leftWeylRep.σ (sl2c_conj 1, sl2c_conj (-1))).map star = 1 := by
    rw [sl2c_conj_one]
    change ((1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ).map star = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hL, hR, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul] at h
  have h_inv : -(S.C * S.C.map star) = S.C * S.C.map star := by
    rw [← Matrix.neg_mul, h]
  rw [S.involutive] at h_inv
  have h00 : (-1 : ℂ) = 1 := by
    simpa using congr_fun (congr_fun h_inv 0) 0
  norm_num at h00

lemma neg_mem_extended_tube_n (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    -z ∈ extended_tube_n n := by
  apply backward_tube_subset_extended_tube_n n
  rw [← neg_mem_forward_tube_n_iff n (-z), neg_neg]
  exact hz

theorem spinor_H_ext_neg_one_one (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    spinor_H_ext R W E n α (-z) =
      ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n β z := by
  have h_smul : spinorPhi ((-1 : SL2C), (1 : SL2C)) • z = -z :=
    spinorPhi_neg_one_one_smul n z
  rw [← h_smul, spinor_H_ext_complexCovariant R W E h_cov n (-1, 1) z α]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n β hz]

theorem spinor_H_ext_neg_rev (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    E.H n α (-(z ∘ Fin.rev)) =
      ∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * spinor_H_ext R W E n β (z ∘ Fin.rev) := by
  rw [← spinor_H_ext_eq_on_forward_tube R W E h_cov n α (neg_rev_mem_forward_tube_n n z hz)]
  have h_smul : spinorPhi ((-1 : SL2C), (1 : SL2C)) • (z ∘ Fin.rev) = -(z ∘ Fin.rev) :=
    spinorPhi_neg_one_one_smul n (z ∘ Fin.rev)
  rw [← h_smul]
  exact spinor_H_ext_complexCovariant R W E h_cov n (-1, 1) (z ∘ Fin.rev) α

theorem tubePCT_two_of_scalar_pt (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    {η δ : ℂ} (E : TubeExtension W)
    (hδ : R.σ (-1, 1) = δ • (1 : Matrix ι ι ℂ)) (hδ_sq : δ ^ 2 = 1)
    (hpct : TubePCT η R E)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 α (-(z ∘ Fin.rev)) = η * E.H 2 (α ∘ Fin.rev) z := by
  have h := hpct 2 α z hz
  rw [two_mul_two_sub_one_div_two, pow_one] at h
  have h_prod : ∀ β : Fin 2 → ι,
      (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) = if α = β then 1 else 0 := by
    intro β
    rw [hδ]
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hδ_sq]
    · rw [ite_eq_right hab]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact hab (funext hc)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
  simp_rw [h_prod] at h
  simpa using h

lemma stdRep_sigma_neg_one_one :
    stdRep.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  change spinorPhi_matrix (-1) 1 i j = ((-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j
  have hval : spinorPhi_matrix (-1) 1 = spinorPT.val.val := rfl
  rw [hval, spinorPT_val]
  by_cases hij : i = j <;> simp [hij]

lemma leftWeylRep_sigma_neg_one_one :
    leftWeylRep.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1
  simp [Matrix.SpecialLinearGroup.coe_neg]

noncomputable def sl2c_iSigma3 : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by rw [Matrix.det_fin_two]; simp⟩

noncomputable def sl2c_iSigma1 : SL2C :=
  ⟨!![0, Complex.I; Complex.I, 0], by rw [Matrix.det_fin_two]; simp⟩

def timeAxisVecC (c : ℂ) : Fin 4 → ℂ := ![c, 0, 0, 0]

lemma vec_to_spinor_timeAxisVecC (c : ℂ) :
    vec_to_spinor (timeAxisVecC c) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeAxisVecC, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]

lemma origin_timeAxisVecC_mem_forward_tube_two {t : ℝ} (ht : 0 < t) :
    ![0, timeAxisVecC (Complex.I * (t : ℂ))] ∈ forward_tube_n 2 := by
  intro i hi
  fin_cases i
  · change (fun k => -((![0, timeAxisVecC (Complex.I * (t : ℂ))] (0 : Fin 2) -
        ![0, timeAxisVecC (Complex.I * (t : ℂ))] (1 : Fin 2)) k).im) ∈ forward_light_cone
    have hv : (fun k : Fin 4 => -((![0, timeAxisVecC (Complex.I * (t : ℂ))] (0 : Fin 2) -
        ![0, timeAxisVecC (Complex.I * (t : ℂ))] (1 : Fin 2)) k).im) = ![t, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp [timeAxisVecC]
    rw [hv]
    refine ⟨ht, ?_⟩
    rw [minkowskiInner_explicit]
    change t * t - (0 : ℝ) * 0 - 0 * 0 - 0 * 0 > 0
    nlinarith
  · simp at hi

lemma spinorPhi_smul_origin_pair (A B : SL2C) (w : Fin 4 → ℂ) :
    spinorPhi (A, B) • (![0, w] : Fin 2 → Fin 4 → ℂ) =
      ![0, spinor_action A.1 B.1 w] := by
  ext i k
  fin_cases i
  · change ((spinorPhi_matrix A B).mulVec 0) k = 0
    rw [Matrix.mulVec_zero]
    rfl
  · change ((spinorPhi_matrix A B).mulVec w) k = spinor_action A.1 B.1 w k
    rw [spinorPhi_matrix_mulVec]

lemma spinor_action_timeAxisVecC_of_mul_transpose_eq_one (A B : SL2C)
    (hAB : A.1 * B.1ᵀ = 1) (c : ℂ) :
    spinor_action A.1 B.1 (timeAxisVecC c) = timeAxisVecC c := by
  dsimp [spinor_action]
  rw [vec_to_spinor_timeAxisVecC]
  have hmul : A.1 * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * B.1ᵀ =
      vec_to_spinor (timeAxisVecC c) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hAB, vec_to_spinor_timeAxisVecC]
  rw [hmul, spinor_to_vec_left_inv]

lemma sl2c_iSigma3_mul_neg_transpose :
    sl2c_iSigma3.1 * (-sl2c_iSigma3 : SL2C).1ᵀ = 1 := by
  have hneg : (-sl2c_iSigma3 : SL2C).1 = -sl2c_iSigma3.1 := rfl
  rw [hneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2c_iSigma3, Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2c_iSigma1_mul_neg_transpose :
    sl2c_iSigma1.1 * (-sl2c_iSigma1 : SL2C).1ᵀ = 1 := by
  have hneg : (-sl2c_iSigma1 : SL2C).1 = -sl2c_iSigma1.1 := rfl
  rw [hneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2c_iSigma1, Matrix.mul_apply, Fin.sum_univ_two]

lemma stdRep_sigma_iSigma3 :
    stdRep.σ (sl2c_iSigma3, -sl2c_iSigma3) = Matrix.diagonal ![1, -1, -1, 1] := by
  change spinorPhi_matrix sl2c_iSigma3 (-sl2c_iSigma3) = Matrix.diagonal ![1, -1, -1, 1]
  apply matrix_eq_of_mulVec_eq
  intro x
  rw [spinorPhi_matrix_mulVec]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_three, Complex.I_mul_I, mul_neg_one]
  have hd2 : (![1, -1, -1, 1] : Fin 4 → ℂ) 2 = -1 := rfl
  have hd3 : (![1, -1, -1, 1] : Fin 4 → ℂ) 3 = 1 := rfl
  have hneg : (-sl2c_iSigma3 : SL2C).1 = -sl2c_iSigma3.1 := rfl
  have h_act : sl2c_iSigma3.1 * vec_to_spinor x * (-sl2c_iSigma3 : SL2C).1ᵀ =
      vec_to_spinor ((Matrix.diagonal ![1, -1, -1, 1]).mulVec x) := by
    rw [hneg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      { simp only [sl2c_iSigma3, vec_to_spinor,
          sigma_0, sigma_1, sigma_2, sigma_3, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue]
        repeat rw [Fin.zero_eta]
        repeat rw [Fin.mk_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        repeat rw [hd2]
        repeat rw [hd3]
        ring_nf
        repeat rw [Complex.I_sq]
        repeat rw [hI3]
        ring }
  unfold spinor_action
  rw [h_act, spinor_to_vec_left_inv]

lemma stdRep_sigma_iSigma1 :
    stdRep.σ (sl2c_iSigma1, -sl2c_iSigma1) = Matrix.diagonal ![1, 1, -1, -1] := by
  change spinorPhi_matrix sl2c_iSigma1 (-sl2c_iSigma1) = Matrix.diagonal ![1, 1, -1, -1]
  apply matrix_eq_of_mulVec_eq
  intro x
  rw [spinorPhi_matrix_mulVec]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_three, Complex.I_mul_I, mul_neg_one]
  have hd2 : (![1, 1, -1, -1] : Fin 4 → ℂ) 2 = -1 := rfl
  have hd3 : (![1, 1, -1, -1] : Fin 4 → ℂ) 3 = -1 := rfl
  have hneg : (-sl2c_iSigma1 : SL2C).1 = -sl2c_iSigma1.1 := rfl
  have h_act : sl2c_iSigma1.1 * vec_to_spinor x * (-sl2c_iSigma1 : SL2C).1ᵀ =
      vec_to_spinor ((Matrix.diagonal ![1, 1, -1, -1]).mulVec x) := by
    rw [hneg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      { simp only [sl2c_iSigma1, vec_to_spinor,
          sigma_0, sigma_1, sigma_2, sigma_3, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue]
        repeat rw [Fin.zero_eta]
        repeat rw [Fin.mk_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        repeat rw [hd2]
        repeat rw [hd3]
        ring_nf
        repeat rw [Complex.I_sq]
        repeat rw [hI3]
        ring }
  unfold spinor_action
  rw [h_act, spinor_to_vec_left_inv]

lemma H_two_timeAxis_eq_of_diagonal_stabilizer {W : WightmanFamily ι}
    {R : HolomorphicLorentzRep ι} (E : TubeExtension W) (h_ccov : ComplexCovariant R E)
    (A B : SL2C) (hAB : A.1 * B.1ᵀ = 1) (d : ι → ℂ)
    (hd : R.σ (A, B) = Matrix.diagonal d)
    {t : ℝ} (ht : 0 < t) (α : Fin 2 → ι) :
    E.H 2 α ![0, timeAxisVecC (Complex.I * (t : ℂ))] =
      (d (α 0) * d (α 1)) * E.H 2 α ![0, timeAxisVecC (Complex.I * (t : ℂ))] := by
  let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
  have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
  have h_fix : spinorPhi (A, B) • z_t = z_t := by
    dsimp [z_t]
    rw [spinorPhi_smul_origin_pair, spinor_action_timeAxisVecC_of_mul_transpose_eq_one A B hAB]
  have h_cov := h_ccov 2 A B z_t hz_t (by rwa [h_fix]) α
  rw [h_fix] at h_cov
  have h_prod : ∀ β : Fin 2 → ι,
      (∏ i : Fin 2, R.σ (A, B) (α i) (β i)) =
        if α = β then d (α 0) * d (α 1) else 0 := by
    intro β
    rw [hd, Fin.prod_univ_two]
    by_cases h : α = β
    · subst h
      simp
    · rw [ite_eq_right h]
      by_cases h0 : α 0 = β 0
      · have h1 : α 1 ≠ β 1 := by
          intro h1
          apply h
          ext i
          fin_cases i <;> assumption
        rw [Matrix.diagonal_apply_ne _ h1, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ h0, zero_mul]
  simp_rw [h_prod] at h_cov
  simpa using h_cov

lemma stdRep_H_two_timeAxis_offDiag_eq_zero {W : WightmanFamily (Fin 4)}
    (E : TubeExtension W) (h_ccov : ComplexCovariant stdRep E)
    {t : ℝ} (ht : 0 < t) (β : Fin 2 → Fin 4) (hne : β 0 ≠ β 1) :
    E.H 2 β ![0, timeAxisVecC (Complex.I * (t : ℂ))] = 0 := by
  have h3 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma3 (-sl2c_iSigma3) sl2c_iSigma3_mul_neg_transpose
    ![1, -1, -1, 1] stdRep_sigma_iSigma3 ht β
  have h1 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma1 (-sl2c_iSigma1) sl2c_iSigma1_mul_neg_transpose
    ![1, 1, -1, -1] stdRep_sigma_iSigma1 ht β
  have : ∀ a b : Fin 4, a ≠ b →
      ((![1, -1, -1, 1] : Fin 4 → ℂ) a * (![1, -1, -1, 1] : Fin 4 → ℂ) b = -1) ∨
      ((![1, 1, -1, -1] : Fin 4 → ℂ) a * (![1, 1, -1, -1] : Fin 4 → ℂ) b = -1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  rcases this (β 0) (β 1) hne with hs3 | hs1
  · rw [hs3] at h3
    linear_combination (1 / 2 : ℂ) * h3
  · rw [hs1] at h1
    linear_combination (1 / 2 : ℂ) * h1

lemma leftWeylRep_H_two_timeAxis_antisymm {W : WightmanFamily (Fin 2)}
    (E : TubeExtension W) (h_ccov : ComplexCovariant leftWeylRep E)
    {t : ℝ} (ht : 0 < t) :
    E.H 2 ![0, 0] ![0, timeAxisVecC (Complex.I * (t : ℂ))] = 0 ∧
    E.H 2 ![1, 1] ![0, timeAxisVecC (Complex.I * (t : ℂ))] = 0 ∧
    E.H 2 ![0, 1] ![0, timeAxisVecC (Complex.I * (t : ℂ))] =
      - E.H 2 ![1, 0] ![0, timeAxisVecC (Complex.I * (t : ℂ))] := by
  let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
  have hd3 : leftWeylRep.σ (sl2c_iSigma3, -sl2c_iSigma3) =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h00 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma3 (-sl2c_iSigma3) sl2c_iSigma3_mul_neg_transpose
    ![Complex.I, -Complex.I] hd3 ht ![0, 0]
  have h11 := H_two_timeAxis_eq_of_diagonal_stabilizer E h_ccov
    sl2c_iSigma3 (-sl2c_iSigma3) sl2c_iSigma3_mul_neg_transpose
    ![Complex.I, -Complex.I] hd3 ht ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul_neg, Complex.I_mul_I] at h00 h11
  have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
  have h_fix1 : spinorPhi (sl2c_iSigma1, -sl2c_iSigma1) • z_t = z_t := by
    dsimp [z_t]
    rw [spinorPhi_smul_origin_pair,
      spinor_action_timeAxisVecC_of_mul_transpose_eq_one _ _ sl2c_iSigma1_mul_neg_transpose]
  have h01 := h_ccov 2 sl2c_iSigma1 (-sl2c_iSigma1) z_t hz_t (by rwa [h_fix1]) ![0, 1]
  rw [h_fix1] at h01
  refine ⟨by linear_combination (1 / 2 : ℂ) * h00, by linear_combination (1 / 2 : ℂ) * h11, ?_⟩
  let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun β => (β 0, β 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun β => by ext i; fin_cases i <;> rfl }
  rw [← e2.sum_comp, Fintype.sum_prod_type] at h01
  simp_rw [Fin.sum_univ_two] at h01
  simp only [e2, Equiv.coe_fn_mk, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have h_s00 : leftWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 0 0 = 0 := rfl
  have h_s11 : leftWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 1 1 = 0 := rfl
  have h_s01 : leftWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 0 1 = Complex.I := rfl
  have h_s10 : leftWeylRep.σ (sl2c_iSigma1, -sl2c_iSigma1) 1 0 = Complex.I := rfl
  rw [h_s00, h_s11, h_s01, h_s10] at h01
  simp only [zero_mul, mul_zero, zero_add, add_zero, Complex.I_mul_I, neg_one_mul] at h01
  exact h01

lemma imagConeVec_mem_forward_tube_two {y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone) :
    ![0, fun k => Complex.I * (y k : ℂ)] ∈ forward_tube_n 2 := by
  intro i hi
  fin_cases i
  · change (fun k : Fin 4 =>
      -((![0, fun k => Complex.I * (y k : ℂ)] (0 : Fin 2) -
        ![0, fun k => Complex.I * (y k : ℂ)] (1 : Fin 2)) k).im) ∈ forward_light_cone
    have h_im : (fun k : Fin 4 =>
        -((![0, fun k => Complex.I * (y k : ℂ)] (0 : Fin 2) -
          ![0, fun k => Complex.I * (y k : ℂ)] (1 : Fin 2)) k).im) = y := by
      ext k
      simp
    rwa [h_im]
  · simp at hi

lemma exists_sl2c_left_orbit_imagCone {y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone) :
    ∃ (t : ℝ) (_ : 0 < t) (A : SL2C),
      spinorPhi (A, 1) • (![0, timeAxisVecC (Complex.I * (t : ℂ))] : Fin 2 → Fin 4 → ℂ) =
        ![0, fun k => Complex.I * (y k : ℂ)] := by
  let t : ℝ := Real.sqrt (minkowskiInner y y)
  have ht : 0 < t := Real.sqrt_pos.mpr hy.2
  let c : ℂ := Complex.I * (t : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  let ζ : Fin 4 → ℂ := fun k => Complex.I * (y k : ℂ)
  have hdet : (vec_to_spinor ζ).det = c ^ 2 := by
    rw [vec_to_spinor_det]
    dsimp [ζ, c, t]
    have hsq : (Real.sqrt (minkowskiInner y y)) ^ 2 = minkowskiInner y y :=
      Real.sq_sqrt hy.2.le
    have hm := minkowskiInner_explicit y
    calc (Complex.I * ↑(y 0)) ^ 2 - (Complex.I * ↑(y 1)) ^ 2 -
          (Complex.I * ↑(y 2)) ^ 2 - (Complex.I * ↑(y 3)) ^ 2
      _ = Complex.I ^ 2 * ((y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2) := by
          ring
      _ = Complex.I ^ 2 * ((minkowskiInner y y : ℝ) : ℂ) := by
          rw [hm]
          push_cast
          ring
      _ = (Complex.I * ↑(Real.sqrt (minkowskiInner y y))) ^ 2 := by
          rw [mul_pow, ← Complex.ofReal_pow, hsq]
  have hA_det : (c⁻¹ • vec_to_spinor ζ).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hdet, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hc_ne)]
  let A : SL2C := ⟨c⁻¹ • vec_to_spinor ζ, hA_det⟩
  refine ⟨t, ht, A, ?_⟩
  rw [spinorPhi_smul_origin_pair]
  have h_act : spinor_action A.1 (1 : SL2C).1 (timeAxisVecC c) = ζ := by
    unfold spinor_action
    have hA_val : A.1 = c⁻¹ • vec_to_spinor ζ := rfl
    have h1_val : (1 : SL2C).1ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.transpose_one
    rw [hA_val, h1_val, vec_to_spinor_timeAxisVecC, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hc_ne, one_smul, spinor_to_vec_left_inv]
  rw [h_act]

lemma exists_sl2c_right_orbit_imagCone {y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone) :
    ∃ (t : ℝ) (_ : 0 < t) (B : SL2C),
      spinorPhi (1, B) • (![0, timeAxisVecC (Complex.I * (t : ℂ))] : Fin 2 → Fin 4 → ℂ) =
        ![0, fun k => Complex.I * (y k : ℂ)] := by
  let t : ℝ := Real.sqrt (minkowskiInner y y)
  have ht : 0 < t := Real.sqrt_pos.mpr hy.2
  let c : ℂ := Complex.I * (t : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  let ζ : Fin 4 → ℂ := fun k => Complex.I * (y k : ℂ)
  have hdet : (vec_to_spinor ζ).det = c ^ 2 := by
    rw [vec_to_spinor_det]
    dsimp [ζ, c, t]
    have hsq : (Real.sqrt (minkowskiInner y y)) ^ 2 = minkowskiInner y y :=
      Real.sq_sqrt hy.2.le
    have hm := minkowskiInner_explicit y
    calc (Complex.I * ↑(y 0)) ^ 2 - (Complex.I * ↑(y 1)) ^ 2 -
          (Complex.I * ↑(y 2)) ^ 2 - (Complex.I * ↑(y 3)) ^ 2
      _ = Complex.I ^ 2 * ((y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2) := by
          ring
      _ = Complex.I ^ 2 * ((minkowskiInner y y : ℝ) : ℂ) := by
          rw [hm]
          push_cast
          ring
      _ = (Complex.I * ↑(Real.sqrt (minkowskiInner y y))) ^ 2 := by
          rw [mul_pow, ← Complex.ofReal_pow, hsq]
  have hB_det : ((c⁻¹ • vec_to_spinor ζ)ᵀ).det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin, hdet, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hc_ne)]
  let B : SL2C := ⟨(c⁻¹ • vec_to_spinor ζ)ᵀ, hB_det⟩
  refine ⟨t, ht, B, ?_⟩
  rw [spinorPhi_smul_origin_pair]
  have h_act : spinor_action (1 : SL2C).1 B.1 (timeAxisVecC c) = ζ := by
    unfold spinor_action
    have h1_val : (1 : SL2C).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    have hB_val : B.1ᵀ = c⁻¹ • vec_to_spinor ζ := Matrix.transpose_transpose _
    rw [h1_val, hB_val, vec_to_spinor_timeAxisVecC, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul, spinor_to_vec_left_inv]
  rw [h_act]

omit [Fintype ι] [DecidableEq ι] in
theorem H_two_origin_exchange_of_imagCone {W : WightmanFamily ι}
    (E : TubeExtension W) (ε : ℂ)
    (h_cone : ∀ y ∈ forward_light_cone, ∀ α : Fin 2 → ι,
      E.H 2 α ![0, fun k => Complex.I * (y k : ℂ)] =
        ε * E.H 2 (α ∘ Fin.rev) ![0, fun k => Complex.I * (y k : ℂ)])
    (α : Fin 2 → ι) (w : Fin 4 → ℂ) (hw : ![0, w] ∈ forward_tube_n 2) :
    E.H 2 α ![0, w] = ε * E.H 2 (α ∘ Fin.rev) ![0, w] := by
  let reMap : (Fin 4 → ℂ) → (Fin 4 → ℝ) := fun u k => (u k).re
  have h_reMap_cont : Continuous reMap :=
    continuous_pi fun k => Complex.continuous_re.comp (continuous_apply k)
  let Ω : Set (Fin 4 → ℂ) := reMap ⁻¹' forward_light_cone
  have hΩ_open : IsOpen Ω := forward_light_cone_isOpen.preimage h_reMap_cont
  have hΩ_conv : Convex ℝ Ω := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have h_lin : reMap (a • u₁ + b • u₂) = a • reMap u₁ + b • reMap u₂ := by
      ext k
      simp [reMap]
    change reMap (a • u₁ + b • u₂) ∈ forward_light_cone
    rw [h_lin]
    exact forward_light_cone_convex hu₁ hu₂ ha hb hab
  let embedL : (Fin 4 → ℂ) →L[ℂ] (Fin 2 → Fin 4 → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      if i = 0 then 0 else Complex.I • ContinuousLinearMap.id ℂ (Fin 4 → ℂ)
  have h_embed_eq : ∀ u : Fin 4 → ℂ,
      embedL u = ![0, fun k => Complex.I * u k] := by
    intro u
    ext i k
    fin_cases i <;> simp [embedL]
  have h_embed_tube : ∀ u ∈ Ω, embedL u ∈ forward_tube_n 2 := by
    intro u hu
    rw [h_embed_eq]
    intro i hi
    fin_cases i
    · change (fun k : Fin 4 =>
        -((![0, fun k => Complex.I * u k] (0 : Fin 2) -
          ![0, fun k => Complex.I * u k] (1 : Fin 2)) k).im) ∈ forward_light_cone
      have h_im : (fun k : Fin 4 =>
          -((![0, fun k => Complex.I * u k] (0 : Fin 2) -
            ![0, fun k => Complex.I * u k] (1 : Fin 2)) k).im) = reMap u := by
        ext k
        simp [reMap]
      rw [h_im]
      exact hu
    · simp at hi
  let F : (Fin 4 → ℂ) → ℂ :=
    fun u => E.H 2 α (embedL u) - ε * E.H 2 (α ∘ Fin.rev) (embedL u)
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    intro u hu
    have h1 : AnalyticAt ℂ (E.H 2 α) (embedL u) :=
      (E.analytic 2 α).analyticAt ((forward_tube_n_isOpen 2).mem_nhds (h_embed_tube u hu))
    have h2 : AnalyticAt ℂ (E.H 2 (α ∘ Fin.rev)) (embedL u) :=
      (E.analytic 2 (α ∘ Fin.rev)).analyticAt
        ((forward_tube_n_isOpen 2).mem_nhds (h_embed_tube u hu))
    exact (h1.comp (embedL.analyticAt u)).sub
      (analyticAt_const.mul (h2.comp (embedL.analyticAt u)))
  have hF_zero : Set.EqOn F 0 Ω := by
    refine Distribution.analyticOnNhd_eqOn_zero_of_real_open hΩ_open hΩ_conv.isPreconnected
      hF_an forward_light_cone_isOpen ⟨unit_time_vector, unit_time_vector_mem_forward_light_cone⟩
      (fun y hy => ?_) (fun y hy => ?_)
    · change (fun k => ((y k : ℂ)).re) ∈ forward_light_cone
      simpa using hy
    · dsimp [F]
      rw [h_embed_eq]
      exact sub_eq_zero.mpr (h_cone y hy α)
  let u₀ : Fin 4 → ℂ := fun k => -Complex.I * w k
  have hu₀ : u₀ ∈ Ω := by
    have hw_cone : (fun k => -((![0, w] (0 : Fin 2) - ![0, w] (1 : Fin 2)) k).im) ∈
        forward_light_cone := hw (0 : Fin 2) (by decide)
    have h_eq : reMap u₀ = fun k => -((![0, w] (0 : Fin 2) - ![0, w] (1 : Fin 2)) k).im := by
      ext k
      simp [reMap, u₀]
    change reMap u₀ ∈ forward_light_cone
    rwa [h_eq]
  have h_emb_u₀ : embedL u₀ = ![0, w] := by
    rw [h_embed_eq]
    ext i k
    fin_cases i
    · rfl
    · simp [u₀, ← mul_assoc]
  have hz0 := hF_zero hu₀
  dsimp [F] at hz0
  rw [h_emb_u₀] at hz0
  exact sub_eq_zero.mp hz0

theorem stdRep_H_two_origin_symm {W : WightmanFamily (Fin 4)}
    (E : TubeExtension W) (h_cov : TubeCovariant stdRep E)
    (α : Fin 2 → Fin 4) (w : Fin 4 → ℂ) (hw : ![0, w] ∈ forward_tube_n 2) :
    E.H 2 α ![0, w] = E.H 2 (α ∘ Fin.rev) ![0, w] := by
  have h_ccov := complex_covariance_of_real stdRep W E h_cov
  have h1 := H_two_origin_exchange_of_imagCone E 1 (fun y hy β => ?_) α w hw
  · simpa using h1
  · obtain ⟨t, ht, A, hA⟩ := exists_sl2c_left_orbit_imagCone hy
    let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
    have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
    have hz_y : ![0, fun k => Complex.I * (y k : ℂ)] ∈ forward_tube_n 2 :=
      imagConeVec_mem_forward_tube_two hy
    have h_lhs := h_ccov 2 A 1 z_t hz_t (by rwa [hA]) β
    have h_rhs := h_ccov 2 A 1 z_t hz_t (by rwa [hA]) (β ∘ Fin.rev)
    rw [hA] at h_lhs h_rhs
    rw [one_mul, h_lhs, h_rhs]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hγ : γ 0 = γ 1
    · rw [Fin.prod_univ_two, Fin.prod_univ_two]
      have hrev0 : (β ∘ Fin.rev) 0 = β 1 := rfl
      have hrev1 : (β ∘ Fin.rev) 1 = β 0 := rfl
      rw [hrev0, hrev1, ← hγ]
      ring
    · rw [stdRep_H_two_timeAxis_offDiag_eq_zero E h_ccov ht γ hγ, mul_zero, mul_zero]

theorem leftWeylRep_H_two_origin_antisymm {W : WightmanFamily (Fin 2)}
    (E : TubeExtension W) (h_cov : TubeCovariant leftWeylRep E)
    (α : Fin 2 → Fin 2) (w : Fin 4 → ℂ) (hw : ![0, w] ∈ forward_tube_n 2) :
    E.H 2 α ![0, w] = (-1 : ℂ) * E.H 2 (α ∘ Fin.rev) ![0, w] := by
  have h_ccov := complex_covariance_of_real leftWeylRep W E h_cov
  refine H_two_origin_exchange_of_imagCone E (-1) (fun y hy β => ?_) α w hw
  obtain ⟨t, ht, A, hA⟩ := exists_sl2c_left_orbit_imagCone hy
  let z_t : Fin 2 → Fin 4 → ℂ := ![0, timeAxisVecC (Complex.I * (t : ℂ))]
  have hz_t : z_t ∈ forward_tube_n 2 := origin_timeAxisVecC_mem_forward_tube_two ht
  have hz_y : ![0, fun k => Complex.I * (y k : ℂ)] ∈ forward_tube_n 2 :=
    imagConeVec_mem_forward_tube_two hy
  obtain ⟨h00, h11, h01⟩ := leftWeylRep_H_two_timeAxis_antisymm E h_ccov ht
  have h_lhs := h_ccov 2 A 1 z_t hz_t (by rwa [hA]) β
  have h_rhs := h_ccov 2 A 1 z_t hz_t (by rwa [hA]) (β ∘ Fin.rev)
  rw [hA] at h_lhs h_rhs
  have h_eval : ∀ γ : Fin 2 → Fin 2,
      (∑ δ : Fin 2 → Fin 2, (∏ i : Fin 2, leftWeylRep.σ (A, 1) (γ i) (δ i)) * E.H 2 δ z_t) =
        (A.1 (γ 0) 1 * A.1 (γ 1) 0 - A.1 (γ 0) 0 * A.1 (γ 1) 1) * E.H 2 ![1, 0] z_t := by
    intro γ
    let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun δ => (δ 0, δ 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun δ => by ext i; fin_cases i <;> rfl }
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    dsimp only [e2, Equiv.coe_fn_mk, z_t]
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h00, h11, h01]
    have hL : ∀ p q : Fin 2, leftWeylRep.σ (A, 1) p q = A.1 p q := fun _ _ => rfl
    simp only [hL]
    ring
  rw [h_lhs, h_rhs, h_eval β, h_eval (β ∘ Fin.rev)]
  have hrev0 : (β ∘ Fin.rev) 0 = β 1 := rfl
  have hrev1 : (β ∘ Fin.rev) 1 = β 0 := rfl
  rw [hrev0, hrev1]
  ring


end QFT
