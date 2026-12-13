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

namespace QFT

open Geometry Geometry.MatrixAnalysis Geometry.SpinorTopology MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff

instance (n : ℕ) : MeasureTheory.Measure.IsAddHaarMeasure
    (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure (Fin n → Fin 4 → ℝ)) :=
  MeasureTheory.Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite

abbrev WightmanFamily (ι : Type*) : Type _ :=
  ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (Fin n → Fin 4 → ℝ) ℂ

noncomputable def minkowskiFourier {n : ℕ} (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) : ℂ :=
  ∫ x : Fin n → Fin 4 → ℝ,
    f x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))

def minkowskiPhaseLM (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    (Fin n → Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k : Fin n, minkowskiInner (p k) (x k)
  map_add' x y := by
    simp only [Pi.add_apply]
    have h : ∀ k, minkowskiInner (p k) (x k + y k) =
        minkowskiInner (p k) (x k) + minkowskiInner (p k) (y k) := by
      intro k
      simp [minkowskiInner_explicit]
      ring
    simp_rw [h, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    have h : ∀ k, minkowskiInner (p k) (c • x k) = c * minkowskiInner (p k) (x k) := by
      intro k
      simp [minkowskiInner_explicit]
      ring
    simp_rw [h, ← Finset.mul_sum]
    rfl

noncomputable def minkowskiPhaseCLM (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (minkowskiPhaseLM n p)

lemma continuous_minkowskiPhase (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    Continuous (fun x : Fin n → Fin 4 → ℝ => ∑ k : Fin n, minkowskiInner (p k) (x k)) :=
  (minkowskiPhaseCLM n p).continuous

lemma integrable_f_mul_exp_phase (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ =>
      f x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) := by
  have h_norm : ∀ x : Fin n → Fin 4 → ℝ,
      ‖f x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))‖ ≤ ‖f x‖ := by
    intro x
    rw [norm_mul]
    have h_exp : -(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) =
        (-((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) * Complex.I := by ring
    rw [h_exp]
    have h_real : (-((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) =
        ((-∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ) := by push_cast; ring
    rw [h_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_cont : Continuous (fun x : Fin n → Fin 4 → ℝ =>
      f x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) := by
    apply f.continuous.mul
    apply Complex.continuous_exp.comp
    apply continuous_neg.comp
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    exact continuous_minkowskiPhase n p
  exact (f.integrable.norm.mono' h_cont.aestronglyMeasurable (ae_of_all _ h_norm))

lemma minkowskiFourier_sub (n : ℕ) (f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (f1 - f2) p = minkowskiFourier f1 p - minkowskiFourier f2 p := by
  dsimp [minkowskiFourier]
  have h_sub : (fun x : Fin n → Fin 4 → ℝ =>
      (f1 - f2) x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
    (fun x => f1 x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))) -
              f2 x * Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) := by
    ext x
    have h_sub_val : (f1 - f2) x = f1 x - f2 x := rfl
    rw [h_sub_val, sub_mul]
  rw [h_sub]
  exact integral_sub (integrable_f_mul_exp_phase n f1 p) (integrable_f_mul_exp_phase n f2 p)

def spectralRegion (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { p | (∑ i, p i = 0) ∧
    (∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), p i) ∈
      closure forward_light_cone) }

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def SpectrumCondition (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    (∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier f p = 0) → W n α f = 0

def ZeroMomentumSpectrumCondition (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    minkowskiFourier f 0 = 0 → W n α f = 0

lemma zero_mem_closure_forward_light_cone :
    (0 : Fin 4 → ℝ) ∈ closure forward_light_cone := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let v : Fin 4 → ℝ := fun μ => if μ = 0 then ε / 2 else 0
  refine ⟨v, ?_, ?_⟩
  · refine ⟨by simp only [v, ↓reduceIte]; positivity, ?_⟩
    simp only [minkowskiInner_explicit, v, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero,
      sub_zero]
    positivity
  · rw [dist_zero_left]
    have hv_norm : ‖v‖ ≤ ε / 2 := by
      refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun μ => ?_
      by_cases hμ : μ = 0
      · subst hμ
        simp only [v, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_of_pos hε, Nat.abs_ofNat, le_rfl]
      · simp only [v, ite_eq_right hμ, norm_zero]
        positivity
    linarith

lemma zero_mem_spectralRegion (n : ℕ) : (0 : Fin n → Fin 4 → ℝ) ∈ spectralRegion n := by
  refine ⟨by simp, fun k => ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact zero_mem_closure_forward_light_cone

omit [Fintype ι] [DecidableEq ι] in
theorem ZeroMomentumSpectrumCondition.toSpectrumCondition {W : WightmanFamily ι}
    (h : ZeroMomentumSpectrumCondition W) : SpectrumCondition W := by
  intro n α f ⟨U, _hU, hsub, hfU⟩
  exact h n α f (hfU 0 (hsub (zero_mem_spectralRegion n)))

def WeakLocality (η : ℂ) (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n n →
    (∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) →
    W n α f = η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) f'

structure StarStructure (R : HolomorphicLorentzRep ι) where
  C : Matrix ι ι ℂ
  involutive : C * C.map star = 1
  intertwine : ∀ A B : SL2C,
    C * R.σ (A, B) = (R.σ (sl2c_conj B, sl2c_conj A)).map star * C

def Positivity {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι) :
    Prop :=
  ∀ (N : ℕ) (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ),
    (∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F k α' (fun i => x (Fin.natAdd j i))) →
    0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i, S.C (α i) (β i)) * W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')

structure TubeExtension (W : WightmanFamily ι) where
  H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ
  analytic : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n)
  boundary : ∀ (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ), v ∈ forward_light_cone →
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        H n α (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x)
      (𝓝[>] 0) (𝓝 (W n α f))

def TubeCovariant {W : WightmanFamily ι} (R : HolomorphicLorentzRep ι)
    (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n → spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n →
    ∀ α : Fin n → ι,
      E.H n α (spinorPhi (A, sl2c_conj A) • z) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * E.H n β z

def ComplexCovariant {W : WightmanFamily ι} (R : HolomorphicLorentzRep ι)
    (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (A B : SL2C) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n → spinorPhi (A, B) • z ∈ forward_tube_n n →
    ∀ α : Fin n → ι,
      E.H n α (spinorPhi (A, B) • z) = ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β z

def TubeTranslationInvariant {W : WightmanFamily ι} (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ),
    z ∈ forward_tube_n n →
    E.H n α (fun i => z i + a) = E.H n α z

lemma lorentzOfSL2C_one : lorentzOfSL2C 1 = 1 := by
  ext i j
  unfold lorentzOfSL2C
  rw [sl2c_conj_one]
  have h1 : (spinorPhi ((1 : SL2C), (1 : SL2C)) : SpecialSpecialComplexLorentzGroup) = 1 := by
    exact map_one spinorPhi
  rw [h1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

lemma poincareAct_one_trans (a : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    poincareAct a 1 x = x + a := by
  dsimp [poincareAct]
  rw [lorentzOfSL2C_one, Matrix.one_mulVec]

lemma rep_one (R : HolomorphicLorentzRep ι) : R.rep 1 = 1 := map_one R.rep

lemma prod_rep_one (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) :
    (∏ i : Fin n, R.rep 1 (α i) (β i)) = if α = β then 1 else 0 := by
  have h_rep : R.rep 1 = 1 := rep_one R
  simp_rw [h_rep]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])

theorem translationInvariant_of_poincare (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (n : ℕ) (a : Fin 4 → ℝ) (α : Fin n → ι)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (h_shift : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    W n α f' = W n α f := by
  have h_poincare : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => poincareAct a 1 (x i)) = f x := by
    intro x
    simp_rw [poincareAct_one_trans]
    exact h_shift x
  have h_cov := hP n a 1 f f' h_poincare α
  rw [h_cov]
  have h_sum : ∑ β : Fin n → ι, (∏ i, R.rep 1 (α i) (β i)) * W n β f = W n α f := by
    simp_rw [prod_rep_one]
    simp
  exact h_sum

lemma lorentzOfSL2C_mul (A B : SL2C) :
    lorentzOfSL2C (A * B) = lorentzOfSL2C A * lorentzOfSL2C B := by
  have h_map : (lorentzOfSL2C (A * B)).map (algebraMap ℝ ℂ) =
      ((lorentzOfSL2C A) * (lorentzOfSL2C B)).map (algebraMap ℝ ℂ) := by
    rw [lorentzOfSL2C_map, Matrix.map_mul]
    rw [lorentzOfSL2C_map, lorentzOfSL2C_map]
    have h1 : spinorPhi (A * B, sl2c_conj (A * B)) =
        spinorPhi (A, sl2c_conj A) * spinorPhi (B, sl2c_conj B) := by
      rw [sl2c_conj_mul]
      exact map_mul spinorPhi (A, sl2c_conj A) (B, sl2c_conj B)
    rw [h1]
    rfl
  ext i j
  have h_ij := congrFun (congrFun h_map i) j
  simp only [Matrix.map_apply] at h_ij
  exact Complex.ofReal_inj.mp h_ij

lemma lorentzOfSL2C_det_one (A : SL2C) :
    (lorentzOfSL2C A).det = 1 := by
  have h_map := lorentzOfSL2C_map A
  have h_det1 : ((spinorPhi (A, sl2c_conj A)).val.val).det = 1 :=
    (spinorPhi (A, sl2c_conj A)).property.2
  have h_det_alg : (algebraMap ℝ ℂ) (lorentzOfSL2C A).det =
                   ((lorentzOfSL2C A).map (algebraMap ℝ ℂ)).det :=
    (algebraMap ℝ ℂ).map_det (lorentzOfSL2C A)
  rw [h_map, h_det1] at h_det_alg
  have h_cast : ((lorentzOfSL2C A).det : ℂ) = 1 := h_det_alg
  exact Complex.ofReal_injective h_cast

noncomputable def lorentzActLM (n : ℕ) (A : SL2C) :
    (Fin n → Fin 4 → ℝ) →ₗ[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun x i := (lorentzOfSL2C A).mulVec (x i)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Matrix.mulVec_add]
  map_smul' c x := by
    ext i k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Matrix.mulVec_smul]
    rfl

lemma lorentzActLM_mul (n : ℕ) (A B : SL2C) (x : Fin n → Fin 4 → ℝ) :
    lorentzActLM n A (lorentzActLM n B x) = lorentzActLM n (A * B) x := by
  ext i
  dsimp [lorentzActLM]
  rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul]

lemma lorentzActLM_one (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    lorentzActLM n 1 x = x := by
  ext i
  dsimp [lorentzActLM]
  rw [lorentzOfSL2C_one, Matrix.one_mulVec]

noncomputable def lorentzEquiv (n : ℕ) (A : SL2C) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := lorentzActLM n A
    invFun := lorentzActLM n A⁻¹
    left_inv := fun x => by
      rw [lorentzActLM_mul, inv_mul_cancel, lorentzActLM_one]
    right_inv := fun x => by
      rw [lorentzActLM_mul, mul_inv_cancel, lorentzActLM_one]
    map_add' := (lorentzActLM n A).map_add
    map_smul' := (lorentzActLM n A).map_smul
  }

lemma lorentzActLM_one_det (A : SL2C) :
    LinearMap.det (lorentzActLM 1 A) = 1 := by
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 1 → Fin 4 → ℝ) :=
    (LinearEquiv.funUnique (Fin 1) ℝ (Fin 4 → ℝ)).symm
  have h_conj : lorentzActLM 1 A = LinearEquiv.conj e (Matrix.toLin' (lorentzOfSL2C A)) := by
    apply LinearMap.ext
    intro x
    apply funext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  rw [h_conj, LinearEquiv.conj_apply]
  rw [LinearMap.comp_assoc]
  have h_det_conj := LinearMap.det_conj (Matrix.toLin' (lorentzOfSL2C A)) e
  rw [h_det_conj, LinearMap.det_toLin']
  exact lorentzOfSL2C_det_one A

lemma measurePreserving_lorentz_single (A : SL2C) :
    MeasurePreserving (fun x : Fin 4 → ℝ => (lorentzOfSL2C A).mulVec x) volume volume := by
  have hdet := lorentzOfSL2C_det_one A
  have h_ne : LinearMap.det (Matrix.toLin' (lorentzOfSL2C A)) ≠ 0 := by
    rw [LinearMap.det_toLin', hdet]
    exact one_ne_zero
  have h_map := Measure.map_linearMap_addHaar_eq_smul_addHaar volume h_ne
  rw [LinearMap.det_toLin', hdet] at h_map
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h_map
  have h_cont : Continuous (fun x : Fin 4 → ℝ => (lorentzOfSL2C A).mulVec x) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (lorentzOfSL2C A))
  exact ⟨h_cont.measurable, h_map⟩

lemma measurePreserving_lorentzAct_n (n : ℕ) (A : SL2C) :
    MeasurePreserving (lorentzActLM n A) volume volume := by
  have h_pi : (lorentzActLM n A : (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℝ)) =
      fun a i => (lorentzOfSL2C A).mulVec (a i) := rfl
  rw [h_pi]
  exact volume_preserving_pi (fun _ => measurePreserving_lorentz_single A)

lemma measurePreserving_lorentzEquiv_n (n : ℕ) (A : SL2C) :
    MeasurePreserving (lorentzEquiv n A) volume volume :=
  measurePreserving_lorentzAct_n n A

lemma measurePreserving_lorentzAct_one (A : SL2C) :
    MeasurePreserving (lorentzActLM 1 A) volume volume :=
  measurePreserving_lorentzAct_n 1 A

noncomputable def schwartzLorentzCLM (n : ℕ) (A : SL2C) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv n A)

lemma schwartzLorentzCLM_apply (n : ℕ) (A : SL2C) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzLorentzCLM n A f x = f (fun i => (lorentzOfSL2C A).mulVec (x i)) := rfl

lemma schwartzLorentz_rel (n : ℕ) (A : SL2C) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    (schwartzLorentzCLM n A⁻¹ f) (fun i => (lorentzOfSL2C A).mulVec (x i)) = f x := by
  change f (lorentzActLM n A⁻¹ (lorentzActLM n A x)) = f x
  rw [lorentzActLM_mul, inv_mul_cancel, lorentzActLM_one]

lemma wightman_lorentz_cov (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hP : PoincareCovariant R W) (n : ℕ) (A : SL2C)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (α : Fin n → ι) :
    W n α (schwartzLorentzCLM n A⁻¹ f) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * W n β f := by
  have h_poincare : ∀ x : Fin n → Fin 4 → ℝ,
      (schwartzLorentzCLM n A⁻¹ f) (fun i => poincareAct 0 A (x i)) = f x := by
    intro x
    dsimp [poincareAct]
    simp only [add_zero]
    exact schwartzLorentz_rel n A f x
  exact hP n 0 A f (schwartzLorentzCLM n A⁻¹ f) h_poincare α

lemma closure_forward_light_cone_subset :
    closure forward_light_cone ⊆ closed_forward_light_cone :=
  closure_minimal (fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩) closed_forward_light_cone_isClosed

noncomputable def coneGap (v : Fin 4 → ℝ) : ℝ :=
  v 0 - Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2)

lemma coneGap_pos (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    0 < coneGap v := by
  dsimp [coneGap]
  have hv0 : 0 < v 0 := hv.1
  have hvv : 0 < minkowskiInner v v := hv.2
  rw [minkowskiInner_explicit] at hvv
  have h_sq : (v 1)^2 + (v 2)^2 + (v 3)^2 < (v 0)^2 := by linarith
  have h_pos : 0 ≤ (v 1)^2 + (v 2)^2 + (v 3)^2 := by positivity
  have h_sqrt := Real.sqrt_lt_sqrt h_pos h_sq
  rw [Real.sqrt_sq (le_of_lt hv0)] at h_sqrt
  linarith

lemma minkowskiInner_ge_coneGap (v : Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (hq : q ∈ closed_forward_light_cone) :
    coneGap v * q 0 ≤ minkowskiInner q v := by
  have hq0 : 0 ≤ q 0 := hq.1
  have hqq : 0 ≤ minkowskiInner q q := hq.2
  rw [minkowskiInner_explicit] at hqq
  have hq_sq : (q 1)^2 + (q 2)^2 + (q 3)^2 ≤ (q 0)^2 := by linarith
  have hq_pos : 0 ≤ (q 1)^2 + (q 2)^2 + (q 3)^2 := by positivity
  have hCS := cauchy_schwarz_3 (q 1) (q 2) (q 3) (v 1) (v 2) (v 3)
  have h_le : q 1 * v 1 + q 2 * v 2 + q 3 * v 3 ≤
      Real.sqrt ((q 1)^2 + (q 2)^2 + (q 3)^2) * Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2) := by
    rw [← Real.sqrt_mul hq_pos]
    exact Real.le_sqrt_of_sq_le hCS
  have hq_sqrt : Real.sqrt ((q 1)^2 + (q 2)^2 + (q 3)^2) ≤ q 0 := by
    have h1 := Real.sqrt_le_sqrt hq_sq
    rwa [Real.sqrt_sq hq0] at h1
  have h_sp : q 1 * v 1 + q 2 * v 2 + q 3 * v 3 ≤
      q 0 * Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2) := by
    apply h_le.trans
    exact mul_le_mul_of_nonneg_right hq_sqrt (Real.sqrt_nonneg _)
  rw [minkowskiInner_explicit]
  dsimp [coneGap]
  calc
    (v 0 - Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2)) * q 0
      = q 0 * v 0 - q 0 * Real.sqrt ((v 1)^2 + (v 2)^2 + (v 3)^2) := by ring
    _ ≤ q 0 * v 0 - (q 1 * v 1 + q 2 * v 2 + q 3 * v 3) := by linarith
    _ = q 0 * v 0 - q 1 * v 1 - q 2 * v 2 - q 3 * v 3 := by ring

lemma minkowskiInner_ge_coneGap_closure (v : Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (hq : q ∈ closure forward_light_cone) :
    coneGap v * q 0 ≤ minkowskiInner q v :=
  minkowskiInner_ge_coneGap v q (closure_forward_light_cone_subset hq)

def diff_z (n : ℕ) (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) : Fin 4 → ℂ :=
  z i - z ⟨i.val + 1, hi⟩

lemma smul_sub_lorentz (Λ : SpecialSpecialComplexLorentzGroup) (u v : Fin 4 → ℂ) :
    Λ • (u - v) = Λ • u - Λ • v := by
  change Λ.val.val.mulVec (u - v) = Λ.val.val.mulVec u - Λ.val.val.mulVec v
  exact Matrix.mulVec_sub Λ.val.val u v

lemma smul_diff_z (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) :
    diff_z n (Λ • z) i hi = Λ • (diff_z n z i hi) := by
  dsimp [diff_z]
  exact (smul_sub_lorentz Λ (z i) (z ⟨i.val + 1, hi⟩)).symm

def diff_im (n : ℕ) (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) : Fin 4 → ℝ :=
  fun k => -((diff_z n z i hi k).im)

lemma diff_im_mem_forward_cone (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (i : Fin n) (hi : i.val + 1 < n) :
    diff_im n z i hi ∈ forward_light_cone :=
  hz i hi

def partial_sum_p (n : ℕ) (p : Fin n → Fin 4 → ℝ) (k : Fin n) : Fin 4 → ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ k), p i

lemma partial_sum_p_mem_closure (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ spectralRegion n)
    (k : Fin n) :
    partial_sum_p n p k ∈ closure forward_light_cone :=
  hp.2 k

lemma partial_cone_inner_nonneg (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ spectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (i : Fin n) (hi : i.val + 1 < n) :
    0 ≤ minkowskiInner (partial_sum_p n p i) (diff_im n z i hi) := by
  have hq := partial_sum_p_mem_closure n p hp i
  have hv := diff_im_mem_forward_cone n z hz i hi
  have h_bound := minkowskiInner_ge_coneGap_closure (diff_im n z i hi) (partial_sum_p n p i) hq
  have h_gap := coneGap_pos _ hv
  have hq_closed := closure_forward_light_cone_subset hq
  have hq0 : 0 ≤ (partial_sum_p n p i) 0 := hq_closed.1
  have h_prod : 0 ≤ coneGap (diff_im n z i hi) * (partial_sum_p n p i) 0 :=
    mul_nonneg (le_of_lt h_gap) hq0
  exact h_prod.trans h_bound

noncomputable def totalConePairing (n : ℕ) (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin n,
    if hi : i.val + 1 < n then
      minkowskiInner (partial_sum_p n p i) (diff_im n z i hi)
    else 0

lemma totalConePairing_nonneg (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ spectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    0 ≤ totalConePairing n p z := by
  dsimp [totalConePairing]
  apply Finset.sum_nonneg
  intro i _
  split_ifs with hi
  · exact partial_cone_inner_nonneg n p hp z hz i hi
  · rfl

lemma abel_summation_step (n : ℕ) (p : ℕ → ℝ) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) * (v i - v (i + 1))) +
      (∑ j ∈ Finset.range (n + 1), p j) * v n =
    ∑ j ∈ Finset.range (n + 1), p j * v j := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
      Finset.sum_singleton]
  | succ m ih =>
    rw [Finset.sum_range_succ _ m, add_assoc]
    have h_p : (∑ j ∈ Finset.range (m + 2), p j) = (∑ j ∈ Finset.range (m + 1), p j) + p (m + 1) :=
      Finset.sum_range_succ p (m + 1)
    have h_split : (∑ j ∈ Finset.range (m + 1), p j) * (v m - v (m + 1)) +
                   (∑ j ∈ Finset.range (m + 2), p j) * v (m + 1) =
                   (∑ j ∈ Finset.range (m + 1), p j) * v m + p (m + 1) * v (m + 1) := by
      rw [h_p]
      ring
    rw [h_split, ← add_assoc, ih]
    rw [Finset.sum_range_succ _ (m + 1)]

lemma abel_summation_zero_sum (n : ℕ) (p : ℕ → ℝ) (v : ℕ → ℝ)
    (h_sum : ∑ j ∈ Finset.range (n + 1), p j = 0) :
    ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) * (v i - v (i + 1)) =
    ∑ j ∈ Finset.range (n + 1), p j * v j := by
  have h := abel_summation_step n p v
  rw [h_sum, zero_mul, add_zero] at h
  exact h

lemma abel_summation_minkowskiInner (n : ℕ) (p : ℕ → Fin 4 → ℝ) (v : ℕ → Fin 4 → ℝ)
    (h_sum : ∑ j ∈ Finset.range (n + 1), p j = 0) :
    ∑ i ∈ Finset.range n, minkowskiInner (∑ j ∈ Finset.range (i + 1), p j) (v i - v (i + 1)) =
    ∑ j ∈ Finset.range (n + 1), minkowskiInner (p j) (v j) := by
  have h_sum_comp (μ : Fin 4) : ∑ j ∈ Finset.range (n + 1), p j μ = 0 := by
    have h := congr_fun h_sum μ
    rwa [Finset.sum_apply] at h
  simp_rw [minkowskiInner_explicit]
  simp only [Pi.sub_apply]
  have h0 := abel_summation_zero_sum n (fun j => p j 0) (fun j => v j 0) (h_sum_comp 0)
  have h1 := abel_summation_zero_sum n (fun j => p j 1) (fun j => v j 1) (h_sum_comp 1)
  have h2 := abel_summation_zero_sum n (fun j => p j 2) (fun j => v j 2) (h_sum_comp 2)
  have h3 := abel_summation_zero_sum n (fun j => p j 3) (fun j => v j 3) (h_sum_comp 3)
  have h_lhs : (∑ i ∈ Finset.range n,
      ((∑ j ∈ Finset.range (i + 1), p j) 0 * (v i 0 - v (i + 1) 0) -
       (∑ j ∈ Finset.range (i + 1), p j) 1 * (v i 1 - v (i + 1) 1) -
       (∑ j ∈ Finset.range (i + 1), p j) 2 * (v i 2 - v (i + 1) 2) -
       (∑ j ∈ Finset.range (i + 1), p j) 3 * (v i 3 - v (i + 1) 3))) =
      (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) 0 * (v i 0 - v (i + 1) 0)) -
      (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) 1 * (v i 1 - v (i + 1) 1)) -
      (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) 2 * (v i 2 - v (i + 1) 2)) -
      (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), p j) 3 * (v i 3 - v (i + 1) 3)) := by
    repeat rw [Finset.sum_sub_distrib]
  have h_rhs : (∑ j ∈ Finset.range (n + 1),
      (p j 0 * v j 0 - p j 1 * v j 1 - p j 2 * v j 2 - p j 3 * v j 3)) =
      (∑ j ∈ Finset.range (n + 1), p j 0 * v j 0) -
      (∑ j ∈ Finset.range (n + 1), p j 1 * v j 1) -
      (∑ j ∈ Finset.range (n + 1), p j 2 * v j 2) -
      (∑ j ∈ Finset.range (n + 1), p j 3 * v j 3) := by
    repeat rw [Finset.sum_sub_distrib]
  rw [h_lhs, h_rhs]
  simp_rw [Finset.sum_apply]
  rw [h0, h1, h2, h3]

lemma diff_im_eq_sub (n : ℕ) (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) :
    diff_im n z i hi = (fun μ => (z ⟨i.val + 1, hi⟩ μ).im) - (fun μ => (z i μ).im) := by
  ext μ
  simp only [diff_im, diff_z, Complex.sub_im, Pi.sub_apply]
  ring

lemma sub_im_eq_neg_diff_im (n : ℕ) (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) :
    (fun μ => (z i μ).im) - (fun μ => (z ⟨i.val + 1, hi⟩ μ).im) = - diff_im n z i hi := by
  rw [diff_im_eq_sub]
  ext μ
  simp

lemma minkowskiInner_neg_right (u v : Fin 4 → ℝ) :
    minkowskiInner u (- v) = - minkowskiInner u v := by
  simp only [minkowskiInner_explicit, Pi.neg_apply]
  ring

lemma partial_sum_p_eq (n : ℕ) (p : Fin n → Fin 4 → ℝ) (k : Fin n)
    (p_ext : ℕ → Fin 4 → ℝ) (hp : ∀ (j : Fin n), p_ext j.val = p j) :
    partial_sum_p n p k = ∑ j ∈ Finset.range (k.val + 1), p_ext j := by
  dsimp [partial_sum_p]
  rw [← Fin.sum_univ_eq_sum_range]
  have h_le (i : Fin n) (hi : i ∈ Finset.univ.filter (· ≤ k)) : i.val < k.val + 1 := by
    rw [Finset.mem_filter] at hi
    exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hi.2)
  have h_lt (j : Fin (k.val + 1)) : j.val < n := by
    exact lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (Fin.is_lt k)
  apply Finset.sum_bij'
    (fun (i : Fin n) hi => ⟨i.val, h_le i hi⟩)
    (fun (j : Fin (k.val + 1)) _ => ⟨j.val, h_lt j⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun (j : Fin (k.val + 1)) _ => by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.isLt))
    (fun i hi => by ext; rfl)
    (fun j hj => by ext; rfl)
    (fun i hi => by
      dsimp
      exact (hp i).symm)

lemma totalConePairing_succ (m : ℕ) (p : Fin (m + 1) → Fin 4 → ℝ) (z : Fin (m + 1) → Fin 4 → ℂ) :
    totalConePairing (m + 1) p z =
      ∑ i : Fin m,
        minkowskiInner (partial_sum_p (m + 1) p i.castSucc)
          (diff_im (m + 1) z i.castSucc (Nat.succ_lt_succ i.isLt)) := by
  dsimp [totalConePairing]
  rw [Fin.sum_univ_castSucc]
  have h_last : (if hi : (Fin.last m).val + 1 < m + 1 then
      minkowskiInner (partial_sum_p (m + 1) p (Fin.last m)) (diff_im (m + 1) z (Fin.last m) hi)
    else 0) = 0 := by
    have h_not : ¬ ((Fin.last m).val + 1 < m + 1) := by
      simp only [Fin.val_last, lt_self_iff_false, not_false_eq_true]
    exact dite_eq_right h_not
  rw [h_last, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.castSucc.val + 1 < m + 1 := by
    simp only [Fin.val_castSucc]
    exact Nat.succ_lt_succ i.isLt
  exact dite_eq_left hi

lemma sum_minkowskiInner_im_eq_neg_totalConePairing (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (z : Fin n → Fin 4 → ℂ) (h_sum : ∑ j : Fin n, p j = 0) :
    ∑ j : Fin n, minkowskiInner (p j) (fun μ => (z j μ).im) =
      -totalConePairing n p z := by
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, totalConePairing, neg_zero]
  | succ m =>
    let p_ext : ℕ → Fin 4 → ℝ := fun j =>
      if hj : j < m + 1 then p ⟨j, hj⟩ else 0
    let v_ext : ℕ → Fin 4 → ℝ := fun j =>
      if hj : j < m + 1 then (fun μ => (z ⟨j, hj⟩ μ).im) else 0
    have hp_ext (j : Fin (m + 1)) : p_ext j.val = p j := by
      dsimp [p_ext]
      exact dite_eq_left j.isLt
    have hv_ext (j : Fin (m + 1)) : v_ext j.val = (fun μ => (z j μ).im) := by
      dsimp [v_ext]
      exact dite_eq_left j.isLt
    have h_sum_ext : ∑ j ∈ Finset.range (m + 1), p_ext j = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have : (∑ i : Fin (m + 1), p_ext i.val) = ∑ i : Fin (m + 1), p i :=
        Finset.sum_congr rfl (fun i _ => hp_ext i)
      rw [this, h_sum]
    have h_abel := abel_summation_minkowskiInner m p_ext v_ext h_sum_ext
    have h_rhs : (∑ j ∈ Finset.range (m + 1), minkowskiInner (p_ext j) (v_ext j)) =
        ∑ j : Fin (m + 1), minkowskiInner (p j) (fun μ => (z j μ).im) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hp_ext j, hv_ext j]
    rw [h_rhs] at h_abel
    rw [← h_abel]
    rw [totalConePairing_succ]
    rw [← Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi_lt : i.val < m + 1 := lt_trans i.isLt (Nat.lt_succ_self m)
    have hi1_lt : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    have h_vi : v_ext i.val = (fun μ => (z ⟨i.val, hi_lt⟩ μ).im) := by
      dsimp [v_ext]; exact dite_eq_left hi_lt
    have h_vi1 : v_ext (i.val + 1) = (fun μ => (z ⟨i.val + 1, hi1_lt⟩ μ).im) := by
      dsimp [v_ext]; exact dite_eq_left hi1_lt
    have h_v_sub : v_ext i.val - v_ext (i.val + 1) =
        - diff_im (m + 1) z ⟨i.val, hi_lt⟩ hi1_lt := by
      rw [h_vi, h_vi1]
      exact sub_im_eq_neg_diff_im (m + 1) z ⟨i.val, hi_lt⟩ hi1_lt
    have h_partial : ∑ j ∈ Finset.range (i.val + 1), p_ext j =
        partial_sum_p (m + 1) p i.castSucc := by
      have h_eq := partial_sum_p_eq (m + 1) p i.castSucc p_ext hp_ext
      rw [Fin.val_castSucc] at h_eq
      exact h_eq.symm
    rw [h_partial, h_v_sub, minkowskiInner_neg_right]
    rfl

def ge_filter (m : ℕ) (i : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => i ≤ j.val)

def diff_to_full (m : ℕ) (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) :
    Fin (m + 1) → Fin 4 → ℝ := fun i =>
  (∑ j ∈ ge_filter m i.val, xi j) + x_last

def full_to_diff (m : ℕ) (x : Fin (m + 1) → Fin 4 → ℝ) :
    (Fin m → Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun k => x (Fin.castSucc k) - x (Fin.succ k), x (Fin.last m))

lemma ge_filter_last (m : ℕ) : ge_filter m m = ∅ := by
  apply Finset.filter_false_of_mem
  intro j _
  exact not_le_of_gt j.isLt

lemma ge_filter_succ (m : ℕ) (k : Fin m) :
    ge_filter m k.val = insert k (ge_filter m (k.val + 1)) := by
  ext j
  simp only [ge_filter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    by_cases heq : j = k
    · exact Or.inl heq
    · right
      have hne : k.val ≠ j.val := fun h => heq (Fin.ext h.symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hj hne)
  · rintro (rfl | hj)
    · exact le_rfl
    · exact le_trans (Nat.le_succ k.val) hj

lemma not_mem_ge_filter_succ (m : ℕ) (k : Fin m) :
    k ∉ ge_filter m (k.val + 1) := by
  simp only [ge_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.not_succ_le_self k.val

lemma full_to_diff_to_full (m : ℕ) (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) :
    full_to_diff m (diff_to_full m xi x_last) = (xi, x_last) := by
  refine Prod.ext ?_ ?_
  · ext k μ
    dsimp [full_to_diff, diff_to_full]
    rw [ge_filter_succ m k]
    rw [Finset.sum_insert (not_mem_ge_filter_succ m k)]
    simp
  · ext μ
    dsimp [full_to_diff, diff_to_full]
    rw [ge_filter_last m, Finset.sum_empty]
    simp

lemma diff_to_full_to_diff_val (m : ℕ) (x : Fin (m + 1) → Fin 4 → ℝ) (d : ℕ) (hd : d ≤ m) :
    diff_to_full m (full_to_diff m x).1 (full_to_diff m x).2 ⟨m - d, by omega⟩ =
    x ⟨m - d, by omega⟩ := by
  induction d with
  | zero =>
    dsimp [diff_to_full, full_to_diff]
    rw [ge_filter_last m, Finset.sum_empty]
    ext μ
    simp only [zero_add]
    have h_last : (Fin.last m) = (⟨m, by omega⟩ : Fin (m + 1)) := rfl
    rw [h_last]
  | succ d ih =>
    have hd_lt : d < m := Nat.lt_of_succ_le hd
    have h_step : m - (d + 1) + 1 = m - d := by omega
    let k : Fin m := ⟨m - (d + 1), by omega⟩
    have hk_val : k.val = m - (d + 1) := rfl
    have ih' := ih (by omega)
    dsimp [diff_to_full, full_to_diff] at ih' ⊢
    rw [ge_filter_succ m k]
    rw [Finset.sum_insert (not_mem_ge_filter_succ m k)]
    simp only [hk_val]
    rw [h_step]
    have h_assoc : (x k.castSucc - x k.succ) +
        (∑ j ∈ ge_filter m (m - d), (x j.castSucc - x j.succ)) + x (Fin.last m) =
        (x k.castSucc - x k.succ) +
        ((∑ j ∈ ge_filter m (m - d), (x j.castSucc - x j.succ)) + x (Fin.last m)) := by
      ext μ; simp; ring
    rw [h_assoc, ih']
    have h_succ_eq : k.succ = (⟨m - d, by omega⟩ : Fin (m + 1)) := by
      ext; simp [hk_val, h_step]
    rw [h_succ_eq]
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply]
    have h_kcast : k.castSucc = (⟨m - (d + 1), by omega⟩ : Fin (m + 1)) := by
      ext; exact hk_val
    rw [h_kcast]
    ring

lemma diff_to_full_to_diff (m : ℕ) (x : Fin (m + 1) → Fin 4 → ℝ) :
    diff_to_full m (full_to_diff m x).1 (full_to_diff m x).2 = x := by
  ext i μ
  have hi_le : m - i.val ≤ m := by omega
  have h_val := congr_fun (diff_to_full_to_diff_val m x (m - i.val) hi_le) μ
  have h_sub : m - (m - i.val) = i.val := Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)
  have h_idx : (⟨m - (m - i.val), by omega⟩ : Fin (m + 1)) = i := by
    ext
    exact h_sub
  rw [h_idx] at h_val
  exact h_val

lemma full_to_diff_lorentz (m : ℕ) (A : SL2C) (x : Fin (m + 1) → Fin 4 → ℝ) :
    full_to_diff m (fun i => (lorentzOfSL2C A).mulVec (x i)) =
    (fun k => (lorentzOfSL2C A).mulVec ((full_to_diff m x).1 k),
     (lorentzOfSL2C A).mulVec ((full_to_diff m x).2)) := by
  refine Prod.ext ?_ ?_
  · ext k μ
    dsimp [full_to_diff]
    rw [Matrix.mulVec_sub]
    rfl
  · rfl

lemma diff_to_full_lorentz (m : ℕ) (A : SL2C) (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) :
    diff_to_full m (fun k => (lorentzOfSL2C A).mulVec (xi k)) ((lorentzOfSL2C A).mulVec x_last) =
    fun i => (lorentzOfSL2C A).mulVec (diff_to_full m xi x_last i) := by
  ext i μ
  dsimp [diff_to_full]
  rw [Matrix.mulVec_add, Matrix.mulVec_sum]
  rfl

def diffCoordLinearEquiv (m : ℕ) :
    (Fin (m + 1) → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin m → Fin 4 → ℝ) × (Fin 4 → ℝ) where
  toFun := full_to_diff m
  invFun p := diff_to_full m p.1 p.2
  left_inv x := diff_to_full_to_diff m x
  right_inv p := full_to_diff_to_full m p.1 p.2
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext k μ
      dsimp [full_to_diff]
      ring
    · ext μ
      rfl
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · ext k μ
      dsimp [full_to_diff]
      ring
    · ext μ
      rfl

noncomputable def diffCoordCLE (m : ℕ) :
    (Fin (m + 1) → Fin 4 → ℝ) ≃L[ℝ] (Fin m → Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv (diffCoordLinearEquiv m)

lemma diffCoordLinearEquiv_lorentz (m : ℕ) (A : SL2C) (x : Fin (m + 1) → Fin 4 → ℝ) :
    diffCoordLinearEquiv m ((lorentzEquiv (m + 1) A) x) =
      ((lorentzEquiv m A) (diffCoordLinearEquiv m x).1,
       (lorentzOfSL2C A).mulVec (diffCoordLinearEquiv m x).2) := by
  dsimp [diffCoordLinearEquiv, lorentzEquiv, lorentzActLM]
  have h := full_to_diff_lorentz m A x
  exact h

lemma diffCoordLinearEquiv_symm_apply (m : ℕ) (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) :
    (diffCoordLinearEquiv m).symm (xi, x_last) = diff_to_full m xi x_last := rfl

lemma diffCoordLinearEquiv_symm_lorentz (m : ℕ) (A : SL2C)
    (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) :
    (diffCoordLinearEquiv m).symm
        ((lorentzEquiv m A) xi, (lorentzOfSL2C A).mulVec x_last) =
      (lorentzEquiv (m + 1) A) ((diffCoordLinearEquiv m).symm (xi, x_last)) := by
  dsimp [diffCoordLinearEquiv, lorentzEquiv, lorentzActLM]
  have h := diff_to_full_lorentz m A xi x_last
  exact h

lemma sum_minkowskiInner_eq_diff (m : ℕ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (x : Fin (m + 1) → Fin 4 → ℝ) (h_sum : ∑ j : Fin (m + 1), p j = 0) :
    ∑ j : Fin (m + 1), minkowskiInner (p j) (x j) =
      ∑ k : Fin m,
        minkowskiInner (partial_sum_p (m + 1) p k.castSucc) ((full_to_diff m x).1 k) := by
  let p_ext : ℕ → Fin 4 → ℝ := fun j =>
    if hj : j < m + 1 then p ⟨j, hj⟩ else 0
  let v_ext : ℕ → Fin 4 → ℝ := fun j =>
    if hj : j < m + 1 then x ⟨j, hj⟩ else 0
  have hp_ext (j : Fin (m + 1)) : p_ext j.val = p j := by
    dsimp [p_ext]
    exact dite_eq_left j.isLt
  have hv_ext (j : Fin (m + 1)) : v_ext j.val = x j := by
    dsimp [v_ext]
    exact dite_eq_left j.isLt
  have h_sum_ext : ∑ j ∈ Finset.range (m + 1), p_ext j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have : (∑ i : Fin (m + 1), p_ext i.val) = ∑ i : Fin (m + 1), p i :=
      Finset.sum_congr rfl (fun i _ => hp_ext i)
    rw [this, h_sum]
  have h_abel := abel_summation_minkowskiInner m p_ext v_ext h_sum_ext
  have h_rhs : (∑ j ∈ Finset.range (m + 1), minkowskiInner (p_ext j) (v_ext j)) =
      ∑ j : Fin (m + 1), minkowskiInner (p j) (x j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp_ext j, hv_ext j]
  rw [h_rhs] at h_abel
  rw [← h_abel]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi_lt : i.val < m + 1 := lt_trans i.isLt (Nat.lt_succ_self m)
  have hi1_lt : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
  have h_vi : v_ext i.val = x ⟨i.val, hi_lt⟩ := by
    dsimp [v_ext]; exact dite_eq_left hi_lt
  have h_vi1 : v_ext (i.val + 1) = x ⟨i.val + 1, hi1_lt⟩ := by
    dsimp [v_ext]; exact dite_eq_left hi1_lt
  have h_v_sub : v_ext i.val - v_ext (i.val + 1) = (full_to_diff m x).1 i := by
    rw [h_vi, h_vi1]
    dsimp [full_to_diff]
    rfl
  have h_partial : ∑ j ∈ Finset.range (i.val + 1), p_ext j =
      partial_sum_p (m + 1) p i.castSucc := by
    have h_eq := partial_sum_p_eq (m + 1) p i.castSucc p_ext hp_ext
    rw [Fin.val_castSucc] at h_eq
    exact h_eq.symm
  rw [h_partial, h_v_sub]

lemma sum_minkowskiInner_diff_to_full (m : ℕ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (xi : Fin m → Fin 4 → ℝ) (x_last : Fin 4 → ℝ) (h_sum : ∑ j : Fin (m + 1), p j = 0) :
    ∑ j : Fin (m + 1), minkowskiInner (p j) (diff_to_full m xi x_last j) =
      ∑ k : Fin m, minkowskiInner (partial_sum_p (m + 1) p k.castSucc) (xi k) := by
  have h := sum_minkowskiInner_eq_diff m p (diff_to_full m xi x_last) h_sum
  have h_full : full_to_diff m (diff_to_full m xi x_last) = (xi, x_last) :=
    full_to_diff_to_full m xi x_last
  rw [h_full] at h
  exact h

def total_momentum_LM (n : ℕ) : (Fin n → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ∑ i : Fin n, p i
  map_add' x y := by
    simp only [Pi.add_apply]
    exact Finset.sum_add_distrib
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]

noncomputable def total_momentum_CLM (n : ℕ) : (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (total_momentum_LM n)

lemma total_momentum_lorentz (n : ℕ) (A : SL2C) (p : Fin n → Fin 4 → ℝ) :
    total_momentum_LM n (lorentzEquiv n A p) =
      (lorentzOfSL2C A).mulVec (total_momentum_LM n p) := by
  dsimp [total_momentum_LM, lorentzEquiv, lorentzActLM]
  rw [Matrix.mulVec_sum]
  rfl

lemma total_momentum_eq_zero_of_mem_spectralRegion (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ spectralRegion n) :
    total_momentum_LM n p = 0 :=
  hp.1

lemma total_momentum_lorentz_eq_zero (n : ℕ) (A : SL2C) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ spectralRegion n) :
    total_momentum_LM n (lorentzEquiv n A p) = 0 := by
  rw [total_momentum_lorentz, total_momentum_eq_zero_of_mem_spectralRegion n p hp]
  exact Matrix.mulVec_zero (lorentzOfSL2C A)

lemma total_momentum_preimage_isOpen (n : ℕ) (V : Set (Fin 4 → ℝ)) (hV : IsOpen V) :
    IsOpen ((total_momentum_CLM n) ⁻¹' V) :=
  (total_momentum_CLM n).continuous.isOpen_preimage V hV

lemma spectralRegion_subset_total_momentum_preimage (n : ℕ) (V : Set (Fin 4 → ℝ)) (h0 : 0 ∈ V) :
    spectralRegion n ⊆ (total_momentum_CLM n) ⁻¹' V := by
  intro p hp
  simp only [Set.mem_preimage]
  have h_zero : total_momentum_CLM n p = 0 := total_momentum_eq_zero_of_mem_spectralRegion n p hp
  rw [h_zero]
  exact h0

def totalComNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) : Set (Fin n → Fin 4 → ℝ) :=
  { p | total_momentum_LM n p ∈ Metric.ball (0 : Fin 4 → ℝ) R ∧
        (lorentzOfSL2C A⁻¹).mulVec (total_momentum_LM n p) ∈ Metric.ball (0 : Fin 4 → ℝ) R }

lemma isOpen_totalComNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) :
    IsOpen (totalComNeighborhood n A R) := by
  have h1 : IsOpen { p : Fin n → Fin 4 → ℝ |
      total_momentum_LM n p ∈ Metric.ball (0 : Fin 4 → ℝ) R } :=
    Metric.isOpen_ball.preimage (total_momentum_CLM n).continuous
  have h2 : IsOpen { p : Fin n → Fin 4 → ℝ |
      (lorentzOfSL2C A⁻¹).mulVec (total_momentum_LM n p) ∈ Metric.ball (0 : Fin 4 → ℝ) R } := by
    have h_cont2 : Continuous (fun p => (lorentzOfSL2C A⁻¹).mulVec (total_momentum_LM n p)) := by
      change Continuous ((Matrix.toLin' (lorentzOfSL2C A⁻¹)).toContinuousLinearMap.comp
        (total_momentum_CLM n))
      exact ContinuousLinearMap.continuous _
    exact Metric.isOpen_ball.preimage h_cont2
  exact h1.inter h2

lemma spectralRegion_subset_totalComNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R) :
    spectralRegion n ⊆ totalComNeighborhood n A R := by
  intro p hp
  have hs0 : total_momentum_LM n p = 0 := total_momentum_eq_zero_of_mem_spectralRegion n p hp
  refine ⟨?_, ?_⟩
  · rw [hs0]
    exact Metric.mem_ball_self hR
  · rw [hs0, Matrix.mulVec_zero]
    exact Metric.mem_ball_self hR

def comNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) : Set (Fin n → Fin 4 → ℝ) :=
  { p | total_momentum_LM n p ∈ Metric.ball (0 : Fin 4 → ℝ) R ∧
        (lorentzOfSL2C A⁻¹).mulVec (total_momentum_LM n p) ∈ Metric.ball (0 : Fin 4 → ℝ) R ∧
        p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) R ∧
        (lorentzEquiv n A⁻¹) p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) R }

lemma isOpen_comNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) :
    IsOpen (comNeighborhood n A R) := by
  have h12 : IsOpen (totalComNeighborhood n A R) := isOpen_totalComNeighborhood n A R
  have h3 : IsOpen { p : Fin n → Fin 4 → ℝ | p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) R } :=
    Metric.isOpen_ball
  have h4 : IsOpen { p : Fin n → Fin 4 → ℝ |
      (lorentzEquiv n A⁻¹) p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) R } :=
    Metric.isOpen_ball.preimage (lorentzEquiv n A⁻¹).continuous
  have h_eq : comNeighborhood n A R =
      totalComNeighborhood n A R ∩
        ({ p | p ∈ Metric.ball 0 R } ∩ { p | (lorentzEquiv n A⁻¹) p ∈ Metric.ball 0 R }) := by
    ext p
    simp [comNeighborhood, totalComNeighborhood, and_assoc]
  rw [h_eq]
  exact h12.inter (h3.inter h4)

lemma zero_mem_comNeighborhood (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R) :
    (0 : Fin n → Fin 4 → ℝ) ∈ comNeighborhood n A R := by
  have hs0 : total_momentum_LM n 0 = 0 := map_zero _
  have hl0 : (lorentzEquiv n A⁻¹) 0 = 0 := map_zero _
  refine ⟨?_, ?_, Metric.mem_ball_self hR, ?_⟩
  · rw [hs0]
    exact Metric.mem_ball_self hR
  · rw [hs0, Matrix.mulVec_zero]
    exact Metric.mem_ball_self hR
  · rw [hl0]
    exact Metric.mem_ball_self hR

def comCutoffBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Fin 4 → ℝ) where
  rIn := R
  rOut := 2 * R
  rIn_pos := hR
  rIn_lt_rOut := by linarith

noncomputable def comCutoff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (p : Fin n → Fin 4 → ℝ) : ℝ :=
  comCutoffBump R hR (total_momentum_LM n p)

lemma comCutoff_lorentz_eq_one_total (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ totalComNeighborhood n A R) :
    comCutoff n R hR p = 1 ∧
    comCutoff n R hR ((lorentzEquiv n A⁻¹) p) = 1 := by
  obtain ⟨h1, h2⟩ := hp
  dsimp [comCutoff]
  have h_com1 : (comCutoffBump R hR) (total_momentum_LM n p) = 1 := by
    apply (comCutoffBump R hR).one_of_mem_closedBall
    exact Metric.ball_subset_closedBall h1
  have h_com2 : (comCutoffBump R hR) (total_momentum_LM n ((lorentzEquiv n A⁻¹) p)) = 1 := by
    rw [total_momentum_lorentz]
    apply (comCutoffBump R hR).one_of_mem_closedBall
    exact Metric.ball_subset_closedBall h2
  exact ⟨h_com1, h_com2⟩

lemma comCutoff_lorentz_eq_one (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ comNeighborhood n A R) :
    comCutoff n R hR p = 1 ∧
    comCutoff n R hR ((lorentzEquiv n A⁻¹) p) = 1 :=
  comCutoff_lorentz_eq_one_total n A R hR p ⟨hp.1, hp.2.1⟩

lemma mul_re_im (a : ℝ) (b : ℂ) :
    (a : ℂ) * b = (a * b.re : ℂ) + Complex.I * (a * b.im : ℂ) := by
  apply Complex.ext <;> simp

lemma minkowskiInnerC_coe_real (p : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => (p μ : ℂ)) z =
      (minkowskiInner p (fun μ => (z μ).re) : ℂ) +
      Complex.I * (minkowskiInner p (fun μ => (z μ).im) : ℂ) := by
  dsimp [minkowskiInnerC]
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  rw [mul_re_im (p 0) (z 0), mul_re_im (p 1) (z 1), mul_re_im (p 2) (z 2), mul_re_im (p 3) (z 3)]
  push_cast
  ring

lemma neg_I_mul_minkowskiInnerC_re (p : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    (- Complex.I * minkowskiInnerC (fun μ => (p μ : ℂ)) z).re =
      minkowskiInner p (fun μ => (z μ).im) := by
  rw [minkowskiInnerC_coe_real]
  have h_mul : - Complex.I * ((minkowskiInner p (fun μ => (z μ).re) : ℂ) +
      Complex.I * (minkowskiInner p (fun μ => (z μ).im) : ℂ)) =
    (minkowskiInner p (fun μ => (z μ).im) : ℂ) -
      Complex.I * (minkowskiInner p (fun μ => (z μ).re) : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h_mul]
  simp

lemma norm_exp_neg_I_minkowskiInnerC (p : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    ‖Complex.exp (- Complex.I * minkowskiInnerC (fun μ => (p μ : ℂ)) z)‖ =
      Real.exp (minkowskiInner p (fun μ => (z μ).im)) := by
  rw [Complex.norm_exp, neg_I_mul_minkowskiInnerC_re]

lemma sum_neg_I_mul_minkowskiInnerC_re (n : ℕ) (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) :
    (- Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k))).re =
      ∑ k : Fin n, minkowskiInner (p k) (fun μ => (z k μ).im) := by
  have h1 : - Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) =
      ∑ k : Fin n, (- Complex.I * minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) := by
    rw [Finset.mul_sum]
  rw [h1, Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => neg_I_mul_minkowskiInnerC_re (p k) (z k))

lemma norm_exp_sum_neg_I_minkowskiInnerC (n : ℕ) (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) :
    ‖Complex.exp (- Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)))‖ =
      Real.exp (∑ k : Fin n, minkowskiInner (p k) (fun μ => (z k μ).im)) := by
  rw [Complex.norm_exp, sum_neg_I_mul_minkowskiInnerC_re]

lemma norm_exp_sum_neg_I_minkowskiInnerC_spectral (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ spectralRegion n) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    ‖Complex.exp (- Complex.I *
      (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)))‖ ≤ 1 := by
  rw [norm_exp_sum_neg_I_minkowskiInnerC]
  rw [sum_minkowskiInner_im_eq_neg_totalConePairing n p z hp.1]
  have h_pair := totalConePairing_nonneg n p hp z hz
  have h_le_zero : -totalConePairing n p z ≤ 0 := by linarith
  have h_exp := Real.exp_le_exp_of_le h_le_zero
  rw [Real.exp_zero] at h_exp
  exact h_exp

lemma add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp

lemma forward_light_cone_smul (t : ℝ) (ht : 0 < t) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    t • v ∈ forward_light_cone := by
  have hv0 : 0 < v 0 := hv.1
  have hvv : 0 < minkowskiInner v v := hv.2
  refine ⟨by simp [mul_pos ht hv0], ?_⟩
  rw [minkowskiInner_explicit] at hvv ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  have h_sq : (t * v 0) * (t * v 0) - (t * v 1) * (t * v 1) - (t * v 2) * (t * v 2) -
      (t * v 3) * (t * v 3) = t^2 * (v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3) := by ring
  rw [h_sq]
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero (ne_of_gt ht)
  exact mul_pos ht2 hvv

lemma line_mem_forward_tube (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 < t) :
    (fun (i : Fin n) (k : Fin 4) => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) ∈
      forward_tube_n n := by
  intro i hi
  have h_im : (fun k => -((((x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) -
      ((x ⟨i.val + 1, hi⟩ k : ℂ) + Complex.I * ((t * ((i.val + 1 : ℕ) : ℝ) * v k : ℝ) : ℂ))).im)) =
      t • v := by
    ext k
    simp only [Complex.sub_im, add_I_mul_im, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  change (fun k => -((((x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) -
      ((x ⟨i.val + 1, hi⟩ k : ℂ) + Complex.I * ((t * ((i.val + 1 : ℕ) : ℝ) * v k : ℝ) : ℂ))).im)) ∈
      forward_light_cone
  rw [h_im]
  exact forward_light_cone_smul t ht v hv

lemma complex_lorentz_preserves_inner_pair (Λ : SpecialSpecialComplexLorentzGroup)
    (z w : Fin 4 → ℂ) :
    minkowskiInnerC (Λ • z) (Λ • w) = minkowskiInnerC z w := by
  rw [minkowskiInnerC_eq_alt, minkowskiInnerC_eq_alt]
  dsimp [minkowskiInnerC_alt]
  have h_lorentz : (Matrix.transpose Λ.val.val) * minkowskiMetric * (Λ.val.val) = minkowskiMetric :=
    Λ.property.1
  have h1 : dotProduct (Λ • z) (minkowskiMetric.mulVec (Λ • w)) =
            dotProduct z (((Matrix.transpose Λ.val.val) * minkowskiMetric *
              (Λ.val.val)).mulVec w) := by
    change dotProduct ((Λ.val.val).mulVec z) (minkowskiMetric.mulVec ((Λ.val.val).mulVec w)) = _
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, h_lorentz]

noncomputable def vladimirov_kernel (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  Complex.exp (- Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)))

lemma vladimirov_kernel_norm (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    ‖vladimirov_kernel n z p‖ =
      Real.exp (∑ k : Fin n, minkowskiInner (p k) (fun μ => (z k μ).im)) := by
  dsimp [vladimirov_kernel]
  exact norm_exp_sum_neg_I_minkowskiInnerC n p z

lemma vladimirov_kernel_norm_le_one_of_spectralRegion (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ spectralRegion n) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    ‖vladimirov_kernel n z p‖ ≤ 1 := by
  rw [vladimirov_kernel_norm]
  have h_sum : ∑ j : Fin n, p j = 0 := hp.1
  rw [sum_minkowskiInner_im_eq_neg_totalConePairing n p z h_sum]
  have h_pair := totalConePairing_nonneg n p hp z hz
  have h_neg : - totalConePairing n p z ≤ 0 := by linarith
  exact Real.exp_le_one_iff.mpr h_neg

lemma lorentzOfSL2C_mulVec_coe (A : SL2C) (p : Fin 4 → ℝ) :
    (fun μ => ((lorentzOfSL2C A).mulVec p μ : ℂ)) =
      (spinorPhi (A, sl2c_conj A)) • (fun μ => (p μ : ℂ)) := by
  ext μ
  have h_map := (lorentzOfSL2C_map A).symm
  change ((lorentzOfSL2C A).mulVec p μ : ℂ) =
    ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (fun ν => (p ν : ℂ))) μ
  rw [h_map]
  dsimp [Matrix.mulVec, dotProduct]
  push_cast
  rfl

lemma vladimirov_kernel_lorentz (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (spinorPhi (A, sl2c_conj A) • z)
      (fun k => (lorentzOfSL2C A).mulVec (p k)) =
    vladimirov_kernel n z p := by
  dsimp [vladimirov_kernel]
  refine congrArg Complex.exp (congrArg (-Complex.I * ·) ?_)
  apply Finset.sum_congr rfl
  intro k _
  rw [lorentzOfSL2C_mulVec_coe A (p k)]
  exact complex_lorentz_preserves_inner_pair (spinorPhi (A, sl2c_conj A))
    (fun μ => (p k μ : ℂ)) (z k)

lemma minkowskiInner_lorentz (A : SL2C) (p q : Fin 4 → ℝ) :
    minkowskiInner ((lorentzOfSL2C A).mulVec p) ((lorentzOfSL2C A).mulVec q) =
    minkowskiInner p q := by
  have h_c : minkowskiInnerC (fun μ => (((lorentzOfSL2C A).mulVec p) μ : ℂ))
                             (fun μ => (((lorentzOfSL2C A).mulVec q) μ : ℂ)) =
             minkowskiInnerC (fun μ => (p μ : ℂ)) (fun μ => (q μ : ℂ)) := by
    rw [lorentzOfSL2C_mulVec_coe, lorentzOfSL2C_mulVec_coe]
    exact complex_lorentz_preserves_inner_pair (spinorPhi (A, sl2c_conj A)) _ _
  have h_re1 : (minkowskiInnerC (fun μ => (((lorentzOfSL2C A).mulVec p) μ : ℂ))
                                (fun μ => (((lorentzOfSL2C A).mulVec q) μ : ℂ))).re =
               minkowskiInner ((lorentzOfSL2C A).mulVec p) ((lorentzOfSL2C A).mulVec q) := by
    rw [minkowskiInnerC_coe_real]
    simp
  have h_re2 : (minkowskiInnerC (fun μ => (p μ : ℂ)) (fun μ => (q μ : ℂ))).re =
               minkowskiInner p q := by
    rw [minkowskiInnerC_coe_real]
    simp
  rw [← h_re1, ← h_re2, h_c]

lemma minkowskiInner_lorentz_pair (A : SL2C) (p x : Fin 4 → ℝ) :
    minkowskiInner p ((lorentzOfSL2C A).mulVec x) =
    minkowskiInner ((lorentzOfSL2C A⁻¹).mulVec p) x := by
  have h := (minkowskiInner_lorentz A⁻¹ p ((lorentzOfSL2C A).mulVec x)).symm
  rw [h]
  have h_mul : (lorentzOfSL2C A⁻¹).mulVec ((lorentzOfSL2C A).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, inv_mul_cancel]
    rw [lorentzOfSL2C_one, Matrix.one_mulVec]
  rw [h_mul]

lemma sum_minkowskiInner_lorentz_pair (n : ℕ) (A : SL2C)
    (p : Fin n → Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) :
    (∑ k : Fin n, minkowskiInner (p k) ((lorentzOfSL2C A).mulVec (x k))) =
    (∑ k : Fin n, minkowskiInner ((lorentzOfSL2C A⁻¹).mulVec (p k)) (x k)) := by
  apply Finset.sum_congr rfl
  intro k _
  exact minkowskiInner_lorentz_pair A (p k) (x k)

lemma minkowskiInner_smul_right (x y : Fin 4 → ℝ) (c : ℝ) :
    minkowskiInner x (c • y) = c * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma minkowskiInner_smul_left (x y : Fin 4 → ℝ) (c : ℝ) :
    minkowskiInner (c • x) y = c * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma line_im_eq (t : ℝ) (v : Fin 4 → ℝ) (k : ℕ) :
    (fun μ => (((k : ℝ) * (t * v μ) : ℝ))) = (t * (k : ℝ)) • v := by
  ext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma minkowskiInner_line_im (n : ℕ) (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (t : ℝ) (k : Fin n) :
    minkowskiInner (p k) (fun μ => (((t * ((k : ℕ) : ℝ) * v μ : ℝ)))) =
      (t * ((k : ℕ) : ℝ)) * minkowskiInner (p k) v := by
  have h_im : (fun μ => (((t * ((k : ℕ) : ℝ) * v μ : ℝ)))) = (t * ((k : ℕ) : ℝ)) • v := by
    ext μ
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [h_im, minkowskiInner_smul_right]

lemma sum_minkowskiInner_line_im (n : ℕ) (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    (∑ k : Fin n, minkowskiInner (p k) (fun μ => (((t * ((k : ℕ) : ℝ) * v μ : ℝ))))) =
      t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v := by
  simp_rw [minkowskiInner_line_im, mul_assoc]
  exact (Finset.mul_sum (Finset.univ : Finset (Fin n)) _ t).symm

lemma vladimirov_kernel_line_norm (n : ℕ) (p : Fin n → Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    ‖vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ =
      Real.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v) := by
  rw [vladimirov_kernel_norm]
  congr 1
  have h_sum : (∑ k : Fin n, minkowskiInner (p k)
      (fun μ => ((x k μ : ℂ) + Complex.I * ((t * ((k : ℕ) : ℝ) * v μ : ℝ) : ℂ)).im)) =
      (∑ k : Fin n, minkowskiInner (p k) (fun μ => (t * ((k : ℕ) : ℝ) * v μ : ℝ))) := by
    apply Finset.sum_congr rfl
    intro k _
    have h_im : (fun μ => ((x k μ : ℂ) + Complex.I * ((t * ((k : ℕ) : ℝ) * v μ : ℝ) : ℂ)).im) =
        (fun μ => (t * ((k : ℕ) : ℝ) * v μ : ℝ)) := by
      ext μ
      exact add_I_mul_im (x k μ) (t * ((k : ℕ) : ℝ) * v μ)
    rw [h_im]
  rw [h_sum, sum_minkowskiInner_line_im]

lemma double_sum_triangle (n : ℕ) (a : Fin n → ℝ) :
    (∑ k : Fin n, ∑ _j ∈ Finset.univ.filter (· < k), a k) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k), a k := by
  have h1 : (∑ k : Fin n, ∑ _j ∈ Finset.univ.filter (· < k), a k) =
      ∑ k : Fin n, ∑ j : Fin n, if j < k then a k else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
  have h2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k), a k) =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then a k else 0 := by
    apply Finset.sum_congr rfl
    intro _ _
    rw [← Finset.sum_filter]
  rw [h1, h2, Finset.sum_comm]

lemma sum_filter_lt_const (n : ℕ) (k : Fin n) (c : ℝ) :
    (∑ _j ∈ Finset.univ.filter (· < k), c) = ((k : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : (Finset.univ.filter (· < k)).card = k.val := by
    have h1 := Fin.card_filter_val_lt (n := n) (m := k.val)
    rwa [Nat.min_eq_right (le_of_lt k.isLt)] at h1
  rw [h]

lemma sum_filter_gt_of_sum_zero (n : ℕ) (a : Fin n → ℝ) (h_sum : ∑ k, a k = 0)
    (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k => j < k), a k) =
      - (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), a k) := by
  have h_split : (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), a k) +
      (∑ k ∈ Finset.univ.filter (fun k => j < k), a k) = ∑ k, a k := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp [le_or_gt]
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      omega
  rw [h_sum] at h_split
  linarith

lemma sum_k_mul_eq_neg_sum_partial (n : ℕ) (a : Fin n → ℝ) (h_sum : ∑ k, a k = 0) :
    (∑ k : Fin n, ((k : ℕ) : ℝ) * a k) =
      - ∑ j : Fin n, (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), a k) := by
  have h_lhs : (∑ k : Fin n, ((k : ℕ) : ℝ) * a k) =
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (· < k), a k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [sum_filter_lt_const]
  rw [h_lhs, double_sum_triangle]
  have h_rhs : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k), a k) =
      ∑ j : Fin n, - (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), a k) := by
    apply Finset.sum_congr rfl
    intro j _
    exact sum_filter_gt_of_sum_zero n a h_sum j
  rw [h_rhs, ← Finset.sum_neg_distrib]

lemma minkowskiInner_add_left (x y z : Fin 4 → ℝ) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner_explicit, Pi.add_apply]
  ring

lemma minkowskiInner_zero_left (z : Fin 4 → ℝ) :
    minkowskiInner 0 z = 0 := by
  simp only [minkowskiInner_explicit, Pi.zero_apply]
  ring

lemma minkowskiInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    minkowskiInner (∑ i ∈ s, f i) v = ∑ i ∈ s, minkowskiInner (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkowskiInner_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, minkowskiInner_add_left, ih]

lemma sum_k_minkowskiInner_le_zero (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ spectralRegion n)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) :
    ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤ 0 := by
  have h_sum0 : (∑ k : Fin n, minkowskiInner (p k) v) = 0 := by
    rw [← minkowskiInner_sum_left, hp.1, minkowskiInner_zero_left]
  rw [sum_k_mul_eq_neg_sum_partial n (fun k => minkowskiInner (p k) v) h_sum0]
  have h_nonneg : 0 ≤ ∑ j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), minkowskiInner (p k) v) := by
    apply Finset.sum_nonneg
    intro j _
    have h_q : (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), minkowskiInner (p k) v) =
        minkowskiInner (partial_sum_p n p j) v := by
      dsimp [partial_sum_p]
      rw [minkowskiInner_sum_left]
    rw [h_q]
    have hq := partial_sum_p_mem_closure n p hp j
    have h_gap := coneGap_pos v hv
    have h_bound := minkowskiInner_ge_coneGap_closure v (partial_sum_p n p j) hq
    have hq_closed := closure_forward_light_cone_subset hq
    have hq0 : 0 ≤ (partial_sum_p n p j) 0 := hq_closed.1
    have h_prod : 0 ≤ coneGap v * (partial_sum_p n p j) 0 :=
      mul_nonneg (le_of_lt h_gap) hq0
    exact h_prod.trans h_bound
  linarith

lemma vladimirov_kernel_line_norm_le_one (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ spectralRegion n)
    (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) (t : ℝ) (ht : 0 ≤ t) :
    ‖vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p‖ ≤ 1 := by
  rw [vladimirov_kernel_line_norm]
  have h_prod : t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht (sum_k_minkowskiInner_le_zero n p hp v hv)
  have h_exp := Real.exp_le_exp.mpr h_prod
  rw [Real.exp_zero] at h_exp
  exact h_exp

lemma neg_I_mul_innerC_line (p : Fin 4 → ℝ) (x : Fin 4 → ℝ) (v : Fin 4 → ℝ) (c : ℝ) :
    - Complex.I * minkowskiInnerC (fun μ => (p μ : ℂ))
        (fun μ => (x μ : ℂ) + Complex.I * ((c * v μ : ℝ) : ℂ)) =
      ((c * minkowskiInner p v : ℝ) : ℂ) - Complex.I * ((minkowskiInner p x : ℝ) : ℂ) := by
  have h_re : (fun μ => ((x μ : ℂ) + Complex.I * ((c * v μ : ℝ) : ℂ)).re) = x := by
    ext μ; simp
  have h_im : (fun μ => ((x μ : ℂ) + Complex.I * ((c * v μ : ℝ) : ℂ)).im) = c • v := by
    ext μ; exact add_I_mul_im (x μ) (c * v μ)
  rw [minkowskiInnerC_coe_real, h_re, h_im, minkowskiInner_smul_right]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma vladimirov_kernel_line_eq (n : ℕ) (p : Fin n → Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p =
      Complex.exp ((t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) -
        Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ))) := by
  dsimp [vladimirov_kernel]
  have h_mul : - Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ))
      (fun μ => (x k μ : ℂ) + Complex.I * ((t * ((k : ℕ) : ℝ) * v μ : ℝ) : ℂ))) =
      ∑ k : Fin n, - Complex.I * minkowskiInnerC (fun μ => (p k μ : ℂ))
        (fun μ => (x k μ : ℂ) + Complex.I * ((t * ((k : ℕ) : ℝ) * v μ : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
  rw [h_mul]
  have h_term : (∑ k : Fin n, - Complex.I * minkowskiInnerC (fun μ => (p k μ : ℂ))
      (fun μ => (x k μ : ℂ) + Complex.I * ((t * ((k : ℕ) : ℝ) * v μ : ℝ) : ℂ))) =
      ∑ k : Fin n, (((t * ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℝ) : ℂ) -
        Complex.I * ((minkowskiInner (p k) (x k) : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact neg_I_mul_innerC_line (p k) (x k) v (t * ((k : ℕ) : ℝ))
  rw [h_term, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · push_cast
    simp_rw [mul_assoc]
    exact (Finset.mul_sum (Finset.univ : Finset (Fin n)) _ (t : ℂ)).symm
  · rw [← Finset.mul_sum]

lemma vladimirov_kernel_line_factor (n : ℕ) (p : Fin n → Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p =
      Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
      Complex.exp (- (Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)))) := by
  rw [vladimirov_kernel_line_eq, sub_eq_add_neg, Complex.exp_add]

lemma tendsto_vladimirov_kernel_boundary (n : ℕ) (p : Fin n → Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (- Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ))))) := by
  have h_eq : (fun t : ℝ => vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      (fun t : ℝ => Complex.exp ((t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) -
        Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)))) := by
    ext t
    exact vladimirov_kernel_line_eq n p x v t
  rw [h_eq]
  have h_cont : Continuous (fun t : ℝ => Complex.exp
      ((t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) -
        Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)))) := by
    apply Continuous.cexp
    apply Continuous.sub
    · exact Complex.continuous_ofReal.mul continuous_const
    · exact continuous_const
  have h_tend := h_cont.tendsto 0
  have h_zero : ((0 : ℝ) * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) -
      Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)) =
      - Complex.I * (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)) := by
    simp
  rw [h_zero] at h_tend
  exact h_tend.mono_left nhdsWithin_le_nhds

lemma integral_f_mul_vladimirov_kernel_line (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
        minkowskiFourier f p := by
  dsimp [minkowskiFourier]
  have h_sum_cast : ∀ (x : Fin n → Fin 4 → ℝ),
      (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)) =
      ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ) := by
    intro x
    push_cast
    rfl
  have h_eq : (fun x => f x * vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      (fun x => Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
        (f x * Complex.exp (- (Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))))) := by
    ext x
    rw [vladimirov_kernel_line_factor, h_sum_cast x]
    ring
  rw [h_eq, integral_const_mul]

lemma tendsto_integral_f_mul_vladimirov_kernel_line (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)
      (𝓝[>] 0)
      (𝓝 (minkowskiFourier f p)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      (fun t : ℝ => Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
        minkowskiFourier f p) := by
    ext t
    exact integral_f_mul_vladimirov_kernel_line n f p v t
  rw [h_eq]
  have h_cont : Continuous (fun t : ℝ => Complex.exp
      (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) * minkowskiFourier f p) := by
    apply Continuous.mul
    · apply Continuous.cexp
      exact Complex.continuous_ofReal.mul continuous_const
    · exact continuous_const
  have h_tend := h_cont.tendsto 0
  have h_zero : Complex.exp ((0 : ℝ) * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
      minkowskiFourier f p = minkowskiFourier f p := by
    simp
  rw [h_zero] at h_tend
  exact h_tend.mono_left nhdsWithin_le_nhds

noncomputable def vladimirov_phase_LM (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    (Fin n → Fin 4 → ℝ) →ₗ[ℝ] ℂ where
  toFun p := - Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k))
  map_add' p q := by
    simp only [Pi.add_apply]
    have h_inner : ∀ k : Fin n,
        minkowskiInnerC (fun μ => ((p k μ + q k μ : ℝ) : ℂ)) (z k) =
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k) +
        minkowskiInnerC (fun μ => (q k μ : ℂ)) (z k) := by
      intro k
      dsimp [minkowskiInnerC]
      push_cast
      ring
    simp_rw [h_inner, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h_inner : ∀ k : Fin n,
        minkowskiInnerC (fun μ => ((c * p k μ : ℝ) : ℂ)) (z k) =
        (c : ℂ) * minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k) := by
      intro k
      dsimp [minkowskiInnerC]
      push_cast
      ring
    simp_rw [h_inner, ← Finset.mul_sum]
    dsimp [HSMul.hSMul, SMul.smul]
    ring

noncomputable def vladimirov_phase_CLM (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (vladimirov_phase_LM n z)

noncomputable def vladimirov_phase_z_LM (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    (Fin n → Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := - Complex.I * (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k))
  map_add' z w := by
    simp only [Pi.add_apply]
    have h_inner : ∀ k : Fin n,
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k + w k) =
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k) +
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (w k) := by
      intro k
      dsimp [minkowskiInnerC]
      ring
    simp_rw [h_inner, Finset.sum_add_distrib]
    ring
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h_inner : ∀ k : Fin n,
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (c • z k) =
        c * minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k) := by
      intro k
      dsimp [minkowskiInnerC]
      ring
    simp_rw [h_inner, ← Finset.mul_sum]
    ring

noncomputable def vladimirov_phase_z_CLM (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (vladimirov_phase_z_LM n p)

lemma vladimirov_phase_z_CLM_add (n : ℕ) (p : Fin n → Fin 4 → ℝ) (h1 h2 : Fin n → Fin 4 → ℂ) :
    (vladimirov_phase_z_CLM n p) (h1 + h2) =
    (vladimirov_phase_z_CLM n p) h1 + (vladimirov_phase_z_CLM n p) h2 :=
  map_add (vladimirov_phase_z_CLM n p) h1 h2

lemma vladimirov_phase_z_CLM_smul (n : ℕ) (p : Fin n → Fin 4 → ℝ) (c : ℂ) (h : Fin n → Fin 4 → ℂ) :
    (vladimirov_phase_z_CLM n p) (c • h) =
    c • (vladimirov_phase_z_CLM n p) h :=
  map_smul (vladimirov_phase_z_CLM n p) c h

lemma vladimirov_kernel_analyticAt (n : ℕ) (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → Fin 4 → ℂ => vladimirov_kernel n w p) z := by
  have h_eq : (fun w => vladimirov_kernel n w p) =
      Complex.exp ∘ (vladimirov_phase_z_CLM n p) := by
    ext w
    rfl
  rw [h_eq]
  exact AnalyticAt.cexp ((vladimirov_phase_z_CLM n p).analyticAt z)

lemma vladimirov_kernel_contDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin n → Fin 4 → ℝ => vladimirov_kernel n z p) := by
  have h_eq : (fun p => vladimirov_kernel n z p) =
      Complex.exp ∘ (vladimirov_phase_CLM n z) := by
    ext p
    rfl
  rw [h_eq]
  exact Complex.contDiff_exp.comp (vladimirov_phase_CLM n z).contDiff

def vladimirovCutoffBump (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ContDiffBump (0 : Fin n → Fin 4 → ℝ) where
  rIn := R
  rOut := 2 * R
  rIn_pos := hR
  rIn_lt_rOut := by linarith

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_nonneg_and_le_one (n : ℕ) (q : Fin n → Fin 4 → ℝ) :
    0 ≤ vladimirovCutoffBump n 1 Real.zero_lt_one q ∧
    vladimirovCutoffBump n 1 Real.zero_lt_one q ≤ 1 :=
  ⟨(vladimirovCutoffBump n 1 Real.zero_lt_one).nonneg,
   (vladimirovCutoffBump n 1 Real.zero_lt_one).le_one⟩

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovCutoffBump_eq_zero_of_two_le (n : ℕ) (q : Fin n → Fin 4 → ℝ)
    (hq : 2 ≤ ‖q‖) :
    vladimirovCutoffBump n 1 Real.zero_lt_one q = 0 := by
  have h_dist : (vladimirovCutoffBump n 1 Real.zero_lt_one).rOut ≤ dist q 0 := by
    dsimp [vladimirovCutoffBump]
    rw [dist_zero_right]
    linarith
  exact (vladimirovCutoffBump n 1 Real.zero_lt_one).zero_of_le_dist h_dist

noncomputable def vladimirov_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * vladimirov_kernel n z p

lemma vladimirov_psi_analyticAt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → Fin 4 → ℂ => vladimirov_psi n R hR w p) z := by
  dsimp [vladimirov_psi]
  exact analyticAt_const.mul (vladimirov_kernel_analyticAt n p z)

lemma vladimirov_kernel_differentiableAt (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (z : Fin n → Fin 4 → ℂ) :
    DifferentiableAt ℂ (fun w => vladimirov_kernel n w p) z :=
  (vladimirov_kernel_analyticAt n p z).differentiableAt

lemma vladimirov_psi_differentiableAt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (p : Fin n → Fin 4 → ℝ) (z : Fin n → Fin 4 → ℂ) :
    DifferentiableAt ℂ (fun w => vladimirov_psi n R hR w p) z :=
  (vladimirov_psi_analyticAt n R hR p z).differentiableAt

lemma vladimirov_psi_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) :
    HasCompactSupport (vladimirov_psi n R hR z) := by
  have h_supp : HasCompactSupport (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ)) := by
    have h1 := (vladimirovCutoffBump n R hR).hasCompactSupport
    exact h1.comp_left (g := fun (r : ℝ) => (r : ℂ)) Complex.ofReal_zero
  change HasCompactSupport
    (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * vladimirov_kernel n z p)
  exact h_supp.mul_right

lemma vladimirov_psi_contDiff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (vladimirov_psi n R hR z) := by
  have h_bump : ContDiff ℝ (⊤ : ℕ∞) (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (vladimirovCutoffBump n R hR).contDiff
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun p => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * vladimirov_kernel n z p)
  exact h_bump.mul (vladimirov_kernel_contDiff n z)

noncomputable def vladimirov_psi_schwartz (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (vladimirov_psi_hasCompactSupport n R hR z).toSchwartzMap
    (vladimirov_psi_contDiff n R hR z)

lemma vladimirov_deriv_psi_contDiff (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => (vladimirov_phase_CLM n h p) * vladimirov_psi n R hR z p) := by
  apply ContDiff.mul
  · exact (vladimirov_phase_CLM n h).contDiff
  · exact vladimirov_psi_contDiff n R hR z

lemma vladimirov_deriv_psi_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) :
    HasCompactSupport (fun p => (vladimirov_phase_CLM n h p) * vladimirov_psi n R hR z p) := by
  have h_supp : HasCompactSupport (vladimirov_psi n R hR z) :=
    vladimirov_psi_hasCompactSupport n R hR z
  exact h_supp.mul_left

noncomputable def vladimirov_deriv_psi_schwartz (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z h : Fin n → Fin 4 → ℂ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (vladimirov_deriv_psi_hasCompactSupport n R hR z h).toSchwartzMap
    (vladimirov_deriv_psi_contDiff n R hR z h)

lemma vladimirov_phase_clm_eq_phase_z_clm (n : ℕ) (h : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    (vladimirov_phase_CLM n h) p = (vladimirov_phase_z_CLM n p) h := by
  dsimp [vladimirov_phase_CLM, vladimirov_phase_z_CLM, vladimirov_phase_LM, vladimirov_phase_z_LM]

lemma vladimirov_deriv_psi_add_eval (n : ℕ) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ)
    (h1 h2 : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    ((vladimirov_phase_CLM n (h1 + h2) p) * vladimirov_psi n R hR z p) =
    (vladimirov_phase_CLM n h1 p) * vladimirov_psi n R hR z p +
    (vladimirov_phase_CLM n h2 p) * vladimirov_psi n R hR z p := by
  rw [vladimirov_phase_clm_eq_phase_z_clm n (h1 + h2),
      vladimirov_phase_clm_eq_phase_z_clm n h1,
      vladimirov_phase_clm_eq_phase_z_clm n h2]
  rw [vladimirov_phase_z_CLM_add]
  ring

lemma vladimirov_deriv_psi_smul_eval (n : ℕ) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ)
    (c : ℂ) (h : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    ((vladimirov_phase_CLM n (c • h) p) * vladimirov_psi n R hR z p) =
    c * ((vladimirov_phase_CLM n h p) * vladimirov_psi n R hR z p) := by
  rw [vladimirov_phase_clm_eq_phase_z_clm n (c • h),
      vladimirov_phase_clm_eq_phase_z_clm n h]
  rw [vladimirov_phase_z_CLM_smul]
  dsimp [HSMul.hSMul, SMul.smul]
  ring

lemma integral_f_mul_vladimirov_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n R hR
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        (Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
          minkowskiFourier f p) := by
  dsimp [vladimirov_psi]
  have h_eq : (fun x => f x * (((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        vladimirov_kernel n (fun i k =>
          (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)) =
      (fun x => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        (f x * vladimirov_kernel n (fun i k =>
          (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)) := by
    ext x
    ring
  rw [h_eq, integral_const_mul, integral_f_mul_vladimirov_kernel_line]

lemma tendsto_integral_f_mul_vladimirov_psi (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (p : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n R hR
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)
      (𝓝[>] 0)
      (𝓝 (((vladimirovCutoffBump n R hR p : ℝ) : ℂ) * minkowskiFourier f p)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_psi n R hR
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p) =
      (fun t : ℝ => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        (Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
          minkowskiFourier f p)) := by
    ext t
    exact integral_f_mul_vladimirov_psi n R hR f p v t
  rw [h_eq]
  have h_conv := tendsto_integral_f_mul_vladimirov_kernel_line n f p v
  have h_eq2 : (fun t : ℝ => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        (Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
          minkowskiFourier f p)) =
      (fun t : ℝ => ((vladimirovCutoffBump n R hR p : ℝ) : ℂ) *
        (∫ x : Fin n → Fin 4 → ℝ, f x * vladimirov_kernel n
          (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p)) := by
    ext t
    rw [integral_f_mul_vladimirov_kernel_line]
  rw [h_eq2]
  exact h_conv.const_mul ((vladimirovCutoffBump n R hR p : ℝ) : ℂ)

def minkowskiFlipFun (n : ℕ) (x : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i k => if k = 0 then x i 0 else - x i k

lemma minkowskiFlipFun_involutive (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    minkowskiFlipFun n (minkowskiFlipFun n x) = x := by
  ext i k
  dsimp [minkowskiFlipFun]
  split_ifs with hk
  · subst hk; rfl
  · simp

noncomputable def minkowskiFlipEquiv (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := minkowskiFlipFun n
    invFun := minkowskiFlipFun n
    left_inv := minkowskiFlipFun_involutive n
    right_inv := minkowskiFlipFun_involutive n
    map_add' := fun x y => by
      ext i k
      dsimp [minkowskiFlipFun]
      split_ifs <;> ring
    map_smul' := fun c x => by
      ext i k
      dsimp [minkowskiFlipFun]
      split_ifs <;> ring
  }

noncomputable def finCurryEquiv (n : ℕ) : (Fin n → Fin 4 → ℝ) ≃L[ℝ] ((Fin n × Fin 4) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun f (i, k) => f i k
    invFun := fun g i k => g (i, k)
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun ⟨_, _⟩ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

noncomputable def finEuclidEquiv (n : ℕ) :
    ((Fin n × Fin 4) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) :=
  (EuclideanSpace.equiv (Fin n × Fin 4) ℝ).symm

noncomputable def piSpaceEquiv (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) :=
  (finCurryEquiv n).trans (finEuclidEquiv n)

noncomputable def schwartzCompCLE {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : D ≃L[ℝ] E) :
    SchwartzMap E ℂ ≃L[ℂ] SchwartzMap D ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
    (fun f => by
      ext x
      simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply])
    (fun g => by
      ext x
      simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply])

noncomputable def schwartzFourierCLE (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    SchwartzMap V ℂ ≃L[ℂ] SchwartzMap V ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.fourierTransformCLM ℂ)
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := V)).toContinuousLinearEquiv).comp
      (SchwartzMap.fourierTransformCLM ℂ))
    (fun f => by
      rw [ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply,
        ← SchwartzMap.fourierInv_apply_eq]
      exact FourierPair.fourierInv_fourier_eq f)
    (fun g => by
      rw [ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply,
        SchwartzMap.fourierTransformCLM_apply, ← SchwartzMap.fourierInv_apply_eq]
      exact FourierInvPair.fourier_fourierInv_eq g)

noncomputable def posScaledMomentumEquivN (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun p := (2 * Real.pi)⁻¹ • p
  invFun q := (2 * Real.pi) • q
  left_inv p := by
    simp only [smul_smul]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hpi, one_smul]
  right_inv q := by
    simp only [smul_smul]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hpi, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm _ c x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def minkowskiFourierCLE (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ ≃L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (schwartzCompCLE ((piSpaceEquiv n).symm.trans (minkowskiFlipEquiv n))).trans
    ((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4))).trans
      (schwartzCompCLE ((posScaledMomentumEquivN n).trans (piSpaceEquiv n))))

noncomputable def minkowskiFourierCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (minkowskiFourierCLE n).toContinuousLinearMap

noncomputable def invMinkowskiFourierCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (minkowskiFourierCLE n).symm.toContinuousLinearMap

noncomputable def vladimirov_H_cutoff (W : WightmanFamily ι) (n : ℕ) (R : ℝ) (hR : 0 < R)
    (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  W n α (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n R hR z))

noncomputable def vladimirov_H (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (z : Fin n → Fin 4 → ℂ) : ℂ :=
  vladimirov_H_cutoff W n 1 Real.zero_lt_one α z

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_analyticOn_iff (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (vladimirov_H W n α) (forward_tube_n n) ↔
    ∀ z ∈ forward_tube_n n, AnalyticAt ℂ (vladimirov_H W n α) z := by
  rw [(forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_analytic_zero (W : WightmanFamily ι) (α : Fin 0 → ι) :
    AnalyticOn ℂ (vladimirov_H W 0 α) (forward_tube_n 0) := by
  have h_const : ∀ z w : Fin 0 → Fin 4 → ℂ, vladimirov_H W 0 α z = vladimirov_H W 0 α w := by
    intro z w
    have h_eq : z = w := Subsingleton.elim z w
    rw [h_eq]
  let z0 : Fin 0 → Fin 4 → ℂ := fun i => Fin.elim0 i
  have h_fun_eq : (vladimirov_H W 0 α) = fun _ => vladimirov_H W 0 α z0 := by
    ext z
    exact h_const z z0
  rw [h_fun_eq]
  exact analyticOn_const

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_analytic_at_zero (W : WightmanFamily ι) (α : Fin 0 → ι)
    (z : Fin 0 → Fin 4 → ℂ) :
    AnalyticAt ℂ (vladimirov_H W 0 α) z := by
  have h_const : ∀ z w : Fin 0 → Fin 4 → ℂ, vladimirov_H W 0 α z = vladimirov_H W 0 α w := by
    intro z w
    have h_eq : z = w := Subsingleton.elim z w
    rw [h_eq]
  let z0 : Fin 0 → Fin 4 → ℂ := fun i => Fin.elim0 i
  have h_fun_eq : (vladimirov_H W 0 α) = fun _ => vladimirov_H W 0 α z0 := by
    ext w
    exact h_const w z0
  rw [h_fun_eq]
  exact analyticAt_const

def SchwartzFamilyAnalyticAt (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) : Prop :=
  ∀ (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ),
    AnalyticAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) z

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_analyticAt_of_family (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (z : Fin n → Fin 4 → ℂ) (h_fam : SchwartzFamilyAnalyticAt n 1 Real.zero_lt_one z) :
    AnalyticAt ℂ (vladimirov_H W n α) z := by
  let T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  exact h_fam T

lemma shift_zero_of_fin_one (t : ℝ) (v : Fin 4 → ℝ) (x : Fin 1 → Fin 4 → ℝ) :
    (fun (i : Fin 1) (k : Fin 4) => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) =
    (fun i k => (x i k : ℂ)) := by
  ext i k
  have hi : (i : ℕ) = 0 := by
    fin_cases i
    rfl
  rw [hi]
  ring_nf
  simp

lemma shift_zero_of_fin_zero (t : ℝ) (v : Fin 4 → ℝ) (x : Fin 0 → Fin 4 → ℝ) :
    (fun (i : Fin 0) (k : Fin 4) => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) =
    (fun i k => (x i k : ℂ)) := by
  ext i
  exact Fin.elim0 i

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_lorentz_diff_one (W : WightmanFamily ι)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    W n α (invMinkowskiFourierCLM n
      (vladimirov_psi_schwartz n 1 Real.zero_lt_one
        (spinorPhi ((1 : SL2C), sl2c_conj (1 : SL2C)) • z))) =
    W n α (schwartzLorentzCLM n (1 : SL2C)⁻¹
      (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) := by
  have h_conj : sl2c_conj (1 : SL2C) = 1 := sl2c_conj_one
  rw [h_conj]
  have h_phi : spinorPhi ((1 : SL2C), (1 : SL2C)) = 1 := map_one spinorPhi
  rw [h_phi]
  have h_smul : ((1 : SpecialSpecialComplexLorentzGroup) • z) = z := one_smul _ z
  rw [h_smul, inv_one]
  have h_clm : schwartzLorentzCLM n 1 = ContinuousLinearMap.id ℂ _ := by
    ext f x
    rw [schwartzLorentzCLM_apply]
    simp only [lorentzOfSL2C_one, Matrix.one_mulVec, ContinuousLinearMap.id_apply]
  rw [h_clm, ContinuousLinearMap.id_apply]

lemma minkowskiFourier_zero (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (0 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) p = 0 := by
  simp [minkowskiFourier]

lemma minkowskiFourier_cutoff_lorentz_diff_one (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    ∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier
        (invMinkowskiFourierCLM n
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one
            (spinorPhi ((1 : SL2C), sl2c_conj (1 : SL2C)) • z)) -
         schwartzLorentzCLM n (1 : SL2C)⁻¹
          (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) p = 0 := by
  have h_conj : sl2c_conj (1 : SL2C) = 1 := sl2c_conj_one
  rw [h_conj]
  have h_phi : spinorPhi ((1 : SL2C), (1 : SL2C)) = 1 := map_one spinorPhi
  rw [h_phi]
  have h_smul : ((1 : SpecialSpecialComplexLorentzGroup) • z) = z := one_smul _ z
  rw [h_smul, inv_one]
  have h_clm : schwartzLorentzCLM n 1 = ContinuousLinearMap.id ℂ _ := by
    ext f x
    rw [schwartzLorentzCLM_apply]
    simp only [lorentzOfSL2C_one, Matrix.one_mulVec, ContinuousLinearMap.id_apply]
  rw [h_clm, ContinuousLinearMap.id_apply, sub_self]
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun p _ => minkowskiFourier_zero n p⟩

lemma lorentzActLM_zero (A : SL2C) (x : Fin 0 → Fin 4 → ℝ) :
    lorentzActLM 0 A x = x := by
  ext i
  exact Fin.elim0 i

lemma spinorPhi_smul_zero (A : SL2C) (z : Fin 0 → Fin 4 → ℂ) :
    (spinorPhi (A, sl2c_conj A) • z) = z := by
  ext i
  exact Fin.elim0 i

lemma schwartzLorentzCLM_zero (A : SL2C) :
    schwartzLorentzCLM 0 A = ContinuousLinearMap.id ℂ _ := by
  ext f x
  rw [schwartzLorentzCLM_apply]
  congr 1
  ext i
  exact Fin.elim0 i

lemma minkowskiFourier_cutoff_lorentz_diff_n0 (A : SL2C) (z : Fin 0 → Fin 4 → ℂ) :
    ∃ U : Set (Fin 0 → Fin 4 → ℝ), IsOpen U ∧ spectralRegion 0 ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier
        (invMinkowskiFourierCLM 0
          (vladimirov_psi_schwartz 0 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)) -
         schwartzLorentzCLM 0 A⁻¹
          (invMinkowskiFourierCLM 0 (vladimirov_psi_schwartz 0 1 Real.zero_lt_one z))) p = 0 := by
  rw [spinorPhi_smul_zero, schwartzLorentzCLM_zero, ContinuousLinearMap.id_apply, sub_self]
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun p _ => minkowskiFourier_zero 0 p⟩

lemma spectralRegion_one (p : Fin 1 → Fin 4 → ℝ) (hp : p ∈ spectralRegion 1) :
    p 0 = 0 := by
  have h_sum := hp.1
  simp only [Fin.sum_univ_one] at h_sum
  exact h_sum

lemma spectralRegion_one_eq_zero (p : Fin 1 → Fin 4 → ℝ) (hp : p ∈ spectralRegion 1) :
    p = 0 := by
  ext i μ
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 := spectralRegion_one p hp
  exact congr_fun h0 μ

lemma spinorPhi_inv_smul (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ) :
    spinorPhi (A⁻¹, sl2c_conj A⁻¹) • (spinorPhi (A, sl2c_conj A) • z) = z := by
  have h := (mul_smul (spinorPhi (A⁻¹, sl2c_conj A⁻¹)) (spinorPhi (A, sl2c_conj A)) z).symm
  apply Eq.trans h
  have h_prod : (spinorPhi (A⁻¹, sl2c_conj A⁻¹) * spinorPhi (A, sl2c_conj A)) = 1 := by
    rw [← map_mul]
    have h_pair : ((A⁻¹, sl2c_conj A⁻¹) * (A, sl2c_conj A)) = 1 := by
      ext <;> simp [sl2c_conj_inv]
    rw [h_pair, map_one]
  rw [h_prod]
  exact one_smul _ z

lemma vladimirov_kernel_lorentz_inv (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (spinorPhi (A, sl2c_conj A) • z) p =
    vladimirov_kernel n z (fun k => (lorentzOfSL2C A⁻¹).mulVec (p k)) := by
  have h := (vladimirov_kernel_lorentz n A⁻¹ (spinorPhi (A, sl2c_conj A) • z) p).symm
  rw [h, spinorPhi_inv_smul]

lemma vladimirov_kernel_lorentz_diff (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (spinorPhi (A, sl2c_conj A) • z) ((lorentzEquiv n A) p) =
    vladimirov_kernel n z p := by
  dsimp [lorentzEquiv, lorentzActLM]
  exact vladimirov_kernel_lorentz n A z p

lemma vladimirov_kernel_lorentz_diff_inv (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (spinorPhi (A, sl2c_conj A) • z) p =
    vladimirov_kernel n z ((lorentzEquiv n A⁻¹) p) := by
  have h := vladimirov_kernel_lorentz_inv n A z p
  dsimp [lorentzEquiv, lorentzActLM]
  exact h

noncomputable def vladimirov_psi_com (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) : ℂ :=
  ((comCutoff n R hR p : ℝ) : ℂ) * vladimirov_kernel n z p

lemma vladimirov_psi_com_lorentz_diff_zero_total (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ totalComNeighborhood n A R) :
    vladimirov_psi_com n R hR (spinorPhi (A, sl2c_conj A) • z) p -
      vladimirov_psi_com n R hR z ((lorentzEquiv n A⁻¹) p) = 0 := by
  dsimp [vladimirov_psi_com]
  have ⟨h1, h2⟩ := comCutoff_lorentz_eq_one_total n A R hR p hp
  have h_inv := vladimirov_kernel_lorentz_diff_inv n A z p
  rw [h1, h2, h_inv]
  push_cast
  ring

lemma vladimirov_psi_com_lorentz_diff_zero (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ comNeighborhood n A R) :
    vladimirov_psi_com n R hR (spinorPhi (A, sl2c_conj A) • z) p -
      vladimirov_psi_com n R hR z ((lorentzEquiv n A⁻¹) p) = 0 :=
  vladimirov_psi_com_lorentz_diff_zero_total n A R hR z p ⟨hp.1, hp.2.1⟩

theorem vladimirov_psi_com_diff_vanishes_on_spectralRegion
    (n : ℕ) (A : SL2C) (R : ℝ) (hR : 0 < R) (z : Fin n → Fin 4 → ℂ) :
    ∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, vladimirov_psi_com n R hR (spinorPhi (A, sl2c_conj A) • z) p -
               vladimirov_psi_com n R hR z ((lorentzEquiv n A⁻¹) p) = 0 := by
  refine ⟨totalComNeighborhood n A R, isOpen_totalComNeighborhood n A R,
          spectralRegion_subset_totalComNeighborhood n A R hR, ?_⟩
  intro p hp
  exact vladimirov_psi_com_lorentz_diff_zero_total n A R hR z p hp

lemma vladimirov_cutoff_bump_one_of_mem_ball_gen (n : ℕ) (r : ℝ) (hr : r ≤ 1)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ Metric.ball (0 : Fin n → Fin 4 → ℝ) r) :
    (vladimirovCutoffBump n 1 Real.zero_lt_one p : ℝ) = 1 := by
  apply (vladimirovCutoffBump n 1 Real.zero_lt_one).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_zero_right] at hp
  exact hp.le.trans hr

noncomputable def cutoffNeighborhood (n : ℕ) (A : SL2C) : Set (Fin n → Fin 4 → ℝ) :=
  Metric.ball (0 : Fin n → Fin 4 → ℝ) 1 ∩ (lorentzEquiv n A⁻¹) ⁻¹' (Metric.ball 0 1)

lemma isOpen_cutoffNeighborhood (n : ℕ) (A : SL2C) :
    IsOpen (cutoffNeighborhood n A) := by
  apply IsOpen.inter Metric.isOpen_ball
  exact Metric.isOpen_ball.preimage (lorentzEquiv n A⁻¹).continuous

lemma cutoff_eq_one_in_neighborhood_gen (n : ℕ) (A : SL2C) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ cutoffNeighborhood n A) :
    vladimirovCutoffBump n 1 Real.zero_lt_one p = 1 ∧
    vladimirovCutoffBump n 1 Real.zero_lt_one ((lorentzEquiv n A⁻¹) p) = 1 := by
  obtain ⟨h1, h2⟩ := hp
  rw [Set.mem_preimage] at h2
  refine ⟨vladimirov_cutoff_bump_one_of_mem_ball_gen n 1 le_rfl p h1,
          vladimirov_cutoff_bump_one_of_mem_ball_gen n 1 le_rfl ((lorentzEquiv n A⁻¹) p) h2⟩

lemma vladimirov_psi_eq_in_neighborhood_gen (n : ℕ) (A : SL2C)
    (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ)
    (hp : p ∈ cutoffNeighborhood n A) :
    vladimirov_psi n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p =
    vladimirov_psi n 1 Real.zero_lt_one z ((lorentzEquiv n A⁻¹) p) := by
  have ⟨h1, h2⟩ := cutoff_eq_one_in_neighborhood_gen n A p hp
  dsimp [vladimirov_psi]
  rw [h1, h2]
  push_cast
  rw [one_mul, one_mul]
  have h_inv := vladimirov_kernel_lorentz_inv n A z p
  rw [h_inv]
  rfl

lemma vladimirov_cutoff_bump_one_of_mem_ball (r : ℝ) (hr : r ≤ 1) (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℝ) r) :
    (vladimirovCutoffBump 1 1 Real.zero_lt_one p : ℝ) = 1 :=
  vladimirov_cutoff_bump_one_of_mem_ball_gen 1 r hr p hp

noncomputable def cutoffNeighborhood_one (A : SL2C) : Set (Fin 1 → Fin 4 → ℝ) :=
  cutoffNeighborhood 1 A

lemma isOpen_cutoffNeighborhood_one (A : SL2C) :
    IsOpen (cutoffNeighborhood_one A) := by
  refine Metric.isOpen_ball.inter ?_
  exact (lorentzEquiv 1 A⁻¹).continuous.isOpen_preimage _ Metric.isOpen_ball

lemma spectralRegion_one_subset_cutoffNeighborhood (A : SL2C) :
    spectralRegion 1 ⊆ cutoffNeighborhood_one A := by
  intro p hp
  have hp0 : p = 0 := spectralRegion_one_eq_zero p hp
  subst hp0
  dsimp [cutoffNeighborhood_one]
  refine ⟨Metric.mem_ball_self Real.zero_lt_one, ?_⟩
  simp only [Set.mem_preimage, map_zero, Metric.mem_ball_self Real.zero_lt_one]

lemma cutoff_eq_one_in_neighborhood (A : SL2C) (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ cutoffNeighborhood_one A) :
    (vladimirovCutoffBump 1 1 Real.zero_lt_one p : ℝ) = 1 ∧
    (vladimirovCutoffBump 1 1 Real.zero_lt_one ((lorentzEquiv 1 A⁻¹) p) : ℝ) = 1 := by
  dsimp [cutoffNeighborhood_one] at hp
  cases hp with
  | intro hp1 hp2 =>
    refine ⟨vladimirov_cutoff_bump_one_of_mem_ball 1 le_rfl p hp1,
            vladimirov_cutoff_bump_one_of_mem_ball 1 le_rfl _ hp2⟩

noncomputable def posScaledMomentum (p : Fin 1 → Fin 4 → ℝ) : Fin 1 → Fin 4 → ℝ :=
  ((2 * Real.pi)⁻¹) • p

noncomputable def posScaledMomentumN (n : ℕ) (p : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  ((2 * Real.pi)⁻¹) • p

lemma vladimirov_psi_eq_in_neighborhood (A : SL2C) (z : Fin 1 → Fin 4 → ℂ) (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ cutoffNeighborhood_one A) :
    vladimirov_psi 1 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p =
    vladimirov_psi 1 1 Real.zero_lt_one z ((lorentzEquiv 1 A⁻¹) p) := by
  have ⟨h1, h2⟩ := cutoff_eq_one_in_neighborhood A p hp
  dsimp [vladimirov_psi]
  rw [h1, h2]
  push_cast
  rw [one_mul, one_mul]
  have h_inv := vladimirov_kernel_lorentz_inv 1 A z p
  rw [h_inv]
  rfl

lemma minkowskiFourier_schwartzLorentzCLM_n (n : ℕ) (A : SL2C)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (schwartzLorentzCLM n A⁻¹ g) p =
    minkowskiFourier g ((lorentzEquiv n A⁻¹) p) := by
  dsimp [minkowskiFourier]
  have h_meas : MeasurePreserving (lorentzEquiv n A) volume volume :=
    measurePreserving_lorentzEquiv_n n A
  have h_emb : MeasurableEmbedding (lorentzEquiv n A) :=
    (lorentzEquiv n A).toHomeomorph.measurableEmbedding
  have h_comp := (MeasurePreserving.integral_comp h_meas h_emb
    (fun x => (schwartzLorentzCLM n A⁻¹ g) x *
      Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))))).symm
  rw [h_comp]
  have h_eq : ∀ x : Fin n → Fin 4 → ℝ,
      (schwartzLorentzCLM n A⁻¹ g) ((lorentzEquiv n A) x) *
        Complex.exp (-(Complex.I *
          ((∑ k, minkowskiInner (p k) (((lorentzEquiv n A) x) k) : ℝ) : ℂ))) =
      g x * Complex.exp (-(Complex.I *
        ((∑ k, minkowskiInner (((lorentzEquiv n A⁻¹) p) k) (x k) : ℝ) : ℂ))) := by
    intro x
    have h_rel : (schwartzLorentzCLM n A⁻¹ g) ((lorentzEquiv n A) x) = g x := by
      exact schwartzLorentz_rel n A g x
    rw [h_rel]
    have h_sum : (∑ k : Fin n, minkowskiInner (p k) (((lorentzEquiv n A) x) k)) =
                 (∑ k : Fin n, minkowskiInner (((lorentzEquiv n A⁻¹) p) k) (x k)) :=
      sum_minkowskiInner_lorentz_pair n A p x
    exact congrArg (g x * ·) (congrArg Complex.exp (congrArg (-(Complex.I * ·))
      (congrArg (fun r : ℝ => (r : ℂ)) h_sum)))
  simp_rw [h_eq]

lemma minkowskiFourier_schwartzLorentzCLM_one (A : SL2C)
    (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (schwartzLorentzCLM 1 A⁻¹ g) p =
    minkowskiFourier g ((lorentzEquiv 1 A⁻¹) p) :=
  minkowskiFourier_schwartzLorentzCLM_n 1 A g p

lemma inner_piSpaceEquiv_minkowskiFlip_n (n : ℕ) (p x : Fin n → Fin 4 → ℝ) :
    inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x)) (piSpaceEquiv n p) =
    ∑ k : Fin n, minkowskiInner (p k) (x k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  change (∑ i : Fin n × Fin 4, p i.1 i.2 * (if i.2 = 0 then x i.1 0 else -x i.1 i.2)) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_four]
  dsimp
  rw [minkowskiInner_explicit]
  ring

lemma inner_piSpaceEquiv_minkowskiFlip (p x : Fin 1 → Fin 4 → ℝ) :
    inner ℝ (piSpaceEquiv 1 (minkowskiFlipFun 1 x)) (piSpaceEquiv 1 p) =
    minkowskiInner (p 0) (x 0) := by
  have h := inner_piSpaceEquiv_minkowskiFlip_n 1 p x
  rw [Fin.sum_univ_one] at h
  exact h

lemma fourier_phase_eq_n (n : ℕ) (p x : Fin n → Fin 4 → ℝ) :
    (-2 * Real.pi * inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x))
        (piSpaceEquiv n (posScaledMomentumN n p))) =
    - ∑ k : Fin n, minkowskiInner (p k) (x k) := by
  dsimp [posScaledMomentumN]
  rw [map_smul, real_inner_smul_right]
  have hpi : 2 * Real.pi ≠ 0 := by
    have := Real.pi_pos
    positivity
  have h_inner := inner_piSpaceEquiv_minkowskiFlip_n n p x
  rw [h_inner]
  have h_cancel : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ∑ k : Fin n, minkowskiInner (p k) (x k)) =
      - (2 * Real.pi * (2 * Real.pi)⁻¹) * ∑ k : Fin n, minkowskiInner (p k) (x k) := by ring
  rw [h_cancel, mul_inv_cancel₀ hpi]
  ring

lemma fourier_phase_eq (p x : Fin 1 → Fin 4 → ℝ) :
    (-2 * Real.pi * inner ℝ (piSpaceEquiv 1 (minkowskiFlipFun 1 x))
        (piSpaceEquiv 1 (posScaledMomentum p))) =
    - minkowskiInner (p 0) (x 0) := by
  dsimp [posScaledMomentum]
  rw [map_smul, real_inner_smul_right]
  have hpi : 2 * Real.pi ≠ 0 := by
    have := Real.pi_pos
    positivity
  have h_inner := inner_piSpaceEquiv_minkowskiFlip p x
  rw [h_inner]
  have h_cancel : -2 * Real.pi * ((2 * Real.pi)⁻¹ * minkowskiInner (p 0) (x 0)) =
      - (2 * Real.pi * (2 * Real.pi)⁻¹) * minkowskiInner (p 0) (x 0) := by ring
  rw [h_cancel, mul_inv_cancel₀ hpi]
  ring

lemma fourier_fourier_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : SchwartzMap V ℂ) (y : V) :
    𝓕 (𝓕 (f : V → ℂ)) (-y) = f y := by
  have h_inv : (𝓕⁻ (𝓕 f) : SchwartzMap V ℂ) = f := FourierPair.fourierInv_fourier_eq f
  have h_apply : ((𝓕⁻ (𝓕 f) : SchwartzMap V ℂ) : V → ℂ) y = f y := by
    rw [h_inv]
  have h_coe : ((𝓕⁻ (𝓕 f) : SchwartzMap V ℂ) : V → ℂ) y = 𝓕 (𝓕 (f : V → ℂ)) (-y) := by
    have h1 : ((𝓕⁻ (𝓕 f) : SchwartzMap V ℂ) : V → ℂ) = 𝓕⁻ ((𝓕 f : SchwartzMap V ℂ) : V → ℂ) :=
      SchwartzMap.fourierInv_coe (𝓕 f)
    have h2 : 𝓕⁻ ((𝓕 f : SchwartzMap V ℂ) : V → ℂ) y = 𝓕 ((𝓕 f : SchwartzMap V ℂ) : V → ℂ) (-y) :=
      Real.fourierInv_eq_fourier_neg ((𝓕 f : SchwartzMap V ℂ) : V → ℂ) y
    have h3 : ((𝓕 f : SchwartzMap V ℂ) : V → ℂ) = 𝓕 (f : V → ℂ) :=
      SchwartzMap.fourier_coe f
    rw [congr_fun h1 y, h2, h3]
  rw [h_coe] at h_apply
  exact h_apply

lemma measurePreserving_refl :
    MeasurePreserving (MeasurableEquiv.refl ℝ) volume volume :=
  ⟨measurable_id, Measure.map_id⟩

lemma measurePreserving_finCurryEquiv_one :
    MeasurePreserving (finCurryEquiv 1) volume volume := by
  let e_prod : (Fin 1 × Fin 4) ≃ Fin 4 := {
    toFun := fun ⟨_, k⟩ => k
    invFun := fun k => (0, k)
    left_inv := fun ⟨i, k⟩ => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rfl
    right_inv := fun k => rfl
  }
  have h_meas : MeasurePreserving
      (MeasurableEquiv.arrowCongr' e_prod (MeasurableEquiv.refl ℝ)) volume volume :=
    volume_preserving_arrowCongr' e_prod (MeasurableEquiv.refl ℝ) measurePreserving_refl
  have h_fun : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)) volume volume :=
    volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)
  have h_comp : MeasurePreserving ((MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).trans
      (MeasurableEquiv.arrowCongr' e_prod (MeasurableEquiv.refl ℝ)).symm) volume volume :=
    h_meas.symm.comp h_fun
  have h_eq : ⇑(finCurryEquiv 1) = ⇑((MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).trans
      (MeasurableEquiv.arrowCongr' e_prod (MeasurableEquiv.refl ℝ)).symm) := by
    ext f ⟨i, k⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  rw [h_eq]
  exact h_comp

lemma measurePreserving_finEuclidEquiv_one :
    MeasurePreserving (finEuclidEquiv 1) volume volume := by
  dsimp [finEuclidEquiv]
  exact PiLp.volume_preserving_toLp (Fin 1 × Fin 4)

lemma measurePreserving_piSpaceEquiv_one :
    MeasurePreserving (piSpaceEquiv 1) volume volume := by
  dsimp [piSpaceEquiv]
  exact measurePreserving_finEuclidEquiv_one.comp measurePreserving_finCurryEquiv_one

lemma abs_det_minkowskiFlip_n (n : ℕ) :
    |LinearMap.det (minkowskiFlipEquiv n).toLinearMap| = 1 := by
  have h_comp : (minkowskiFlipEquiv n).toLinearMap.comp (minkowskiFlipEquiv n).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact minkowskiFlipFun_involutive n x
  have h_det := congr_arg LinearMap.det h_comp
  rw [LinearMap.det_comp, LinearMap.det_id] at h_det
  rcases mul_self_eq_one_iff.mp h_det with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

lemma abs_det_minkowskiFlip_one :
    |LinearMap.det (minkowskiFlipEquiv 1).toLinearMap| = 1 :=
  abs_det_minkowskiFlip_n 1

lemma measurePreserving_minkowskiFlip_n (n : ℕ) :
    MeasurePreserving (minkowskiFlipEquiv n) volume volume := by
  have h_abs := abs_det_minkowskiFlip_n n
  have h_det_ne : LinearMap.det (minkowskiFlipEquiv n).toLinearMap ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h_abs
    exact zero_ne_one h_abs
  have h_map := Measure.map_linearMap_addHaar_eq_smul_addHaar volume h_det_ne
  rw [abs_inv, h_abs, inv_one, ENNReal.ofReal_one, one_smul] at h_map
  exact ⟨(minkowskiFlipEquiv n).continuous.measurable, h_map⟩

lemma measurePreserving_minkowskiFlip_one :
    MeasurePreserving (minkowskiFlipEquiv 1) volume volume :=
  measurePreserving_minkowskiFlip_n 1

lemma measurePreserving_minkowskiFlip_piSpace_one :
    MeasurePreserving
      (fun x : Fin 1 → Fin 4 → ℝ => piSpaceEquiv 1 (minkowskiFlipFun 1 x)) volume volume := by
  have h_comp : (fun x : Fin 1 → Fin 4 → ℝ => piSpaceEquiv 1 (minkowskiFlipFun 1 x)) =
      (piSpaceEquiv 1) ∘ (minkowskiFlipEquiv 1) := rfl
  rw [h_comp]
  exact measurePreserving_piSpaceEquiv_one.comp measurePreserving_minkowskiFlip_one

noncomputable def minkowskiFlip_piSpace_homeomorph_n (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n × Fin 4) :=
  (minkowskiFlipEquiv n).toHomeomorph.trans (piSpaceEquiv n).toHomeomorph

lemma coe_minkowskiFlip_piSpace_homeomorph_n (n : ℕ) :
    ⇑(minkowskiFlip_piSpace_homeomorph_n n) = fun x => piSpaceEquiv n (minkowskiFlipFun n x) := rfl

lemma measurableEmbedding_minkowskiFlip_piSpace_n (n : ℕ) :
    MeasurableEmbedding (fun x : Fin n → Fin 4 → ℝ => piSpaceEquiv n (minkowskiFlipFun n x)) := by
  rw [← coe_minkowskiFlip_piSpace_homeomorph_n n]
  exact (minkowskiFlip_piSpace_homeomorph_n n).measurableEmbedding

noncomputable def minkowskiFlip_piSpace_homeomorph_one :
    (Fin 1 → Fin 4 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 1 × Fin 4) :=
  minkowskiFlip_piSpace_homeomorph_n 1

lemma coe_minkowskiFlip_piSpace_homeomorph_one :
    ⇑minkowskiFlip_piSpace_homeomorph_one = fun x => piSpaceEquiv 1 (minkowskiFlipFun 1 x) := rfl

lemma measurableEmbedding_minkowskiFlip_piSpace_one :
    MeasurableEmbedding (fun x : Fin 1 → Fin 4 → ℝ => piSpaceEquiv 1 (minkowskiFlipFun 1 x)) :=
  measurableEmbedding_minkowskiFlip_piSpace_n 1

lemma measurePreserving_finEuclidEquiv_n (n : ℕ) :
    MeasurePreserving (finEuclidEquiv n) volume volume := by
  dsimp [finEuclidEquiv]
  exact PiLp.volume_preserving_toLp (Fin n × Fin 4)

lemma measurePreserving_finCurryEquiv_n (n : ℕ) :
    MeasurePreserving (finCurryEquiv n) volume volume := by
  have h_meas : Measurable (finCurryEquiv n) := (finCurryEquiv n).continuous.measurable
  refine ⟨h_meas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h_preimage : (finCurryEquiv n) ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun k => s (i, k))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    dsimp [finCurryEquiv]
    constructor
    · intro h i k
      exact h (i, k)
    · intro h ⟨i, k⟩
      exact h i k
  rw [Measure.map_apply h_meas (MeasurableSet.univ_pi hs), h_preimage]
  rw [volume_pi, Measure.pi_pi]
  have h_inner (i : Fin n) :
      (volume : Measure (Fin 4 → ℝ)) (Set.pi Set.univ (fun k => s (i, k))) =
      ∏ k : Fin 4, volume (s (i, k)) := by
    rw [volume_pi, Measure.pi_pi]
  simp_rw [h_inner]
  exact (Fintype.prod_prod_type (fun p : Fin n × Fin 4 => volume (s p))).symm

lemma measurePreserving_piSpaceEquiv_n (n : ℕ) :
    MeasurePreserving (piSpaceEquiv n) volume volume := by
  dsimp [piSpaceEquiv]
  exact (measurePreserving_finEuclidEquiv_n n).comp (measurePreserving_finCurryEquiv_n n)

lemma measurePreserving_minkowskiFlip_piSpace_n (n : ℕ) :
    MeasurePreserving
      (fun x : Fin n → Fin 4 → ℝ => piSpaceEquiv n (minkowskiFlipFun n x)) volume volume := by
  have h_comp : (fun x : Fin n → Fin 4 → ℝ => piSpaceEquiv n (minkowskiFlipFun n x)) =
      (piSpaceEquiv n) ∘ (minkowskiFlipEquiv n) := rfl
  rw [h_comp]
  exact (measurePreserving_piSpaceEquiv_n n).comp (measurePreserving_minkowskiFlip_n n)

lemma minkowskiFourierCLM_apply (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    (minkowskiFourierCLM n f) p = minkowskiFourier f p := by
  have h_meas := measurePreserving_minkowskiFlip_piSpace_n n
  have h_emb := measurableEmbedding_minkowskiFlip_piSpace_n n
  let g_euclid : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ :=
    (schwartzCompCLE ((piSpaceEquiv n).symm.trans (minkowskiFlipEquiv n))) f
  have h_lhs : (minkowskiFourierCLM n f) p =
      (𝓕 (g_euclid : EuclideanSpace ℝ (Fin n × Fin 4) → ℂ))
        (piSpaceEquiv n (posScaledMomentumN n p)) := by
    change ((schwartzCompCLE ((posScaledMomentumEquivN n).trans (piSpaceEquiv n)))
      ((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4))) g_euclid)) p = _
    have h1 : ((schwartzCompCLE ((posScaledMomentumEquivN n).trans (piSpaceEquiv n)))
        ((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4))) g_euclid)) p =
        ((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4))) g_euclid)
          (piSpaceEquiv n (posScaledMomentumN n p)) := rfl
    rw [h1]
    have h2 : (((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4))) g_euclid :
        SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) :
        EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) =
        𝓕 (g_euclid : EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) :=
      SchwartzMap.fourier_coe g_euclid
    exact congr_fun h2 (piSpaceEquiv n (posScaledMomentumN n p))
  rw [h_lhs, Real.fourier_eq]
  dsimp [minkowskiFourier]
  have h_comp := (MeasurePreserving.integral_comp h_meas h_emb
    (fun u : EuclideanSpace ℝ (Fin n × Fin 4) =>
      Real.fourierChar (- inner ℝ u (piSpaceEquiv n (posScaledMomentumN n p))) • g_euclid u)).symm
  rw [h_comp]
  congr 1
  ext x
  rw [Circle.smul_def, Real.fourierChar_apply]
  have h_g_eval : g_euclid (piSpaceEquiv n (minkowskiFlipFun n x)) = f x := by
    change f (minkowskiFlipEquiv n ((piSpaceEquiv n).symm
      (piSpaceEquiv n (minkowskiFlipFun n x)))) = f x
    rw [(piSpaceEquiv n).symm_apply_apply]
    exact congr_arg f (minkowskiFlipFun_involutive n x)
  rw [h_g_eval, smul_eq_mul, mul_comm]
  congr 1
  congr 1
  have h_mul : 2 * Real.pi *
      -inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x)) (piSpaceEquiv n (posScaledMomentumN n p)) =
      -2 * Real.pi * inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x))
        (piSpaceEquiv n (posScaledMomentumN n p)) := by ring
  rw [h_mul, fourier_phase_eq_n n p x]
  push_cast
  ring

lemma minkowskiFourierCLE_apply (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    (minkowskiFourierCLE n f) p = minkowskiFourier f p :=
  minkowskiFourierCLM_apply n f p

lemma minkowskiFourier_invMinkowskiFourierCLM_all (n : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (invMinkowskiFourierCLM n g) p = g p := by
  rw [← minkowskiFourierCLM_apply]
  change ((minkowskiFourierCLE n) ((minkowskiFourierCLE n).symm g)) p = g p
  rw [(minkowskiFourierCLE n).apply_symm_apply]

lemma minkowskiFourier_invMinkowskiFourierCLM_one (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (p : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (invMinkowskiFourierCLM 1 g) p = g p :=
  minkowskiFourier_invMinkowskiFourierCLM_all 1 g p

lemma invMinkowskiFourierCLM_minkowskiFourierCLM (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    invMinkowskiFourierCLM n (minkowskiFourierCLM n f) = f :=
  (minkowskiFourierCLE n).symm_apply_apply f

lemma minkowskiFourier_injective {n : ℕ}
    {f1 f2 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ}
    (h : ∀ p, minkowskiFourier f1 p = minkowskiFourier f2 p) : f1 = f2 := by
  apply (minkowskiFourierCLE n).injective
  ext p
  rw [minkowskiFourierCLE_apply, minkowskiFourierCLE_apply, h p]

lemma minkowskiFourier_cutoff_lorentz_diff_n1 (A : SL2C) (z : Fin 1 → Fin 4 → ℂ) :
    ∃ U : Set (Fin 1 → Fin 4 → ℝ), IsOpen U ∧ spectralRegion 1 ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier
        (invMinkowskiFourierCLM 1
          (vladimirov_psi_schwartz 1 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)) -
         schwartzLorentzCLM 1 A⁻¹
          (invMinkowskiFourierCLM 1 (vladimirov_psi_schwartz 1 1 Real.zero_lt_one z))) p = 0 := by
  refine ⟨cutoffNeighborhood_one A, isOpen_cutoffNeighborhood_one A,
          spectralRegion_one_subset_cutoffNeighborhood A, ?_⟩
  intro p hp
  rw [minkowskiFourier_sub]
  rw [minkowskiFourier_schwartzLorentzCLM_one]
  rw [minkowskiFourier_invMinkowskiFourierCLM_one]
  rw [minkowskiFourier_invMinkowskiFourierCLM_one]
  have h_eq := vladimirov_psi_eq_in_neighborhood A z p hp
  change (vladimirov_psi 1 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p) -
         (vladimirov_psi 1 1 Real.zero_lt_one z ((lorentzEquiv 1 A⁻¹) p)) = 0
  rw [h_eq, sub_self]

lemma minkowskiFourier_eval_diff (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ)
    (p : Fin n → Fin 4 → ℝ) (hp : p ∈ cutoffNeighborhood n A) :
    minkowskiFourier
      (invMinkowskiFourierCLM n
        (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)) -
       schwartzLorentzCLM n A⁻¹
        (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) p = 0 := by
  rw [minkowskiFourier_sub]
  rw [minkowskiFourier_schwartzLorentzCLM_n]
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  have h_eq := vladimirov_psi_eq_in_neighborhood_gen n A z p hp
  change (vladimirov_psi n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z) p) -
         (vladimirov_psi n 1 Real.zero_lt_one z ((lorentzEquiv n A⁻¹) p)) = 0
  rw [h_eq, sub_self]

def totalCutoffNeighborhood (n : ℕ) (A : SL2C) : Set (Fin n → Fin 4 → ℝ) :=
  { p | (fun _ : Fin 1 => total_momentum_LM n p) ∈ cutoffNeighborhood 1 A }

lemma isOpen_totalCutoffNeighborhood (n : ℕ) (A : SL2C) :
    IsOpen (totalCutoffNeighborhood n A) := by
  let phi : (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin 1 → Fin 4 → ℝ) :=
    ContinuousLinearMap.pi (fun _ => total_momentum_CLM n)
  have h_eq : totalCutoffNeighborhood n A = phi ⁻¹' (cutoffNeighborhood 1 A) := by
    ext p; rfl
  rw [h_eq]
  exact (isOpen_cutoffNeighborhood 1 A).preimage phi.continuous

lemma spectralRegion_subset_totalCutoffNeighborhood (n : ℕ) (A : SL2C) :
    spectralRegion n ⊆ totalCutoffNeighborhood n A := by
  intro p hp
  dsimp [totalCutoffNeighborhood]
  have hp0 := total_momentum_eq_zero_of_mem_spectralRegion n p hp
  have h_fun_zero : (fun _ : Fin 1 => total_momentum_LM n p) = 0 := by
    ext i; rw [hp0]; rfl
  rw [h_fun_zero]
  dsimp [cutoffNeighborhood]
  refine ⟨Metric.mem_ball_self Real.zero_lt_one, ?_⟩
  simp only [Set.mem_preimage, map_zero, Metric.mem_ball_self Real.zero_lt_one]

lemma minkowskiFourier_cutoff_lorentz_diff (n : ℕ) (hn : n ≤ 1) (A : SL2C) (z : Fin n → Fin 4 → ℂ) :
    ∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ spectralRegion n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier
        (invMinkowskiFourierCLM n
          (vladimirov_psi_schwartz n 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z)) -
         schwartzLorentzCLM n A⁻¹
          (invMinkowskiFourierCLM n (vladimirov_psi_schwartz n 1 Real.zero_lt_one z))) p = 0 := by
  interval_cases n
  · exact minkowskiFourier_cutoff_lorentz_diff_n0 A z
  · exact minkowskiFourier_cutoff_lorentz_diff_n1 A z

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_cutoff_lorentz_diff_zero (W : WightmanFamily ι)
    (A : SL2C) (z : Fin 0 → Fin 4 → ℂ) (α : Fin 0 → ι) :
    W 0 α (invMinkowskiFourierCLM 0
      (vladimirov_psi_schwartz 0 1 Real.zero_lt_one (spinorPhi (A, sl2c_conj A) • z))) =
    W 0 α (schwartzLorentzCLM 0 A⁻¹
      (invMinkowskiFourierCLM 0 (vladimirov_psi_schwartz 0 1 Real.zero_lt_one z))) := by
  have h_phi : (spinorPhi (A, sl2c_conj A) • z) = z := spinorPhi_smul_zero A z
  rw [h_phi]
  have h_clm : schwartzLorentzCLM 0 A⁻¹ = ContinuousLinearMap.id ℂ _ := schwartzLorentzCLM_zero A⁻¹
  rw [h_clm, ContinuousLinearMap.id_apply]


end QFT
