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

open Complex Filter Topology Set ContinuousLinearMap ContinuousMultilinearMap MeasureTheory
open intervalIntegral
open scoped Distributions FourierTransform RealInnerProductSpace NNReal

namespace Analysis

lemma complex_multilinear_zero_of_real_zero_N {ι : Type*} [Finite ι] (k : ℕ)
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin k => (ι → ℂ)) ℂ)
    (ofRealN : (ι → ℝ) →L[ℝ] (ι → ℂ))
    (h_ofReal : ∀ x : ι → ℝ, ofRealN x = (fun i => (x i : ℂ)))
    (h : ∀ x : Fin k → (ι → ℝ), p (fun i => ofRealN (x i)) = 0) :
    p = 0 := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  classical
  have := Fintype.ofFinite ι
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ ι)
  intro v
  have hx : ∀ j, (Pi.basisFun ℂ ι) (v j) = ofRealN (Pi.basisFun ℝ ι (v j)) := by
    intro j
    rw [h_ofReal]
    ext i
    dsimp [Pi.basisFun]
    by_cases hij : v j = i
    · simp [hij]
    · simp [hij]
  have h_eq : (fun j => (Pi.basisFun ℂ ι) (v j)) = (fun j => ofRealN (Pi.basisFun ℝ ι (v j))) := by
    ext j i
    rw [hx j]
  rw [h_eq]
  exact h (fun j => Pi.basisFun ℝ ι (v j))

lemma tendsto_ofReal_ne (a : ℝ) : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_inj.not.mpr hx

lemma freq_zero_of_real_zero (h : ℂ → ℂ) (a : ℝ) (h_sub : ∀ᶠ t : ℝ in 𝓝 a, h (t : ℂ) = 0) :
    ∃ᶠ z in 𝓝[≠] (a : ℂ), h z = 0 := by
  have h_sub_ne : ∀ᶠ t : ℝ in 𝓝[≠] a, h (t : ℂ) = 0 := nhdsWithin_le_nhds h_sub
  have h_ne_bot : (𝓝[≠] a).NeBot := PerfectSpace.not_isolated a
  have h_freq_real : Filter.Frequently (fun (t : ℝ) => h (t : ℂ) = 0) (𝓝[≠] a) :=
    h_sub_ne.frequently
  have h_tendsto := tendsto_ofReal_ne a
  exact h_tendsto.frequently h_freq_real

lemma analytic_nhds_eq_of_real_eq_1D (f g : ℂ → ℂ) (a : ℝ)
    (hf : AnalyticAt ℂ f (a : ℂ)) (hg : AnalyticAt ℂ g (a : ℂ))
    (h_real : ∀ᶠ t : ℝ in 𝓝 a, f (t : ℂ) = g (t : ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 (a : ℂ), f z = g z := by
  have hfg : AnalyticAt ℂ (f - g) (a : ℂ) := hf.sub hg
  have h_sub : ∀ᶠ t : ℝ in 𝓝 a, (f - g) (t : ℂ) = 0 := by
    filter_upwards [h_real] with t ht
    simp [ht]
  have h_freq := freq_zero_of_real_zero (f - g) a h_sub
  have h_zero_or_freq := hfg.eventually_eq_zero_or_eventually_ne_zero
  cases h_zero_or_freq with
  | inl h_zero =>
    filter_upwards [h_zero] with z hz
    exact sub_eq_zero.mp hz
  | inr h_ne =>
    exact (h_freq h_ne).elim

lemma symm_multilinear_real_eq_zero_of_diagonal_zero_N {ι : Type*} [Finite ι] {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) ℂ)
    (h_symm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → (ι → ℝ)), p (fun i => v (σ i)) = p v)
    (h_diag : ∀ x : (ι → ℝ), p (fun _ => x) = 0) :
    p = 0 := by
  have := Fintype.ofFinite ι
  apply ContinuousMultilinearMap.ext
  intro v
  have h_func_zero : (fun x : (ι → ℝ) => p (fun _ => x)) = fun _ => 0 := by
    ext x; exact h_diag x
  have h_deriv : iteratedFDeriv ℝ n (fun x : (ι → ℝ) => p (fun _ => x)) 0 v = 0 := by
    rw [h_func_zero]
    rw [iteratedFDeriv_fun_zero]
    simp
  have h_deriv_diag := p.iteratedFDeriv_comp_diagonal 0 v
  rw [h_deriv] at h_deriv_diag
  have h_sum : (∑ σ : Equiv.Perm (Fin n), p (fun i => v (σ i))) = (Nat.factorial n) • (p v) := by
    have h_symm_eval : ∀ σ : Equiv.Perm (Fin n), p (fun i => v (σ i)) = p v := fun σ => h_symm σ v
    rw [Finset.sum_congr rfl (fun σ _ => h_symm_eval σ)]
    rw [Finset.sum_const]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [h_sum] at h_deriv_diag
  have h_smul_zero := h_deriv_diag.symm
  cases smul_eq_zero.mp h_smul_zero with
  | inl h =>
    have h2 : Nat.factorial n = 0 := Nat.cast_eq_zero.mp h
    exfalso
    exact Nat.factorial_ne_zero n h2
  | inr h => exact h

lemma complex_multilinear_zero_of_diagonal_real_zero_N {ι : Type*} [Finite ι] {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => (ι → ℂ)) ℂ)
    (h_symm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → (ι → ℂ)), p (fun i => v (σ i)) = p v)
    (ofRealN : (ι → ℝ) →L[ℝ] (ι → ℂ))
    (h_ofReal : ∀ x : ι → ℝ, ofRealN x = (fun i => (x i : ℂ)))
    (h_diag : ∀ x : (ι → ℝ), p (fun _ => ofRealN x) = 0) :
    p = 0 := by
  have := Fintype.ofFinite ι
  let p_real := (p.restrictScalars ℝ).compContinuousLinearMap (fun _ => ofRealN)
  have h_symm_real :
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → (ι → ℝ)), p_real (fun i => v (σ i)) = p_real v := by
    intro σ v
    exact h_symm σ (fun i => ofRealN (v i))
  have h_diag_real : ∀ x : (ι → ℝ), p_real (fun _ => x) = 0 := h_diag
  have p_real_zero :=
    symm_multilinear_real_eq_zero_of_diagonal_zero_N p_real h_symm_real h_diag_real
  have h_eval : ∀ v : Fin n → (ι → ℝ), p (fun i => ofRealN (v i)) = 0 := by
    intro v
    have h_zero : p_real v = (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => (ι → ℝ)) ℂ) v := by
      rw [p_real_zero]
    exact h_zero
  exact complex_multilinear_zero_of_real_zero_N n p ofRealN h_ofReal h_eval

lemma ftaylorSeries_isSymmetric {ι : Type*} [Fintype ι] {n : ℕ} (f : (ι → ℂ) → ℂ) (a : ι → ℂ)
    (hf : AnalyticAt ℂ f a) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → (ι → ℂ)),
      (ftaylorSeries ℂ f a) n (fun i => v (σ i)) = (ftaylorSeries ℂ f a) n v := by
  intro σ v
  have h_cont : ContDiffAt ℂ ⊤ f a := hf.contDiffAt
  exact h_cont.iteratedFDeriv_comp_perm v σ

lemma ftaylorSeries_diag_zero {ι : Type*} [Fintype ι] {n : ℕ} (f : (ι → ℂ) → ℂ) (a : ι → ℂ)
    (hf : AnalyticAt ℂ f a)
    (ofRealN : (ι → ℝ) →L[ℝ] (ι → ℂ))
    (h_ofReal : ∀ x : ι → ℝ, ofRealN x = (fun i => (x i : ℂ)))
    (h_real : ∀ᶠ t : ι → ℝ in 𝓝 0, f (a + ofRealN t) = 0) :
    ∀ x : (ι → ℝ), (ftaylorSeries ℂ f a) n (fun _ => ofRealN x) = 0 := by
  intro x
  rcases hf with ⟨p, hp⟩
  let L : ℂ →L[ℂ] (ι → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ofRealN x)
  have hp_shifted := hp.comp_sub (-a)
  have h_add : (a + -a) = 0 := add_neg_cancel a
  rw [h_add] at hp_shifted
  have h_simp : (fun z => f (z - -a)) = (fun z => f (a + z)) := by
    ext z
    rw [sub_neg_eq_add, add_comm]
  rw [h_simp] at hp_shifted
  have h_L_zero : L 0 = 0 := ContinuousLinearMap.map_zero L
  have hp_shifted2 : HasFPowerSeriesAt (fun z => f (a + z)) p (L 0) := by
    rw [h_L_zero]
    exact hp_shifted
  have hp_comp : HasFPowerSeriesAt (fun z => f (a + L z)) (p.compContinuousLinearMap L) 0 := by
    exact HasFPowerSeriesAt.compContinuousLinearMap (u := L) hp_shifted2
  have h_g_real : ∀ᶠ t : ℝ in 𝓝 0, f (a + L (t : ℂ)) = (fun _ : ℂ => (0 : ℂ)) t := by
    let φ : ℝ → (ι → ℝ) := fun t => t • x
    have h_φ_cont : Continuous φ := continuous_id.smul continuous_const
    have h_φ_zero : φ 0 = 0 := zero_smul ℝ x
    have h_tendsto := Continuous.tendsto h_φ_cont 0
    rw [h_φ_zero] at h_tendsto
    have h_eventually := h_tendsto.eventually h_real
    refine h_eventually.mono ?_
    intro t ht
    have h_L_t : L (t : ℂ) = (t : ℂ) • ofRealN x := rfl
    rw [h_L_t]
    have h_smul : (t : ℂ) • ofRealN x = ofRealN (t • x) := by
      ext i
      rw [h_ofReal, h_ofReal]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [h_smul]
    exact ht
  have h_g_zero : ∀ᶠ z : ℂ in 𝓝 0, f (a + L z) = 0 := by
    have h_g_ana : AnalyticAt ℂ (fun z => f (a + L z)) (0 : ℝ) := ⟨_, hp_comp⟩
    have h_zero_ana : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) (0 : ℝ) := analyticAt_const
    exact analytic_nhds_eq_of_real_eq_1D (fun z => f (a + L z)) (fun _ => 0) (0 : ℝ)
      h_g_ana h_zero_ana h_g_real
  have h_p_comp_zero : p.compContinuousLinearMap L = 0 := by
    exact HasFPowerSeriesAt.eq_zero_of_eventually hp_comp h_g_zero
  have h_pn_comp_zero : (p.compContinuousLinearMap L) n = 0 := by
    rw [h_p_comp_zero]; rfl
  have h_eval : (p.compContinuousLinearMap L) n (fun _ => 1) = p n (fun _ => L 1) := rfl
  have h_L_1 : L 1 = ofRealN x := by simp [L]
  rw [h_L_1] at h_eval
  rw [h_pn_comp_zero] at h_eval
  have h_p_zero : p n (fun _ => ofRealN x) = 0 := h_eval.symm
  rcases hp with ⟨r, hp_ball⟩
  have h_sum := hp_ball.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => ofRealN x)
  have h_sum_const : (∑ σ : Equiv.Perm (Fin n), p n (fun _ : Fin n => ofRealN x)) =
      (Fintype.card (Equiv.Perm (Fin n))) • p n (fun _ => ofRealN x) := by
    exact Finset.sum_const _
  rw [h_sum_const, h_p_zero] at h_sum
  have h_smul_zero : (Fintype.card (Equiv.Perm (Fin n))) • (0 : ℂ) = 0 := smul_zero _
  rw [h_smul_zero] at h_sum
  exact h_sum

lemma eq_zero_of_ftaylorSeries_zero {ι : Type*} [Fintype ι] (f : (ι → ℂ) → ℂ) (a : ι → ℂ)
    (hf : AnalyticAt ℂ f a)
    (h_zero : ∀ n, (ftaylorSeries ℂ f a) n = 0) :
    ∀ᶠ z in 𝓝 a, f z = 0 := by
  rcases hf with ⟨p, hp⟩
  rcases hp with ⟨r, hp_ball⟩
  have h_p_diag : ∀ n y, p n (fun _ => y) = 0 := by
    intro n y
    have h_sum := hp_ball.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => y)
    have hz := h_zero n
    have h_iter : iteratedFDeriv ℂ n f a = 0 := hz
    rw [h_iter] at h_sum
    have h_eval_zero :
        (0 : ContinuousMultilinearMap ℂ (fun _ : Fin n => (ι → ℂ)) ℂ) (fun _ => y) = 0 := rfl
    rw [h_eval_zero] at h_sum
    have h_sum_const : (∑ σ : Equiv.Perm (Fin n), p n (fun _ : Fin n => y)) =
        (Fintype.card (Equiv.Perm (Fin n))) • p n (fun _ => y) := by
      exact Finset.sum_const _
    rw [h_sum_const] at h_sum
    have h_card : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [h_card] at h_sum
    have h_symm_eq : (n.factorial) • p n (fun _ => y) = 0 := h_sum.symm
    have h_fact : n.factorial ≠ 0 := n.factorial_ne_zero
    cases smul_eq_zero.mp h_symm_eq with
    | inl h => contradiction
    | inr h => exact h
  filter_upwards [hp_ball.eventually_hasSum_sub] with z hz
  have h_zero_seq : (fun n : ℕ => p n (fun _ : Fin n => z - a)) = (fun _ : ℕ => 0) := by
    ext n
    exact h_p_diag n (z - a)
  rw [h_zero_seq] at hz
  have h_zero_sum : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
  exact hz.unique h_zero_sum

lemma analytic_nhds_eq_of_real_eq_N {ι : Type*} [Fintype ι] (f g : (ι → ℂ) → ℂ)
    (a : ι → ℝ) (ofRealN : (ι → ℝ) →L[ℝ] (ι → ℂ))
    (h_ofReal : ∀ x : ι → ℝ, ofRealN x = (fun i => (x i : ℂ)))
    (hf : AnalyticAt ℂ f (ofRealN a)) (hg : AnalyticAt ℂ g (ofRealN a))
    (h_real : ∀ᶠ t : ι → ℝ in 𝓝 a, f (ofRealN t) = g (ofRealN t)) :
    ∀ᶠ z : ι → ℂ in 𝓝 (ofRealN a), f z = g z := by
  have hfg : AnalyticAt ℂ (f - g) (ofRealN a) := hf.sub hg
  have hp_zero : ∀ n, (ftaylorSeries ℂ (f - g) (ofRealN a)) n = 0 := by
    intro n
    have h_symm := ftaylorSeries_isSymmetric (n := n) (f - g) (ofRealN a) hfg
    have h_real_zero : ∀ᶠ t : ι → ℝ in 𝓝 0, (f - g) (ofRealN a + ofRealN t) = 0 := by
      have h_cont : Continuous (fun t : ι → ℝ => a + t) := continuous_const.add continuous_id
      have h_tendsto := h_cont.tendsto 0
      have h_zero : a + 0 = a := add_zero a
      rw [h_zero] at h_tendsto
      have h_ev := h_tendsto.eventually h_real
      refine h_ev.mono ?_
      intro t ht
      have h_lin : ofRealN (a + t) = ofRealN a + ofRealN t := ofRealN.map_add a t
      rw [← h_lin]
      exact sub_eq_zero.mpr ht
    have h_diag :=
      ftaylorSeries_diag_zero (n := n) (f - g) (ofRealN a) hfg ofRealN h_ofReal h_real_zero
    exact complex_multilinear_zero_of_diagonal_real_zero_N
      ((ftaylorSeries ℂ (f - g) (ofRealN a)) n) h_symm ofRealN h_ofReal h_diag
  have h_zero_nhds := eq_zero_of_ftaylorSeries_zero (f - g) (ofRealN a) hfg hp_zero
  filter_upwards [h_zero_nhds] with z hz
  exact sub_eq_zero.mp hz

lemma analytic_eq_of_real_eq_R_N {ι : Type*} [Fintype ι] {U : Set (ι → ℂ)}
    (_hU_open : IsOpen U) (hU_conn : IsConnected U)
    (f g : (ι → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (a : ι → ℝ) (ofRealN : (ι → ℝ) →L[ℝ] (ι → ℂ))
    (h_ofReal : ∀ x : ι → ℝ, ofRealN x = (fun i => (x i : ℂ)))
    (ha : ofRealN a ∈ U)
    (h_real : ∀ᶠ t : ι → ℝ in 𝓝 a, f (ofRealN t) = g (ofRealN t)) :
    Set.EqOn f g U := by
  have h_nhds_eq : ∀ᶠ z : ι → ℂ in 𝓝 (ofRealN a), f z = g z := by
    apply analytic_nhds_eq_of_real_eq_N f g a ofRealN h_ofReal (hf _ ha) (hg _ ha) h_real
  have hfg : AnalyticOnNhd ℂ (f - g) U := hf.sub hg
  have h_nhds_zero : ∀ᶠ z : ι → ℂ in 𝓝 (ofRealN a), (f - g) z = 0 := by
    filter_upwards [h_nhds_eq] with z hz
    simp [hz]
  have h_eq_zero :=
    hfg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn.isPreconnected ha h_nhds_zero
  intro z hz
  have hz_zero := h_eq_zero hz
  exact sub_eq_zero.mp hz_zero

def upperHalfPlane : Set ℂ := {z | 0 < z.im}
def lowerHalfPlane : Set ℂ := {z | z.im < 0}

def slitDomain (I : Set ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ I}

lemma isOpen_slitDomain {I : Set ℝ} (hI : IsOpen I) : IsOpen (slitDomain I) := by
  have h1 : IsOpen {z : ℂ | z.im ≠ 0} := by
    have : {z : ℂ | z.im ≠ 0} = (fun z : ℂ => z.im) ⁻¹' {y : ℝ | y ≠ 0} := rfl
    rw [this]
    exact isOpen_ne.preimage continuous_im
  have h2 : IsOpen {z : ℂ | z.re ∈ I} := hI.preimage continuous_re
  exact IsOpen.union h1 h2

lemma wedgeIntegral_split_y (z w : ℂ) (y_mid : ℝ) (f : ℂ → ℂ)
    (hf_int_w : IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im y_mid ∧
                IntervalIntegrable (fun y => f (w.re + y * I)) volume y_mid w.im)
    (hf_int_z : IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im y_mid ∧
                IntervalIntegrable (fun y => f (z.re + y * I)) volume y_mid w.im) :
    wedgeIntegral z w f + wedgeIntegral w z f =
    (wedgeIntegral z (w.re + y_mid * I) f + wedgeIntegral (w.re + y_mid * I) z f) +
    (wedgeIntegral (z.re + y_mid * I) w f + wedgeIntegral w (z.re + y_mid * I) f) := by
  have h1 := wedgeIntegral_add_wedgeIntegral_eq z w f
  have h2 := wedgeIntegral_add_wedgeIntegral_eq z (w.re + y_mid * I) f
  have h3 := wedgeIntegral_add_wedgeIntegral_eq (z.re + y_mid * I) w f
  simp only [mul_re, mul_im, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    sub_zero, zero_add, mul_zero, add_zero, mul_one] at h1 h2 h3
  rw [h1, h2, h3]
  have hw : (∫ (y : ℝ) in z.im..y_mid, f (↑w.re + ↑y * I)) +
      (∫ (y : ℝ) in y_mid..w.im, f (↑w.re + ↑y * I)) =
      (∫ (y : ℝ) in z.im..w.im, f (↑w.re + ↑y * I)) :=
    intervalIntegral.integral_add_adjacent_intervals hf_int_w.1 hf_int_w.2
  have hz : (∫ (y : ℝ) in z.im..y_mid, f (↑z.re + ↑y * I)) +
      (∫ (y : ℝ) in y_mid..w.im, f (↑z.re + ↑y * I)) =
      (∫ (y : ℝ) in z.im..w.im, f (↑z.re + ↑y * I)) :=
    intervalIntegral.integral_add_adjacent_intervals hf_int_z.1 hf_int_z.2
  generalize H1 : (∫ (x : ℝ) in z.re..w.re, f (↑x + ↑z.im * I)) = A at *
  generalize H2 : (∫ (x : ℝ) in z.re..w.re, f (↑x + ↑w.im * I)) = B at *
  generalize H3 : (∫ (x : ℝ) in z.re..w.re, f (↑x + ↑y_mid * I)) = C at *
  generalize H4 : (∫ (y : ℝ) in z.im..y_mid, f (↑w.re + ↑y * I)) = W1 at *
  generalize H5 : (∫ (y : ℝ) in y_mid..w.im, f (↑w.re + ↑y * I)) = W2 at *
  generalize H6 : (∫ (y : ℝ) in z.im..w.im, f (↑w.re + ↑y * I)) = W at *
  generalize H7 : (∫ (y : ℝ) in z.im..y_mid, f (↑z.re + ↑y * I)) = Z1 at *
  generalize H8 : (∫ (y : ℝ) in y_mid..w.im, f (↑z.re + ↑y * I)) = Z2 at *
  generalize H9 : (∫ (y : ℝ) in z.im..w.im, f (↑z.re + ↑y * I)) = Z at *
  have hw_subst : W = W1 + W2 := hw.symm
  have hz_subst : Z = Z1 + Z2 := hz.symm
  rw [hw_subst, hz_subst]
  ring

lemma wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn (f : ℂ → ℂ) (z w : ℂ)
    (Hc : ContinuousOn f (z.Rectangle w))
    (Hd : DifferentiableOn ℂ f
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im))) :
    wedgeIntegral z w f + wedgeIntegral w z f = 0 := by
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  exact integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w Hc Hd

lemma intervalIntegrable_of_continuousOn_rect (z w : ℂ) (f : ℂ → ℂ) (x : ℝ)
    (hx : x ∈ uIcc z.re w.re) (y1 y2 : ℝ) (hy1 : y1 ∈ uIcc z.im w.im)
    (hy2 : y2 ∈ uIcc z.im w.im) (hf : ContinuousOn f (z.Rectangle w)) :
    IntervalIntegrable (fun y => f (x + y * I)) volume y1 y2 := by
  apply ContinuousOn.intervalIntegrable
  have h_comp : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have h_comp_on := h_comp.continuousOn (s := uIcc y1 y2)
  apply hf.comp h_comp_on
  intro y hy
  rw [Rectangle, mem_reProdIm]
  have h_re : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have h_im : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [h_re, h_im]
  refine ⟨hx, ?_⟩
  exact uIcc_subset_uIcc hy1 hy2 hy

lemma differentiableOn_split_y0 (f : ℂ → ℂ) (x1 x2 y : ℝ)
    (hf_ana_neg : AnalyticOn ℂ f lowerHalfPlane)
    (hf_ana_pos : AnalyticOn ℂ f upperHalfPlane) :
    DifferentiableOn ℂ f (Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0)) := by
  rcases lt_trichotomy y 0 with h | h | h
  · have h_min : min y 0 = y := min_eq_left h.le
    have h_max : max y 0 = 0 := max_eq_right h.le
    have h_sub : Ioo (min y 0) (max y 0) ⊆ Iio 0 := by
      rw [h_min, h_max]; intro t ht; exact ht.2
    have h_sub2 : Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0) ⊆ lowerHalfPlane := by
      intro z hz; rw [mem_reProdIm] at hz; exact h_sub hz.2
    exact hf_ana_neg.differentiableOn.mono h_sub2
  · have h_min : min y 0 = 0 := by rw [h]; exact min_self 0
    have h_max : max y 0 = 0 := by rw [h]; exact max_self 0
    have h_empty : Ioo (min y 0) (max y 0) = ∅ := by rw [h_min, h_max]; simp
    have h_empty2 : Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0) = ∅ := by
      ext z; simp [mem_reProdIm, h_empty]
    rw [h_empty2]; exact differentiableOn_empty
  · have h_min : min y 0 = 0 := min_eq_right h.le
    have h_max : max y 0 = y := max_eq_left h.le
    have h_sub : Ioo (min y 0) (max y 0) ⊆ Ioi 0 := by
      rw [h_min, h_max]; intro t ht; exact ht.1
    have h_sub2 : Ioo x1 x2 ×ℂ Ioo (min y 0) (max y 0) ⊆ upperHalfPlane := by
      intro z hz; rw [mem_reProdIm] at hz; exact h_sub hz.2
    exact hf_ana_pos.differentiableOn.mono h_sub2

theorem isConservativeOn_slitDomain (S : Set ℝ) (_hS : IsOpen S) (f : ℂ → ℂ)
    (hf_cont : ContinuousOn f (slitDomain S))
    (hf_ana_pos : AnalyticOn ℂ f upperHalfPlane)
    (hf_ana_neg : AnalyticOn ℂ f lowerHalfPlane) :
    IsConservativeOn f (slitDomain S) := by
  intro z w hzw
  rw [eq_neg_iff_add_eq_zero]
  have h_cont_rect : ContinuousOn f (z.Rectangle w) := hf_cont.mono hzw
  by_cases h0 : (0:ℝ) ∈ uIcc z.im w.im
  · have hf_int_w : IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im 0 ∧
        IntervalIntegrable (fun y => f (w.re + y * I)) volume 0 w.im := by
      constructor
      · exact intervalIntegrable_of_continuousOn_rect z w f w.re right_mem_uIcc z.im 0
          left_mem_uIcc h0 h_cont_rect
      · exact intervalIntegrable_of_continuousOn_rect z w f w.re right_mem_uIcc 0 w.im
          h0 right_mem_uIcc h_cont_rect
    have hf_int_z : IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im 0 ∧
        IntervalIntegrable (fun y => f (z.re + y * I)) volume 0 w.im := by
      constructor
      · exact intervalIntegrable_of_continuousOn_rect z w f z.re left_mem_uIcc z.im 0
          left_mem_uIcc h0 h_cont_rect
      · exact intervalIntegrable_of_continuousOn_rect z w f z.re left_mem_uIcc 0 w.im
          h0 right_mem_uIcc h_cont_rect
    have h_split := wedgeIntegral_split_y z w 0 f hf_int_w hf_int_z
    rw [h_split]
    have h1 : wedgeIntegral z (w.re + (0:ℝ) * I) f + wedgeIntegral (w.re + (0:ℝ) * I) z f = 0 := by
      apply wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn
      · apply h_cont_rect.mono
        intro v hv
        rw [Rectangle, mem_reProdIm] at hv ⊢
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
          mul_im, I_im, mul_one, add_zero] at hv
        refine ⟨hv.1, ?_⟩
        exact uIcc_subset_uIcc left_mem_uIcc h0 hv.2
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
          mul_im, I_im, mul_one, add_zero]
        exact differentiableOn_split_y0 f (min z.re w.re) (max z.re w.re) z.im hf_ana_neg hf_ana_pos
    have h2 : wedgeIntegral (z.re + (0:ℝ) * I) w f + wedgeIntegral w (z.re + (0:ℝ) * I) f = 0 := by
      apply wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn
      · apply h_cont_rect.mono
        intro v hv
        rw [Rectangle, mem_reProdIm] at hv ⊢
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
          mul_im, I_im, mul_one, add_zero] at hv
        refine ⟨hv.1, ?_⟩
        exact uIcc_subset_uIcc h0 right_mem_uIcc hv.2
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_im, ofReal_im,
          mul_im, I_im, mul_one, add_zero, min_comm 0 w.im, max_comm 0 w.im]
        exact differentiableOn_split_y0 f (min z.re w.re) (max z.re w.re) w.im hf_ana_neg hf_ana_pos
    rw [h1, h2, add_zero]
  · apply wedgeIntegral_add_eq_zero_of_continuousOn_of_differentiableOn f z w h_cont_rect
    rcases lt_trichotomy 0 z.im with h | h | h
    · have hw_im : 0 < w.im := by
        by_contra h_contra
        push Not at h_contra
        have h_in : (0:ℝ) ∈ uIcc z.im w.im := by
          rw [mem_uIcc]
          exact Or.inr ⟨h_contra, h.le⟩
        exact h0 h_in
      have h_sub : Ioo (min z.im w.im) (max z.im w.im) ⊆ Ioi 0 := by
        intro t ht
        exact lt_trans (lt_min h hw_im) ht.1
      have h_sub2 :
          Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) ⊆
            upperHalfPlane := by
        intro v hv; rw [mem_reProdIm] at hv; exact h_sub hv.2
      exact hf_ana_pos.differentiableOn.mono h_sub2
    · rw [← h] at h0
      have h_in : (0:ℝ) ∈ uIcc 0 w.im := left_mem_uIcc
      exact False.elim (h0 h_in)
    · have hw_im : w.im < 0 := by
        by_contra h_contra
        push Not at h_contra
        have h_in : (0:ℝ) ∈ uIcc z.im w.im := by
          rw [mem_uIcc]
          exact Or.inl ⟨h.le, h_contra⟩
        exact h0 h_in
      have h_sub : Ioo (min z.im w.im) (max z.im w.im) ⊆ Iio 0 := by
        intro t ht
        exact lt_trans ht.2 (max_lt h hw_im)
      have h_sub2 :
          Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) ⊆
            lowerHalfPlane := by
        intro v hv; rw [mem_reProdIm] at hv; exact h_sub hv.2
      exact hf_ana_neg.differentiableOn.mono h_sub2

theorem eow_1d_continuous (S : Set ℝ) (hS : IsOpen S) (f : ℂ → ℂ)
    (hf_cont : ContinuousOn f (slitDomain S))
    (hf_ana_pos : AnalyticOn ℂ f upperHalfPlane)
    (hf_ana_neg : AnalyticOn ℂ f lowerHalfPlane) :
    AnalyticOn ℂ f (slitDomain S) := by
  apply DifferentiableOn.analyticOn _ (isOpen_slitDomain hS)
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn (isOpen_slitDomain hS)).mp
  constructor
  · exact isConservativeOn_slitDomain S hS f hf_cont hf_ana_pos hf_ana_neg
  · exact hf_cont

lemma complex_algebra_lemma_aux (Z I_c F W : ℂ) :
    (Z * I_c) * (W * W * F) = (Z * W) * (I_c * W) * F := by
  ring

lemma complex_algebra_lemma (Z I_c F : ℂ) (hZ : Z ≠ 0) :
    (Z * I_c) * ((1 / Z ^ 2) * F) = (I_c / Z) * F := by
  have hz2 : Z ^ 2 = Z * Z := sq Z
  rw [hz2]
  calc
    (Z * I_c) * ((1 / (Z * Z)) * F) = (Z * I_c) * ((Z * Z)⁻¹ * F) := by rw [one_div]
    _ = (Z * I_c) * ((Z⁻¹ * Z⁻¹) * F) := by rw [mul_inv_rev, mul_comm Z⁻¹ Z⁻¹]
    _ = (Z * Z⁻¹) * (I_c * Z⁻¹) * F := by rw [complex_algebra_lemma_aux Z I_c F Z⁻¹]
    _ = 1 * (I_c * Z⁻¹) * F := by rw [mul_inv_cancel₀ hZ]
    _ = (I_c / Z) * F := by rw [one_mul, div_eq_mul_inv]

lemma integrand_eq (f : ℂ × ℂ → ℂ) (x y : ℂ) (R : ℝ) (hR : 0 < R) (θ : ℝ) :
    deriv (circleMap x R) θ • ((1 / (circleMap x R θ - x) ^ 2) * f (circleMap x R θ, y)) =
    (I / (R * exp (θ * I))) * f (x + R * exp (θ * I), y) := by
  rw [deriv_circleMap]
  rw [circleMap_sub_center]
  have h_c0 : circleMap 0 R θ = R * exp (θ * I) := by
    simp [circleMap]
  rw [h_c0]
  have h_cx : circleMap x R θ = x + R * exp (θ * I) := by
    simp [circleMap]
  rw [h_cx]
  change (↑R * exp (↑θ * I) * I) *
    ((1 / (↑R * exp (↑θ * I)) ^ 2) * f (x + ↑R * exp (↑θ * I), y)) = _
  have hZ : (R : ℂ) * exp (θ * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hR.ne') (exp_ne_zero _)
  exact complex_algebra_lemma _ I _ hZ

lemma partial_deriv_eq_intervalIntegral
    (f : ℂ × ℂ → ℂ) (x y : ℂ) (R : ℝ) (hR : 0 < R)
    (h_diff : DifferentiableOn ℂ (fun w => f (w, y)) (Metric.closedBall x R)) :
    deriv (fun w => f (w, y)) x =
      (2 * ↑Real.pi * I)⁻¹ * ∫ θ in (0:ℝ)..(2 * Real.pi),
        (I / (R * exp (θ * I))) * f (x + R * exp (θ * I), y) := by
  have hc := DifferentiableOn.deriv_eq_smul_circleIntegral (E := ℂ)
    (f := fun w => f (w, y)) (c := x) (R := R) hR h_diff
  have hc2 : ∮ z in C(x, R), (1 / (z - x) ^ 2) * f (z, y) =
      (2 * ↑Real.pi * I) * deriv (fun w => f (w, y)) x := hc
  have hint := circleIntegral_def_Icc (fun w => (1 / (w - x) ^ 2) * f (w, y)) x R
  have h_eq_int : (∫ θ in (0:ℝ)..(2 * Real.pi),
        (I / (R * exp (θ * I))) * f (x + R * exp (θ * I), y)) =
      ∫ θ in Icc 0 (2 * Real.pi),
        deriv (circleMap x R) θ • ((1 / (circleMap x R θ - x) ^ 2) * f (circleMap x R θ, y)) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1
    ext θ
    exact (integrand_eq f x y R hR θ).symm
  rw [hint, ← h_eq_int] at hc2
  calc deriv (fun w => f (w, y)) x
    _ = (2 * ↑Real.pi * I)⁻¹ * ((2 * ↑Real.pi * I) * deriv (fun w => f (w, y)) x) := by
      rw [← mul_assoc, inv_mul_cancel₀, one_mul]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) I_ne_zero
    _ = (2 * ↑Real.pi * I)⁻¹ *
        ∫ θ in (0:ℝ)..(2 * Real.pi), (I / (↑R * exp (↑θ * I))) * f (x + ↑R * exp (↑θ * I), y) := by
      rw [← hc2]

lemma cont_aux (R : ℝ) (hR : 0 < R) (p₀ : ℂ × ℂ) (U : Set (ℂ × ℂ)) (f : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f U)
    (h_in_U : ∀ p ∈ Metric.ball p₀ R, ∀ θ : ℝ, (p.1 + R * exp (θ * I), p.2) ∈ U) :
    Continuous (Function.uncurry (fun (p : Metric.ball p₀ R) (θ : ℝ) =>
      (I / (R * exp (θ * I))) * f (p.val.1 + R * exp (θ * I), p.val.2))) := by
  have h_left : Continuous (fun (X : Metric.ball p₀ R × ℝ) => I / (R * exp (X.2 * I))) := by
    have h1 : Continuous (fun (x : ℝ) => I / ((R : ℂ) * exp ((x : ℂ) * I))) := by
      fun_prop (disch := intro x; exact mul_ne_zero (by exact_mod_cast hR.ne') (exp_ne_zero _))
    exact h1.comp continuous_snd
  have h_inner :
      Continuous (fun (X : Metric.ball p₀ R × ℝ) =>
        (X.1.val.1 + R * exp (X.2 * I), X.1.val.2)) :=
    Continuous.prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
        (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))))
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  exact h_left.mul (h_cont.comp_continuous h_inner (fun X => h_in_U X.1.val X.1.property X.2))

lemma continuousAt_partial_deriv_of_continuous_of_analytic
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (f : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f U)
    (h_holo_x : ∀ (y : ℂ), DifferentiableOn ℂ (fun x => f (x, y)) {x | (x, y) ∈ U})
    (p₀ : ℂ × ℂ) (hp₀ : p₀ ∈ U) :
    ContinuousAt (fun p : ℂ × ℂ => deriv (fun x => f (x, p.2)) p.1) p₀ := by
  rcases Metric.isOpen_iff.mp hU p₀ hp₀ with ⟨ε, hε, h_ball⟩
  have hR : 0 < ε / 2 := half_pos hε
  set R := ε / 2
  have hR_le : ε / 2 ≤ ε := by linarith
  have h_subset : Metric.ball p₀ (2 * R) ⊆ U := by
    have h2R : 2 * R = ε := mul_div_cancel₀ ε two_ne_zero
    rw [h2R]
    exact h_ball
  have h_in_U : ∀ p ∈ Metric.ball p₀ R, ∀ θ : ℝ, (p.1 + R * exp (θ * I), p.2) ∈ U := by
    intro p hp θ
    apply h_subset
    rw [Metric.mem_ball] at hp ⊢
    have hp1 : dist p.1 p₀.1 ≤ dist p p₀ := le_max_left _ _
    have hp2 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right _ _
    have h1 : dist p.1 p₀.1 < R := lt_of_le_of_lt hp1 hp
    have h2 : dist p.2 p₀.2 < R := lt_of_le_of_lt hp2 hp
    have h2_lt : dist p.2 p₀.2 < 2 * R := lt_trans h2 (by linarith)
    have hd1 : dist (p.1 + R * exp (θ * I)) p₀.1 ≤
        dist (p.1 + R * exp (θ * I)) p.1 + dist p.1 p₀.1 :=
      dist_triangle _ _ _
    have h_circle : dist (p.1 + R * exp (θ * I)) p.1 = R := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg (le_of_lt hR),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hd1_val : dist (p.1 + R * exp (θ * I)) p₀.1 < 2 * R := by linarith
    exact max_lt hd1_val h2_lt
  let f_int (p : Metric.ball p₀ R) (θ : ℝ) : ℂ :=
    (I / (R * exp (θ * I))) * f (p.val.1 + R * exp (θ * I), p.val.2)
  have h_cont_int : Continuous (Function.uncurry f_int) :=
    cont_aux R hR p₀ U f h_cont h_in_U
  let F_int (p : ℂ × ℂ) : ℂ :=
    ∫ θ in (0:ℝ)..(2 * Real.pi), (I / (R * exp (θ * I))) * f (p.1 + R * exp (θ * I), p.2)
  have h_int_cont : Continuous (fun (p : Metric.ball p₀ R) => F_int p.val) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h_cont_int 0 (2 * Real.pi)
  have h_int_contOn : ContinuousOn F_int (Metric.ball p₀ R) :=
    continuousOn_iff_continuous_domRestrict.mpr h_int_cont
  have hp₀_nhds : Metric.ball p₀ R ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hR
  have h_int_contAt : ContinuousAt F_int p₀ :=
    ContinuousOn.continuousAt h_int_contOn hp₀_nhds
  have h_mul : ContinuousAt (fun p => (2 * ↑Real.pi * I)⁻¹ * F_int p) p₀ :=
    ContinuousAt.mul continuousAt_const h_int_contAt
  apply ContinuousAt.congr h_mul
  rw [Filter.EventuallyEq, eventually_nhds_iff]
  refine ⟨Metric.ball p₀ R, ?_, Metric.isOpen_ball, Metric.mem_ball_self hR⟩
  intro p hp
  have h_diff_p : DifferentiableOn ℂ (fun w => f (w, p.2)) (Metric.closedBall p.1 R) := by
    apply DifferentiableOn.mono (h_holo_x p.2)
    intro w hw
    simp only [mem_ofPred_eq]
    have hw_dist : dist w p.1 ≤ R := Metric.mem_closedBall.mp hw
    have hp_dist : dist p p₀ < R := Metric.mem_ball.mp hp
    have d1 : dist w p₀.1 ≤ dist w p.1 + dist p.1 p₀.1 := dist_triangle w p.1 p₀.1
    have h1 : dist p.1 p₀.1 ≤ dist p p₀ := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have h2 : dist p.2 p₀.2 ≤ dist p p₀ := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have d1_lt : dist w p₀.1 < 2 * R := by
      calc dist w p₀.1 ≤ dist w p.1 + dist p.1 p₀.1 := d1
        _ ≤ R + dist p p₀ := add_le_add hw_dist h1
        _ < R + R := by linarith
        _ = 2 * R := by ring
    have d2_lt : dist p.2 p₀.2 < 2 * R := by
      calc dist p.2 p₀.2 ≤ dist p p₀ := h2
        _ < R := hp_dist
        _ < 2 * R := by linarith
    have h_max : dist (w, p.2) p₀ < ε := by
      rw [Prod.dist_eq]
      have h_eq : 2 * R = ε := by
        change 2 * (ε / 2) = ε
        ring
      rw [← h_eq]
      exact max_lt d1_lt d2_lt
    exact h_ball h_max
  have heq := partial_deriv_eq_intervalIntegral f p.1 p.2 R hR h_diff_p
  exact heq.symm

lemma osgood_2d {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (f : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f U)
    (h_holo_x : ∀ (y : ℂ), DifferentiableOn ℂ (fun x => f (x, y)) {x | (x, y) ∈ U})
    (h_holo_y : ∀ (x : ℂ), DifferentiableOn ℂ (fun y => f (x, y)) {y | (x, y) ∈ U}) :
    DifferentiableOn ℂ f U := by
  intro p hp
  let f₁ : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun x y => (1 : ℂ →L[ℂ] ℂ).smulRight (deriv (fun w => f (w, y)) x)
  let f₂ : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun x y => (1 : ℂ →L[ℂ] ℂ).smulRight (deriv (fun w => f (x, w)) y)
  have df₁ : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun x => f (x, v.2)) (f₁ v.1 v.2) v.1 := by
    apply eventually_nhds_iff.mpr
    refine ⟨U, ?_, hU, hp⟩
    intro v hv
    have h_diff : DifferentiableWithinAt ℂ (fun x => f (x, v.2)) {x | (x, v.2) ∈ U} v.1 :=
      h_holo_x v.2 v.1 hv
    have hU_x : IsOpen {x | (x, v.2) ∈ U} :=
      hU.preimage (Continuous.prodMk continuous_id continuous_const)
    exact (h_diff.differentiableAt (hU_x.mem_nhds hv)).hasDerivAt.hasFDerivAt
  have df₂ : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun y => f (v.1, y)) (f₂ v.1 v.2) v.2 := by
    apply eventually_nhds_iff.mpr
    refine ⟨U, ?_, hU, hp⟩
    intro v hv
    have h_diff : DifferentiableWithinAt ℂ (fun y => f (v.1, y)) {y | (v.1, y) ∈ U} v.2 :=
      h_holo_y v.1 v.2 hv
    have hU_y : IsOpen {y | (v.1, y) ∈ U} :=
      hU.preimage (Continuous.prodMk continuous_const continuous_id)
    exact (h_diff.differentiableAt (hU_y.mem_nhds hv)).hasDerivAt.hasFDerivAt
  have cf₁ : ContinuousAt ↿f₁ p := by
    have hc := continuousAt_partial_deriv_of_continuous_of_analytic hU f h_cont h_holo_x p hp
    have h_smul : Continuous (fun c : ℂ => (1 : ℂ →L[ℂ] ℂ).smulRight c) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
    exact h_smul.continuousAt.comp hc
  have cf₂ : ContinuousAt ↿f₂ p := by
    let f_symm : ℂ × ℂ → ℂ := fun v => f (v.2, v.1)
    have hU_symm : IsOpen (Prod.swap ⁻¹' U) := hU.preimage continuous_swap
    have h_cont_symm : ContinuousOn f_symm (Prod.swap ⁻¹' U) :=
      h_cont.comp continuous_swap.continuousOn (fun _ hx => hx)
    have hc := continuousAt_partial_deriv_of_continuous_of_analytic hU_symm f_symm h_cont_symm
      (fun x => h_holo_y x) p.swap (by simp [hp])
    have hc2 : ContinuousAt (fun v : ℂ × ℂ => deriv (fun w => f (v.1, w)) v.2) p :=
      hc.comp continuous_swap.continuousAt
    have h_smul : Continuous (fun c : ℂ => (1 : ℂ →L[ℂ] ℂ).smulRight c) :=
      (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
    exact h_smul.continuousAt.comp hc2
  have h_strict := hasStrictFDerivAt_uncurry_coprod (f := fun x y => f (x, y)) df₁ df₂ cf₁ cf₂
  exact h_strict.hasFDerivAt.differentiableAt.differentiableWithinAt

lemma continuous_coprod_C :
    Continuous (fun (w : (ℂ →L[ℂ] ℂ) × (ℂ →L[ℂ] ℂ)) => w.1.coprod w.2) := by
  fun_prop

lemma continuous_compRight_C (e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ) :
    Continuous (fun (L : ℂ × ℂ →L[ℂ] ℂ) => L.comp e) := by
  have h : (fun (L : ℂ × ℂ →L[ℂ] ℂ) => L.comp e) =
      fun L => ContinuousLinearMap.compL ℂ (Fin 2 → ℂ) (ℂ × ℂ) ℂ L e := by
    ext L x
    rfl
  rw [h]
  fun_prop

noncomputable def partial_x (f' : ℂ × ℂ → ℂ) : ℂ → ℂ → ℂ →L[ℂ] ℂ :=
  fun x y => (1 : ℂ →L[ℂ] ℂ).smulRight (deriv (fun w => f' (w, y)) x)

noncomputable def partial_y (f' : ℂ × ℂ → ℂ) : ℂ → ℂ → ℂ →L[ℂ] ℂ :=
  fun x y => (1 : ℂ →L[ℂ] ℂ).smulRight (deriv (fun w => f' (x, w)) y)

lemma continuousOn_fderiv_of_differentiableOn_fin2_cf1 {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f' U')
    (h_holo_x : ∀ y, DifferentiableOn ℂ (fun x => f' (x, y)) {x | (x, y) ∈ U'}) :
    ContinuousOn ↿(partial_x f') U' := by
  intro p hp
  have hc := continuousAt_partial_deriv_of_continuous_of_analytic hU' f' h_cont h_holo_x p hp
  have h_smul : Continuous (fun c : ℂ => (1 : ℂ →L[ℂ] ℂ).smulRight c) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
  exact (h_smul.continuousAt.comp hc).continuousWithinAt

lemma continuousOn_fderiv_of_differentiableOn_fin2_cf2 {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f' U')
    (h_holo_y : ∀ x, DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'}) :
    ContinuousOn ↿(partial_y f') U' := by
  intro p hp
  let f_symm : ℂ × ℂ → ℂ := fun v => f' (v.2, v.1)
  have hU_symm : IsOpen (Prod.swap ⁻¹' U') := hU'.preimage continuous_swap
  have h_cont_symm : ContinuousOn f_symm (Prod.swap ⁻¹' U') :=
    h_cont.comp continuous_swap.continuousOn (fun _ hx => hx)
  have hc := continuousAt_partial_deriv_of_continuous_of_analytic hU_symm f_symm h_cont_symm
    (fun x => h_holo_y x) p.swap (by simp [hp])
  have hc2 : ContinuousAt (fun v : ℂ × ℂ => deriv (fun w => f' (v.1, w)) v.2) p :=
    hc.comp continuous_swap.continuousAt
  have h_smul : Continuous (fun c : ℂ => (1 : ℂ →L[ℂ] ℂ).smulRight c) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous
  exact (h_smul.continuousAt.comp hc2).continuousWithinAt

lemma continuousOn_fderiv_of_differentiableOn_fin2_df1 {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (h_holo_x : ∀ y, DifferentiableOn ℂ (fun x => f' (x, y)) {x | (x, y) ∈ U'}) :
    ∀ p ∈ U', HasFDerivAt (fun x => f' (x, p.2)) (partial_x f' p.1 p.2) p.1 := by
  intro p hp
  have hU_x : IsOpen {x | (x, p.2) ∈ U'} :=
    hU'.preimage (Continuous.prodMk continuous_id continuous_const)
  exact ((h_holo_x p.2 p.1 hp).differentiableAt (hU_x.mem_nhds hp)).hasDerivAt.hasFDerivAt

lemma continuousOn_fderiv_of_differentiableOn_fin2_df2 {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (h_holo_y : ∀ x, DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'}) :
    ∀ p ∈ U', HasFDerivAt (fun y => f' (p.1, y)) (partial_y f' p.1 p.2) p.2 := by
  intro p hp
  have hU_y : IsOpen {y | (p.1, y) ∈ U'} :=
    hU'.preimage (Continuous.prodMk continuous_const continuous_id)
  exact ((h_holo_y p.1 p.2 hp).differentiableAt (hU_y.mem_nhds hp)).hasDerivAt.hasFDerivAt

lemma continuousOn_fderiv_of_differentiableOn_fin2_fderiv {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (cf₁ : ContinuousOn ↿(partial_x f') U') (cf₂ : ContinuousOn ↿(partial_y f') U')
    (df₁ : ∀ p ∈ U', HasFDerivAt (fun x => f' (x, p.2)) (partial_x f' p.1 p.2) p.1)
    (df₂ : ∀ p ∈ U', HasFDerivAt (fun y => f' (p.1, y)) (partial_y f' p.1 p.2) p.2) :
    ∀ p ∈ U', fderiv ℂ f' p = (partial_x f' p.1 p.2).coprod (partial_y f' p.1 p.2) := by
  intro p hp
  have h_strict := hasStrictFDerivAt_uncurry_coprod (f := fun x y => f' (x, y))
    (by
      apply eventually_nhds_iff.mpr
      refine ⟨U', ?_, hU', hp⟩
      intro v hv
      exact df₁ v hv)
    (by
      apply eventually_nhds_iff.mpr
      refine ⟨U', ?_, hU', hp⟩
      intro v hv
      exact df₂ v hv)
    ((cf₁ p hp).continuousAt (hU'.mem_nhds hp))
    ((cf₂ p hp).continuousAt (hU'.mem_nhds hp))
  exact h_strict.hasFDerivAt.fderiv

lemma continuousOn_fderiv_of_differentiableOn_fin2_aux {U' : Set (ℂ × ℂ)} (hU' : IsOpen U')
    (f' : ℂ × ℂ → ℂ)
    (h_cont : ContinuousOn f' U')
    (h_holo_x : ∀ y, DifferentiableOn ℂ (fun x => f' (x, y)) {x | (x, y) ∈ U'})
    (h_holo_y : ∀ x, DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'}) :
    ContinuousOn (fderiv ℂ f') U' := by
  have cf₁ : ContinuousOn ↿(partial_x f') U' :=
    continuousOn_fderiv_of_differentiableOn_fin2_cf1 hU' f' h_cont h_holo_x
  have cf₂ : ContinuousOn ↿(partial_y f') U' :=
    continuousOn_fderiv_of_differentiableOn_fin2_cf2 hU' f' h_cont h_holo_y
  have df₁ : ∀ p ∈ U', HasFDerivAt (fun x => f' (x, p.2)) (partial_x f' p.1 p.2) p.1 :=
    continuousOn_fderiv_of_differentiableOn_fin2_df1 hU' f' h_holo_x
  have df₂ : ∀ p ∈ U', HasFDerivAt (fun y => f' (p.1, y)) (partial_y f' p.1 p.2) p.2 :=
    continuousOn_fderiv_of_differentiableOn_fin2_df2 hU' f' h_holo_y
  have h_fderiv' : ∀ p ∈ U', fderiv ℂ f' p = coprod (partial_x f' p.1 p.2) (partial_y f' p.1 p.2) :=
    continuousOn_fderiv_of_differentiableOn_fin2_fderiv hU' f' cf₁ cf₂ df₁ df₂
  have h_prod : ContinuousOn (fun p => (partial_x f' p.1 p.2, partial_y f' p.1 p.2)) U' :=
    ContinuousOn.prodMk cf₁ cf₂
  exact ContinuousOn.congr (continuous_coprod_C.comp_continuousOn h_prod) h_fderiv'

lemma continuousOn_fderiv_of_differentiableOn_fin2 {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    (f : (Fin 2 → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let U' := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  let f' : ℂ × ℂ → ℂ := f ∘ e.symm
  have h_cont : ContinuousOn f' U' :=
    ContinuousOn.comp hf.continuousOn e.symm.continuous.continuousOn (fun _ hx => hx)
  have h_holo_x : ∀ y, DifferentiableOn ℂ (fun x => f' (x, y)) {x | (x, y) ∈ U'} := by
    intro y x hx
    have hg : DifferentiableAt ℂ (fun x' : ℂ => e.symm (x', y)) x :=
      (e.symm : ℂ × ℂ →L[ℂ] Fin 2 → ℂ).differentiableAt.comp x
        (differentiableAt_id.prodMk (differentiableAt_const y))
    exact ((hf.differentiableAt (hU.mem_nhds hx)).comp x hg).differentiableWithinAt
  have h_holo_y : ∀ x, DifferentiableOn ℂ (fun y => f' (x, y)) {y | (x, y) ∈ U'} := by
    intro x y hy
    have hg : DifferentiableAt ℂ (fun y' : ℂ => e.symm (x, y')) y :=
      (e.symm : ℂ × ℂ →L[ℂ] Fin 2 → ℂ).differentiableAt.comp y
        ((differentiableAt_const x).prodMk differentiableAt_id)
    exact ((hf.differentiableAt (hU.mem_nhds hy)).comp y hg).differentiableWithinAt
  have h_cont_fderiv' :=
    continuousOn_fderiv_of_differentiableOn_fin2_aux hU' f' h_cont h_holo_x h_holo_y
  have h_fderiv :
      ∀ p ∈ U, fderiv ℂ f p = (fderiv ℂ f' (e p)).comp (e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ) := by
    intro p hp
    have hp_U' : e p ∈ U' := by simpa [U'] using hp
    have hd_f'_aux : DifferentiableAt ℂ f (e.symm (e p)) := by
      have heq : e.symm (e p) = p := ContinuousLinearEquiv.symm_apply_apply e p
      rw [heq]
      exact hf.differentiableAt (hU.mem_nhds hp)
    have hd_f' : DifferentiableAt ℂ f' (e p) :=
      DifferentiableAt.comp (e p) hd_f'_aux e.symm.differentiableAt
    have h_fderiv_comp := fderiv_comp p hd_f' e.differentiableAt
    have h_eq_f : f = f' ∘ e := by
      ext x
      simp [f']
    rw [h_eq_f]
    rw [e.hasFDerivAt.fderiv] at h_fderiv_comp
    exact h_fderiv_comp
  have h_cont_comp :
      ContinuousOn (fun p => (fderiv ℂ f' (e p)).comp (e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ)) U := by
    let F : (Fin 2 → ℂ) → ℂ × ℂ →L[ℂ] ℂ := fun p => fderiv ℂ f' (e p)
    have hF_cont : ContinuousOn F U :=
      h_cont_fderiv'.comp e.continuous.continuousOn (fun p hp => by simpa [U'] using hp)
    have step1 : ContinuousOn (fun p => (F p).comp (e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ)) U :=
      (continuous_compRight_C e).comp_continuousOn hF_cont
    apply ContinuousOn.congr step1
    intro x hx
    rfl
  exact ContinuousOn.congr h_cont_comp h_fderiv

end Analysis

namespace QFT

variable {n : ℕ}
def IsCone (V : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ V, ∀ c > 0, (fun i => c * x i) ∈ V

def DualCone (V : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { y | ∀ x ∈ V, 0 ≤ ∑ i, x i * y i }

lemma isClosed_DualCone (V : Set (Fin n → ℝ)) : IsClosed (DualCone V) := by
  have h_eq : DualCone V = ⋂ x ∈ V, { y | 0 ≤ ∑ i, x i * y i } := by
    ext y
    simp only [DualCone, mem_ofPred_eq, mem_iInter]
  rw [h_eq]
  apply isClosed_biInter
  intro x _
  change IsClosed ((fun y : Fin n → ℝ => ∑ i, x i * y i) ⁻¹' Set.Ici 0)
  exact isClosed_Ici.preimage (continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_apply i))

lemma convex_DualCone (V : Set (Fin n → ℝ)) : Convex ℝ (DualCone V) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [DualCone, mem_ofPred_eq] at *
  intro x hx
  have h1 := hy₁ x hx
  have h2 := hy₂ x hx
  have h_sum : (∑ i, x i * (a * y₁ i + b * y₂ i)) =
      a * (∑ i, x i * y₁ i) + b * (∑ i, x i * y₂ i) := by
    calc
      _ = ∑ i, (a * (x i * y₁ i) + b * (x i * y₂ i)) := by
        congr 1
        ext i
        ring
      _ = (∑ i, a * (x i * y₁ i)) + (∑ i, b * (x i * y₂ i)) := Finset.sum_add_distrib
      _ = a * (∑ i, x i * y₁ i) + b * (∑ i, x i * y₂ i) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h_target : (a • y₁ + b • y₂) = fun i => a * y₁ i + b * y₂ i := rfl
  rw [h_target]
  rw [h_sum]
  apply add_nonneg
  · exact mul_nonneg ha h1
  · exact mul_nonneg hb h2

lemma isCone_DualCone (V : Set (Fin n → ℝ)) : IsCone (DualCone V) := by
  intro y hy c hc
  simp only [DualCone, mem_ofPred_eq] at *
  intro x hx
  have h1 := hy x hx
  have h_sum : (∑ i, x i * (c * y i)) = c * (∑ i, x i * y i) := by
    calc
      _ = ∑ i, c * (x i * y i) := by
        congr 1
        ext i
        ring
      _ = c * (∑ i, x i * y i) := by rw [← Finset.mul_sum]
  rw [h_sum]
  exact mul_nonneg (le_of_lt hc) h1

def TubeDomain (V : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  { z | (fun i => (z i).im) ∈ V }

lemma isOpen_TubeDomain {V : Set (Fin n → ℝ)} (hV : IsOpen V) :
    IsOpen (TubeDomain V) := by
  have h_eq : TubeDomain V = (fun z : Fin n → ℂ => fun i => (z i).im) ⁻¹' V := by rfl
  rw [h_eq]
  apply IsOpen.preimage
  · apply continuous_pi
    intro i
    exact Complex.continuous_im.comp (continuous_apply i)
  · exact hV

lemma convex_TubeDomain {V : Set (Fin n → ℝ)} (hV : Convex ℝ V) :
    Convex ℝ (TubeDomain V) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [TubeDomain, mem_ofPred_eq] at *
  have h_im : (fun i => ((a • z₁ + b • z₂) i).im) =
      a • (fun i => (z₁ i).im) + b • (fun i => (z₂ i).im) := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply, Complex.add_im]
  rw [h_im]
  exact hV hz₁ hz₂ ha hb hab

def WedgeDomain (V_plus V_minus U : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  TubeDomain V_plus ∪ TubeDomain V_minus ∪
    {z : Fin n → ℂ | (fun i => (z i).re) ∈ U ∧ (fun i => (z i).im) = 0}

def LocalTubeDomain (V U : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℂ) :=
  { z | (fun i => (z i).re) ∈ U ∧ (fun i => (z i).im) ∈ V ∧ ‖(fun i => (z i).im)‖ < r }

def LocalWedgeDomain (V_plus V_minus U : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℂ) :=
  LocalTubeDomain V_plus U r ∪ LocalTubeDomain V_minus U r ∪
    {z : Fin n → ℂ | (fun i => (z i).re) ∈ U ∧ (fun i => (z i).im) = 0}

lemma isOpen_LocalTubeDomain {V U : Set (Fin n → ℝ)} {r : ℝ} (hV : IsOpen V) (hU : IsOpen U) :
    IsOpen (LocalTubeDomain V U r) := by
  have h1 : Continuous (fun z : Fin n → ℂ => fun i => (z i).re) := by
    apply continuous_pi; intro i; exact Complex.continuous_re.comp (continuous_apply i)
  have h2 : Continuous (fun z : Fin n → ℂ => fun i => (z i).im) := by
    apply continuous_pi; intro i; exact Complex.continuous_im.comp (continuous_apply i)
  have h3 : Continuous (fun z : Fin n → ℂ => ‖fun i => (z i).im‖) :=
    continuous_norm.comp h2
  have eq : LocalTubeDomain V U r =
    ((fun z : Fin n → ℂ => fun i => (z i).re) ⁻¹' U) ∩
    ((fun z : Fin n → ℂ => fun i => (z i).im) ⁻¹' V) ∩
    ((fun z : Fin n → ℂ => ‖fun i => (z i).im‖) ⁻¹' (Set.Iio r)) := by
    ext z
    simp [LocalTubeDomain, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    tauto
  rw [eq]
  apply IsOpen.inter
  · apply IsOpen.inter
    · exact hU.preimage h1
    · exact hV.preimage h2
  · exact isOpen_Iio.preimage h3

def EpsteinTubeDomain (V_plus V_minus : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  TubeDomain (convexHull ℝ (V_plus ∪ V_minus))

lemma isOpen_EpsteinTubeDomain {V_plus V_minus : Set (Fin n → ℝ)}
    (hV_plus : IsOpen V_plus) (hV_minus : IsOpen V_minus) :
    IsOpen (EpsteinTubeDomain V_plus V_minus) := by
  apply isOpen_TubeDomain
  apply IsOpen.convexHull
  exact IsOpen.union hV_plus hV_minus

noncomputable def supportFunction (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ :=
  sSup { ∑ i, x i * y i | x ∈ K }

lemma bddAbove_inner_of_isCompact {K : Set (Fin n → ℝ)} (hK : IsCompact K) (y : Fin n → ℝ) :
    BddAbove { ∑ i, x i * y i | x ∈ K } := by
  have h_cont : Continuous (fun x : Fin n → ℝ => ∑ i, x i * y i) := by
    apply continuous_finsetSum Finset.univ
    intro i _
    exact Continuous.mul (continuous_apply i) continuous_const
  have h_comp : IsCompact ((fun x : Fin n → ℝ => ∑ i, x i * y i) '' K) := hK.image h_cont
  have h_bdd : BddAbove ((fun x : Fin n → ℝ => ∑ i, x i * y i) '' K) := h_comp.bddAbove
  have h_eq : ((fun x : Fin n → ℝ => ∑ i, x i * y i) '' K) = { ∑ i, x i * y i | x ∈ K } := by
    ext r
    simp only [mem_image, mem_ofPred_eq]
  rw [← h_eq]
  exact h_bdd

lemma supportFunction_nonpos_of_subset_dualCone
    {V K : Set (Fin n → ℝ)} (hK : K ⊆ DualCone V) (y : Fin n → ℝ) (hy : y ∈ V) :
    supportFunction K (-y) ≤ 0 := by
  unfold supportFunction
  by_cases h_emp : K = ∅
  · simp [h_emp]
  · have h_nonempty : K.Nonempty := nonempty_iff_ne_empty.mpr h_emp
    apply csSup_le
    · rcases h_nonempty with ⟨x, hx⟩
      use (∑ i, x i * (-y) i)
      simp only [mem_ofPred_eq]
      exact ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx_dual := hK hx
      simp only [DualCone, mem_ofPred_eq] at hx_dual
      have h_nonneg := hx_dual y hy
      have h_eq : (∑ i, x i * (-y) i) = - (∑ i, y i * x i) := by
        calc
          (∑ i, x i * (-y) i) = ∑ i, -(x i * y i) := by simp [mul_neg]
          _ = - (∑ i, x i * y i) := by rw [Finset.sum_neg_distrib]
          _ = - (∑ i, y i * x i) := by simp [mul_comm]
      rw [h_eq]
      exact neg_nonpos.mpr h_nonneg

lemma tendsto_integral_boundary
    (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ) → ℂ)
    (g : (Fin n → ℝ) → ℂ)
    (bound : (Fin n → ℝ) → ℝ)
    (h_bound_integrable : Integrable bound volume)
    (h_f_meas : ∀ᶠ y in nhdsWithin 0 V, AEStronglyMeasurable (f y) volume)
    (h_bound : ∀ᶠ y in nhdsWithin 0 V, ∀ᵐ x ∂volume, ‖f y x‖ ≤ bound x)
    (h_tendsto : ∀ᵐ x ∂volume, Tendsto (fun y => f y x) (nhdsWithin 0 V) (nhds (g x))) :
    Tendsto (fun y => ∫ x, f y x) (nhdsWithin 0 V) (nhds (∫ x, g x)) := by
  exact tendsto_integral_filter_of_dominated_convergence bound
    h_f_meas h_bound h_bound_integrable h_tendsto

lemma differentiableOn_integral_of_dominated_measure_1d
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : Set ℂ) (hU : IsOpen U)
    (f : ℂ → α → ℂ)
    (f' : ℂ → α → ℂ →L[ℂ] ℂ)
    (bound : α → ℝ)
    (h_bound_integrable : Integrable bound μ)
    (h_f_meas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ)
    (h_f_int : ∀ z ∈ U, Integrable (f z) μ)
    (h_f'_meas : ∀ z ∈ U, AEStronglyMeasurable (f' z) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖f' z x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, ∀ z ∈ U, HasFDerivAt (fun w => f w x) (f' z x) z) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro z₀ hz₀
  have hs : U ∈ nhds z₀ := hU.mem_nhds hz₀
  have hF_meas : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (f z) μ :=
    eventually_of_mem hs h_f_meas
  have hF_int_z₀ : Integrable (f z₀) μ := h_f_int z₀ hz₀
  have hF'_meas_z₀ : AEStronglyMeasurable (f' z₀) μ := h_f'_meas z₀ hz₀
  have h_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    hF_meas hF_int_z₀ hF'_meas_z₀ h_bound h_bound_integrable h_diff
  exact h_deriv.differentiableAt.differentiableWithinAt

lemma differentiableOn_integral_of_dominated_measure_2d
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : Set (Fin 2 → ℂ)) (hU : IsOpen U)
    (f : (Fin 2 → ℂ) → α → ℂ)
    (f' : (Fin 2 → ℂ) → α → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (bound : α → ℝ)
    (h_bound_integrable : Integrable bound μ)
    (h_f_meas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ)
    (h_f_int : ∀ z ∈ U, Integrable (f z) μ)
    (h_f'_meas : ∀ z ∈ U, AEStronglyMeasurable (f' z) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖f' z x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, ∀ z ∈ U, HasFDerivAt (fun w => f w x) (f' z x) z) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro z₀ hz₀
  have hs : U ∈ nhds z₀ := hU.mem_nhds hz₀
  have hF_meas : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (f z) μ :=
    eventually_of_mem hs h_f_meas
  have hF_int_z₀ : Integrable (f z₀) μ := h_f_int z₀ hz₀
  have hF'_meas_z₀ : AEStronglyMeasurable (f' z₀) μ := h_f'_meas z₀ hz₀
  have h_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    hF_meas hF_int_z₀ hF'_meas_z₀ h_bound h_bound_integrable h_diff
  exact h_deriv.differentiableAt.differentiableWithinAt

lemma differentiableOn_integral_of_dominated
    (U : Set ℂ) (hU : IsOpen U)
    (f : ℂ → (Fin n → ℝ) → ℂ)
    (f' : ℂ → (Fin n → ℝ) → ℂ)
    (bound : (Fin n → ℝ) → ℝ)
    (h_bound_integrable : Integrable bound volume)
    (h_f_meas : ∀ z ∈ U, AEStronglyMeasurable (f z) volume)
    (h_f_int : ∀ z ∈ U, Integrable (f z) volume)
    (h_f'_meas : ∀ z ∈ U, AEStronglyMeasurable (f' z) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ z ∈ U, ‖f' z x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂volume, ∀ z ∈ U, HasDerivAt (fun w => f w x) (f' z x) z) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x) U := by
  intro z₀ hz₀
  have hs : U ∈ nhds z₀ := hU.mem_nhds hz₀
  have hF_meas : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (f z) volume :=
    eventually_of_mem hs h_f_meas
  have hF_int_z₀ : Integrable (f z₀) volume := h_f_int z₀ hz₀
  have hF'_meas_z₀ : AEStronglyMeasurable (f' z₀) volume := h_f'_meas z₀ hz₀
  have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF_meas hF_int_z₀ hF'_meas_z₀ h_bound h_bound_integrable h_diff
  exact h_deriv.2.differentiableAt.differentiableWithinAt

noncomputable def fourierLaplaceTransform
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (φ : 𝓓(Ω, ℂ)) (z : Fin n → ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, (φ x) * Complex.exp (-Complex.I * (∑ i, z i * (x i : ℂ)))

def ForwardCone (n : ℕ) : Set (Fin n → ℝ) :=
  {y | ∃ h : 0 < n, 0 < y ⟨0, h⟩ ∧
    (∑ i : Fin n, if i = ⟨0, h⟩ then (0 : ℝ) else (y i) ^ 2) < (y ⟨0, h⟩) ^ 2}

def slice_fun (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (v : Fin n → ℝ) (w : ℂ) : ℂ :=
  f (fun i => x i + w * (v i : ℂ))

lemma slice_in_T_plus (V_plus : Set (Fin n → ℝ))
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (x : Fin n → ℂ) (hx_real : ∀ i, (x i).im = 0)
    (v : Fin n → ℝ) (hv : v ∈ V_plus) (w : ℂ) (hw : w.im > 0) :
    (fun i => x i + w * (v i : ℂ)) ∈ TubeDomain V_plus := by
  have H : (fun i => (x i + w * (v i : ℂ)).im) = (fun i => w.im * v i) := by
    ext i
    simp [Complex.add_im, Complex.mul_im, hx_real i]
  change (fun i => (x i + w * (v i : ℂ)).im) ∈ V_plus
  rw [H]
  exact hV_plus_cone v hv w.im hw

lemma slice_in_T_minus (V_plus : Set (Fin n → ℝ))
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (x : Fin n → ℂ) (hx_real : ∀ i, (x i).im = 0)
    (v : Fin n → ℝ) (hv : v ∈ V_plus) (w : ℂ) (hw : w.im < 0) :
    (fun i => x i + w * (v i : ℂ)) ∈ TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus) := by
  have H : (fun i => (x i + w * (v i : ℂ)).im) = (fun i => w.im * v i) := by
    ext i
    simp [Complex.add_im, Complex.mul_im, hx_real i]
  change (fun i => (x i + w * (v i : ℂ)).im) ∈ ((fun v : Fin n → ℝ => -v) '' V_plus)
  rw [H]
  have h_pos : -w.im > 0 := neg_pos.mpr hw
  have h_in_V : (fun i => -w.im * v i) ∈ V_plus := hV_plus_cone v hv (-w.im) h_pos
  have H2 : (fun i => w.im * v i) = (fun i => - (-w.im * v i)) := by
    ext i
    ring
  rw [H2]
  exact mem_image_of_mem (fun v => -v) h_in_V

def slice_real_set (U : Set (Fin n → ℝ)) (x : Fin n → ℂ) (v : Fin n → ℝ) : Set ℝ :=
  {w : ℝ | (fun i => (x i).re + w * v i) ∈ U}

lemma isOpen_slice_real_set
    (U : Set (Fin n → ℝ)) (hU_open : IsOpen U) (x : Fin n → ℂ) (v : Fin n → ℝ) :
    IsOpen (slice_real_set U x v) := by
  have h_cont : Continuous (fun w : ℝ => fun i => (x i).re + w * v i) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_id.mul continuous_const)
  exact hU_open.preimage h_cont

lemma slice_in_wedge (V_plus U : Set (Fin n → ℝ))
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (x : Fin n → ℂ) (hx_real : ∀ i, (x i).im = 0)
    (v : Fin n → ℝ) (hv : v ∈ V_plus) (w : ℂ)
    (hw : w ∈ Analysis.slitDomain (slice_real_set U x v)) :
    (fun i => x i + w * (v i : ℂ)) ∈
      WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U := by
  by_cases hw_im0 : w.im = 0
  · right
    dsimp [Analysis.slitDomain] at hw
    have hw_in : w.re ∈ slice_real_set U x v := by
      rcases hw with hw_ne | hw_in
      · exfalso; exact hw_ne hw_im0
      · exact hw_in
    have h_im : (fun i => (x i + w * (v i : ℂ)).im) = 0 := by
      ext i
      simp [Complex.add_im, Complex.mul_im, hx_real i, hw_im0]
    have h_re : (fun i => (x i + w * (v i : ℂ)).re) = (fun i => (x i).re + w.re * v i) := by
      ext i
      simp [Complex.add_re, Complex.mul_re, hw_im0]
    constructor
    · change (fun i => (x i + w * (v i : ℂ)).re) ∈ U
      rw [h_re]
      exact hw_in
    · change (fun i => (x i + w * (v i : ℂ)).im) = 0
      rw [h_im]
  · rcases lt_or_gt_of_ne hw_im0 with hw_neg | hw_pos
    · left; right; exact slice_in_T_minus V_plus hV_plus_cone x hx_real v hv w hw_neg
    · left; left; exact slice_in_T_plus V_plus hV_plus_cone x hx_real v hv w hw_pos

lemma slice_analytic (V_plus U : Set (Fin n → ℝ))
    (_hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℂ) (hx_real : ∀ i, (x i).im = 0) (_hx_U : (fun i => (x i).re) ∈ U)
    (v : Fin n → ℝ) (hv : v ∈ V_plus) :
    AnalyticOn ℂ (slice_fun f x v) (Analysis.slitDomain (slice_real_set U x v)) := by
  let slice_map := fun w : ℂ => (fun i => x i + w * (v i : ℂ))
  have h_slice_diff : Differentiable ℂ slice_map := by
    exact differentiable_pi.mpr (fun i => Differentiable.add
      ((differentiable_const (x i) : Differentiable ℂ (fun w : ℂ => x i)))
      (Differentiable.mul (differentiable_id : Differentiable ℂ (fun w : ℂ => w))
        ((differentiable_const (v i : ℂ) : Differentiable ℂ (fun w : ℂ => (v i : ℂ))))))
  have h_slice_cont : Continuous slice_map := h_slice_diff.continuous
  have hf_cont_slice :
      ContinuousOn (slice_fun f x v) (Analysis.slitDomain (slice_real_set U x v)) := by
    apply ContinuousOn.comp h_cont h_slice_cont.continuousOn
    intro w hw
    exact slice_in_wedge V_plus U hV_plus_cone x hx_real v hv w hw
  have h_isOpen_upper : IsOpen Analysis.upperHalfPlane := isOpen_lt continuous_const continuous_im
  have h_isOpen_lower : IsOpen Analysis.lowerHalfPlane := isOpen_lt continuous_im continuous_const
  have hf_ana_pos : AnalyticOn ℂ (slice_fun f x v) Analysis.upperHalfPlane := by
    have h_diff_on : DifferentiableOn ℂ (slice_fun f x v) Analysis.upperHalfPlane := by
      apply DifferentiableOn.comp h_holo_plus h_slice_diff.differentiableOn
      intro w hw
      exact slice_in_T_plus V_plus hV_plus_cone x hx_real v hv w hw
    exact DifferentiableOn.analyticOn h_diff_on h_isOpen_upper
  have hf_ana_neg : AnalyticOn ℂ (slice_fun f x v) Analysis.lowerHalfPlane := by
    have h_diff_on : DifferentiableOn ℂ (slice_fun f x v) Analysis.lowerHalfPlane := by
      apply DifferentiableOn.comp h_holo_minus h_slice_diff.differentiableOn
      intro w hw
      exact slice_in_T_minus V_plus hV_plus_cone x hx_real v hv w hw
    exact DifferentiableOn.analyticOn h_diff_on h_isOpen_lower
  exact Analysis.eow_1d_continuous (slice_real_set U x v)
    (isOpen_slice_real_set U hU_open x v) _ hf_cont_slice hf_ana_pos hf_ana_neg

lemma slice_analytic_at_zero (V_plus U : Set (Fin n → ℝ))
    (hV_plus_open : IsOpen V_plus)
    (hV_plus_cone : ∀ v ∈ V_plus, ∀ (c : ℝ), c > 0 → (fun i => c * v i) ∈ V_plus)
    (hU_open : IsOpen U)
    (f : (Fin n → ℂ) → ℂ)
    (h_cont : ContinuousOn f (WedgeDomain V_plus ((fun v : Fin n → ℝ => -v) '' V_plus) U))
    (h_holo_plus : DifferentiableOn ℂ f (TubeDomain V_plus))
    (h_holo_minus : DifferentiableOn ℂ f (TubeDomain ((fun v : Fin n → ℝ => -v) '' V_plus)))
    (x : Fin n → ℝ) (hx_U : x ∈ U)
    (v : Fin n → ℝ) (hv : v ∈ V_plus) :
    AnalyticAt ℂ (slice_fun f (fun i => (x i : ℂ)) v) 0 := by
  let x_c : Fin n → ℂ := fun i => (x i : ℂ)
  have hx_real : ∀ i, (x_c i).im = 0 := fun i => by simp [x_c]
  have hx_re_U : (fun i => (x_c i).re) ∈ U := by
    have heq : (fun i => (x_c i).re) = x := by
      ext i
      simp [x_c]
    rw [heq]
    exact hx_U
  have h_ana := slice_analytic V_plus U hV_plus_open hV_plus_cone hU_open f h_cont
    h_holo_plus h_holo_minus x_c hx_real hx_re_U v hv
  have h0_in : (0 : ℂ) ∈ Analysis.slitDomain (slice_real_set U x_c v) := by
    simp only [Analysis.slitDomain, mem_ofPred_eq, Complex.zero_im, ne_eq, not_true_eq_false,
      Complex.zero_re, false_or]
    simp only [slice_real_set, mem_ofPred_eq]
    have heq : (fun i => (x_c i).re + 0 * v i) = (fun i => (x_c i).re) := by
      ext i
      ring
    rw [heq]
    exact hx_re_U
  have h_open : IsOpen (Analysis.slitDomain (slice_real_set U x_c v)) :=
    Analysis.isOpen_slitDomain (isOpen_slice_real_set U hU_open x_c v)
  exact h_ana.analyticAt (h_open.mem_nhds h0_in)

noncomputable def eow_F_disc
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (v : Fin n → ℝ) (r : ℝ) (w : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ • ∮ z in C(0, r), (z - w)⁻¹ • (slice_fun f x v z)

lemma eow_F_disc_eq_slice_fun (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (v : Fin n → ℝ)
    (r : ℝ) (_hr : 0 < r)
    (h_diff : DifferentiableOn ℂ (slice_fun f x v) (Metric.closedBall 0 r))
    (w : ℂ) (hw : norm w < r) :
    eow_F_disc f x v r w = slice_fun f x v w := by
  have hw_ball : w ∈ Metric.ball (0:ℂ) r := by simpa using hw
  rw [eow_F_disc]
  have h_eq := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hw_ball h_diff.continuousOn (by
      intro z hz
      have h_nhds : Metric.closedBall (0:ℂ) r ∈ 𝓝 z :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall
      exact h_diff.differentiableAt h_nhds)
  exact h_eq


end QFT
