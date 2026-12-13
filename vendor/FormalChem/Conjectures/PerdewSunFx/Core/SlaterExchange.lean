import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Finiteness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx

open MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

noncomputable section

abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- Representatives of a single spin channel of orthonormal spatial orbitals. -/
structure SlaterOrbitals (N : ℕ) where
  orbital : Fin N → Point3 → ℂ
  measurable : ∀ i, AEStronglyMeasurable (orbital i) volume
  square_integrable : ∀ i, Integrable (fun x => ‖orbital i x‖ ^ 2) volume
  orthonormal : ∀ i j, (∫ x, conj (orbital i x) * orbital j x) = if i = j then 1 else 0

variable {N : ℕ} (φ : SlaterOrbitals N)

def density (x : Point3) : ℝ := ∑ i, ‖φ.orbital i x‖ ^ 2

def rdm1 (x y : Point3) : ℂ := ∑ i, φ.orbital i x * conj (φ.orbital i y)

def exchangeKernel (x y : Point3) : ℝ := ‖rdm1 φ x y‖ ^ 2

def negExchangeEnergy : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) *
  ∫⁻ p : Point3 × Point3, ENNReal.ofReal (exchangeKernel φ p.1 p.2) * (edist p.1 p.2)⁻¹
    ∂(volume.prod volume)

def densityFourThirds (ρ : Point3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((ρ x) ^ (4 / 3 : ℝ))

/-- Each spatial orbital occurs once in each spin channel. -/
def unpolarizedDensity (x : Point3) : ℝ := 2 * density φ x

/-- Equal-spin pairs contribute separately in the two identical channels. -/
def unpolarizedNegExchangeEnergy : ℝ≥0∞ := 2 * negExchangeEnergy φ

theorem density_nonneg (x : Point3) : 0 ≤ density φ x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exchangeKernel_nonneg (x y : Point3) : 0 ≤ exchangeKernel φ x y := sq_nonneg _

theorem exchangeKernel_symm (x y : Point3) : exchangeKernel φ x y = exchangeKernel φ y x := by
  have h : conj (rdm1 φ x y) = rdm1 φ y x := by simp [rdm1, mul_comm]
  simp [exchangeKernel, ← h]

theorem exchangeKernel_le_mul_density (x y : Point3) :
    exchangeKernel φ x y ≤ density φ x * density φ y := by
  have h := norm_sum_le Finset.univ (fun i => φ.orbital i x * conj (φ.orbital i y))
  simp only [norm_mul, Complex.norm_conj] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖φ.orbital i x‖) (fun i => ‖φ.orbital i y‖))

/-- Orbital products index a finite Gram representation of the exchange kernel. -/
def transition (t : Fin N × Fin N) (x : Point3) : ℂ :=
  conj (φ.orbital t.1 x) * φ.orbital t.2 x

theorem exchangeKernel_gram (x y : Point3) :
    (exchangeKernel φ x y : ℂ) = ∑ t, conj (transition φ t x) * transition φ t y := by
  rw [exchangeKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, rdm1,
    map_sum, Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, transition, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm, mul_left_comm]

theorem exchangeKernel_quadratic_form {m : ℕ} (x : Fin m → Point3) (c : Fin m → ℂ) :
    (∑ a, ∑ b, conj (c a) * c b * (exchangeKernel φ (x a) (x b) : ℂ)) =
      ((∑ t, ‖∑ a, c a * transition φ t (x a)‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [exchangeKernel_gram, Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem exchangeKernel_psd {m : ℕ} (x : Fin m → Point3) (c : Fin m → ℂ) :
    0 ≤ (∑ a, ∑ b, conj (c a) * c b * (exchangeKernel φ (x a) (x b) : ℂ)).re := by
  rw [exchangeKernel_quadratic_form, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem transition_integrable (t : Fin N × Fin N) : Integrable (transition φ t) := by
  have hi : MemLp (fun x => conj (φ.orbital t.1 x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm ((Complex.continuous_conj.comp_aestronglyMeasurable
      (φ.measurable t.1)))).2 (by simpa using φ.square_integrable t.1)
  exact hi.integrable_mul ((memLp_two_iff_integrable_sq_norm (φ.measurable t.2)).2
    (φ.square_integrable t.2))

private theorem kernel_row_integrable (x : Point3) : Integrable (exchangeKernel φ x) := by
  have h := integrable_finsetSum Finset.univ (fun t _ =>
    (transition_integrable φ t).const_mul (conj (transition φ t x)))
  exact h.norm.congr (Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [← exchangeKernel_gram, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (exchangeKernel_nonneg φ x y)]))

theorem exchangeKernel_sum_rule (x : Point3) : (∫ y, exchangeKernel φ x y) = density φ x := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [exchangeKernel_gram]
  rw [integral_finsetSum _ (fun t _ =>
    (transition_integrable φ t).const_mul (conj (transition φ t x)))]
  simp_rw [integral_const_mul, transition, φ.orthonormal]
  simp [Fintype.sum_prod_type, density, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]

theorem unpolarized_densityFourThirds :
    densityFourThirds (unpolarizedDensity φ) =
      (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) * densityFourThirds (density φ) := by
  unfold densityFourThirds unpolarizedDensity
  simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (density_nonneg φ _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4 / 3), ENNReal.ofReal_ofNat]

theorem unpolarized_polarized_equiv (C : ℝ≥0∞) :
    negExchangeEnergy φ ≤ C * densityFourThirds (density φ) ↔
    unpolarizedNegExchangeEnergy φ ≤
      C / (2 : ℝ≥0∞) ^ (1 / 3 : ℝ) * densityFourThirds (unpolarizedDensity φ) := by
  have h : (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) = (2 : ℝ≥0∞) ^ (1 / 3 : ℝ) * 2 := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ENNReal.rpow_one]
  rw [unpolarized_densityFourThirds, h, unpolarizedNegExchangeEnergy]
  set d := densityFourThirds (density φ)
  set q := (2 : ℝ≥0∞) ^ (1 / 3 : ℝ)
  rw [show C / q * (q * 2 * d) = 2 * (C * d) from calc
    _ = (C / q * q) * 2 * d := by ac_rfl
    _ = _ := by rw [ENNReal.div_mul_cancel (by positivity : q ≠ 0) (by finiteness : q ≠ ⊤)]; ac_rfl]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).symm

abbrev pairVolume : Measure (Point3 × Point3) := volume.prod volume

private theorem conj_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ := by
  apply hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).le

theorem exchangeKernel_integrable :
    Integrable (fun p : Point3 × Point3 => exchangeKernel φ p.1 p.2) pairVolume := by
  have h := integrable_finsetSum Finset.univ (fun t _ =>
    (conj_integrable (transition_integrable φ t)).mul_prod (transition_integrable φ t))
  exact h.norm.congr (Filter.Eventually.of_forall (fun p => by
    dsimp only
    rw [← exchangeKernel_gram, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (exchangeKernel_nonneg φ _ _)]))

open scoped InnerProductSpace

/-- Fourier convention with angular frequency k. -/
def planeWave (k x : Point3) : ℂ := Complex.exp ((⟪k, x⟫_ℝ : ℂ) * Complex.I)

private theorem wave_difference (k x y : Point3) :
    (planeWave k x * conj (planeWave k y)).re = Real.cos ⟪k, x - y⟫_ℝ := by
  simp only [planeWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub,
    Complex.exp_ofReal_mul_I_re, inner_sub_right]

/-- Fourier positivity with an explicit sum of orbital transition intensities. -/
theorem exchangeKernel_fourier (k : Point3) :
    (∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 * Real.cos ⟪k, p.1 - p.2⟫_ℝ
      ∂pairVolume) =
    ∑ t, ‖∫ x, conj (transition φ t x) * planeWave k x‖ ^ 2 := by
  let f (t : Fin N × Fin N) (x : Point3) := conj (transition φ t x) * planeWave k x
  have hf (t) : Integrable (f t) :=
    (conj_integrable (transition_integrable φ t)).mul_bdd (by unfold planeWave; fun_prop)
      (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  let F (t : Fin N × Fin N) (p : Point3 × Point3) := f t p.1 * conj (f t p.2)
  have hF (t) : Integrable (F t) pairVolume := by
    exact Integrable.mul_prod (μ := (volume : Measure Point3)) (ν := (volume : Measure Point3))
      (f := f t) (g := fun x => conj (f t x)) (hf t) (conj_integrable (f := f t) (hf t))
  have hid (p : Point3 × Point3) : (∑ t, F t p).re =
      exchangeKernel φ p.1 p.2 * Real.cos ⟪k, p.1 - p.2⟫_ℝ := by
    rw [← wave_difference, ← Complex.re_ofReal_mul, exchangeKernel_gram, Finset.sum_mul]
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro t _
    simp [F, f, mul_comm, mul_left_comm]
  have factor (t) : (∫ p, F t p ∂pairVolume) = ((‖∫ x, f t x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← integral_conj]
    exact integral_prod_mul (f t) (fun x => conj (f t x))
  calc
    _ = ∫ p, (∑ t, F t p).re ∂pairVolume :=
      integral_congr_ae (.of_forall fun p => (hid p).symm)
    _ = (∫ p, ∑ t, F t p ∂pairVolume).re := integral_re (μ := pairVolume) (f := fun p => ∑ t, F t p)
        (integrable_finsetSum (μ := pairVolume) (f := F) Finset.univ fun t _ => hF t)
    _ = _ := by
      rw [integral_finsetSum (μ := pairVolume) (f := F) Finset.univ fun t _ => hF t]
      simp only [factor, ← Complex.ofReal_sum, Complex.ofReal_re, f]

/-- Finite positive spectral measures include radial positive-definite kernels
when their spectra are rotation invariant. -/
def bochnerKernel (ν : Measure Point3) (p : Point3 × Point3) : ℝ :=
  ∫ k, Real.cos ⟪k, p.1 - p.2⟫_ℝ ∂ν

private theorem cos_bounded (r : ℝ) : ‖Real.cos r‖ ≤ 1 := Real.abs_cos_le_one _

private theorem bochner_joint_integrable (ν : Measure Point3) [IsFiniteMeasure ν] :
    Integrable (fun z : (Point3 × Point3) × Point3 =>
      exchangeKernel φ z.1.1 z.1.2 * Real.cos ⟪z.2, z.1.1 - z.1.2⟫_ℝ) (pairVolume.prod ν) := by
  have h := (exchangeKernel_integrable φ).mul_prod (integrable_const (μ := ν) (1 : ℝ))
  simp only [mul_one] at h
  exact h.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun _ => cos_bounded _)

theorem exchangeKernel_bochner_nonneg (ν : Measure Point3) [IsFiniteMeasure ν] :
    0 ≤ ∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 * bochnerKernel ν p ∂pairVolume := by
  simp_rw [bochnerKernel, ← integral_const_mul]
  rw [integral_integral_swap (bochner_joint_integrable φ ν)]
  simp_rw [exchangeKernel_fourier]
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The positive part of the dual residual, retaining the Coulomb singularity.
The two nonnegative parts encode the signed correction K in extended arithmetic. -/
def dualResidual (μ : Point3 → ℝ) (K : Point3 × Point3 → ℝ) (p : Point3 × Point3) : ℝ≥0∞ :=
  (edist p.1 p.2)⁻¹ + ENNReal.ofReal (K p) -
    (ENNReal.ofReal (μ p.1 + μ p.2) + ENNReal.ofReal (-K p))

theorem dualResidual_off_diagonal (μ : Point3 → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (K : Point3 × Point3 → ℝ) (p : Point3 × Point3) (h : p.1 ≠ p.2) :
    dualResidual μ K p =
      ENNReal.ofReal ((dist p.1 p.2)⁻¹ + K p - (μ p.1 + μ p.2)) := by
  have hu := add_nonneg (hn p.1) (hn p.2)
  have hv : 0 ≤ (dist p.1 p.2)⁻¹ := inv_nonneg.mpr dist_nonneg
  rw [dualResidual, edist_dist, ← ENNReal.ofReal_inv_of_pos (dist_pos.mpr h)]
  by_cases hk : 0 ≤ K p
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hk), add_zero, ← ENNReal.ofReal_add hv hk,
      ← ENNReal.ofReal_sub _ hu]
  · have hk' := le_of_not_ge hk
    rw [ENNReal.ofReal_of_nonpos hk', add_zero, ← ENNReal.ofReal_add hu (neg_nonneg.mpr hk'),
      ← ENNReal.ofReal_sub _ (add_nonneg hu (neg_nonneg.mpr hk'))]
    congr 1
    ring

private theorem marginal (u : Point3 → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ p : Point3 × Point3, ENNReal.ofReal (exchangeKernel φ p.1 p.2) * u p.1 ∂pairVolume) =
    ∫⁻ x, ENNReal.ofReal (density φ x) * u x := by
  have hm := (exchangeKernel_integrable φ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_prod (fun p : Point3 × Point3 => ENNReal.ofReal (exchangeKernel φ p.1 p.2) * u p.1)
    (hm.mul (hu.comp measurable_fst).aemeasurable)]
  apply lintegral_congr
  intro x
  dsimp only
  have hy := (kernel_row_integrable φ x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_mul_const'' (u x) hy,
    ← ofReal_integral_eq_lintegral_ofReal (kernel_row_integrable φ x)
      (Filter.Eventually.of_forall (exchangeKernel_nonneg φ x)), exchangeKernel_sum_rule]

private theorem marginal_snd (u : Point3 → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ p : Point3 × Point3, ENNReal.ofReal (exchangeKernel φ p.1 p.2) * u p.2 ∂pairVolume) =
    ∫⁻ x, ENNReal.ofReal (density φ x) * u x := by
  rw [← marginal φ u hu, ← lintegral_prod_swap (fun p : Point3 × Point3 =>
    ENNReal.ofReal (exchangeKernel φ p.1 p.2) * u p.1)]
  exact lintegral_congr fun p => by simp [exchangeKernel_symm φ p.2 p.1]

/-- General dual reduction for a correction with nonnegative Slater pairing. -/
theorem compensated_exchange_master_bound (μ : Point3 → ℝ) (hm : Measurable μ)
    (hn : ∀ x, 0 ≤ μ x) (K : Point3 × Point3 → ℝ)
    (hi : Integrable (fun p : Point3 × Point3 => exchangeKernel φ p.1 p.2 * K p) pairVolume)
    (hp : 0 ≤ ∫ p : Point3 × Point3, exchangeKernel φ p.1 p.2 * K p ∂pairVolume) :
    negExchangeEnergy φ ≤ (∫⁻ x, ENNReal.ofReal (density φ x * μ x)) +
      (1 / 2 : ℝ≥0∞) * ∫⁻ p : Point3 × Point3,
        ENNReal.ofReal (density φ p.1 * density φ p.2) * dualResidual μ K p ∂pairVolume := by
  let g (p : Point3 × Point3) := ENNReal.ofReal (exchangeKernel φ p.1 p.2)
  let d (p : Point3 × Point3) := ENNReal.ofReal (density φ p.1 * density φ p.2)
  let v (p : Point3 × Point3) := (edist p.1 p.2)⁻¹
  let u (x : Point3) := ENNReal.ofReal (μ x)
  let s (p : Point3 × Point3) := exchangeKernel φ p.1 p.2 * K p
  let P (p : Point3 × Point3) := ENNReal.ofReal (s p)
  let M (p : Point3 × Point3) := ENNReal.ofReal (-s p)
  have hg : AEMeasurable g pairVolume :=
    (exchangeKernel_integrable φ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hu : Measurable u := hm.ennreal_ofReal
  have hP : AEMeasurable P pairVolume := hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hM : AEMeasurable M pairVolume := hi.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have Pfin : (∫⁻ p, P p ∂pairVolume) ≠ ⊤ :=
    ((lintegral_mono fun p => Real.ofReal_le_eNorm (s p)).trans_lt hi.hasFiniteIntegral).ne
  have Mfin : (∫⁻ p, M p ∂pairVolume) ≠ ⊤ :=
    ((lintegral_mono fun p => Real.ofReal_le_eNorm (-s p)).trans_lt hi.neg.hasFiniteIntegral).ne
  have hMP : (∫⁻ p, M p ∂pairVolume) ≤ ∫⁻ p, P p ∂pairVolume := by
    apply (ENNReal.toReal_le_toReal Mfin Pfin).mp
    exact sub_nonneg.mp ((integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi) ▸ hp)
  have pointwise (p) : g p * v p + P p ≤
      g p * u p.1 + g p * u p.2 + d p * dualResidual μ K p + M p := by
    have h : v p + ENNReal.ofReal (K p) ≤ dualResidual μ K p +
        (u p.1 + u p.2 + ENNReal.ofReal (-K p)) := by
      apply tsub_le_iff_right.mp
      simp [dualResidual, v, u, ENNReal.ofReal_add (hn _) (hn _)]
    have hd : g p ≤ d p := ENNReal.ofReal_le_ofReal (exchangeKernel_le_mul_density φ _ _)
    have hp' : P p = g p * ENNReal.ofReal (K p) :=
      ENNReal.ofReal_mul (exchangeKernel_nonneg φ _ _)
    have hm' : M p = g p * ENNReal.ofReal (-K p) := by
      simp [M, s, g, ← mul_neg, ENNReal.ofReal_mul (exchangeKernel_nonneg φ _ _)]
    rw [hp', hm', ← mul_add]
    calc
      _ ≤ _ := mul_le_mul_right h (g p)
      _ = g p * dualResidual μ K p + (g p * u p.1 + g p * u p.2 +
          g p * ENNReal.ofReal (-K p)) := by simp only [mul_add]
      _ ≤ _ := by calc
        _ ≤ d p * dualResidual μ K p + (g p * u p.1 + g p * u p.2 +
            g p * ENNReal.ofReal (-K p)) := add_le_add (mul_le_mul_left hd _) le_rfl
        _ = _ := by ac_rfl
  have hx : AEMeasurable (fun p : Point3 × Point3 => g p * u p.1) pairVolume :=
    hg.mul (hu.comp measurable_fst).aemeasurable
  have hy : AEMeasurable (fun p : Point3 × Point3 => g p * u p.2) pairVolume :=
    hg.mul (hu.comp measurable_snd).aemeasurable
  have hxy : AEMeasurable (fun p : Point3 × Point3 => g p * u p.1 + g p * u p.2) pairVolume :=
    hx.add hy
  have h := lintegral_mono (μ := pairVolume) pointwise
  rw [lintegral_add_right' _ hP, lintegral_add_right' _ hM,
    lintegral_add_left' hxy, lintegral_add_left' hx,
    marginal φ u hu, marginal_snd φ u hu] at h
  have h' := ENNReal.le_of_add_le_add_right Pfin (h.trans (add_le_add le_rfl hMP))
  unfold negExchangeEnergy
  calc
    _ ≤ _ := mul_le_mul_right h' (1 / 2 : ℝ≥0∞)
    _ = _ := by
      dsimp only [d, u]
      simp_rw [ENNReal.ofReal_mul (density_nonneg φ _)]
      rw [← two_mul, mul_add, ← mul_assoc]
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem dual_exchange_master_bound (μ : Point3 → ℝ) (hm : Measurable μ)
    (hn : ∀ x, 0 ≤ μ x) :
    negExchangeEnergy φ ≤ (∫⁻ x, ENNReal.ofReal (density φ x * μ x)) +
      (1 / 2 : ℝ≥0∞) * ∫⁻ p : Point3 × Point3, ENNReal.ofReal (density φ p.1 * density φ p.2) *
        ((edist p.1 p.2)⁻¹ - ENNReal.ofReal (μ p.1 + μ p.2)) ∂pairVolume := by
  simpa [dualResidual] using compensated_exchange_master_bound φ μ hm hn 0
    (by simp) (by simp)

theorem bochner_exchange_master_bound (μ : Point3 → ℝ) (hm : Measurable μ)
    (hn : ∀ x, 0 ≤ μ x) (ν : Measure Point3) [IsFiniteMeasure ν] :
    negExchangeEnergy φ ≤ (∫⁻ x, ENNReal.ofReal (density φ x * μ x)) +
      (1 / 2 : ℝ≥0∞) * ∫⁻ p : Point3 × Point3, ENNReal.ofReal (density φ p.1 * density φ p.2) *
        dualResidual μ (bochnerKernel ν) p ∂pairVolume := by
  apply compensated_exchange_master_bound φ μ hm hn _ _ (exchangeKernel_bochner_nonneg φ ν)
  simpa only [bochnerKernel, integral_const_mul] using
    (bochner_joint_integrable φ ν).integral_prod_left

end
end PerdewSunFx
