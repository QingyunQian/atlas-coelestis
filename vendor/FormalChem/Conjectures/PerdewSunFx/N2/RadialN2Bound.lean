import Conjectures.PerdewSunFx.Core.SlaterExchange
import Conjectures.PerdewSunFx.N2.Multipoles
import Conjectures.PerdewSunFx.N2.BinaryShell
import Conjectures.PerdewSunFx.N2.BallRadialPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

noncomputable section

private def components (z w : ℂ) : Fin 3 → ℝ :=
  ![2 * (z * conj w).re, 2 * (z * conj w).im, ‖z‖ ^ 2 - ‖w‖ ^ 2]

private def spinDensity (φ : SlaterOrbitals 2) (x : Point3) : Fin 3 → ℝ :=
  components (φ.orbital 0 x) (φ.orbital 1 x)

/-- Division in ℝ gives the zero vector on the vacuum set. -/
def blochVector (φ : SlaterOrbitals 2) (x : Point3) (i : Fin 3) : ℝ :=
  spinDensity φ x i / density φ x

variable (φ : SlaterOrbitals 2)

private theorem components_sq (z w : ℂ) :
    ∑ i, (components z w i) ^ 2 = (‖z‖ ^ 2 + ‖w‖ ^ 2) ^ 2 := by
  simp [components, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem spinDensity_sq (x : Point3) :
    ∑ i, (spinDensity φ x i) ^ 2 = density φ x ^ 2 := by
  simpa [spinDensity, density, Fin.sum_univ_two] using
    components_sq (φ.orbital 0 x) (φ.orbital 1 x)

theorem blochVector_norm_sq (x : Point3) (h : 0 < density φ x) :
    ∑ i, (blochVector φ x i) ^ 2 = 1 := by
  simp only [blochVector, div_pow, ← Finset.sum_div, spinDensity_sq]
  exact div_self (pow_ne_zero _ h.ne')

private theorem weighted_component (x : Point3) (i : Fin 3) :
    density φ x * blochVector φ x i = spinDensity φ x i := by
  by_cases h : density φ x = 0
  · have hi := Finset.single_le_sum (f := fun j => spinDensity φ x j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [spinDensity_sq, h] at hi
    simp [h]
    nlinarith
  · unfold blochVector
    field_simp

private theorem mass_orbital (i : Fin 2) : (∫ x, ‖φ.orbital i x‖ ^ 2) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    using φ.orthonormal i i

theorem density_integral_two : (∫ x, density φ x) = 2 := by
  simp [density, Fin.sum_univ_two, integral_add (φ.square_integrable 0) (φ.square_integrable 1),
    mass_orbital]
  norm_num

private def crossTerm (x : Point3) := φ.orbital 0 x * conj (φ.orbital 1 x)

private theorem cross_integrable : Integrable (crossTerm φ) := by
  have hc := Complex.continuous_conj.comp_aestronglyMeasurable (φ.measurable 1)
  exact ((memLp_two_iff_integrable_sq_norm (φ.measurable 0)).2 (φ.square_integrable 0)).integrable_mul
    ((memLp_two_iff_integrable_sq_norm hc).2 (by simpa using φ.square_integrable 1))

private theorem cross_integral : (∫ x, crossTerm φ x) = 0 := by
  simpa [crossTerm, mul_comm] using φ.orthonormal 1 0

theorem blochVector_balance (i : Fin 3) : (∫ x, density φ x * blochVector φ x i) = 0 := by
  simp_rw [weighted_component]
  fin_cases i
  · change (∫ x, 2 * RCLike.re (crossTerm φ x)) = 0
    rw [integral_const_mul, integral_re (cross_integrable φ), cross_integral]
    simp
  · change (∫ x, 2 * RCLike.im (crossTerm φ x)) = 0
    rw [integral_const_mul, integral_im (cross_integrable φ), cross_integral]
    simp
  · change (∫ x, ‖φ.orbital 0 x‖ ^ 2 - ‖φ.orbital 1 x‖ ^ 2) = 0
    rw [integral_sub (φ.square_integrable 0) (φ.square_integrable 1), mass_orbital, mass_orbital]
    norm_num

private theorem kernel_polynomial (z w v u : ℂ) :
    2 * ‖z * conj v + w * conj u‖ ^ 2 =
    (‖z‖ ^ 2 + ‖w‖ ^ 2) * (‖v‖ ^ 2 + ‖u‖ ^ 2) +
    ∑ i, components z w i * components v u i := by
  simp [components, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem exchangeKernel_eq_bloch (x y : Point3) :
    exchangeKernel φ x y = 1 / 2 * density φ x * density φ y *
      (1 + ∑ i, blochVector φ x i * blochVector φ y i) := by
  have h : 2 * exchangeKernel φ x y = density φ x * density φ y +
      ∑ i, spinDensity φ x i * spinDensity φ y i := by
    simpa [exchangeKernel, density, rdm1, Fin.sum_univ_two, spinDensity] using
      kernel_polynomial (φ.orbital 0 x) (φ.orbital 1 x) (φ.orbital 0 y) (φ.orbital 1 y)
  simp_rw [← weighted_component φ] at h
  have e (i) : density φ x * blochVector φ x i * (density φ y * blochVector φ y i) =
      (density φ x * density φ y) * (blochVector φ x i * blochVector φ y i) := by ring
  simp_rw [e, ← Finset.mul_sum] at h
  linarith only [h]

private def pairTerm (f : Point3 → ℝ) (p : Point3 × Point3) : ℝ :=
  f p.1 * f p.2 * (dist p.1 p.2)⁻¹

def coulombSelf (f : Point3 → ℝ) : ℝ :=
  (1 / 2) * ∫ p, pairTerm f p ∂pairVolume

/-- Absolute finiteness, before taking a real-valued Bochner integral. -/
def FiniteCoulomb (ρ : Point3 → ℝ) : Prop := Integrable (pairTerm ρ) pairVolume

private theorem spin_integrable (i : Fin 3) : Integrable (fun x => spinDensity φ x i) := by
  fin_cases i
  · exact (cross_integrable φ).re.const_mul 2
  · exact (cross_integrable φ).im.const_mul 2
  · exact (φ.square_integrable 0).sub (φ.square_integrable 1)

private theorem abs_spin_le (x : Point3) (i : Fin 3) :
    |spinDensity φ x i| ≤ density φ x := by
  have hi := Finset.single_le_sum (f := fun j => spinDensity φ x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [spinDensity_sq] at hi
  exact (sq_le_sq₀ (abs_nonneg _) (density_nonneg φ x)).mp (by simpa using hi)

private theorem spin_pair_integrable (h : FiniteCoulomb (density φ)) (i : Fin 3) :
    Integrable (pairTerm (fun x => spinDensity φ x i)) pairVolume := by
  have hm := (spin_integrable φ i).aestronglyMeasurable
  apply h.mono' ((hm.comp_fst.mul hm.comp_snd).mul (by fun_prop))
  filter_upwards with p
  change ‖pairTerm (fun x => spinDensity φ x i) p‖ ≤ pairTerm (density φ) p
  simp only [pairTerm, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg dist_nonneg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_spin_le φ _ _) (abs_spin_le φ _ _)
    (abs_nonneg _) (density_nonneg _ _)) (inv_nonneg.mpr dist_nonneg)

private theorem off_diagonal : ∀ᵐ p ∂pairVolume, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).2
  exact Filter.Eventually.of_forall fun x => (volume.ae_ne x).mono fun _ h => Ne.symm h

theorem n2_negExchangeEnergy_bloch_split (h : FiniteCoulomb (density φ)) :
    negExchangeEnergy φ ≠ ⊤ ∧ (negExchangeEnergy φ).toReal =
      (1 / 2) * coulombSelf (density φ) +
        (1 / 2) * ∑ i, coulombSelf (fun x => density φ x * blochVector φ x i) := by
  simp_rw [weighted_component φ]
  let k (p : Point3 × Point3) := exchangeKernel φ p.1 p.2 * (dist p.1 p.2)⁻¹
  have hk (p) : 0 ≤ k p := mul_nonneg (exchangeKernel_nonneg φ _ _) (inv_nonneg.mpr dist_nonneg)
  have ki : Integrable k pairVolume := by
    apply h.mono' ((exchangeKernel_integrable φ).aestronglyMeasurable.mul (by fun_prop))
    filter_upwards with p
    change ‖k p‖ ≤ pairTerm (density φ) p
    rw [Real.norm_eq_abs, abs_of_nonneg (hk p)]
    exact mul_le_mul_of_nonneg_right (exchangeKernel_le_mul_density φ _ _) (inv_nonneg.mpr dist_nonneg)
  have he : negExchangeEnergy φ = ENNReal.ofReal ((1 / 2) * ∫ p, k p ∂pairVolume) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ofReal_integral_eq_lintegral_ofReal ki (Filter.Eventually.of_forall hk)]
    simp only [negExchangeEnergy, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      Nat.ofNat_pos]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [off_diagonal] with p hp
    rw [edist_dist, ← ENNReal.ofReal_inv_of_pos (dist_pos.mpr hp)]
    exact (ENNReal.ofReal_mul (exchangeKernel_nonneg φ _ _)).symm
  have pointwise (p : Point3 × Point3) : k p = (1 / 2) *
      (pairTerm (density φ) p + ∑ i, pairTerm (fun x => spinDensity φ x i) p) := by
    simp only [k, pairTerm, ← weighted_component φ, exchangeKernel_eq_bloch, Fin.sum_univ_succ]
    ring
  rw [he, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg hk))]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  simp_rw [pointwise]
  rw [integral_const_mul, integral_add h (integrable_finsetSum _ fun i _ => spin_pair_integrable φ h i),
    integral_finsetSum _ (fun i _ => spin_pair_integrable φ h i)]
  simp only [coulombSelf, ← Finset.mul_sum]
  ring

end
end PerdewSunFx.N2
