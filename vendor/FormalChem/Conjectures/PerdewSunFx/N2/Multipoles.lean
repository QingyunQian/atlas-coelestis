import Conjectures.PerdewSunFx.N2.LogMoments
import Conjectures.PerdewSunFx.N2.MonopoleTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Real MeasureTheory Filter Set
open scoped ENNReal BigOperators

noncomputable section

/-- Index n corresponds to angular degree n+1. The dipole prefactor 1/3
is already included in the external Coulomb coefficient. -/
def logMultipole (n : ℕ) (t u : ℝ) :=
  3/(2*(n:ℝ)+3) * exp (-((n:ℝ)+3/2)* |t-u|)

private theorem logMultipole_le (n : ℕ) (t u : ℝ) :
    |logMultipole n t u| ≤ dipoleLogKernel t u := by
  unfold logMultipole dipoleLogKernel
  rw [abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (show 3/(2*(n:ℝ)+3) ≤ 1 by
    apply (div_le_one (by positivity)).2; linarith [Nat.cast_nonneg (α := ℝ) n]) (exp_pos _).le)
  rw [one_mul, exp_le_exp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (t-u))]

theorem multipole_series_le_dipole {ι : Type*} (degreeIndex : ι → ℕ)
    (v w : ι → ℝ) (t u A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ F : Finset ι, ∑ i ∈ F, v i^2 ≤ A^2)
    (hw : ∀ F : Finset ι, ∑ i ∈ F, w i^2 ≤ B^2) :
    Summable (fun i => logMultipole (degreeIndex i) t u * v i * w i) ∧
    |∑' i, logMultipole (degreeIndex i) t u * v i * w i| ≤ A*B*dipoleLogKernel t u := by
  let z := fun i => logMultipole (degreeIndex i) t u * v i * w i
  have bound (F : Finset ι) : ∑ i ∈ F, ‖z i‖ ≤ A*B*dipoleLogKernel t u := by
    calc
      _ ≤ ∑ i ∈ F, (|v i| * |w i|)*dipoleLogKernel t u := by
        apply Finset.sum_le_sum
        intro i _
        simp only [z,Real.norm_eq_abs,abs_mul]
        calc
          _ = (|v i| * |w i|)* |logMultipole (degreeIndex i) t u| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (logMultipole_le _ _ _) (by positivity)
      _ = (∑ i ∈ F, |v i| * |w i|)*dipoleLogKernel t u := Finset.sum_mul .. |>.symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        have h := Real.sum_mul_le_sqrt_mul_sqrt F (fun i => |v i|) (fun i => |w i|)
        simp only [sq_abs] at h
        exact h.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hA,hv F⟩)
          (Real.sqrt_le_iff.mpr ⟨hB,hw F⟩) (sqrt_nonneg _) hA)
  have hn := summable_of_sum_le (fun i => norm_nonneg (z i)) bound
  exact ⟨hn.of_norm,(norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_of_sum_le bound)⟩

/-- Absolute angular cross-shell contribution in log-radius coordinates. -/
def angularSeriesMajorant {ι : Type*} (k : ι → ℕ) (v : ℝ → ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4*π)^(1/3 : ℝ)/12) * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
    |∑' i, logMultipole (k i) p.1 p.2 * v p.1 i * v p.2 i|

/-- An upper bound for signed angular cross-shell interactions. -/
theorem angular_series_bound {ι : Type*} (k : ι → ℕ) (v : ℝ → ι → ℝ)
    {m j : ℝ → ℝ} (hm : Integrable m) (hj : Integrable j) (hM : (∫ t, ‖m t‖) = 2)
    (hv : ∀ t (F : Finset ι), ∑ i ∈ F, v t i^2 ≤ logForcing m j t ^ 2) :
    angularSeriesMajorant k v ≤ ENNReal.ofReal (angularCoefficient (400/1089)*(∫ t, ‖j t‖)) := by
  apply le_trans _ (mass_two_dipole_bound hm hj hM)
  apply mul_le_mul (le_refl _) _ bot_le bot_le
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  have hpos (t) : 0 ≤ logForcing m j t := by dsimp [logForcing]; positivity
  exact (multipole_series_le_dipole k (v p.1) (v p.2) p.1 p.2 _ _
    (hpos _) (hpos _) (hv _) (hv _)).2

/-- Transfer in the Newton/multipole representation. The shell normalization,
Bessel estimate and radial moments are explicit inputs to this theorem. -/
theorem radial_multipole_transfer {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure ℝ} [SFinite μ] [NullSingletonClass μ]
    {ρ a : ℝ → ℝ} {v : ℝ → E} {C : ℝ} (hC : 27/25 ≤ C) (hOne : OneElectronNewtonBound μ C)
    (hr : ∀ᵐ r ∂μ, 0 < r) (hρ : Integrable ρ μ) (hρ₀ : ∀ r, 0 ≤ ρ r)
    (hm : ∫ r, ρ r ∂μ = 2) (hI : Integrable (fun r => ρ r ^ (4/3 : ℝ)) μ)
    (ha : AEStronglyMeasurable a μ) (haI : ∀ r, a r ∈ Icc 0 1)
    (hv : Integrable v μ) (hv₀ : ∫ r, v r ∂μ = 0) (hvρ : ∀ᵐ r ∂μ, ‖v r‖ ≤ ρ r*a r)
    (hfin : Integrable (fun p : ℝ × ℝ => ρ p.1*ρ p.2/max p.1 p.2) (μ.prod μ))
    (degreeIndex : ι → ℕ) (coeff : ℝ → ι → ℝ) {m j : ℝ → ℝ}
    (hmi : Integrable m) (hji : Integrable j) (hM : (∫ t, ‖m t‖) = 2)
    (hJ : (∫ t, ‖j t‖) = ∫ r, ρ r^(4/3 : ℝ)*(1-a r^2) ∂μ)
    (hBessel : ∀ t (F : Finset ι), ∑ i ∈ F, coeff t i^2 ≤ logForcing m j t ^ 2) :
    angularSeriesMajorant degreeIndex coeff ≠ ⊤ ∧
    (newtonSelf μ ρ + newtonSelf μ v)/2 + (angularSeriesMajorant degreeIndex coeff).toReal ≤
      C*(∫ r, ρ r^(4/3 : ℝ) ∂μ) - (1/1000)*(∫ r, ρ r^(4/3 : ℝ)*(1-a r^2) ∂μ) := by
  have hmono := monopole_one_electron_transfer (by linarith : 0 ≤ C) hOne hr hρ hρ₀ hm hI
    ha haI hv hv₀ hvρ hfin
  have hang := angular_series_bound degreeIndex coeff hmi hji hM hBessel
  refine ⟨(hang.trans_lt ENNReal.ofReal_lt_top).ne,?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hang
  have hpos : 0 ≤ angularCoefficient (400/1089) := by unfold angularCoefficient; positivity
  have hjpos : 0 ≤ ∫ t, ‖j t‖ := integral_nonneg fun _ => norm_nonneg _
  rw [ENNReal.toReal_ofReal (mul_nonneg hpos hjpos), hJ] at hreal
  rw [hJ] at hjpos
  linarith only [hmono, hreal, mul_le_mul_of_nonneg_right (dipole_angular_margin hC).le hjpos]

end
end PerdewSunFx.N2
