import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ideal gas entropy, adiabats and finite grand canonical ensembles

## ModelAssumptions

The gas is classical, monatomic, nonrelativistic and noninteracting. The physical
particle count is at least one, and the entropy formula extends it to positive real
arguments. Volume, temperature and particle mass are positive. The thermal wavelength
is a symbolic length parameter in units with Planck's and Boltzmann's constants set
to one. The formulas use no numerical values for these constants or dimensional checks.
The corrected entropy uses the Stirling approximation
`log(N!) ≈ N log N − N` in the thermodynamic limit. The algebra below applies exactly
to that entropy formula at each positive argument.

The adiabatic path is quasistatic with constant heat-capacity ratio greater than one.
The Carnot bound assumes the Clausius inequality with positive heat input and ordered
positive reservoir temperatures. The grand ensemble has positive inverse temperature,
fixed real energies and one state for each particle count from zero through a finite cutoff.
-/

noncomputable section
open scoped BigOperators

namespace ChemPaperLib.StatisticalMechanics.IdealGasAndEnsembles

/-- Thermal wavelength in the chosen units. -/
def thermalWavelength (m T : ℝ) : ℝ := 1 / Real.sqrt (2 * Real.pi * m * T)

/-- Monatomic ideal-gas entropy with the Stirling correction for indistinguishability. -/
def sackurTetrode (N V T m : ℝ) : ℝ :=
  N * (Real.log (V / (N * thermalWavelength m T ^ 3)) + 5 / 2)

/-- Entropy without the Gibbs factor for indistinguishable particles. -/
def sackurTetrodeUncorrected (N V T m : ℝ) : ℝ :=
  N * (Real.log (V / thermalWavelength m T ^ 3) + 3 / 2)

/-- Temperature along the ideal-gas adiabat through the reference state. -/
def adiabaticT (γ T0 V0 V : ℝ) : ℝ := T0 * (V0 / V) ^ (γ - 1)

private def boltzmannFactor (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) : ℝ :=
  Real.exp (β * μ * N.val) * Real.exp (-(β * E N))

/-- Partition function with particle counts from zero to `n` inclusive. -/
def grandZ (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ :=
  ∑ N, boltzmannFactor β μ E N

/-- Normalized probability of the state with particle count `N`. -/
def grandW (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) : ℝ :=
  boltzmannFactor β μ E N / grandZ β μ n E

/-- Expected particle count. -/
def grandMeanN (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ :=
  ∑ N, grandW β μ n E N * (N.val : ℝ)

/-- Variance of the particle count as a centered second moment. -/
def grandVarN (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ :=
  ∑ N, grandW β μ n E N * ((N.val : ℝ) - grandMeanN β μ n E) ^ 2

theorem sackurTetrode_extensive (N V T m lam : ℝ) (_hN : 0 < N) (_hV : 0 < V) (_hT : 0 < T)
    (_hm : 0 < m) (hlam : 0 < lam) :
    sackurTetrode (lam * N) (lam * V) T m = lam * sackurTetrode N V T m := by
  unfold sackurTetrode
  rw [mul_assoc lam N (thermalWavelength m T ^ 3), mul_div_mul_left _ _ hlam.ne', mul_assoc]

theorem gibbs_gap (N V T m : ℝ) (_hN : 0 < N) (hV : 0 < V) (hT : 0 < T) (hm : 0 < m) :
    sackurTetrodeUncorrected (2 * N) (2 * V) T m =
      2 * sackurTetrodeUncorrected N V T m + 2 * N * Real.log 2 := by
  have hw : 0 < thermalWavelength m T := by unfold thermalWavelength; positivity
  unfold sackurTetrodeUncorrected
  rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hV (pow_pos hw 3)).ne']
  ring

/-- Doubling volume and particle count gives the equal-gas mixing corollary. -/
theorem mixing_entropy_corrected (N V T m : ℝ) (hN : 0 < N) (hV : 0 < V) (hT : 0 < T)
    (hm : 0 < m) :
    sackurTetrode (2 * N) (2 * V) T m = 2 * sackurTetrode N V T m :=
  sackurTetrode_extensive N V T m 2 hN hV hT hm (by norm_num)

theorem adiabat_pvGamma (γ T0 V0 V nR : ℝ) (_hγ : 1 < γ) (_hT0 : 0 < T0) (hV0 : 0 < V0)
    (hV : 0 < V) :
    (nR / V) * adiabaticT γ T0 V0 V * V ^ γ = (nR / V0) * T0 * V0 ^ γ := by
  rw [adiabaticT, Real.div_rpow hV0.le hV.le, Real.rpow_sub_one hV0.ne', Real.rpow_sub_one hV.ne']
  field_simp [hV.ne', hV0.ne', (Real.rpow_pos_of_pos hV γ).ne']

theorem adiabaticT_strictAnti (γ T0 V0 : ℝ) (hγ : 1 < γ) (hT0 : 0 < T0) (hV0 : 0 < V0) :
    StrictAntiOn (adiabaticT γ T0 V0) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_nonneg hV0.le (le_of_lt hy))
    (div_lt_div_of_pos_left hV0 hx hxy) (sub_pos.mpr hγ)) hT0

theorem carnot_efficiency_le (QH QC TC TH : ℝ) (_hQH : 0 < QH) (_hTC : 0 < TC)
    (_hTC_lt_TH : TC < TH) (hclausius : TC / TH ≤ QC / QH) :
    1 - QC / QH ≤ 1 - TC / TH :=
  sub_le_sub_left hclausius 1

theorem carnot_reversible_eq (QH QC TC TH : ℝ) (h : QC / QH = TC / TH) :
    1 - QC / QH = 1 - TC / TH := by rw [h]

private theorem factor_pos (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    0 < boltzmannFactor β μ E N :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem grandZ_pos (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : 0 < grandZ β μ n E :=
  Finset.sum_pos (fun N _ => factor_pos β μ E N) Finset.univ_nonempty

private theorem grandW_pos (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    0 < grandW β μ n E N :=
  div_pos (factor_pos β μ E N) (grandZ_pos β μ n E)

private theorem grandW_sum (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) :
    ∑ N, grandW β μ n E N = 1 := by
  unfold grandW
  rw [← Finset.sum_div]
  exact div_self (grandZ_pos β μ n E).ne'

private theorem factor_hasDerivAt (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    HasDerivAt (fun u => boltzmannFactor β u E N) (β * boltzmannFactor β μ E N * N.val) μ := by
  apply (((((hasDerivAt_id μ).const_mul β).mul_const (N.val : ℝ)).exp).mul_const
    (Real.exp (-(β * E N)))).congr_deriv
  simp only [boltzmannFactor, id_eq]
  ring

private theorem grandW_hasDerivAt (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    HasDerivAt (fun u => grandW β u n E N)
      (β * grandW β μ n E N * (N.val - grandMeanN β μ n E)) μ := by
  have hZ : HasDerivAt (fun u => grandZ β u n E)
      (β * (grandMeanN β μ n E * grandZ β μ n E)) μ := by
    apply (HasDerivAt.fun_sum (fun i _ => factor_hasDerivAt β μ E i)).congr_deriv
    unfold grandMeanN grandW
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(grandZ_pos β μ n E).ne']
  apply ((factor_hasDerivAt β μ E N).div hZ (grandZ_pos β μ n E).ne').congr_deriv
  unfold grandW
  field_simp [(grandZ_pos β μ n E).ne']

theorem meanN_hasDerivAt (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    HasDerivAt (fun μ => grandMeanN β μ n E) (β * grandVarN β μ n E) μ := by
  have centered : (∑ i, grandW β μ n E i * (i.val - grandMeanN β μ n E)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, grandW_sum, one_mul]
    exact sub_self _
  apply (HasDerivAt.fun_sum (fun i _ => (grandW_hasDerivAt β μ n E i).mul_const
    (i.val : ℝ))).congr_deriv
  calc
    _ = β * grandVarN β μ n E +
        β * ((∑ i, grandW β μ n E i * (i.val - grandMeanN β μ n E)) * grandMeanN β μ n E) := by
      unfold grandVarN
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [centered]; ring

theorem grandVarN_nonneg (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    0 ≤ grandVarN β μ n E :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (grandW_pos β μ n E i).le (sq_nonneg _))

theorem grandVarN_eq_zero_iff (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    grandVarN β μ n E = 0 ↔ n = 0 := by
  constructor
  · intro hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin (n + 1)) _ => mul_nonneg (grandW_pos β μ n E i).le
        (sq_nonneg ((i.val : ℝ) - grandMeanN β μ n E)))).mp hv
    have hcount (i : Fin (n + 1)) : (i.val : ℝ) = grandMeanN β μ n E := by
      have hs := (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left (grandW_pos β μ n E i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have heq := (hcount (Fin.last n)).trans (hcount 0).symm
    simpa using heq
  · rintro rfl
    simp [grandVarN, grandMeanN]

end ChemPaperLib.StatisticalMechanics.IdealGasAndEnsembles
