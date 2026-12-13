import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Boltzmann probabilities and Gibbs entropy

## ModelAssumptions

The canonical ensemble has finitely many microstates and at least one microstate.
Each microstate has a fixed real energy, and multiple states may have the same energy.
Temperature is positive, volume is fixed, and units are chosen so that `k_B = 1`
and `β = 1 / T`. The Gibbs inequality compares a probability distribution (which
may vanish on some states) with a strictly positive probability distribution.
-/

noncomputable section

open scoped BigOperators

namespace ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical partition function. -/
def Z (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, Real.exp (-(β * E i))

/-- Canonical probability of a microstate. -/
def boltz (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ := Real.exp (-(β * E i)) / Z β E

/-- Mean energy in the canonical ensemble. -/
def meanE (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, boltz β E i * E i

/-- Mean squared fluctuation about the canonical mean. -/
def varE (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, boltz β E i * (E i - meanE β E) ^ 2

/-- Canonical Gibbs entropy in units of the Boltzmann constant. -/
def entropy (β : ℝ) (E : ι → ℝ) : ℝ := -∑ i, boltz β E i * Real.log (boltz β E i)

/-- Helmholtz free energy. -/
def freeEnergy (β : ℝ) (E : ι → ℝ) : ℝ := -(1 / β) * Real.log (Z β E)

/-- Constant-volume heat capacity in terms of the energy fluctuation. -/
def heatCapacity (β : ℝ) (E : ι → ℝ) : ℝ := β ^ 2 * varE β E

theorem Z_pos (β : ℝ) (E : ι → ℝ) (_hβ : 0 < β) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem boltz_pos (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i : ι) : 0 < boltz β E i :=
  div_pos (Real.exp_pos _) (Z_pos β E hβ)

theorem boltz_sum_one (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : ∑ i, boltz β E i = 1 := by
  simp only [boltz, ← Finset.sum_div]
  exact div_self (Z_pos β E hβ).ne'

theorem boltz_ratio (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i j : ι) :
    boltz β E i / boltz β E j = Real.exp (-(β * (E i - E j))) := by
  rw [boltz, boltz, div_div_div_cancel_right₀ (Z_pos β E hβ).ne', ← Real.exp_sub]
  congr 1
  ring

theorem boltz_ratio_strictAnti (_β : ℝ) (E : ι → ℝ) (i j : ι) (hE : E i < E j) :
    StrictAntiOn (fun β => boltz β E j / boltz β E i) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change boltz y E j / boltz y E i < boltz x E j / boltz x E i
  rw [boltz_ratio y E hy, boltz_ratio x E hx, Real.exp_lt_exp]
  exact neg_lt_neg (mul_lt_mul_of_pos_right hxy (sub_pos.mpr hE))

private theorem gibbs_gap_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q ∧ (p * Real.log (p / q) - p + q = 0 ↔ p = q) := by
  rcases hp.eq_or_lt with heq | hp
  · subst p
    simp [hq.le, hq.ne', hq.ne]
  have hr := div_pos hq hp
  have hgap : p * Real.log (p / q) - p + q = p * ((q / p - 1) - Real.log (q / p)) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    field_simp
    ring
  rw [hgap]
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hr)), ?_⟩
  constructor
  · intro h
    by_contra hne
    have hr1 : q / p ≠ 1 := fun he => hne ((div_eq_one_iff_eq hp.ne').mp he).symm
    exact (mul_pos hp (sub_pos.mpr (Real.log_lt_sub_one_of_pos hr hr1))).ne' h
  · rintro rfl
    simp [hp.ne']

theorem gibbs_inequality {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => (gibbs_gap_pointwise (hp i) (hq i)).1)
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1] using h

theorem gibbs_inequality_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, p i * Real.log (p i / q i) = 0 ↔ p = q) := by
  constructor
  · intro h
    have hsum : ∑ i, (p i * Real.log (p i / q i) - p i + q i) = 0 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, h]
    have heq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (gibbs_gap_pointwise (hp i) (hq i)).1)).mp hsum
    exact funext fun i => (gibbs_gap_pointwise (hp i) (hq i)).2.mp (heq i (Finset.mem_univ i))
  · rintro rfl
    simp [fun i => (hq i).ne']

private theorem cross_entropy (β : ℝ) (E p : ι → ℝ) (hβ : 0 < β) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (boltz β E i) = β * (∑ i, p i * E i) + Real.log (Z β E) := by
  calc
    _ = ∑ i, (β * (p i * E i) + p i * Real.log (Z β E)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [boltz, Real.log_div (Real.exp_pos _).ne' (Z_pos β E hβ).ne', Real.log_exp]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]

theorem entropy_eq_beta_energy_sub_logZ (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    entropy β E = β * meanE β E + Real.log (Z β E) :=
  cross_entropy β E _ hβ (boltz_sum_one β E hβ)

theorem entropy_le_boltz (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hU : ∑ i, p i * E i = meanE β E) :
    -∑ i, p i * Real.log (p i) ≤ entropy β E := by
  have h := gibbs_inequality p _ hp (boltz_pos β E hβ) hp1 (boltz_sum_one β E hβ)
  have hterm (i : ι) : p i * Real.log (p i / boltz β E i) =
      p i * Real.log (p i) - p i * Real.log (boltz β E i) := by
    rcases (hp i).eq_or_lt with hz | hpos
    · simp [← hz]
    · rw [Real.log_div hpos.ne' (boltz_pos β E hβ i).ne', mul_sub]
  simp only [hterm, Finset.sum_sub_distrib] at h
  rw [entropy_eq_beta_energy_sub_logZ β E hβ, ← hU, ← cross_entropy β E p hβ hp1]
  linarith

private theorem varE_eq (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    varE β E = (∑ i, boltz β E i * E i ^ 2) - meanE β E ^ 2 := by
  calc
    _ = ∑ i, (boltz β E i * E i ^ 2 - (boltz β E i * E i) * (2 * meanE β E) +
        boltz β E i * meanE β E ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        boltz_sum_one β E hβ]
      change _ - meanE β E * _ + 1 * _ = _
      ring

private theorem weight_hasDerivAt (β e : ℝ) :
    HasDerivAt (fun x => Real.exp (-(x * e))) (Real.exp (-(β * e)) * (-e)) β := by
  simpa using (((hasDerivAt_id β).mul_const e).neg.exp)

private theorem Z_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun x => Z x E) (-(meanE β E) * Z β E) β := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => weight_hasDerivAt β (E i))).congr_deriv
  rw [meanE, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold boltz
  field_simp [(Z_pos β E hβ).ne']

private theorem boltz_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i : ι) :
    HasDerivAt (fun x => boltz x E i) (boltz β E i * (meanE β E - E i)) β := by
  have hz := (Z_pos β E hβ).ne'
  apply ((weight_hasDerivAt β (E i)).fun_div (Z_hasDerivAt β E hβ) hz).congr_deriv
  unfold boltz
  field_simp
  ring

theorem meanE_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => meanE β E) (-(varE β E)) β := by
  apply (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (boltz_hasDerivAt β E hβ i).mul_const (E i))).congr_deriv
  calc
    _ = ∑ i, ((boltz β E i * E i) * meanE β E - boltz β E i * E i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, varE_eq β E hβ]
      change meanE β E * _ - _ = _
      ring

theorem varE_nonneg (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : 0 ≤ varE β E :=
  Finset.sum_nonneg fun i _ => mul_nonneg (boltz_pos β E hβ i).le (sq_nonneg _)

theorem varE_eq_zero_iff (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    varE β E = 0 ↔ ∀ i j, E i = E j := by
  constructor
  · intro hz
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (boltz_pos β E hβ i).le (sq_nonneg (E i - meanE β E)))).mp hz
    have he (i : ι) : E i = meanE β E := by
      have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (boltz_pos β E hβ i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact fun i j => (he i).trans (he j).symm
  · intro h
    have hm (i : ι) : meanE β E = E i := by
      calc
        _ = ∑ j, boltz β E j * E i := Finset.sum_congr rfl fun j _ => congrArg _ (h j i)
        _ = E i := by rw [← Finset.sum_mul, boltz_sum_one β E hβ, one_mul]
    unfold varE
    exact Finset.sum_eq_zero fun i _ => by simp [hm i]

theorem heatCapacity_nonneg (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : 0 ≤ heatCapacity β E :=
  mul_nonneg (sq_nonneg β) (varE_nonneg β E hβ)

theorem heatCapacity_eq_zero_iff (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    heatCapacity β E = 0 ↔ ∀ i j, E i = E j := by
  simp [heatCapacity, hβ.ne', varE_eq_zero_iff β E hβ]

/-- The first derivative of log Z with respect to inverse temperature. -/
theorem logZ_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => Real.log (Z β E)) (-(meanE β E)) β := by
  apply ((Z_hasDerivAt β E hβ).log (Z_pos β E hβ).ne').congr_deriv
  exact mul_div_cancel_right₀ _ (Z_pos β E hβ).ne'

/-- The derivative of the slope of log Z is the energy variance. -/
theorem logZ_second_deriv (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => -(meanE β E)) (varE β E) β := by
  simpa only [neg_neg] using (meanE_hasDerivAt β E hβ).fun_neg

theorem freeEnergy_eq_energy_sub_entropy (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    freeEnergy β E = meanE β E - entropy β E / β := by
  rw [freeEnergy, entropy_eq_beta_energy_sub_logZ β E hβ]
  field_simp
  ring

theorem heatCapacity_eq_derivT (t : ℝ) (E : ι → ℝ) (ht : 0 < t) :
    HasDerivAt (fun T => meanE (1 / T) E) (heatCapacity (1 / t) E) t := by
  have hinv : HasDerivAt (fun T : ℝ => 1 / T) (-(1 / t) ^ 2) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  apply ((meanE_hasDerivAt (1 / t) E (one_div_pos.mpr ht)).comp t hinv).congr_deriv
  unfold heatCapacity
  ring

end ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
