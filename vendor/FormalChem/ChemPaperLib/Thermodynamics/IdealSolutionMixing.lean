import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Ideal solution mixing

At fixed temperature and pressure, the ideal solution model expresses the Gibbs energy and
entropy of mixing in terms of mole fractions. Two distinct components with positive amounts
give strictly positive entropy of mixing. Raoult's law makes the total vapour pressure a
weighted mean of the pure-component pressures. Excess quantities and non-ideal interactions
lie outside the model.
-/

namespace ChemPaperLib.Thermodynamics.IdealSolutionMixing

noncomputable section

structure ModelAssumptions (n : ℕ) where
  n_pos : 0 < n
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  pStar : Fin n → ℝ
  pStar_pos : ∀ i, 0 < pStar i
  N : Fin n → ℝ
  N_pos : ∀ i, 0 < N i

noncomputable def moleFraction {n : ℕ} (N : Fin n → ℝ) (i : Fin n) : ℝ :=
  N i / ∑ j, N j

noncomputable def gibbsMixing {n : ℕ} (R T : ℝ) (N : Fin n → ℝ) : ℝ :=
  R * T * ∑ i, N i * Real.log (moleFraction N i)

noncomputable def entropyMixing {n : ℕ} (R : ℝ) (N : Fin n → ℝ) : ℝ :=
  -R * ∑ i, N i * Real.log (moleFraction N i)

noncomputable def raoultPressure {n : ℕ} (pStar N : Fin n → ℝ) (i : Fin n) : ℝ :=
  moleFraction N i * pStar i

noncomputable def totalPressure {n : ℕ} (pStar N : Fin n → ℝ) : ℝ :=
  ∑ i, raoultPressure pStar N i

/-- Total amount of substance. -/
noncomputable def totalAmount {n : ℕ} (N : Fin n → ℝ) : ℝ := ∑ i, N i

private theorem amount_sum_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) (i : Fin n) :
    0 < ∑ j, N j :=
  Finset.sum_pos (fun j _ => hN j) ⟨i, Finset.mem_univ i⟩

theorem moleFraction_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) (i : Fin n) :
    0 < moleFraction N i :=
  div_pos (hN i) (amount_sum_pos hN i)

theorem sum_moleFraction_eq_one {n : ℕ} (hn : 0 < n) {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) :
    ∑ i, moleFraction N i = 1 := by
  simp only [moleFraction, ← Finset.sum_div]
  exact div_self (amount_sum_pos hN ⟨0, hn⟩).ne'

theorem moleFraction_le_one {n : ℕ} {N : Fin n → ℝ} (hN0 : ∀ i, 0 ≤ N i)
    (hN : ∃ i, 0 < N i) (i : Fin n) : moleFraction N i ≤ 1 := by
  obtain ⟨j, hj⟩ := hN
  have hle (k : Fin n) : N k ≤ ∑ l, N l :=
    Finset.single_le_sum (fun l _ => hN0 l) (Finset.mem_univ k)
  exact (div_le_one (hj.trans_le (hle j))).2 (hle i)

private theorem other_amount_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {i j : Fin n} (hji : j ≠ i) : 0 < ∑ k ∈ Finset.univ.erase i, N k :=
  Finset.sum_pos (fun k _ => hN k) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩

private theorem moleFraction_lt_one {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {i j : Fin n} (hji : j ≠ i) : moleFraction N i < 1 := by
  apply (div_lt_one (amount_sum_pos hN i)).2
  rw [← Finset.univ.sum_erase_add N (Finset.mem_univ i)]
  exact lt_add_of_pos_left _ (other_amount_pos hN hji)

theorem gibbsMixing_eq_RT_mul_sum_log {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hN : ∀ i, 0 < N i) :
    gibbsMixing R T N =
      R * T * (∑ i, N i * Real.log (N i) - (∑ i, N i) * Real.log (∑ i, N i)) := by
  have hs := (amount_sum_pos hN ⟨0, hn⟩).ne'
  simp only [gibbsMixing, moleFraction, Real.log_div (hN _).ne' hs, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]

private theorem log_term_nonpos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    (hne : ∃ j, 0 < N j) (i : Fin n) : N i * Real.log (moleFraction N i) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (hN i).le <| Real.log_nonpos (moleFraction_pos hN i).le
    (moleFraction_le_one (fun j => (hN j).le) hne i)

theorem gibbsMixing_nonpos {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) : gibbsMixing R T N ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_pos hR hT).le <|
    Finset.sum_nonpos fun i _ => log_term_nonpos hN ⟨⟨0, hn⟩, hN _⟩ i

theorem gibbsMixing_neg_of_two_components {n : ℕ} {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) (h : ∃ i j : Fin n, i ≠ j) :
    gibbsMixing R T N < 0 := by
  obtain ⟨i, j, hij⟩ := h
  apply mul_neg_of_pos_of_neg (mul_pos hR hT)
  apply Finset.sum_neg' (fun k _ => log_term_nonpos hN ⟨i, hN i⟩ k)
  exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hN i)
    (Real.log_neg (moleFraction_pos hN i) (moleFraction_lt_one hN hij.symm))⟩

theorem gibbsMixing_eq_zero_iff {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) :
    gibbsMixing R T N = 0 ↔ Subsingleton (Fin n) := by
  constructor
  · intro hz
    refine ⟨fun i j => ?_⟩
    by_contra hij
    exact (gibbsMixing_neg_of_two_components hR hT hN ⟨i, j, hij⟩).ne hz
  · intro hsub
    have hx (i : Fin n) : moleFraction N i = 1 := by
      rw [← sum_moleFraction_eq_one hn hN]
      exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji => (hji (hsub.elim j i)).elim)).symm
    simp [gibbsMixing, hx]

theorem entropyMixing_eq_neg_gibbs_div_T {n : ℕ} {R T : ℝ} {N : Fin n → ℝ} (hT : T ≠ 0) :
    entropyMixing R N = -(gibbsMixing R T N) / T := by
  apply (eq_div_iff hT).2
  unfold entropyMixing gibbsMixing
  ring

theorem entropyMixing_pos {n : ℕ} {R : ℝ} {N : Fin n → ℝ} (hR : 0 < R)
    (hN : ∀ i, 0 < N i) (h : ∃ i j : Fin n, i ≠ j) : 0 < entropyMixing R N := by
  rw [entropyMixing_eq_neg_gibbs_div_T (T := 1) one_ne_zero, div_one]
  exact neg_pos.mpr (gibbsMixing_neg_of_two_components hR zero_lt_one hN h)

theorem entropyMixing_extensive {n : ℕ} {R : ℝ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {c : ℝ} (hc : 0 < c) : entropyMixing R (fun i => c * N i) = c * entropyMixing R N := by
  have hx (i : Fin n) : moleFraction (fun j => c * N j) i = moleFraction N i := by
    unfold moleFraction
    rw [← Finset.mul_sum]
    apply (div_eq_div_iff (mul_pos hc (amount_sum_pos hN i)).ne' (amount_sum_pos hN i).ne').2
    ring
  simp only [entropyMixing, hx, mul_assoc, ← Finset.mul_sum]
  ring

theorem raoultPressure_pos {n : ℕ} {pStar N : Fin n → ℝ} (hp : ∀ i, 0 < pStar i)
    (hN : ∀ i, 0 < N i) (i : Fin n) : 0 < raoultPressure pStar N i :=
  mul_pos (moleFraction_pos hN i) (hp i)

theorem raoultPressure_lt_pure {n : ℕ} {pStar N : Fin n → ℝ} (hp : ∀ i, 0 < pStar i)
    (hN : ∀ i, 0 < N i) (i : Fin n) (h : ∃ j : Fin n, j ≠ i) :
    raoultPressure pStar N i < pStar i := by
  obtain ⟨j, hji⟩ := h
  exact mul_lt_of_lt_one_left (hp i) (moleFraction_lt_one hN hji)

theorem totalPressure_eq_sum_mul_div {n : ℕ} {pStar N : Fin n → ℝ} :
    totalPressure pStar N = (∑ i, N i * pStar i) / (∑ i, N i) := by
  simp only [totalPressure, raoultPressure, moleFraction, Finset.sum_div, div_mul_eq_mul_div]

theorem totalPressure_between_extremes {n : ℕ} (hn : 0 < n) {pStar N : Fin n → ℝ}
    (hp : ∀ i, 0 < pStar i) (hN : ∀ i, 0 < N i) {m M : ℝ} (hm : ∀ i, m ≤ pStar i)
    (hM : ∀ i, pStar i ≤ M) :
    m ≤ totalPressure pStar N ∧ totalPressure pStar N ≤ M := by
  have havg (v : ℝ) : ∑ i, moleFraction N i * v = v := by
    rw [← Finset.sum_mul, sum_moleFraction_eq_one hn hN, one_mul]
  constructor
  · calc
      m = ∑ i, moleFraction N i * m := (havg m).symm
      _ ≤ totalPressure pStar N := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i) (moleFraction_pos hN i).le
  · calc
      totalPressure pStar N ≤ ∑ i, moleFraction N i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul le_rfl (hM i) (hp i).le (moleFraction_pos hN i).le
      _ = M := havg M

theorem moleFraction_strictMono_in_component {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    (i : Fin n) (h : ∃ j : Fin n, j ≠ i) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    moleFraction (Function.update N i a) i < moleFraction (Function.update N i b) i := by
  obtain ⟨j, hji⟩ := h
  have hs := other_amount_pos hN hji
  simp only [moleFraction, Function.update_self, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  apply (div_lt_div_iff₀ (add_pos ha hs) (add_pos (ha.trans hab) hs)).2
  nlinarith only [mul_lt_mul_of_pos_right hab hs]

theorem modelAssumptions_bridge {n : ℕ} (M : ModelAssumptions n) :
    ∑ i, moleFraction M.N i = 1 ∧ gibbsMixing M.R M.T M.N ≤ 0 ∧
      (∀ i, 0 < raoultPressure M.pStar M.N i) ∧
      totalPressure M.pStar M.N = (∑ i, M.N i * M.pStar i) / totalAmount M.N ∧
      0 < totalAmount M.N :=
  ⟨sum_moleFraction_eq_one M.n_pos M.N_pos, gibbsMixing_nonpos M.n_pos M.R_pos M.T_pos M.N_pos,
    raoultPressure_pos M.pStar_pos M.N_pos, totalPressure_eq_sum_mul_div,
    amount_sum_pos M.N_pos ⟨0, M.n_pos⟩⟩

end
end ChemPaperLib.Thermodynamics.IdealSolutionMixing
