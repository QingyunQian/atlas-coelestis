import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# NE-14 · Schnakenberg entropy production of a master equation (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/Schnakenberg.lean`, under the same
names. Catalogue id NE-14.

**Proof sketch.** Write `a = pᵢ kᵢⱼ` and `b = pⱼ kⱼᵢ`. Positivity of `p` and microscopic
reversibility give either `a = b = 0`, where the term is `0`, or `a, b > 0`, where
`(a − b) log (a / b) = (a − b)(log a − log b) ≥ 0` because `log` is increasing; it is `0` only
when `a = b`, because `log` is injective on positive numbers. A sum of nonnegative terms is
nonnegative, and it is zero exactly when every term is.
-/

namespace Coelestis.Nonequilibrium

open Finset

noncomputable def entropyProduction {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (p i * k i j - p j * k j i) * Real.log (p i * k i j / (p j * k j i))

/-- One flux pair: nonnegative, and zero exactly when the two fluxes agree. -/
private theorem pair_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a = 0 ↔ b = 0) :
    0 ≤ (a - b) * Real.log (a / b) ∧ ((a - b) * Real.log (a / b) = 0 ↔ a = b) := by
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb0 : b = 0 := hab.mp ha0.symm
    subst hb0
    simp [← ha0]
  have hb0 : 0 < b := hb.lt_of_ne fun h => ha0.ne' (hab.mpr h.symm)
  rw [Real.log_div ha0.ne' hb0.ne']
  refine ⟨?_, ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  · rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [Real.log_le_log ha0 h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log hb0 h])
  · rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact Real.log_injOn_pos ha0 hb0 (by linarith)

private theorem pair {n : ℕ} {k : Fin n → Fin n → ℝ} {p : Fin n → ℝ}
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (hp : ∀ i, 0 < p i)
    (i j : Fin n) :
    0 ≤ (p i * k i j - p j * k j i) * Real.log (p i * k i j / (p j * k j i)) ∧
      ((p i * k i j - p j * k j i) * Real.log (p i * k i j / (p j * k j i)) = 0 ↔
        p i * k i j = p j * k j i) :=
  pair_term (mul_nonneg (hp i).le (hk i j)) (mul_nonneg (hp j).le (hk j i)) (by
    rw [mul_eq_zero, mul_eq_zero]
    simp [(hp i).ne', (hp j).ne', hrev i j])

theorem entropyProduction_nonneg {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (hp : ∀ i, 0 < p i) :
    0 ≤ entropyProduction k p :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => (pair hk hrev hp i j).1)

theorem entropyProduction_eq_zero_iff {n : ℕ} (k : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hrev : ∀ i j, k i j = 0 ↔ k j i = 0) (hp : ∀ i, 0 < p i) :
    entropyProduction k p = 0 ↔ ∀ i j, p i * k i j = p j * k j i := by
  rw [entropyProduction, mul_eq_zero, or_iff_right (by norm_num),
    sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => (pair hk hrev hp i j).1]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [sum_eq_zero_iff_of_nonneg fun j _ => (pair hk hrev hp i j).1]
  simp only [mem_univ, true_implies]
  exact forall_congr' fun j => (pair hk hrev hp i j).2

end Coelestis.Nonequilibrium
