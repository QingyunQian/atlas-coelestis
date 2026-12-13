import Coelestis.SolidElectronic.BandFilling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for BS-04 · Band filling

1. **The hypotheses can hold together**: two dispersive spin-degenerate bands
   `ε_n(k) = 2n + k` on `N = 2` cells (`k ∈ {0, 1}`), sorted in `n`, with a gap at `μ = 3/2`
   between band 0 (energies `0, 1`) and band 1 (energies `2, 3`).
2. **Known answer**: for those bands the count below `μ = 3/2` is `4`, computed directly from the
   definition; `ν = 4 / 2 = 2`, one filled band.
3. **`NoStateAt` is weaker than a band gap**: one band `ε(k) = k` on `N = 2` cells with
   `μ = 1/2` has no state at `μ` and `N_e = 2` (even), but `ν = 1` is odd, and the theorem says it
   is not a band insulator (the band is half filled: a metal).
4. **Spin degeneracy is needed**: a Zeeman-split band `ε(k, σ) = σ` on `N = 1` cell with
   `μ = 1/2` is separated by `μ` with one electron per cell.
-/

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic

/-- Two spin-degenerate bands `ε_n(k) = 2n + k` on the grid `k ∈ Fin 2`. -/
def εTwo : Fin 2 → Fin 2 → Fin 2 → ℝ := fun n k _ => 2 * (n : ℝ) + (k : ℝ)

theorem εTwo_spin : ∀ n k, εTwo n k 0 = εTwo n k 1 := fun _ _ => rfl

theorem εTwo_sorted : ∀ k σ, Monotone fun n => εTwo n k σ := by
  intro k σ n n' hle
  have : (n : ℝ) ≤ n' := by exact_mod_cast Fin.le_iff_val_le_val.mp hle
  simp only [εTwo]
  linarith

theorem εTwo_below : ∀ n : Fin 2, n.val + 1 = 1 → ∀ k σ, εTwo n k σ < 3 / 2 := by
  intro n hn k σ
  fin_cases n <;> fin_cases k <;> simp_all [εTwo]
  norm_num

theorem εTwo_above : ∀ n : Fin 2, n.val = 1 → ∀ k σ, 3 / 2 < εTwo n k σ := by
  intro n hn k σ
  fin_cases n <;> fin_cases k <;> simp_all [εTwo] <;> norm_num

/-- Test 1: spin degeneracy, sorting, the gap, `m ≤ b` and `N ≥ 1` hold together. -/
example : (∀ n k, εTwo n k 0 = εTwo n k 1) ∧ (∀ k σ, Monotone fun n => εTwo n k σ) ∧
    (1 ≤ 2) ∧ (∀ n : Fin 2, n.val + 1 = 1 → ∀ k σ, εTwo n k σ < 3 / 2) ∧
    (∀ n : Fin 2, n.val = 1 → ∀ k σ, 3 / 2 < εTwo n k σ) ∧ 0 < Fintype.card (Fin 2) :=
  ⟨εTwo_spin, εTwo_sorted, by norm_num, εTwo_below, εTwo_above, by simp⟩

/-- Test 2: the count below `3/2`, straight from the definition, is `4`. -/
theorem εTwo_count : countBelow εTwo (3 / 2) = 4 := by
  rw [countBelow, Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, εTwo]
  norm_num

/-- Test 2, continued: the theorem agrees (`2 · 1 · 2 = 4`) and gives `ν = 2`. -/
example : countBelow εTwo (3 / 2) = 2 * 1 * Fintype.card (Fin 2) :=
  countBelow_of_sorted_gap εTwo (3 / 2) 1 εTwo_sorted (by norm_num) εTwo_below εTwo_above

example : (2 : ℕ) = 2 * 1 :=
  filling_eq_of_sorted_gap εTwo (3 / 2) 1 2 εTwo_sorted (by norm_num) εTwo_below εTwo_above
    (by simp) (by rw [εTwo_count]; simp)

example : IsBandInsulator εTwo (2 * Fintype.card (Fin 2)) :=
  ⟨3 / 2, fun n σ => by
    fin_cases n
    · exact Or.inl fun k => εTwo_below 0 rfl k σ
    · exact Or.inr fun k => εTwo_above 1 rfl k σ, by rw [εTwo_count]; simp⟩

/-- One spin-degenerate band `ε(k) = k` on two cells. -/
def εHalf : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ k _ => (k : ℝ)

/-- Test 3: no state at `1/2` and an even electron count `2 = 1 · 2`... -/
example : NoStateAt εHalf (1 / 2) ∧ countBelow εHalf (1 / 2) = 1 * Fintype.card (Fin 2) := by
  refine ⟨fun n k σ => ?_, ?_⟩
  · fin_cases k <;> simp [εHalf]
  · rw [countBelow, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, εHalf]
    norm_num

/-- ...yet with `ν = 1` odd this is not a band insulator. -/
example : ¬ IsBandInsulator εHalf (1 * Fintype.card (Fin 2)) :=
  not_isBandInsulator_of_odd εHalf 1 (fun _ _ => rfl) (by simp) odd_one

/-- A Zeeman-split band `ε(k, σ) = σ` on one cell: not spin-degenerate. -/
def εZeeman : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ σ => (σ : ℝ)

/-- Test 4: without spin degeneracy a whole-band gap is possible at `ν = 1`. -/
example : IsBandInsulator εZeeman (1 * Fintype.card (Fin 1)) ∧ ¬ (∀ n k, εZeeman n k 0 = εZeeman n k 1) := by
  refine ⟨⟨1 / 2, fun n σ => ?_, ?_⟩, fun hSpin => ?_⟩
  · fin_cases σ
    · exact Or.inl fun _ => by simp [εZeeman]
    · exact Or.inr fun _ => by simp [εZeeman]; norm_num
  · rw [countBelow, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, εZeeman]
    norm_num
  · have := hSpin 0 0
    simp [εZeeman] at this

end Coelestis.SolidElectronic.Test
