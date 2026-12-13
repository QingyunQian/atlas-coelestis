import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# BS-04 · Band filling: a band insulator has an even number of electrons per cell (proof)

Proofs of the statements in `CoelestisStatements/SolidElectronic/BandFilling.lean`, under the
same names. Catalogue id BS-04.

**Proof sketch.** Write the number of spin-orbitals below `μ` as
`Σₙ Σ_σ #{k : ε n k σ < μ}`. A band channel `(n, σ)` that lies wholly below `μ` contributes `N`,
one that lies wholly above contributes `0`; so under band separation the count is
`N · #{filled channels}`. Spin degeneracy pairs the two channels of each band, so the number of
filled channels is `2 · #{filled bands}` and `N_e = 2 m N`. If `N_e = ν N` with `N ≥ 1`, cancel
`N` to get `ν = 2 m`. For sorted bands with a gap above band `m`, monotonicity in the band index
puts bands `0, …, m-1` below the gap and the others above, so exactly `m` bands are filled.
Without any gap hypothesis, spin degeneracy alone makes the count `2 · #{(n, k) : ε n k < μ}`.
-/

namespace Coelestis.SolidElectronic

open Finset

variable {b : ℕ} {BZ : Type*} [Fintype BZ]

/-- Number of spin-orbitals `(n, k, σ)` with energy strictly below `μ`: the electron count of the
non-interacting ground state whose Fermi level lies at `μ`. -/
noncomputable def countBelow (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : ℕ :=
  (univ.filter fun s : Fin b × BZ × Fin 2 => ε s.1 s.2.1 s.2.2 < μ).card

/-- Number of states `(k, σ)` of band `n` with energy strictly below `μ`. -/
noncomputable def bandCount (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b) : ℕ :=
  (univ.filter fun s : BZ × Fin 2 => ε n s.1 s.2 < μ).card

/-- No spin-orbital has energy exactly `μ`. On a finite `k` grid this alone is *not* a band gap. -/
def NoStateAt (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  ∀ n k σ, ε n k σ ≠ μ

/-- `μ` lies in a gap between whole bands: in every band and spin channel, all states lie
strictly below `μ` or all lie strictly above it. -/
def SeparatesBands (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  ∀ n σ, (∀ k, ε n k σ < μ) ∨ (∀ k, μ < ε n k σ)

/-- A band insulator with `Ne` electrons: some `μ` separates whole bands and exactly `Ne`
spin-orbitals lie below it, so the occupied set is a union of whole band channels. -/
def IsBandInsulator (ε : Fin b → BZ → Fin 2 → ℝ) (Ne : ℕ) : Prop :=
  ∃ μ, SeparatesBands ε μ ∧ countBelow ε μ = Ne

/-! ### Counting lemmas -/

private theorem card_filter_eq_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ a, if p a then 1 else 0 := by
  rw [card_filter]

private theorem countBelow_eq_sum_channels (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) :
    countBelow ε μ = ∑ n, ∑ σ, (univ.filter fun k => ε n k σ < μ).card := by
  unfold countBelow
  rw [card_filter_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [card_filter_eq_sum]

private theorem channel_card_of_separates (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (n : Fin b) (σ : Fin 2) (hSep : (∀ k, ε n k σ < μ) ∨ (∀ k, μ < ε n k σ)) :
    (univ.filter fun k => ε n k σ < μ).card =
      if ∀ k, ε n k σ < μ then Fintype.card BZ else 0 := by
  split_ifs with hFill
  · rw [filter_true_of_mem fun k _ => hFill k, card_univ]
  · rcases hSep with hBelow | hAbove
    · exact absurd hBelow hFill
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun k _ => not_lt.mpr (hAbove k).le

/-! ### Main statements -/

/-- **One band holds `2N` electrons.** A band lying wholly below `μ` contributes `2N` occupied
spin-orbitals, `N = |BZ|`. -/
theorem bandCount_of_filled (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b)
    (hFilled : ∀ k σ, ε n k σ < μ) :
    bandCount ε μ n = 2 * Fintype.card BZ := by
  unfold bandCount
  rw [filter_true_of_mem fun s _ => hFilled s.1 s.2, card_univ, Fintype.card_prod,
    Fintype.card_fin, mul_comm]

/-- A band lying wholly above `μ` contributes no occupied spin-orbitals. -/
theorem bandCount_of_empty (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (n : Fin b)
    (hEmpty : ∀ k σ, μ < ε n k σ) :
    bandCount ε μ n = 0 := by
  unfold bandCount
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun s _ => not_lt.mpr (hEmpty s.1 s.2).le

/-- **Spin pairing.** With spin-degenerate energies, the count below any `μ` is twice the number
of orbitals `(n, k)` below `μ`. No gap is assumed. -/
theorem countBelow_eq_two_mul (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) :
    countBelow ε μ = 2 * (univ.filter fun p : Fin b × BZ => ε p.1 p.2 0 < μ).card := by
  unfold countBelow
  rw [card_filter_eq_sum, card_filter_eq_sum, mul_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two, hSpin]
  split_ifs <;> rfl

/-- With spin-degenerate energies, the electron count below any `μ` is even. This is weaker than
an even number of electrons per cell. -/
theorem even_countBelow (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) :
    Even (countBelow ε μ) := by
  rw [countBelow_eq_two_mul ε μ hSpin]
  exact even_two_mul _

omit [Fintype BZ] in
/-- A gap between whole bands contains no state. -/
theorem noStateAt_of_separates (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSep : SeparatesBands ε μ) : NoStateAt ε μ := by
  intro n k σ
  rcases hSep n σ with hBelow | hAbove
  · exact (hBelow k).ne
  · exact (hAbove k).ne'

/-- **Whole-band filling.** If `μ` separates whole bands and energies are spin-degenerate, the
electron count is `2 · (number of filled bands) · N`. -/
theorem countBelow_of_separates (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hSep : SeparatesBands ε μ) :
    countBelow ε μ =
      2 * (univ.filter fun n : Fin b => ∀ k, ε n k 0 < μ).card * Fintype.card BZ := by
  rw [countBelow_eq_sum_channels, card_filter_eq_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Fin.sum_univ_two, channel_card_of_separates ε μ n 0 (hSep n 0),
    channel_card_of_separates ε μ n 1 (hSep n 1)]
  simp only [← hSpin]
  split_ifs <;> omega

/-- **Wilson's band-filling rule.** A spin-degenerate band insulator with `ν` electrons per cell
on `N ≥ 1` cells has `ν` even. -/
theorem filling_even_of_isBandInsulator (ε : Fin b → BZ → Fin 2 → ℝ) (ν : ℕ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hN : 0 < Fintype.card BZ)
    (hIns : IsBandInsulator ε (ν * Fintype.card BZ)) :
    Even ν := by
  obtain ⟨μ, hSep, hCount⟩ := hIns
  rw [countBelow_of_separates ε μ hSpin hSep] at hCount
  exact ⟨_, (Nat.eq_of_mul_eq_mul_right hN hCount).symm.trans (two_mul _)⟩

/-- **Contrapositive.** An odd number `ν` of electrons per cell admits no whole-band gap: such a
spin-degenerate non-interacting system is a metal in band theory. -/
theorem not_isBandInsulator_of_odd (ε : Fin b → BZ → Fin 2 → ℝ) (ν : ℕ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) (hN : 0 < Fintype.card BZ) (hOdd : Odd ν) :
    ¬ IsBandInsulator ε (ν * Fintype.card BZ) := fun hIns =>
  (Nat.not_even_iff_odd.mpr hOdd) (filling_even_of_isBandInsulator ε ν hSpin hN hIns)

/-- **Sorted bands with a gap above band `m`.** If the energies are sorted in the band index at
each `(k, σ)`, the bands with zero-based index `m - 1` lie below `μ` and those with index `m` lie
above it (`max_k ε_{m-1} < μ < min_k ε_m`), then the count below `μ` is `2 m N`. -/
theorem countBelow_of_sorted_gap (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (m : ℕ)
    (hSorted : ∀ k σ, Monotone fun n => ε n k σ) (hm : m ≤ b)
    (hBelow : ∀ n : Fin b, n.val + 1 = m → ∀ k σ, ε n k σ < μ)
    (hAbove : ∀ n : Fin b, n.val = m → ∀ k σ, μ < ε n k σ) :
    countBelow ε μ = 2 * m * Fintype.card BZ := by
  have hChannel : ∀ (n : Fin b) (σ : Fin 2),
      (univ.filter fun k => ε n k σ < μ).card = if n.val < m then Fintype.card BZ else 0 := by
    intro n σ
    split_ifs with hn
    · have hTop : m - 1 < b := by omega
      rw [filter_true_of_mem fun k _ => ?_, card_univ]
      have hle : n ≤ ⟨m - 1, hTop⟩ := Fin.mk_le_mk.mpr (by omega)
      exact (hSorted k σ hle).trans_lt (hBelow ⟨m - 1, hTop⟩ (by simp; omega) k σ)
    · have hGap : m < b := by omega
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _
      have hle : (⟨m, hGap⟩ : Fin b) ≤ n := Fin.mk_le_mk.mpr (by omega)
      exact not_lt.mpr ((hAbove ⟨m, hGap⟩ rfl k σ).trans_le (hSorted k σ hle)).le
  rw [countBelow_eq_sum_channels]
  simp only [hChannel, Fin.sum_univ_two]
  have hTerm : ∀ n : Fin b,
      ((if n.val < m then Fintype.card BZ else 0) + if n.val < m then Fintype.card BZ else 0) =
        2 * Fintype.card BZ * (if n.val < m then 1 else 0) := by
    intro n
    split_ifs <;> omega
  simp only [hTerm]
  rw [← mul_sum, sum_boole, Fin.card_filter_val_lt, min_eq_right hm]
  simp only [Nat.cast_id]
  exact Nat.mul_right_comm _ _ _

/-- With `N ≥ 1` cells, a gap above the `m`-th sorted band forces `ν = 2 m` electrons per cell. -/
theorem filling_eq_of_sorted_gap (ε : Fin b → BZ → Fin 2 → ℝ) (μ : ℝ) (m ν : ℕ)
    (hSorted : ∀ k σ, Monotone fun n => ε n k σ) (hm : m ≤ b)
    (hBelow : ∀ n : Fin b, n.val + 1 = m → ∀ k σ, ε n k σ < μ)
    (hAbove : ∀ n : Fin b, n.val = m → ∀ k σ, μ < ε n k σ)
    (hN : 0 < Fintype.card BZ) (hFill : countBelow ε μ = ν * Fintype.card BZ) :
    ν = 2 * m := by
  rw [countBelow_of_sorted_gap ε μ m hSorted hm hBelow hAbove] at hFill
  exact (Nat.eq_of_mul_eq_mul_right hN hFill).symm

end Coelestis.SolidElectronic
