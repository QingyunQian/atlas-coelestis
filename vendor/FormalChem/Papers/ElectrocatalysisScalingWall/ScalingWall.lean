import Papers.ElectrocatalysisScalingWall.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The universal scaling wall for four-electron OER/ORR and its exact breaking criterion

The linear scaling relation and cycle closure fix the sums of two disjoint
pairs of step energies. Their means bound the limiting steps for OER and ORR.
The same energy assignment attains both bounds.
-/

namespace Papers.ElectrocatalysisScalingWall.ScalingWall

open scoped BigOperators

noncomputable section

/-! ## The cycle identity and the two pinned pairs -/

theorem oerSteps_sum (dG_OH dG_O dG_OOH U : ℝ) :
    ∑ i, oerSteps dG_OH dG_O dG_OOH U i = 4 * U := by
  rw [Fin.sum_univ_four]
  simp [oerSteps]

/-- A measured energy triple satisfying the scaling law belongs to the family. -/
theorem oerSteps_of_model {a dG_OOH c : ℝ} (U b : ℝ) (h : ModelAssumptions a dG_OOH c) :
    oerScalingFamily c U a b = oerSteps a b dG_OOH U := by
  rw [h.scaling]
  funext i
  fin_cases i <;> simp [oerScalingFamily, oerSteps]
  ring

theorem oerSteps_eq_scalingFamily (c U a b : ℝ) :
    oerScalingFamily c U a b = oerSteps a b (a + c) U :=
  oerSteps_of_model U b ⟨rfl⟩

theorem oerScalingFamily_apply_zero (c U a b : ℝ) : oerScalingFamily c U a b 0 = a := by
  simp [oerScalingFamily]

theorem oerScalingFamily_apply_one (c U a b : ℝ) : oerScalingFamily c U a b 1 = b - a := by
  simp [oerScalingFamily]

theorem oerScalingFamily_apply_two (c U a b : ℝ) : oerScalingFamily c U a b 2 = a + c - b := by
  simp [oerScalingFamily]

theorem oerScalingFamily_apply_three (c U a b : ℝ) :
    oerScalingFamily c U a b 3 = 4 * U - a - c := by
  simp [oerScalingFamily]

theorem scalingFamily_pairSum (c U a b : ℝ) :
    oerScalingFamily c U a b 1 + oerScalingFamily c U a b 2 = c := by
  simp [oerScalingFamily]

theorem scalingFamily_complementSum (c U a b : ℝ) :
    oerScalingFamily c U a b 0 + oerScalingFamily c U a b 3 = 4 * U - c := by
  simp [oerScalingFamily]
  ring

theorem scalingFamily_sum (c U a b : ℝ) :
    ∑ i, oerScalingFamily c U a b i = 4 * U := by
  rw [Fin.sum_univ_four]
  simp [oerScalingFamily]

/-- The offset of the scaling family is exactly `c`. -/
theorem scalingOffset_scalingFamily (c a : ℝ) :
    scalingOffset a (a + c) = c := by
  simp [scalingOffset]

/-! ## The mean-value lemma for finite families -/

/-- Two members of a finite family with fixed sum `c` force the supremum to be at
least `c/2`. This is the only place where the pairing enters. -/
theorem pair_le_sup {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (j k : ι) {c : ℝ}
    (h : x j + x k = c) :
    c / 2 ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  have hj : x j ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    Finset.le_sup' x (Finset.mem_univ j)
  have hk : x k ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    Finset.le_sup' x (Finset.mem_univ k)
  linarith

/-- The order-dual of `pair_le_sup`: two members with fixed sum `c` force the
infimum to be at most `c/2`. This is what makes the ORR direction work. -/
theorem inf_le_pair {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (j k : ι) {c : ℝ}
    (h : x j + x k = c) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ c / 2 := by
  have hj : Finset.univ.inf' Finset.univ_nonempty x ≤ x j :=
    Finset.inf'_le x (Finset.mem_univ j)
  have hk : Finset.univ.inf' Finset.univ_nonempty x ≤ x k :=
    Finset.inf'_le x (Finset.mem_univ k)
  linarith

/-- Supremum of a four-term family, in terms of its four entries. -/
theorem sup'_fin_four (f : Fin 4 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty f ?_
    intro i _
    fin_cases i
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact max_le (Finset.le_sup' f (Finset.mem_univ 0))
        (Finset.le_sup' f (Finset.mem_univ 1))
    · exact max_le (Finset.le_sup' f (Finset.mem_univ 2))
        (Finset.le_sup' f (Finset.mem_univ 3))

/-- Infimum of a four-term family, in terms of its four entries. -/
theorem inf'_fin_four (f : Fin 4 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (min (f 0) (f 1)) (min (f 2) (f 3)) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact le_min (Finset.inf'_le f (Finset.mem_univ 0))
        (Finset.inf'_le f (Finset.mem_univ 1))
    · exact le_min (Finset.inf'_le f (Finset.mem_univ 2))
        (Finset.inf'_le f (Finset.mem_univ 3))
  · refine Finset.le_inf' Finset.univ_nonempty f ?_
    intro i _
    fin_cases i
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- `max (max a b) (max b a) = max a b`. -/
theorem max_max_swap (a b : ℝ) : max (max a b) (max b a) = max a b := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_left h]
  · simp [max_eq_left h, max_eq_right h]

/-- `min (min a b) (min b a) = min a b`. -/
theorem min_min_swap (a b : ℝ) : min (min a b) (min b a) = min a b := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, min_eq_right h]
  · simp [min_eq_right h, min_eq_left h]

/-! ## The wall: lower bounds in both directions -/

theorem oer_wall_lower (c U a b : ℝ) :
    max (c / 2) (2 * U - c / 2) ≤
      Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) := by
  have h1 : c / 2 ≤ Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) :=
    pair_le_sup _ 1 2 (scalingFamily_pairSum c U a b)
  have h2 : 2 * U - c / 2 ≤ Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) := by
    have h := pair_le_sup (oerScalingFamily c U a b) 0 3 (scalingFamily_complementSum c U a b)
    linarith
  exact max_le h1 h2

/-- The two-branch sharp value simplifies to a single closed form. -/
theorem max_sub_eq_abs (c U : ℝ) :
    max (c / 2) (2 * U - c / 2) - U = |c / 2 - U| := by
  rcases le_total U (c / 2) with h | h
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- **The OER scaling wall.** For every free-energy assignment satisfying the
`*OOH`-`*OH` scaling relation with offset `c`, the anodic overpotential is at
least `|c/2 - U|`. -/
theorem oer_overpotential_lower (c U a b : ℝ) :
    |c / 2 - U| ≤ theoOverpotentialOER (oerScalingFamily c U a b) U := by
  have h := oer_wall_lower c U a b
  have h' : max (c / 2) (2 * U - c / 2) - U ≤
      theoOverpotentialOER (oerScalingFamily c U a b) U := by
    simp only [theoOverpotentialOER]
    linarith
  rwa [max_sub_eq_abs] at h'

/-- **The ORR scaling wall.** The same step energies, read in the discharge
direction, obey the same lower bound `|c/2 - U|`. -/
theorem orr_overpotential_lower (c U a b : ℝ) :
    |c / 2 - U| ≤ theoOverpotentialORR (oerScalingFamily c U a b) U := by
  have h1 : Finset.univ.inf' Finset.univ_nonempty (oerScalingFamily c U a b) ≤ c / 2 :=
    inf_le_pair _ 1 2 (scalingFamily_pairSum c U a b)
  have h2 : Finset.univ.inf' Finset.univ_nonempty (oerScalingFamily c U a b) ≤ 2 * U - c / 2 := by
    have h := inf_le_pair (oerScalingFamily c U a b) 0 3 (scalingFamily_complementSum c U a b)
    linarith
  have hmin : Finset.univ.inf' Finset.univ_nonempty (oerScalingFamily c U a b) ≤
      min (c / 2) (2 * U - c / 2) := le_min h1 h2
  have hU : U - min (c / 2) (2 * U - c / 2) = |c / 2 - U| := by
    rcases le_total U (c / 2) with h | h
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
  simp only [theoOverpotentialORR]
  linarith

/-! ## The unifying witness and the sharpness of both bounds -/

theorem oerWitness_apply_zero (c U : ℝ) : oerWitness c U 0 = 2 * U - c / 2 := by
  simp [oerWitness, oerScalingFamily]

theorem oerWitness_apply_one (c U : ℝ) : oerWitness c U 1 = c / 2 := by
  simp [oerWitness, oerScalingFamily]

theorem oerWitness_apply_two (c U : ℝ) : oerWitness c U 2 = c / 2 := by
  simp [oerWitness, oerScalingFamily]
  ring

theorem oerWitness_apply_three (c U : ℝ) : oerWitness c U 3 = 2 * U - c / 2 := by
  simp [oerWitness, oerScalingFamily]
  ring

theorem oerWitness_sup (c U : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (oerWitness c U) = max (2 * U - c / 2) (c / 2) := by
  rw [sup'_fin_four, oerWitness_apply_zero, oerWitness_apply_one, oerWitness_apply_two,
    oerWitness_apply_three, max_max_swap]

theorem oerWitness_inf (c U : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (oerWitness c U) = min (2 * U - c / 2) (c / 2) := by
  rw [inf'_fin_four, oerWitness_apply_zero, oerWitness_apply_one, oerWitness_apply_two,
    oerWitness_apply_three, min_min_swap]

theorem oerWitness_overpotential (c U : ℝ) :
    theoOverpotentialOER (oerWitness c U) U = |c / 2 - U| := by
  simp only [theoOverpotentialOER, oerWitness_sup]
  rw [max_comm, max_sub_eq_abs]

theorem orrWitness_overpotential (c U : ℝ) :
    theoOverpotentialORR (oerWitness c U) U = |c / 2 - U| := by
  simp only [theoOverpotentialORR, oerWitness_inf]
  rcases le_total U (c / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- **Sharp OER wall.** `|c/2 - U|` is a lower bound *and* it is attained, at the
witness `(ΔG_OH, ΔG_O) = (2U - c/2, 2U)`. -/
theorem oer_sharp (c U : ℝ) :
    IsSharpBound (Set.range (fun p : ℝ × ℝ => oerScalingFamily c U p.1 p.2))
      (fun dG => theoOverpotentialOER dG U) |c / 2 - U| := by
  refine ⟨?_, ?_⟩
  · rintro dG ⟨p, rfl⟩
    exact oer_overpotential_lower c U p.1 p.2
  · exact ⟨oerWitness c U, ⟨(2 * U - c / 2, 2 * U), rfl⟩, oerWitness_overpotential c U⟩

/-- **Sharp ORR wall.** The *same* witness also attains the reverse-direction
bound, so the anodic and cathodic sharp values coincide. -/
theorem orr_sharp (c U : ℝ) :
    IsSharpBound (Set.range (fun p : ℝ × ℝ => oerScalingFamily c U p.1 p.2))
      (fun dG => theoOverpotentialORR dG U) |c / 2 - U| := by
  refine ⟨?_, ?_⟩
  · rintro dG ⟨p, rfl⟩
    exact orr_overpotential_lower c U p.1 p.2
  · exact ⟨oerWitness c U, ⟨(2 * U - c / 2, 2 * U), rfl⟩, orrWitness_overpotential c U⟩

/-! ## Equality cases: the complete solution set in each branch -/

private theorem scaling_sup_le_iff (c U a b M : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) ≤ M ↔
      (a ≤ M ∧ b - a ≤ M) ∧ (a + c - b ≤ M ∧ 4 * U - a - c ≤ M) := by
  rw [sup'_fin_four]
  simp only [max_le_iff, oerScalingFamily_apply_zero, oerScalingFamily_apply_one,
    oerScalingFamily_apply_two, oerScalingFamily_apply_three]

/-- At the upper-branch optimum, the OH-to-O and O-to-OOH steps both equal
`c/2`. The complementary steps are bounded above by the same value. -/
theorem oer_wall_eq_iff (c U a b : ℝ) :
    theoOverpotentialOER (oerScalingFamily c U a b) U = c / 2 - U ↔
      b = a + c / 2 ∧ 4 * U - 3 * c / 2 ≤ a ∧ a ≤ c / 2 := by
  have hmean := pair_le_sup _ 1 2 (scalingFamily_pairSum c U a b)
  rw [theoOverpotentialOER, sub_left_inj, le_antisymm_iff, and_iff_left hmean,
    scaling_sup_le_iff]
  constructor
  · rintro ⟨⟨ha, h₁⟩, h₂, h₃⟩
    exact ⟨by linarith, by linarith, ha⟩
  · rintro ⟨hb, hlo, hhi⟩
    exact ⟨⟨hhi, by linarith⟩, by linarith, by linarith⟩

/-- At the lower-branch optimum, the first and last steps both equal
`2U - c/2`, giving an overpotential of `U - c/2`. -/
theorem oer_wall_eq_iff_lower (c U a b : ℝ) :
    theoOverpotentialOER (oerScalingFamily c U a b) U = U - c / 2 ↔
      a = 2 * U - c / 2 ∧ c ≤ b ∧ b ≤ 4 * U - c := by
  have hmean : 2 * U - c / 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) := by
    linarith [pair_le_sup _ 0 3 (scalingFamily_complementSum c U a b)]
  rw [theoOverpotentialOER, sub_eq_iff_eq_add,
    show U - c / 2 + U = 2 * U - c / 2 by ring, le_antisymm_iff, and_iff_left hmean,
    scaling_sup_le_iff]
  constructor
  · rintro ⟨⟨ha, h₁⟩, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hlo, hhi⟩
    exact ⟨⟨ha.le, by linarith⟩, by linarith, by linarith⟩

/-- The upper-branch equality interval is non-empty exactly in the branch `2U ≤ c`. -/
theorem oer_upper_branch_nonempty_iff (c U : ℝ) :
    (∃ a : ℝ, 4 * U - 3 * c / 2 ≤ a ∧ a ≤ c / 2) ↔ 2 * U ≤ c := by
  constructor
  · rintro ⟨a, h1, h2⟩; linarith
  · intro h; exact ⟨c / 2, by linarith, le_rfl⟩

theorem oer_lower_branch_nonempty_iff (c U : ℝ) :
    (∃ b : ℝ, c ≤ b ∧ b ≤ 4 * U - c) ↔ c ≤ 2 * U := by
  constructor
  · rintro ⟨b, h1, h2⟩; linarith
  · intro h; exact ⟨c, le_rfl, by linarith⟩

/-! ## The classical value as a corollary of the sharp bound -/

/-- At `c ≥ 2U` the sharp anodic overpotential is the classical `c/2 - U`. -/
theorem oer_sharp_value_of_ge (c U : ℝ) (h : 2 * U ≤ c) :
    theoOverpotentialOER (oerWitness c U) U = c / 2 - U := by
  rw [oerWitness_overpotential, abs_of_nonneg]
  linarith

/-- The witness at offset 3.2 eV and equilibrium potential 1.23 V. -/
theorem oer_wall_value_3_2 :
    theoOverpotentialOER (oerSteps 0.86 2.46 4.06 1.23) 1.23 = 0.37 := by
  rw [show (4.06 : ℝ) = 0.86 + 3.2 by norm_num, ← oerSteps_eq_scalingFamily]
  rw [show (0.86 : ℝ) = 2 * 1.23 - 3.2 / 2 by norm_num,
    show (2.46 : ℝ) = 2 * 1.23 by norm_num]
  rw [← oerWitness, oer_sharp_value_of_ge 3.2 1.23 (by norm_num)]
  norm_num

/-- Degenerate endpoint `c = 2U`: the wall vanishes and the witness is flat. -/
theorem oer_wall_zero_at_c_eq_two_U (U : ℝ) :
    theoOverpotentialOER (oerWitness (2 * U) U) U = 0 := by
  rw [oerWitness_overpotential]
  norm_num

/-! ## Breaking the scaling relation: existence of an ideal catalyst -/

/-- An ideal catalyst with offset `2U` witnesses the existence of a zero
overpotential outside the scaling family. A different offset alone is
insufficient to guarantee a flat cycle. -/
theorem wall_breaking_witness (c U : ℝ) (_hU : 0 < U) (hc : c ≠ 2 * U) :
    theoOverpotentialOER (oerSteps U (2 * U) (3 * U) U) U = 0 ∧
      scalingOffset U (3 * U) ≠ c := by
  have hflat : ∀ i : Fin 4, oerSteps U (2 * U) (3 * U) U i = U := by
    intro i
    fin_cases i <;> simp [oerSteps] <;> ring
  constructor
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (oerSteps U (2 * U) (3 * U) U) = U := by
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty _ (by
          intro i _; exact (hflat i).le)
      · have h := Finset.le_sup' (oerSteps U (2 * U) (3 * U) U) (Finset.mem_univ (0 : Fin 4))
        rwa [hflat 0] at h
    simp only [theoOverpotentialOER, hsup, sub_self]
  · simp only [scalingOffset]
    intro h
    exact hc (by linarith)

/-! ## The flat-face criterion (merged from the retired C3 proposal) -/

/-- For a step family whose total driving force is `m U`, the maximum equals `U`
exactly when every step is flat at `U`. -/
theorem flat_face_sup_iff {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ i, dG i = (m : ℝ) * U) :
    Finset.univ.sup' Finset.univ_nonempty dG = U ↔ ∀ i, dG i = U := by
  constructor
  · intro h i
    have hle : ∀ j, dG j ≤ U := by
      intro j
      rw [← h]
      exact Finset.le_sup' dG (Finset.mem_univ j)
    have hz : ∑ j, (U - dG j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hsum]
      ring
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ U - dG j := by
      intro j _; linarith [hle j]
    have hzero : U - dG i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz i (Finset.mem_univ i)
    linarith
  · intro h
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), dG j ≤ U := by
      intro j _; exact (h j).le
    refine le_antisymm (Finset.sup'_le _ _ hle) ?_
    have h0 := Finset.le_sup' dG (Finset.mem_univ (0 : Fin m))
    rwa [h 0] at h0

/-- The same criterion phrased for the anodic overpotential. -/
theorem flat_face_overpotential_iff {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ i, dG i = (m : ℝ) * U) :
    theoOverpotentialOER dG U = 0 ↔ ∀ i, dG i = U := by
  have hiff := flat_face_sup_iff dG U hsum
  constructor
  · intro h
    simp only [theoOverpotentialOER] at h
    exact hiff.mp (by linarith)
  · intro h
    simp only [theoOverpotentialOER]
    rw [hiff.mpr h, sub_self]

/-! ## General serial chains: `m` pinned pairs, `2m` steps -/

/-- **The wall for an arbitrary `m`-pair chain.** If the `2m` steps are grouped
into `m` pairs whose members sum to `c t`, the mean of the largest pinned pair
bounds the overpotential from below. No disjointness or covering hypothesis is
needed for the lower bound; the pairing alone suffices. -/
theorem chain_wall {m : ℕ} [NeZero m] (dG : Fin m → Fin 2 → ℝ) (c : Fin m → ℝ)
    (hpair : ∀ t, pairSum dG t = c t) :
    (Finset.univ.sup' Finset.univ_nonempty c) / 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (chainSteps dG) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  rw [ht]
  exact pair_le_sup (chainSteps dG) (t, 0) (t, 1) (hpair t)

/-- **Sharpness of the chain wall.** Splitting each pair evenly, `dG t j = c t / 2`,
attains the bound `sup c / 2`; the total driving force is preserved exactly when
`Σ c t = 2m U`. -/
theorem chain_sharp {m : ℕ} [NeZero m] (c : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ t, c t = (2 * (m : ℝ)) * U) :
    IsSharpBound
      {dG : Fin m → Fin 2 → ℝ | (∀ t, pairSum dG t = c t) ∧ chainTotal dG = (2 * (m : ℝ)) * U}
      (fun dG => Finset.univ.sup' Finset.univ_nonempty (chainSteps dG) - U)
      (Finset.univ.sup' Finset.univ_nonempty c / 2 - U) := by
  constructor
  · rintro dG ⟨hpair, -⟩
    linarith [chain_wall dG c hpair]
  · let dG : Fin m → Fin 2 → ℝ := fun t _ => c t / 2
    have hpair (t : Fin m) : pairSum dG t = c t := by simp [pairSum, dG]
    refine ⟨dG, ⟨hpair, by simpa only [chainTotal, hpair] using hsum⟩, ?_⟩
    apply congrArg (· - U)
    refine le_antisymm (Finset.sup'_le _ _ ?_) (chain_wall dG c hpair)
    intro p _
    exact div_le_div_of_nonneg_right (Finset.le_sup' c (Finset.mem_univ p.1)) (by norm_num)

/-- The `2m` steps of an `m`-pair chain: the pairing partitions the index set. -/
theorem chain_card {m : ℕ} : Fintype.card (Fin m × Fin 2) = 2 * m := by
  simp [Fintype.card_prod, Nat.mul_comm]

end

end Papers.ElectrocatalysisScalingWall.ScalingWall
