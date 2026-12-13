import Papers.ElectrocatalysisScalingWall.Defs
import Papers.ElectrocatalysisScalingWall.ScalingWall

/-! # Thermodynamic scaling bounds for four-electron OER and ORR -/

namespace Papers.ElectrocatalysisScalingWall

open scoped BigOperators

noncomputable section

theorem oerSteps_sum (dG_OH dG_O dG_OOH U : ℝ) :
    ∑ i, oerSteps dG_OH dG_O dG_OOH U i = 4 * U :=
  ScalingWall.oerSteps_sum dG_OH dG_O dG_OOH U

theorem oerScalingFamily_eq_oerSteps (c U a b : ℝ) :
    oerScalingFamily c U a b = oerSteps a b (a + c) U :=
  ScalingWall.oerSteps_eq_scalingFamily c U a b

theorem oerScalingFamily_pairSum (c U a b : ℝ) :
    oerScalingFamily c U a b 1 + oerScalingFamily c U a b 2 = c :=
  ScalingWall.scalingFamily_pairSum c U a b

theorem oerScalingFamily_complementSum (c U a b : ℝ) :
    oerScalingFamily c U a b 0 + oerScalingFamily c U a b 3 = 4 * U - c :=
  ScalingWall.scalingFamily_complementSum c U a b

theorem pair_le_sup {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (j k : ι) {c : ℝ}
    (h : x j + x k = c) :
    c / 2 ≤ Finset.univ.sup' Finset.univ_nonempty x :=
  ScalingWall.pair_le_sup x j k h

theorem inf_le_pair {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (j k : ι) {c : ℝ}
    (h : x j + x k = c) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ c / 2 :=
  ScalingWall.inf_le_pair x j k h

theorem oer_scaling_wall_lower (c U a b : ℝ) :
    max (c / 2) (2 * U - c / 2) ≤
      Finset.univ.sup' Finset.univ_nonempty (oerScalingFamily c U a b) :=
  ScalingWall.oer_wall_lower c U a b

theorem oer_overpotential_lower (c U a b : ℝ) :
    |c / 2 - U| ≤ theoOverpotentialOER (oerScalingFamily c U a b) U :=
  ScalingWall.oer_overpotential_lower c U a b

theorem orr_overpotential_lower (c U a b : ℝ) :
    |c / 2 - U| ≤ theoOverpotentialORR (oerScalingFamily c U a b) U :=
  ScalingWall.orr_overpotential_lower c U a b

theorem oer_sharp (c U : ℝ) :
    IsSharpBound (Set.range (fun p : ℝ × ℝ => oerScalingFamily c U p.1 p.2))
      (fun dG => theoOverpotentialOER dG U) |c / 2 - U| :=
  ScalingWall.oer_sharp c U

theorem orr_sharp (c U : ℝ) :
    IsSharpBound (Set.range (fun p : ℝ × ℝ => oerScalingFamily c U p.1 p.2))
      (fun dG => theoOverpotentialORR dG U) |c / 2 - U| :=
  ScalingWall.orr_sharp c U

theorem oer_wall_eq_iff (c U a b : ℝ) :
    theoOverpotentialOER (oerScalingFamily c U a b) U = c / 2 - U ↔
      b = a + c / 2 ∧ 4 * U - 3 * c / 2 ≤ a ∧ a ≤ c / 2 :=
  ScalingWall.oer_wall_eq_iff c U a b

theorem oer_wall_eq_iff_lower (c U a b : ℝ) :
    theoOverpotentialOER (oerScalingFamily c U a b) U = U - c / 2 ↔
      a = 2 * U - c / 2 ∧ c ≤ b ∧ b ≤ 4 * U - c :=
  ScalingWall.oer_wall_eq_iff_lower c U a b

theorem oer_wall_value_3_2 :
    theoOverpotentialOER (oerSteps 0.86 2.46 4.06 1.23) 1.23 = 0.37 :=
  ScalingWall.oer_wall_value_3_2

theorem oer_wall_zero_at_c_eq_two_U (U : ℝ) :
    theoOverpotentialOER (oerWitness (2 * U) U) U = 0 :=
  ScalingWall.oer_wall_zero_at_c_eq_two_U U

theorem wall_breaking_witness (c U : ℝ) (hU : 0 < U) (hc : c ≠ 2 * U) :
    theoOverpotentialOER (oerSteps U (2 * U) (3 * U) U) U = 0 ∧
      scalingOffset U (3 * U) ≠ c :=
  ScalingWall.wall_breaking_witness c U hU hc

theorem flat_face_sup_iff {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ i, dG i = (m : ℝ) * U) :
    Finset.univ.sup' Finset.univ_nonempty dG = U ↔ ∀ i, dG i = U :=
  ScalingWall.flat_face_sup_iff dG U hsum

theorem flat_face_overpotential_iff {m : ℕ} [NeZero m] (dG : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ i, dG i = (m : ℝ) * U) :
    theoOverpotentialOER dG U = 0 ↔ ∀ i, dG i = U :=
  ScalingWall.flat_face_overpotential_iff dG U hsum

theorem chain_wall {m : ℕ} [NeZero m] (dG : Fin m → Fin 2 → ℝ) (c : Fin m → ℝ)
    (hpair : ∀ t, pairSum dG t = c t) :
    (Finset.univ.sup' Finset.univ_nonempty c) / 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (chainSteps dG) :=
  ScalingWall.chain_wall dG c hpair

theorem chain_sharp {m : ℕ} [NeZero m] (c : Fin m → ℝ) (U : ℝ)
    (hsum : ∑ t, c t = (2 * (m : ℝ)) * U) :
    IsSharpBound
      {dG : Fin m → Fin 2 → ℝ | (∀ t, pairSum dG t = c t) ∧ chainTotal dG = (2 * (m : ℝ)) * U}
      (fun dG => Finset.univ.sup' Finset.univ_nonempty (chainSteps dG) - U)
      (Finset.univ.sup' Finset.univ_nonempty c / 2 - U) :=
  ScalingWall.chain_sharp c U hsum

theorem chain_card {m : ℕ} : Fintype.card (Fin m × Fin 2) = 2 * m :=
  ScalingWall.chain_card

end

end Papers.ElectrocatalysisScalingWall
