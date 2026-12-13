import Mathlib
open Polynomial
open scoped BigOperators
namespace MoharD4

noncomputable def auxPoly {R : Type*} [Ring R] : Fin 5 → R[X] :=
  ![X ^ 2 + C (-3), X + C 2, X ^ 3 + (X ^ 2 - C 2 * X - C 1),
    X ^ 2 + (-X - C 5), X ^ 4 + (-C 6 * X ^ 2 - X + C 7)]

noncomputable abbrev p : Fin 5 → ℤ[X] := auxPoly
noncomputable abbrev pR : Fin 5 → ℝ[X] := auxPoly

theorem auxPoly_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (i : Fin 5) :
    (auxPoly i).map f = auxPoly i := by
  fin_cases i <;> simp [auxPoly, map_ofNat]

theorem pR_eq_map (i : Fin 5) : pR i = (p i).map (Int.castRingHom ℝ) :=
  (auxPoly_map _ i).symm

theorem auxPoly_monic {R : Type*} [Ring R] (i : Fin 5) : (auxPoly (R := R) i).Monic := by
  fin_cases i
  · exact monic_X_pow_add_C (-3) (by decide)
  · exact monic_X_add_C 2
  · apply monic_X_pow_add
    exact (degree_le_of_natDegree_le (n := 2) (by compute_degree!)).trans_lt (by decide)
  · apply monic_X_pow_add
    exact (degree_le_of_natDegree_le (n := 1) (by compute_degree!)).trans_lt (by decide)
  · apply monic_X_pow_add
    exact (degree_le_of_natDegree_le (n := 2) (by compute_degree!)).trans_lt (by decide)

def pDegree : Fin 5 → ℕ := ![2, 1, 3, 2, 4]

theorem auxPoly_degree {R : Type*} [Ring R] [Nontrivial R] (i : Fin 5) :
    (auxPoly (R := R) i).natDegree = pDegree i := by
  fin_cases i <;> dsimp [auxPoly, pDegree] <;> compute_degree!

def weight : Fin 5 → ℝ := ![0.606114, 0.179353, 0.101265, 0.054733, 0.058535]

theorem weight_nonneg (i : Fin 5) : 0 ≤ weight i := by
  fin_cases i <;> norm_num [weight]

def q (x : ℝ) : ℝ := 3.070117 - 3.764198 * x + 0.951260 * x ^ 2 +
  0.032562 * (15 * x ^ 2 - x ^ 4)

def tailPenalty : ℝ := 15.836145

noncomputable def phi (x : ℝ) : ℝ :=
  q x - if x < -Real.sqrt 3 then tailPenalty else 0

noncomputable def net (x : ℝ) : ℝ :=
  phi x - ∑ i, weight i * Real.log ((pR i).eval x)

private theorem has_root (f : ℝ[X]) (a b : ℝ) (hab : a ≤ b)
    (h : 0 ∈ Set.uIcc (f.eval a) (f.eval b)) :
    ∃ x ∈ Set.Icc a b, f.eval x = 0 := by
  exact intermediate_value_uIcc f.continuous.continuousOn h |>.imp fun x hx => by
    simpa only [Set.uIcc_of_le hab] using hx

private theorem roots_eq_of_list (f : ℝ[X]) (hf : f ≠ 0) (l : List ℝ)
    (hn : l.Nodup) (hc : f.natDegree ≤ l.length) (hr : ∀ x ∈ l, f.eval x = 0) :
    f.roots = (l : Multiset ℝ) := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (by exact hn)).mpr
    intro x hx
    exact (mem_roots hf).mpr (hr x hx)
  · exact (card_roots' f).trans hc

theorem roots_0 : (pR 0).roots = ({-Real.sqrt 3, Real.sqrt 3} : Multiset ℝ) := by
  have hpos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply roots_eq_of_list _ (auxPoly_monic 0).ne_zero [-Real.sqrt 3, Real.sqrt 3]
  · simp
    linarith
  · rw [auxPoly_degree (R := ℝ) 0]
    decide
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [pR, auxPoly, hsq]

theorem roots_1 : (pR 1).roots = ({-2} : Multiset ℝ) := by
  apply roots_eq_of_list _ (auxPoly_monic 1).ne_zero [-2]
  · simp
  · rw [auxPoly_degree (R := ℝ) 1]
    decide
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    norm_num [pR, auxPoly]

theorem roots_2 : ∃ x0 x1 x2 : ℝ,
    x0 ∈ Set.Icc (-1.80193774) (-1.80193773) ∧
    x1 ∈ Set.Icc (-0.44504187) (-0.44504186) ∧
    x2 ∈ Set.Icc (1.24697960) (1.24697961) ∧
    (pR 2).roots = ([x0, x1, x2] : Multiset ℝ) := by
  obtain ⟨x0, h0, hz0⟩ := has_root (pR 2) (-1.80193774) (-1.80193773) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x1, h1, hz1⟩ := has_root (pR 2) (-0.44504187) (-0.44504186) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x2, h2, hz2⟩ := has_root (pR 2) (1.24697960) (1.24697961) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  refine ⟨x0, x1, x2, h0, h1, h2, ?_⟩
  apply roots_eq_of_list _ (auxPoly_monic 2).ne_zero [x0, x1, x2]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals
      apply ne_of_lt
      linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · rw [auxPoly_degree (R := ℝ) 2]
    norm_num [pDegree]
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption

theorem roots_3 : ∃ x0 x1 : ℝ,
    x0 ∈ Set.Icc (-1.79128785) (-1.79128784) ∧
    x1 ∈ Set.Icc (2.79128784) (2.79128785) ∧
    (pR 3).roots = ([x0, x1] : Multiset ℝ) := by
  obtain ⟨x0, h0, hz0⟩ := has_root (pR 3) (-1.79128785) (-1.79128784) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x1, h1, hz1⟩ := has_root (pR 3) (2.79128784) (2.79128785) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  refine ⟨x0, x1, h0, h1, ?_⟩
  apply roots_eq_of_list _ (auxPoly_monic 3).ne_zero [x0, x1]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    apply ne_of_lt
    linarith only [h0.1, h0.2, h1.1, h1.2]
  · rw [auxPoly_degree (R := ℝ) 3]
    norm_num [pDegree]
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption

theorem roots_4 : ∃ x0 x1 x2 x3 : ℝ,
    x0 ∈ Set.Icc (-1.84291577) (-1.84291576) ∧
    x1 ∈ Set.Icc (-1.51861040) (-1.51861039) ∧
    x2 ∈ Set.Icc (1.11174865) (1.11174866) ∧
    x3 ∈ Set.Icc (2.24977751) (2.24977752) ∧
    (pR 4).roots = ([x0, x1, x2, x3] : Multiset ℝ) := by
  obtain ⟨x0, h0, hz0⟩ := has_root (pR 4) (-1.84291577) (-1.84291576) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x1, h1, hz1⟩ := has_root (pR 4) (-1.51861040) (-1.51861039) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x2, h2, hz2⟩ := has_root (pR 4) (1.11174865) (1.11174866) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  obtain ⟨x3, h3, hz3⟩ := has_root (pR 4) (2.24977751) (2.24977752) (by norm_num)
    (by norm_num [pR, auxPoly, Set.uIcc, min_def, max_def, Set.mem_Icc])
  refine ⟨x0, x1, x2, x3, h0, h1, h2, h3, ?_⟩
  apply roots_eq_of_list _ (auxPoly_monic 4).ne_zero [x0, x1, x2, x3]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals
      apply ne_of_lt
      linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [auxPoly_degree (R := ℝ) 4]
    norm_num [pDegree]
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption

theorem pR_splits (i : Fin 5) : (pR i).Splits := by
  apply splits_iff_card_roots.mpr
  rw [auxPoly_degree (R := ℝ) i]
  fin_cases i
  · change (pR 0).roots.card = 2
    rw [roots_0]
    rfl
  · change (pR 1).roots.card = 1
    rw [roots_1]
    rfl
  · obtain ⟨_, _, _, _, _, _, h⟩ := roots_2
    change (pR 2).roots.card = 3
    rw [h]
    rfl
  · obtain ⟨_, _, _, _, h⟩ := roots_3
    change (pR 3).roots.card = 2
    rw [h]
    rfl
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := roots_4
    change (pR 4).roots.card = 4
    rw [h]
    rfl

end MoharD4
