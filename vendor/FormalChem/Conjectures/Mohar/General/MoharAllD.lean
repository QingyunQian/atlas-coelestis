import Conjectures.Mohar.General.MoharTheorem

namespace MoharGeneral

open Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private theorem upper_median_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ ≤ 1 := by
  let f (x : ℝ) := (5 / 2 - x) * (x + 1) ^ 2 * (x + 2)
  have hfactor (x : ℝ) :
      f x - 18 = (x - 1) * (2 - x) * (x ^ 2 + 9 / 2 * x + 13 / 2) := by
    dsimp [f]
    ring
  have hpoint (x : ℝ) (hx : |x| ≤ 2) : (if 1 < x then 18 else 0) ≤ f x := by
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    by_cases h : 1 < x
    · rw [ite_eq_left h, ← sub_nonneg, hfactor]
      have hx0 : 0 ≤ x := by linarith
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hr)) (by positivity)
    · rw [ite_eq_right h]
      have ha : 0 ≤ 5 / 2 - x := by linarith
      have hb : 0 ≤ x + 2 := by linarith
      exact mul_nonneg (mul_nonneg ha (sq_nonneg _)) hb
  have hsum : ∑ v, f (eigenvalue G v) ≤ 9 * Fintype.card V := by
    have hf (x : ℝ) : f x = 5 * x ^ 2 - x ^ 4 - 3 / 2 * x ^ 3 + 21 / 2 * x + 5 := by
      dsimp [f]
      ring
    have hdegrees : (∑ v, (5 * (G.degree v : ℝ) -
        (2 * (G.degree v : ℝ) ^ 2 - G.degree v) + 5)) ≤
        ∑ _v : V, (9 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      have hv : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by
        have := hdeg v
        omega
      rcases hv with hv | hv | hv <;> norm_num [hv]
    have hfour := sum_degree_sq_le_eigenvalue_fourth G
    have hcube := sum_eigenvalue_cube_nonneg G
    simp only [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eigenvalue, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero,
      add_zero] at hdegrees ⊢
    rw [sum_eigenvalue_sq]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfour
    linarith only [hdegrees, hfour, hcube]
  by_contra! hbad
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let mid : Fin n := ⟨(n - 1) / 2, by omega⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let t := Finset.univ.filter (fun v => 1 < eigenvalue G v)
  let initial (i : Fin ((n - 1) / 2 + 1)) : {v // v ∈ t} :=
    ⟨reorder ⟨i.val, by have := i.isLt; omega⟩, by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 1 < (adjHermitian G).eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact hbad.trans_le ((adjHermitian G).eigenvalues₀_antitone (show _ ≤ mid from by
        have := i.isLt
        change i.val ≤ (n - 1) / 2
        omega))⟩
  have hcardNat : n ≤ 2 * t.card := by
    have h := Fintype.card_le_of_injective initial (fun i j hij => by
      have he := reorder.injective (congrArg Subtype.val hij)
      exact Fin.ext (congrArg (fun k : Fin n => k.val) he))
    rw [Fintype.card_fin, Fintype.card_coe] at h
    omega
  have hcard : (n : ℝ) ≤ 2 * t.card := by exact_mod_cast hcardNat
  have htail : 9 * (n : ℝ) ≤ ∑ v, (if 1 < eigenvalue G v then (18 : ℝ) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ (t.card : ℝ) * 18
    linarith
  have htop (v : V) (hv : v ∈ t) : eigenvalue G v = 2 := by
    have hl := (Finset.mem_filter.mp hv).2
    have hr := (abs_le.mp (abs_eigenvalue_le G hdeg v)).2
    by_contra hne
    have hx : 0 ≤ eigenvalue G v := by linarith
    have hstrict : 18 < f (eigenvalue G v) := by
      rw [← sub_pos, hfactor]
      exact mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr (lt_of_le_of_ne hr hne)))
        (by positivity)
    have hstrictSum : (∑ w, if 1 < eigenvalue G w then (18 : ℝ) else 0) <
        ∑ w, f (eigenvalue G w) := by
      refine Finset.sum_lt_sum (fun w _ => hpoint _ (abs_eigenvalue_le G hdeg w))
        ⟨v, Finset.mem_univ _, ?_⟩
      rwa [ite_eq_left hl]
    exact (not_lt_of_ge (hsum.trans htail)) hstrictSum
  -- The first two moments bound the multiplicity of the endpoint 2.
  have hmass : 9 * (t.card : ℝ) ≤ ∑ v, (eigenvalue G v + 1) ^ 2 := by
    calc
      _ = ∑ v ∈ t, (eigenvalue G v + 1) ^ 2 := by
        rw [show (∑ v ∈ t, (eigenvalue G v + 1) ^ 2) = ∑ _v ∈ t, (9 : ℝ) from
          Finset.sum_congr rfl (fun v hv => by norm_num [htop v hv])]
        simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
        sq_nonneg _)
  have hshifted : ∑ v, (eigenvalue G v + 1) ^ 2 ≤ 3 * (n : ℝ) := by
    simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eigenvalue,
      mul_zero, add_zero, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsq := sum_eigenvalue_sq_le G hdeg
    change _ ≤ (2 : ℝ) * n at hsq
    change _ ≤ 3 * (Fintype.card V : ℝ)
    change _ ≤ (2 : ℝ) * Fintype.card V at hsq
    linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Both median adjacency eigenvalues have absolute value at most `√(d - 1)` for `d ≥ 2`. -/
theorem mohar_median_abs_bounds_ge_two {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d) :
    |(adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩| ≤
      Real.sqrt (d - 1) ∧
    |(adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩| ≤
      Real.sqrt (d - 1) := by
  by_cases h : d = 2
  · subst d
    have hlower := mohar_lower_bound_perfect_square G (k := 1) (by decide)
      (by simpa using hdeg)
    norm_num at hlower ⊢
    have hupper := upper_median_le_one G hdeg
    have horder : (adjHermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ ≤
        (adjHermitian G).eigenvalues₀
          ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ := by
      apply (adjHermitian G).eigenvalues₀_antitone
      exact Nat.div_le_div_right (Nat.sub_le _ _)
    exact ⟨abs_le.mpr ⟨hlower.trans horder, hupper⟩,
      abs_le.mpr ⟨hlower, horder.trans hupper⟩⟩
  · exact mohar_median_abs_bounds (by omega) G hdeg

/-- The median adjacency eigenvalue bound for a graph on `Fin n` with `d ≥ 2`. -/
theorem mohar_median_abs_bounds_ge_two_fin {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d) :
    |(adjHermitian G).eigenvalues₀ ⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩| ≤
      Real.sqrt (d - 1) ∧
    |(adjHermitian G).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩| ≤
      Real.sqrt (d - 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hupper : (⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin n))) =
      ⟨(Fintype.card (Fin n) - 1) / 2, by have := Fintype.card_pos (α := Fin n); omega⟩ :=
    Fin.ext (by simp only [Fintype.card_fin])
  have hlower : (⟨n / 2, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) =
      ⟨Fintype.card (Fin n) / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
    Fin.ext (by simp only [Fintype.card_fin])
  rw [hupper, hlower]
  exact mohar_median_abs_bounds_ge_two hd G hdeg

end MoharGeneral
