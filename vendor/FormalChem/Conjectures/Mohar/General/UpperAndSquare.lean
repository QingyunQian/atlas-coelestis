import Conjectures.Mohar.General.Integrality
import Mathlib.Tactic.LinearCombination

open Polynomial
open Classical
open scoped BigOperators

namespace MoharGeneral

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem upper_tail_half (s : ℝ)
    (hbad : s < (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩) :
    Fintype.card V ≤ 2 * Fintype.card {v : V // s < eigenvalue G v} := by
  let n := Fintype.card V
  let hA := adjHermitian G
  let mid : Fin n := ⟨(n - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : Fin ((n - 1) / 2 + 1)) : {v : V // s < eigenvalue G v} :=
    ⟨reorder ⟨i.val, by
      have := Fintype.card_pos (α := V)
      have := i.isLt
      change 0 < n at ‹0 < Fintype.card V›
      omega⟩, by
      change s < hA.eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact hbad.trans_le (hA.eigenvalues₀_antitone (show _ ≤ mid from by
        have := i.isLt
        change i.val ≤ (n - 1) / 2
        omega))⟩
  have h := Fintype.card_le_of_injective f (fun a b hab => by
    have hv := reorder.injective (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun j : Fin n => j.val) hv))
  rw [Fintype.card_fin] at h
  change n ≤ _
  have := Fintype.card_pos (α := V)
  change 0 < n at ‹0 < Fintype.card V›
  omega

/-- Upper bound on the upper median for graphs of maximum degree at most `d`.
The quartic is the one in arXiv:2603.27434, scaled by `d + 2 * √(d-1)`. -/
theorem mohar_upper_bound {d : ℕ} (hd : 3 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ ≤
        Real.sqrt ((d : ℝ) - 1) := by
  let D : ℝ := d
  let s := Real.sqrt (D - 1)
  let A := D + 2 * s
  let B := D ^ 2 + 2 * D * s + 2 * s ^ 2
  let f (x : ℝ) := (B - A * x) * (x + s) ^ 2 * (x + D)
  have hd' : 3 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hsp : 0 < s := by by_contra! h; have : s = 0 := le_antisymm h hs; rw [this] at hs2; linarith
  have hA : 0 < A := by dsimp [A]; linarith
  have hc3 : B - A ^ 2 ≤ 0 := by
    dsimp [B, A]
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) hs, sq_nonneg s]
  have hcoeff : 0 ≤ A * (D ^ 2 + s ^ 2 - (4 * D - 1)) := by
    apply mul_nonneg hA.le
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ D - 3 by linarith)]
  have hvalue : f D / 2 =
      A * (2 * D ^ 2) + A * (D ^ 2 + s ^ 2 - (4 * D - 1)) * D + B * s ^ 2 * D := by
    dsimp [f, A, B]
    linear_combination (D * (D - 1) * (D + 2 * s)) * hs2
  have hpoint (x : ℝ) (hx : |x| ≤ D) :
      (if s < x then f D else 0) ≤ f x := by
    have hx' := abs_le.mp hx
    by_cases h : s < x
    · rw [ite_eq_left h]
      have heq : f x - f D = (x - s) * (D - x) *
          (A * x ^ 2 + (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) := by
        dsimp [f, A, B]
        ring
      have hproduct : 0 ≤ (x - s) * (D - x) *
          (A * x ^ 2 + (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) := by
        have hD : 0 ≤ D := by linarith
        have hx0 : 0 ≤ x := hs.trans h.le
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx'.2)) (by positivity)
      linarith
    · rw [ite_eq_right h]
      have heq : B - A * x = 2 * s ^ 2 + A * (D - x) := by dsimp [A, B]; ring
      dsimp only [f]
      rw [heq]
      have hdif := sub_nonneg.mpr hx'.2
      have hxD : 0 ≤ x + D := by linarith [hx'.1]
      positivity
  have hstrict (x : ℝ) (hl : s < x) (hr : x < D) : f D < f x := by
    have heq : f x - f D = (x - s) * (D - x) *
        (A * x ^ 2 + (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) := by
      dsimp [f, A, B]
      ring
    have hx0 : 0 < x := hs.trans_lt hl
    have hD : 0 < D := by linarith
    have h : 0 < (x - s) * (D - x) *
        (A * x ^ 2 + (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) :=
      mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)) (by positivity)
    linarith
  have hsum : ∑ v, f (eigenvalue G v) ≤ f D / 2 * Fintype.card V := by
    have hf (x : ℝ) : f x = A * ((4 * D - 1) * x ^ 2 - x ^ 4) +
        A * (D ^ 2 + s ^ 2 - (4 * D - 1)) * x ^ 2 + (B - A ^ 2) * x ^ 3 +
        (B * (2 * D * s + s ^ 2) - A * D * s ^ 2) * x + B * s ^ 2 * D := by
      dsimp [A, B, f]
      ring
    rw [hvalue]
    simp only [hf, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      sum_eigenvalue, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    have h1 := mul_le_mul_of_nonneg_left (sum_eigenvalue_moment_bound G d) hA.le
    have h2 := mul_le_mul_of_nonneg_left (sum_eigenvalue_sq_le G hdeg) hcoeff
    have h3 := mul_nonpos_of_nonpos_of_nonneg hc3 (sum_eigenvalue_cube_nonneg G)
    change (A * ∑ v, ((4 * D - 1) * eigenvalue G v ^ 2 - eigenvalue G v ^ 4)) ≤
        A * (2 * D ^ 2 * Fintype.card V) at h1
    change _ ≤ A * (D ^ 2 + s ^ 2 - (4 * D - 1)) * (D * Fintype.card V) at h2
    linarith only [h1, h2, h3]
  by_contra! hbad
  let t := Finset.univ.filter (fun v => s < eigenvalue G v)
  have hcount : (Fintype.card V : ℝ) ≤ 2 * t.card := by
    exact_mod_cast (by simpa only [t, Fintype.card_subtype] using upper_tail_half G s hbad :
      Fintype.card V ≤ 2 * t.card)
  have hfd : 0 < f D := by
    have heq : B - A * D = 2 * s ^ 2 := by dsimp [A, B]; ring
    have hD : 0 < D := by linarith
    dsimp only [f]
    rw [heq]
    positivity
  have hcardf : f D / 2 * Fintype.card V ≤ ∑ v, if s < eigenvalue G v then f D else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hcount hfd.le]
  have htop (v : V) (hv : v ∈ t) : eigenvalue G v = D := by
    have hl := (Finset.mem_filter.mp hv).2
    have hr := (abs_le.mp (abs_eigenvalue_le G hdeg v)).2
    by_contra hne
    have hlt := hstrict (eigenvalue G v) hl (lt_of_le_of_ne hr hne)
    have hlt' : (∑ v, if s < eigenvalue G v then f D else 0) < ∑ v, f (eigenvalue G v) := by
      refine Finset.sum_lt_sum (fun w _ => hpoint _ (abs_eigenvalue_le G hdeg w)) ⟨v, by simp, ?_⟩
      rwa [ite_eq_left hl]
    exact (not_lt_of_ge (hsum.trans hcardf)) hlt'
  have hmass : (t.card : ℝ) * D ^ 2 ≤ ∑ v, eigenvalue G v ^ 2 := by
    calc
      _ = ∑ v ∈ t, eigenvalue G v ^ 2 := by
        rw [show (∑ v ∈ t, eigenvalue G v ^ 2) = ∑ _v ∈ t, D ^ 2 from
          Finset.sum_congr rfl (fun v hv => by rw [htop v hv])]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hlarge : (Fintype.card V : ℝ) * D ^ 2 ≤ 2 * (t.card * D ^ 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcount (sq_nonneg D)
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 2 * D < D ^ 2 := by nlinarith [mul_pos (show 0 < D by linarith) (show 0 < D - 2 by linarith)]
  have := mul_lt_mul_of_pos_right hh hn
  linarith [sum_eigenvalue_sq_le G hdeg]

/-- A quadratic majorant of the shifted logarithm with one constant on each
side of the strict tail. The squared distance records the equality case. -/
private theorem shifted_log_bound (k s x : ℝ) (hk : 1 ≤ k) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = k ^ 2 + 1) :
    Real.log (k + x) + (if x < -k then 2 * k * s + 2 * Real.log (s + k) else 0) +
      (x - if x < -k then -s else s) ^ 2 / 4 ≤
      (x ^ 2 - s ^ 2) / 2 - k * (x - s) + Real.log (s + k) := by
  have hks : k < s := by nlinarith [sq_nonneg (s - k)]
  have hb : 0 < s + k := by linarith
  have hab : (s - k) * (s + k) = 1 := by nlinarith
  by_cases hx : x < -k
  · simp only [ite_eq_left hx]
    have hrat : 0 < (-k - x) / (s - k) := div_pos (by linarith) (by linarith)
    have h := Real.log_le_sub_one_of_pos hrat
    rw [Real.log_div (by linarith) (by linarith)] at h
    have hlog : Real.log (s - k) = -Real.log (s + k) := by
      have hh := Real.log_mul (show s - k ≠ 0 by linarith) hb.ne'
      rw [hab, Real.log_one] at hh
      linarith
    rw [hlog] at h
    have hrat' : (-k - x) / (s - k) - 1 = -(s + k) * (x + s) := by
      apply (div_sub_one (show s - k ≠ 0 by linarith)).trans
      apply (div_eq_iff (show s - k ≠ 0 by linarith)).mpr
      linear_combination (x + s) * hab
    rw [hrat', show -k - x = -(k + x) by ring, Real.log_neg_eq_log] at h
    linarith [sq_nonneg (x + s)]
  · simp only [ite_eq_right hx, add_zero]
    rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hx'
    · rw [add_neg_cancel, Real.log_zero, zero_add]
      have h := Real.log_nonneg (show 1 ≤ s + k by linarith)
      nlinarith [sq_nonneg (s + k - 2), show 2 ≤ s + k by linarith]
    · have hrat : 0 < (k + x) / (s + k) := div_pos (by linarith) hb
      have h := Real.log_le_sub_one_of_pos hrat
      rw [Real.log_div (by linarith) hb.ne'] at h
      have hrat' : (k + x) / (s + k) - 1 = (s - k) * (x - s) := by
        apply (div_sub_one hb.ne').trans
        apply (div_eq_iff hb.ne').mpr
        linear_combination -(x - s) * hab
      rw [hrat'] at h
      linarith [sq_nonneg (x - s)]

/-- Lower bound on the lower median when the maximum degree is at most `k² + 1`.
The sum of shifted logarithms is nonnegative by the integral characteristic
polynomial. The fourth moment excludes equality in the quadratic bound. -/
theorem mohar_lower_bound_perfect_square {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ k ^ 2 + 1) :
    -(k : ℝ) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  let K : ℝ := k
  let d := k ^ 2 + 1
  let D : ℝ := d
  let s := Real.sqrt D
  let H := 2 * K * s + 2 * Real.log (s + K)
  have hk' : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hD : D = K ^ 2 + 1 := by simp [D, d, K]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = K ^ 2 + 1 := (Real.sq_sqrt (by rw [hD]; positivity)).trans hD
  have hH : 0 ≤ H := by
    have h := Real.log_nonneg (show 1 ≤ s + K by linarith)
    dsimp [H]
    positivity
  have hlog : 0 ≤ ∑ v, Real.log (K + eigenvalue G v) := by
    let p : Fin 1 → ℤ[X] := fun _ => X + C (k : ℤ)
    have hm (i : Fin 1) : (p i).Monic := monic_X_add_C _
    have hp (i : Fin 1) : (p i).natDegree = 1 := natDegree_X_add_C _
    have hi (i : Fin 1) : Irreducible ((p i).map (Int.castRingHom ℚ)) := by
      apply ((hm i).map _).irreducible_of_degree_eq_one
      rw [degree_eq_natDegree ((hm i).map _).ne_zero, (hm i).natDegree_map, hp i]
      simp
    have hpos : ∀ i, 0 < (p i).natDegree := fun i => by rw [hp i]; decide
    have ht := sum_eigenvalue_logs_nonneg p hm hi G hpos (0 : Fin 1)
    simpa [p, K, add_comm] using ht
  apply lower_median_of_neg_tail_lt G
  by_contra! hcard
  change Fintype.card V ≤ 2 * Fintype.card {v : V // eigenvalue G v < -K} at hcard
  have hcount : (Fintype.card V : ℝ) ≤
      2 * (Fintype.card {v : V // eigenvalue G v < -K} : ℝ) := by exact_mod_cast hcard
  have hpen :
      (∑ v : V, if eigenvalue G v < -K then H else 0) =
        H * (Fintype.card {v : V // eigenvalue G v < -K} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  have hnot : ∃ v, eigenvalue G v ^ 2 ≠ D := by
    by_contra! h
    have hm := sum_eigenvalue_moment_bound G d
    change (∑ i, ((4 * D - 1) * eigenvalue G i ^ 2 - eigenvalue G i ^ 4)) ≤ _ at hm
    simp only [show ∀ i, eigenvalue G i ^ 4 = D ^ 2 from fun i => by rw [← h i]; ring,
      h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hD1 : 1 < D := by nlinarith [sq_nonneg (K - 1)]
    have hcalc : 2 * D ^ 2 < (4 * D - 1) * D - D ^ 2 := by
      nlinarith [mul_pos (show 0 < D by linarith) (show 0 < D - 1 by linarith)]
    change _ ≤ 2 * D ^ 2 * _ at hm
    linarith [mul_lt_mul_of_pos_right hcalc hn]
  obtain ⟨v, hv⟩ := hnot
  have hstrict : 0 < ∑ w : V, (eigenvalue G w - if eigenvalue G w < -K then -s else s) ^ 2 / 4 := by
    apply Finset.sum_pos' (fun w _ => by positivity)
    refine ⟨v, Finset.mem_univ _, ?_⟩
    have hne : eigenvalue G v - (if eigenvalue G v < -K then -s else s) ≠ 0 := by
      intro he
      apply hv
      have he' := sub_eq_zero.mp he
      rw [he']
      split <;> nlinarith
    exact div_pos (sq_pos_of_ne_zero hne) (by norm_num)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    shifted_log_bound K s (eigenvalue G w) hk' hs hs2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_eigenvalue] at hsum
  rw [hpen] at hsum
  have htwo := sum_eigenvalue_sq_le G hdeg
  change _ ≤ D * _ at htwo
  have hmass := mul_le_mul_of_nonneg_left hcount hH
  dsimp [H] at hmass hsum
  rw [show s ^ 2 = D by linarith] at hsum
  simp only [← Finset.sum_div] at hsum hstrict
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end MoharGeneral
