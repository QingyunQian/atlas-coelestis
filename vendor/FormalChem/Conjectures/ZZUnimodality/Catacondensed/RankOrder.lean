import Conjectures.ZZUnimodality.ShiftedUnimodality.ShiftedWindow

namespace ZZCatacondensedUnimod
open Polynomial

def rankCoeff (P : ℕ[X]) (i : ℤ) : ℝ := if 0 ≤ i then P.coeff i.toNat else 0

theorem rank_nonneg (P : ℕ[X]) (i : ℤ) : 0 ≤ rankCoeff P i := by
  unfold rankCoeff; split <;> positivity

theorem rankCoeff_nat (P : ℕ[X]) (i : ℕ) : rankCoeff P i = P.coeff i := by simp [rankCoeff]

theorem rankCoeff_add (P Q : ℕ[X]) (i : ℤ) :
    rankCoeff (P+Q) i = rankCoeff P i + rankCoeff Q i := by
  unfold rankCoeff; split <;> simp

theorem rankCoeff_X_mul (P : ℕ[X]) (i : ℤ) :
    rankCoeff (X*P) i = rankCoeff P (i-1) := by
  cases i with
  | ofNat n => cases n <;> simp [rankCoeff, coeff_X_mul]; omega
  | negSucc n => simp [rankCoeff]

theorem rankCoeff_natCast_mul (m : ℕ) (P : ℕ[X]) (i : ℤ) :
    rankCoeff (m*P) i = m * rankCoeff P i := by
  change rankCoeff (C m*P) i = _
  unfold rankCoeff; split <;> simp

theorem rankCoeff_sum {α : Type*} (s : Finset α) (f : α → ℕ[X]) (i : ℤ) :
    rankCoeff (∑ x ∈ s, f x) i = ∑ x ∈ s, rankCoeff (f x) i := by
  classical
  simp only [rankCoeff, finsetSum_coeff, Nat.cast_sum]
  split <;> simp

def StrongLogConcave (P : ℕ[X]) : Prop := ∀ i j : ℤ, i ≤ j →
  rankCoeff P (i-1)*rankCoeff P (j+1) ≤ rankCoeff P i * rankCoeff P j

noncomputable def linearFactor (m : ℕ) : ℕ[X] := 1 + (m:ℕ[X])*(1+X)

theorem factor_update (m : ℕ) (P : ℕ[X]) (i : ℤ) :
    rankCoeff (linearFactor m*P) i = (1+(m:ℝ))*rankCoeff P i + m*rankCoeff P (i-1) := by
  have eq : linearFactor m*P = ((1+m:ℕ):ℕ[X])*P + (m:ℕ[X])*(X*P) := by
    unfold linearFactor; push_cast; ring
  rw [eq,rankCoeff_add,rankCoeff_natCast_mul,rankCoeff_natCast_mul,rankCoeff_X_mul,Nat.cast_add,Nat.cast_one]

theorem linearFactor_logConcave {P : ℕ[X]} (h : StrongLogConcave P) (m : ℕ) :
    StrongLogConcave (linearFactor m*P) := by
  intro i j hij
  simp only [factor_update, add_sub_cancel_right]
  have e₁ := h i j hij
  have e₂ := h (i-1) (j-1) (by omega)
  have e₃ := h (i-1) j (by omega)
  simp only [sub_add_cancel] at e₂
  have e₄ : rankCoeff P (i-1)*rankCoeff P j ≤ rankCoeff P i * rankCoeff P (j-1) := by
    rcases hij.eq_or_lt with rfl|hlt
    · rw [mul_comm]
    · simpa only [sub_add_cancel] using h i (j-1) (by omega)
  have em : (0:ℝ) ≤ m := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left e₁ (sq_nonneg (1+(m:ℝ))),
    mul_le_mul_of_nonneg_left e₂ (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left (e₃.trans e₄) (mul_nonneg (by positivity : (0:ℝ) ≤ 1+m) em)]

theorem product_logConcave (ms : List ℕ) : StrongLogConcave ((ms.map linearFactor).prod) := by
  induction ms with
  | nil =>
    intro i j hij
    simp only [List.map_nil, List.prod_nil]
    by_cases hi : i = 1
    · subst i
      have hj : 0 ≤ j+1 := by omega
      have hn : (j+1).toNat ≠ 0 := by omega
      simp [rankCoeff, hj, coeff_one, hn]
    · have zero : rankCoeff (1:ℕ[X]) (i-1) = 0 := by
        unfold rankCoeff; split
        next h => simp [coeff_one]; omega
        next => rfl
      rw [zero,zero_mul]; exact mul_nonneg (rank_nonneg ..) (rank_nonneg ..)
  | cons m ms ih => exact linearFactor_logConcave ih m

/-- Last-coordinate coupling in cross-product form. A and B are the
unmarked and marked fibers, with respective multiplicities a and b. -/
theorem fiber_ratio_step {vp v vn a0 ap bm b0 a b : ℝ}
    (hv : 0 < v) (hn : 0 ≤ vn) (hp : 0 ≤ vp) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lc : vp*vn ≤ v*v)
    (ra : ap*v ≤ a0*vn) (rb : b0*vp ≤ bm*v)
    (order : a*b0 ≤ b*a0) :
    (ap+b0)*(a*v+b*vp) ≤ (a0+bm)*(a*vn+b*v) := by
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [mul_le_mul_of_nonneg_right ra (mul_nonneg ha hv.le),
    mul_le_mul_of_nonneg_right rb (mul_nonneg hb hv.le),
    mul_le_mul_of_nonneg_right ra (mul_nonneg hb hp),
    mul_le_mul_of_nonneg_right rb (mul_nonneg ha hn),
    mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr lc)]

end ZZCatacondensedUnimod
