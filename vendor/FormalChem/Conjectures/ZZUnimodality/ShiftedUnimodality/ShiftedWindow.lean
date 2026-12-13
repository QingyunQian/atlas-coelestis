import Conjectures.ZZUnimodality.ShiftedUnimodality.ForestPrefix
import Conjectures.ZZUnimodality.HexagonalSystems.RightHalfMonotone

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

def WeaklyUnimodal (P : ℕ[X]) : Prop :=
  ∃ m : ℕ, (∀ k < m, P.coeff k ≤ P.coeff (k+1)) ∧
    ∀ k, m ≤ k → P.coeff (k+1) ≤ P.coeff k

theorem shifted_prefix {P : ℕ[X]} {n : ℕ} (pre : Prefix n P) (k : ℕ) :
    let b := (P.comp (X+1)).coeff
    n*b k ≤ 4*(k+1)*b (k+1)+3*k*b k := by
  obtain ⟨E,hE⟩ := pre
  have eq := congrArg (fun p : ℕ[X] => p.comp (X+1)) hE
  simp only [add_comp,mul_comp,C_comp,one_comp,ofNat_comp,X_comp] at eq
  let S := P.comp (X+1)
  have der : derivative S = P.derivative.comp (X+1) := by simp [S,derivative_comp]
  rw [← der] at eq
  have e : C n*S+E.comp (X+1) = 4*derivative S+3*(X*derivative S) := by rw [eq]; ring
  have hc := congrArg (fun p : ℕ[X] => p.coeff k) e
  simp only [coeff_add,coeff_C_mul,coeff_ofNat_mul,coeff_derivative] at hc
  change n*S.coeff k ≤ 4*(k+1)*S.coeff (k+1)+3*k*S.coeff k
  cases k with
  | zero => simp at hc ⊢; omega
  | succ k => rw [coeff_X_mul,coeff_derivative] at hc; push_cast at hc; nlinarith

theorem forest_increasing_prefix (F : RForest) {k : ℕ} (hk : k < (forestOrder F+3)/7) :
    ((forestPoly F).comp (X+1)).coeff k ≤ ((forestPoly F).comp (X+1)).coeff (k+1) := by
  have h := shifted_prefix (forest_prefix F) k
  let b := ((forestPoly F).comp (X+1)).coeff
  change forestOrder F*b k ≤ 4*(k+1)*b (k+1)+3*k*b k at h
  have e := Nat.mul_le_mul_right (b k) (show 4*(k+1)+3*k ≤ forestOrder F by omega)
  have h' : (4*(k+1))*b k ≤ (4*(k+1))*b (k+1) := by nlinarith only [e,h]
  exact Nat.le_of_mul_le_mul_left h' (by omega)

private theorem cross_sum (s : Finset ℕ) (a b f : ℕ → ℤ)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → a j*b i ≤ a i*b j) (hf : Monotone f) :
    (∑ i ∈ s, a i*f i)*(∑ i ∈ s, b i) ≤ (∑ i ∈ s, a i)*(∑ i ∈ s, b i*f i) := by
  have pair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      0 ≤ (a i*b j-a j*b i)*(f j-f i) := by
    rcases le_total i j with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hab i hi j hj h)) (sub_nonneg.mpr (hf h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hab j hj i hi h)) (sub_nonpos.mpr (hf h))
  have nn := Finset.sum_nonneg (s := s) (fun i hi => Finset.sum_nonneg (s := s) (pair i hi))
  have aux (i j : ℕ) : (a i*b j-a j*b i)*(f j-f i) =
      a i*(b j*f j) + (b i*f i)*a j - (a i*f i)*b j - b i*(a j*f j) := by ring
  simp only [aux,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at nn
  linarith only [nn]

/-- Binomial translation preserves likelihood-ratio order, stated without
division so that zero coefficients and unequal supports are covered. -/
theorem shifted_ratio_order (P D : ℕ[X])
    (rat : ∀ i j, i ≤ j → P.coeff j*D.coeff i ≤ P.coeff i*D.coeff j) (k : ℕ) :
    (P.comp (X+1)).coeff (k+1)*(D.comp (X+1)).coeff k ≤
      (P.comp (X+1)).coeff k*(D.comp (X+1)).coeff (k+1) := by
  classical
  let s := P.support ∪ D.support
  let v (Q : ℕ[X]) (i : ℕ) : ℤ := (Q.coeff i : ℤ)*i.choose k
  let f (i : ℕ) : ℤ := (i-k : ℕ)
  have sum_eq (Q : ℕ[X]) (hq : Q.support ⊆ s) (j : ℕ) :
      ∑ i ∈ s, (Q.coeff i : ℤ)*i.choose j = ((Q.comp (X+1)).coeff j : ℤ) := by
    rw [ZZUnimodality.coeff_shift]
    push_cast
    apply (Finset.sum_subset hq _).symm
    intro i _ hi
    simp [notMem_support_iff.mp hi]
  have weighted (Q : ℕ[X]) (hq : Q.support ⊆ s) :
      ∑ i ∈ s, v Q i*f i = ((Q.comp (X+1)).coeff (k+1) : ℤ)*(k+1) := by
    rw [← sum_eq Q hq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have e : (i.choose (k+1) : ℤ)*(k+1) = (i.choose k : ℤ)*(i-k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq i k
    dsimp [v,f]; linear_combination -(Q.coeff i : ℤ)*e
  have e := cross_sum s (v P) (v D) f (fun i _ j _ hij => by
    dsimp [v]
    have r : (P.coeff j : ℤ)*D.coeff i ≤ (P.coeff i : ℤ)*D.coeff j := by exact_mod_cast rat i j hij
    have fac : (0:ℤ) ≤ (j.choose k : ℤ)*i.choose k := by positivity
    linarith only [mul_le_mul_of_nonneg_right r fac])
    (fun _ _ hij => by dsimp [f]; exact_mod_cast Nat.sub_le_sub_right hij k)
  have hp : P.support ⊆ s := Finset.subset_union_left
  have hd : D.support ⊆ s := Finset.subset_union_right
  rw [weighted P hp, weighted D hd] at e
  change _ * (∑ i ∈ s, (D.coeff i : ℤ)*i.choose k) ≤
    (∑ i ∈ s, (P.coeff i : ℤ)*i.choose k)*_ at e
  rw [sum_eq D hd,sum_eq P hp] at e
  have hk : (0:ℤ) < (k+1 : ℕ) := by positivity
  have res : ((P.comp (X+1)).coeff (k+1) : ℤ)*(D.comp (X+1)).coeff k ≤
      ((P.comp (X+1)).coeff k : ℤ)*(D.comp (X+1)).coeff (k+1) := by
    apply (mul_le_mul_iff_left₀ hk).mp
    push_cast
    linarith only [e]
  exact_mod_cast res

end
end ZZUnimodalityProof
