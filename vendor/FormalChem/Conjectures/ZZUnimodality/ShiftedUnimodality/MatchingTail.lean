import Conjectures.ZZUnimodality.ShiftedUnimodality.ShiftedWindow

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

def matchingPoly (a b : ℕ) : ℕ[X] := (1+2*X)^a*(1+X)^b
def markedMatching (a b : ℕ) : ℕ[X] := (3+2*X)^a*(2+X)^b

theorem shift_matching (a b : ℕ) : (matchingPoly a b).comp (X+1) = markedMatching a b := by
  simp [matchingPoly,markedMatching]; ring

private theorem markedEuler (a b : ℕ) :
    C (a+b)*markedMatching a b = X*(markedMatching a b).derivative +
      C a*(3*markedMatching (a-1) b) + C b*(2*markedMatching a (b-1)) := by
  unfold markedMatching
  simp only [derivative_mul,derivative_pow]
  cases a <;> cases b <;> simp [pow_succ] <;> ring

private theorem marked_factor (P : ℕ[X]) (a b k : ℕ) :
    ((C a+C b*X)*P).coeff (k+1) = a*P.coeff (k+1)+b*P.coeff k := by
  rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul]

theorem matching_tail (a b k : ℕ) (hk : 6*a+5*b ≤ 15*k) :
    (markedMatching a b).coeff (k+1) ≤ (markedMatching a b).coeff k := by
  have e₁ : a*(markedMatching a b).coeff (k+1) ≤ 5*a*(markedMatching (a-1) b).coeff k := by
    cases a with
    | zero => simp
    | succ a =>
      have ih := matching_tail a b k (by omega)
      have fac : markedMatching (a+1) b = (C 3+C 2*X)*markedMatching a b := by
        unfold markedMatching; rw [pow_succ]; change _ = (3+2*X)*_; ring
      rw [fac,marked_factor,Nat.add_sub_cancel]
      nlinarith only [mul_le_mul_of_nonneg_left ih (Nat.zero_le (a+1)),ih]
  have e₂ : b*(markedMatching a b).coeff (k+1) ≤ 3*b*(markedMatching a (b-1)).coeff k := by
    cases b with
    | zero => simp
    | succ b =>
      have ih := matching_tail a b k (by omega)
      have fac : markedMatching a (b+1) = (C 2+C 1*X)*markedMatching a b := by
        unfold markedMatching; rw [pow_succ]; change _ = (2+1*X)*_; ring
      rw [fac,marked_factor,Nat.add_sub_cancel]
      nlinarith only [mul_le_mul_of_nonneg_left ih (Nat.zero_le (b+1)),ih]
  have deriv : (X*(markedMatching a b).derivative).coeff k = k*(markedMatching a b).coeff k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have eu := congrArg (fun P : ℕ[X] => P.coeff k) (markedEuler a b)
  simp only [coeff_C_mul,coeff_add,coeff_ofNat_mul,deriv] at eu
  rcases Nat.eq_zero_or_pos (9*a+10*b) with eq|p
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,markedMatching,coeff_one]
  · apply Nat.le_of_mul_le_mul_left (c := 9*a+10*b) _ p
    nlinarith only [e₁,e₂,eu,Nat.mul_le_mul_right ((markedMatching a b).coeff k) hk]
termination_by a+b

private theorem shift_pos {P : ℕ[X]} {j k : ℕ} (hp : 0 < P.coeff j) (hk : k ≤ j) :
    0 < (P.comp (X+1)).coeff k := by
  rw [ZZUnimodality.coeff_shift]
  exact lt_of_lt_of_le (Nat.mul_pos hp (Nat.choose_pos hk))
    (Finset.single_le_sum (f := fun i => P.coeff i*i.choose k) (by intros; omega)
      (mem_support_iff.mpr hp.ne'))

theorem dominated_tail (P : ℕ[X]) (a b k : ℕ)
    (rat : ∀ i j, i ≤ j → P.coeff j*(matchingPoly a b).coeff i ≤ P.coeff i*(matchingPoly a b).coeff j)
    (hk : 6*a+5*b ≤ 15*k) :
    (P.comp (X+1)).coeff (k+1) ≤ (P.comp (X+1)).coeff k := by
  have ratio := shifted_ratio_order P _ rat k
  rw [shift_matching] at ratio
  have tail := matching_tail a b k hk
  by_cases pos : 0 < (markedMatching a b).coeff k
  · apply Nat.le_of_mul_le_mul_right _ pos
    exact ratio.trans (Nat.mul_le_mul_left _ tail)
  · suffices (P.comp (X+1)).coeff (k+1)=0 by omega
    rw [ZZUnimodality.coeff_shift]; apply Finset.sum_eq_zero
    intro j hj
    have p := Nat.pos_of_ne_zero (mem_support_iff.mp hj)
    have r := rat 0 j (Nat.zero_le _)
    have const : (matchingPoly a b).coeff 0 = 1 := by
      simp [matchingPoly,coeff_zero_eq_eval_zero]
    rw [const,mul_one] at r
    have dp : 0 < (matchingPoly a b).coeff j := by
      by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at r; omega
    by_cases le : k ≤ j
    · have q := shift_pos dp le
      rw [shift_matching] at q; contradiction
    · rw [Nat.choose_eq_zero_of_lt (by omega),mul_zero]

end
end ZZUnimodalityProof
