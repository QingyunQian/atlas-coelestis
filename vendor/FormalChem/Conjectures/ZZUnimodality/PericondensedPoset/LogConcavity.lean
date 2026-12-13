import Conjectures.ZZUnimodality.PericondensedPoset.Pinned
import Conjectures.ZZUnimodality.PericondensedPoset.Examples

open Polynomial
namespace ZZPericondensedPoset
noncomputable section

private def seq (p : ℕ[X]) : ℤ → ℕ
  | .ofNat n => p.coeff n
  | .negSucc _ => 0

private def Cross (p : ℕ[X]) := ∀ i j : ℤ, i ≤ j →
  seq p i * seq p (j+1) ≤ seq p (i+1) * seq p j

private theorem seq_mul_linear (p : ℕ[X]) (a b : ℕ) (z : ℤ) :
    seq (p*(C a + C b * X)) z = a*seq p z + b*seq p (z-1) := by
  cases z with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero =>
      change (p*(C a+C b*X)).coeff 0 = a*p.coeff 0 + b*0
      simp [mul_add,←mul_assoc,Nat.mul_comm]
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by change ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ); push_cast; omega]
      change (p*(C a + C b*X)).coeff (n+1) = a*p.coeff (n+1) + b*p.coeff n
      simp [mul_add, ← mul_assoc,coeff_mul_X,Nat.mul_comm]

private theorem cross_mul (p : ℕ[X]) (h : Cross p) (a b : ℕ) : Cross (p*(C a+C b*X)) := by
  intro i j hij
  by_cases he : i = j
  · subst j; exact (Nat.mul_comm _ _).le
  have hi := h i j hij
  have hp := h (i-1) (j-1) (by omega)
  have hm := h (i-1) j (by omega)
  have hn := h i (j-1) (by omega)
  simp only [sub_add_cancel] at hp hm hn
  have hx := hm.trans hn
  simp only [seq_mul_linear,add_sub_cancel_right]
  nlinarith [Nat.mul_le_mul_left (a*a) hi, Nat.mul_le_mul_left (b*b) hp, Nat.mul_le_mul_left (a*b) hx]

private theorem cross_one : Cross 1 := by
  have eqv (i : ℤ) : seq 1 i = if i = 0 then 1 else 0 := by
    cases i with
    | negSucc n => simp [seq]
    | ofNat n => simp [seq,coeff_one]
  intro i j hij
  simp only [eqv]
  split_ifs <;> omega

private theorem cross_product (a b c d m n : ℕ) :
    Cross ((C a + C b*X)^m*(C c+C d*X)^n) := by
  have grow (p : ℕ[X]) (hp : Cross p) (x y k : ℕ) : Cross (p*(C x + C y*X)^k) := by
    induction k with
    | zero => simpa using hp
    | succ k ih => simpa only [pow_succ,← mul_assoc] using cross_mul _ ih x y
  apply grow
  simpa using grow 1 cross_one a b m

private theorem shape_of_cross {p : ℕ[X]} (h : Cross p) :
    (∀ k : ℕ, p.coeff k * p.coeff (k+2) ≤ p.coeff (k+1)^2) ∧ WeaklyUnimodal p := by
  constructor
  · intro k
    have he := h (k : ℤ) ((k+1 : ℕ) : ℤ) (by omega)
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,← Nat.cast_add] at he
    have hs (r : ℕ) : seq p (r : ℤ) = p.coeff r := rfl
    simpa only [hs,pow_two] using he
  · classical
    by_cases hd : ∃ k, p.coeff (k+1) < p.coeff k
    · let m := Nat.find hd
      refine ⟨m,fun k hk => le_of_not_gt (Nat.find_min hd hk),?_⟩
      intro k hk
      have hm : p.coeff (m+1) < p.coeff m := Nat.find_spec hd
      have hmk : p.coeff m * p.coeff (k+1) ≤ p.coeff (m+1) * p.coeff k := h m k (by exact_mod_cast hk)
      by_contra! hr
      exact (not_lt_of_ge hmk) ((Nat.mul_le_mul_right _ hm.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left hr (by omega)))
    · refine ⟨p.natDegree, fun k _ => le_of_not_gt (fun h => hd ⟨k,h⟩),fun k hk => ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+1)]
      exact Nat.zero_le _

theorem pinned_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedPoly ℕ n).coeff k * (pinnedPoly ℕ n).coeff (k+2) ≤ (pinnedPoly ℕ n).coeff (k+1)^2) ∧
    WeaklyUnimodal (pinnedPoly ℕ n) := by
  apply shape_of_cross
  simpa [pinnedPoly] using cross_product 1 2 1 1 2 n

theorem pinnedZZ_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedZZ ℕ n).coeff k * (pinnedZZ ℕ n).coeff (k+2) ≤ (pinnedZZ ℕ n).coeff (k+1)^2) ∧
    WeaklyUnimodal (pinnedZZ ℕ n) := by
  apply shape_of_cross
  simpa [pinnedZZ] using cross_product 3 2 2 1 2 n

end
end ZZPericondensedPoset
