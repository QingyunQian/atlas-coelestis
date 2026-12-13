import Mathlib

open Finset Polynomial
open scoped BigOperators

namespace ZZPericondensedPoset
noncomputable section
universe u
variable {P : Type u} [PartialOrder P] [Fintype P]

abbrev OrderIdeal (P : Type*) [PartialOrder P] := LowerSet P
abbrev Antichain (P : Type*) [PartialOrder P] := {s : Finset P // IsAntichain (· ≤ ·) (s : Set P)}
instance : Fintype (Antichain P) := by classical exact Fintype.ofFinite _
instance : Finite (OrderIdeal P) := Finite.of_injective _ (SetLike.coe_injective (A := LowerSet P))
instance : Fintype (OrderIdeal P) := Fintype.ofFinite _

def maxElems (I : OrderIdeal P) : Finset P := by classical exact {x | Maximal (· ∈ I) x}.toFinset

@[simp] theorem mem_maxElems {I : OrderIdeal P} {x : P} :
    x ∈ maxElems I ↔ Maximal (· ∈ I) x := by classical exact Set.mem_toFinset

def idealMax (I : OrderIdeal P) : Antichain P :=
  ⟨maxElems I, by simpa only [maxElems, Set.coe_toFinset] using
    setOfPred_maximal_antichain (· ∈ I)⟩

def antichainEquivOrderIdeal : Antichain P ≃ OrderIdeal P where
  toFun A := lowerClosure (A.val : Set P)
  invFun := idealMax
  left_inv A := by
    apply Subtype.ext
    ext x
    exact mem_maxElems.trans A.property.maximal_mem_lowerClosure_iff_mem
  right_inv I := by
    ext x
    change (∃ y ∈ maxElems I, x ≤ y) ↔ x ∈ I
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact I.lower hxy (mem_maxElems.mp hy).prop
    · intro hx
      obtain ⟨y, hxy, hy⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ I) x hx
      exact ⟨y, mem_maxElems.mpr hy, hxy⟩

variable (P) in
def antichainPoly : ℕ[X] := ∑ A : Antichain P, X ^ A.val.card

variable (P) in
def cubePoly : ℕ[X] := ∑ I : OrderIdeal P, (1 + X) ^ (maxElems I).card

variable (P) in
def width : ℕ := univ.sup (fun A : Antichain P => A.val.card)

theorem cubePoly_eq_antichainPoly_shift : cubePoly P = (antichainPoly P).comp (X + 1) := by
  classical
  rw [antichainPoly, Polynomial.sum_comp]
  simp only [pow_comp, X_comp]
  exact (antichainEquivOrderIdeal.symm.sum_comp (fun A : Antichain P => (1 + X : ℕ[X]) ^ A.val.card)).trans
    (by simp [add_comm])

theorem antichainPoly_coeff (k : ℕ) : (antichainPoly P).coeff k =
    Fintype.card {A : Antichain P // A.val.card = k} := by
  classical
  simp [antichainPoly, coeff_X_pow, Fintype.card_subtype, eq_comm]

theorem antichainPoly_coeff_zero : (antichainPoly P).coeff 0 = 1 := by
  classical
  rw [antichainPoly_coeff, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨∅, by simp⟩, rfl⟩, ?_⟩
  intro a
  exact Subtype.ext (Subtype.ext (card_eq_zero.mp a.property))

private theorem exists_antichain_card {k : ℕ} (hk : k ≤ width P) :
    ∃ A : Antichain P, A.val.card = k := by
  classical
  have h : (univ : Finset (Antichain P)).Nonempty := ⟨⟨∅, by simp⟩, mem_univ _⟩
  obtain ⟨A, _, ha⟩ := sup_mem_of_nonempty (f := fun A : Antichain P => A.val.card) h
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (s := A.val) (by change A.val.card = width P at ha; rwa [ha])
  exact ⟨⟨S, A.property.subset hS⟩, hs⟩

theorem antichainPoly_coeff_pos_of_le_width {k : ℕ} (hk : k ≤ width P) :
    0 < (antichainPoly P).coeff k := by
  rw [antichainPoly_coeff, Fintype.card_pos_iff]
  obtain ⟨a, ha⟩ := exists_antichain_card hk
  exact ⟨⟨a, ha⟩⟩

theorem cubePoly_coeff (k : ℕ) : (cubePoly P).coeff k =
    ∑ A : Antichain P, A.val.card.choose k := by
  rw [cubePoly_eq_antichainPoly_shift, antichainPoly, Polynomial.sum_comp, finsetSum_coeff]
  simp [coeff_X_add_one_pow]

theorem cubePoly_right_half_strict_anti {k : ℕ} (hk : k < width P) (hhalf : width P ≤ 2*k+1) :
    (cubePoly P).coeff (k+1) < (cubePoly P).coeff k := by
  classical
  rw [cubePoly_coeff, cubePoly_coeff]
  apply sum_lt_sum
  · intro A _
    have ha : A.val.card ≤ width P := le_sup (f := fun A : Antichain P => A.val.card) (mem_univ A)
    have h := Nat.choose_succ_right_eq A.val.card k
    have hle : A.val.card - k ≤ k + 1 := by omega
    exact Nat.le_of_mul_le_mul_right (h.trans_le (Nat.mul_le_mul_left _ hle)) (by omega)
  · obtain ⟨A, hA⟩ := exists_antichain_card hk.le
    exact ⟨A, mem_univ _, by simp [hA]⟩

end
end ZZPericondensedPoset
