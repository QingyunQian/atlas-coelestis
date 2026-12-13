import Conjectures.ZZUnimodality.ShiftedUnimodality.ShiftedWindow
import Conjectures.ZZUnimodality.ShiftedUnimodality.SmallOrderArithmetic

namespace ZZUnimodalityProof
open Polynomial
noncomputable section

def gapValue (k w : ℕ) (f : ℕ → ℕ) : ℤ :=
  64*(f k : ℤ)-w*(f (k-1) : ℤ)-(64-w : ℕ)*(f (k+1) : ℤ)

def fiberGap (k w j m : ℕ) := gapValue k w (fiberCoeff j m)

/-- The empty choice gives zero; a present outside set contributes at least this minimum. -/
def worst (d k w j : ℕ) : ℤ :=
  if d < j then 0 else (List.range (d-j+1)).foldl (fun v m => min v (fiberGap k w j m)) 0

def uniformBound (d k w : ℕ) : ℤ :=
  fiberGap k w 0 d + ((List.range (24-d)).map fun i =>
    (Nat.fast_choose (24-d) (i+1) : ℤ)*worst d k w (i+1)).sum

private def witnesses : List (List Nat) := [
  [],
  [],
  [],
  [0],
  [64],
  [64, 0],
  [64, 23],
  [64, 32, 0],
  [64, 64, 22],
  [64, 64, 30, 0],
  [64, 64, 35, 21],
  [64, 64, 58, 26, 0],
  [64, 64, 64, 30, 0],
  [64, 64, 64, 36, 14, 0],
  [64, 64, 64, 64, 18, 0],
  [64, 64, 64, 64, 24, 0, 0],
  [64, 64, 64, 64, 48, 0, 0],
  [64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 11, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0, 0]]

private def witness (d k : ℕ) := ((witnesses[d]?.getD [])[k-1]?).getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bounds_table : ∀ d : Fin 25, ∀ k : Fin 13, 0 < k.val → 2*k.val+1 < d.val →
    witness d.val k.val ≤ 64 ∧ 0 < uniformBound d.val k.val (witness d.val k.val) := by
  decide +kernel

theorem uniform_fiber_witness {d k : ℕ} (hd : d ≤ 24) (hk : 0 < k) (hu : 2*k+1 < d) :
    ∃ w ≤ 64, 0 < uniformBound d k w :=
  ⟨_,bounds_table ⟨d,by omega⟩ ⟨k,by omega⟩ hk hu⟩

private theorem fold_min_le (f : ℕ → ℤ) (l : List ℕ) (v : ℤ) :
    l.foldl (fun u m => min u (f m)) v ≤ v ∧
      ∀ i ∈ l, l.foldl (fun u m => min u (f m)) v ≤ f i := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨le,all⟩ := ih (min v (f a))
    refine ⟨le.trans (min_le_left ..),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact le.trans (min_le_right ..)
    · exact all i e

theorem worst_nonpos (d k w j : ℕ) : worst d k w j ≤ 0 := by
  unfold worst; split
  · exact le_rfl
  · exact (fold_min_le _ _ _).1

theorem worst_le {j m d : ℕ} (k w : ℕ) (hm : j+m ≤ d) : worst d k w j ≤ fiberGap k w j m := by
  unfold worst; split
  · omega
  · exact (fold_min_le _ _ _).2 _ (List.mem_range.mpr (by omega))

def fiberPoly (j m : ℕ) : ℕ[X] := (X+1)^j*(X+2)^m

theorem list_range_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem fiber_coefficient (j m k : ℕ) : (fiberPoly j m).coeff k = fiberCoeff j m k := by
  unfold fiberPoly fiberCoeff
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_X_add_one_pow, show (2:ℕ[X]) = C 2 from rfl, coeff_X_add_C_pow, Nat.cast_id]
  rw [list_range_sum]
  change _ = ∑ i ∈ Finset.range (min j k+1), chooseFast j i*chooseFast m (k-i)*2^(m-(k-i))
  simp only [choose_fast_eq]
  calc
    _ = ∑ i ∈ Finset.range (min j k+1), j.choose i*(2^(m-(k-i))*m.choose (k-i)) := by
      apply (Finset.sum_subset (Finset.range_mono (by omega)) _).symm
      intro i hi ho; simp only [Finset.mem_range] at hi ho
      rw [Nat.choose_eq_zero_of_lt (by omega : j<i)]; simp
    _ = _ := by apply Finset.sum_congr rfl; intros; ring

theorem unimodal_of_no_reascent (P : ℕ[X])
    (step : ∀ k, P.coeff (k+1) ≤ P.coeff k → P.coeff (k+2) ≤ P.coeff (k+1)) :
    WeaklyUnimodal P := by
  classical
  have ex : ∃ k, P.coeff (k+1) ≤ P.coeff k := ⟨P.natDegree,
    by rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]; exact Nat.zero_le _⟩
  refine ⟨Nat.find ex, fun k hk => le_of_not_ge (Nat.find_min ex hk), ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact Nat.find_spec ex
  | succ i _ ih => exact step i ih

end
end ZZUnimodalityProof
