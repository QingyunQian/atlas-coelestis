import Conjectures.ZZUnimodality.Catacondensed.RankOrder
import Conjectures.ZZUnimodality.Catacondensed.CliqueExpansion

namespace ZZCatacondensedUnimod
open Polynomial
variable {V : Type*} [DecidableEq V]

inductive CliquePartition (G : SimpleGraph V) : List (Finset V) → Finset V → Prop
  | nil : CliquePartition G [] ∅
  | cons {ds R} (D : Finset V) (cl : G.IsClique ↑D) (dis : Disjoint D R)
      (tail : CliquePartition G ds R) : CliquePartition G (D::ds) (D ∪ R)

noncomputable def comparisonPoly (ds : List (Finset V)) :=
  ((ds.map Finset.card).map linearFactor).prod

private theorem partial_ratio {G : SimpleGraph V} {ds R} (cover : CliquePartition G ds R)
    (U : Finset V) (i : ℤ) :
    let v := rankCoeff (comparisonPoly ds)
    let b := rankCoeff (partialPoly G R U)
    b i ≤ v i ∧ b (i+1)*v i ≤ b i*v (i+1) := by
  classical
  induction cover generalizing i U with
  | nil =>
    simp only [partialPoly, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
      Finset.card_empty,pow_zero,comparisonPoly,List.map_nil,List.prod_nil]
    split
    · exact ⟨le_rfl,by rw [mul_comm]⟩
    · simp [rankCoeff]; split <;> simp
  | @cons ds R D cl dis _ ih =>
    let v := rankCoeff (comparisonPoly ds)
    let f := rankCoeff (partialPoly G R U)
    let Q := ∑ x ∈ D, partialPoly G R (insert x U)
    let g := rankCoeff Q
    let m : ℝ := D.card
    have gsum j : g j = ∑ x ∈ D, rankCoeff (partialPoly G R (insert x U)) j := rankCoeff_sum ..
    have vpos j : 0 ≤ v j := rank_nonneg ..
    have gpos j : 0 ≤ g j := rank_nonneg ..
    have mpos : 0 ≤ m := by dsimp [m]; positivity
    have fj j : f j ≤ v j := (ih U j).1
    have gj j : g j ≤ m*f j := by
      rw [gsum]
      calc
        _ ≤ ∑ _x ∈ D, f j := by
          apply Finset.sum_le_sum; intro x _
          unfold rankCoeff; dsimp only [f,rankCoeff]; split
          · exact_mod_cast partialPoly_mono G R (Finset.subset_insert x U) j.toNat
          · rfl
        _ = _ := by simp [m]
    have gd j : g j ≤ m*v j := (gj j).trans (mul_le_mul_of_nonneg_left (fj j) mpos)
    have fr j : f (j+1)*v j ≤ f j*v (j+1) := (ih U j).2
    have gr j : g (j+1)*v j ≤ g j*v (j+1) := by
      simp only [gsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => (ih (insert x U) j).2
    have nu j : rankCoeff (partialPoly G (D ∪ R) U) j = f j+g j+g (j-1) := by
      rw [partialPoly_clique G D R U cl dis]
      change rankCoeff (partialPoly G R U+(1+X)*Q) j = _
      rw [add_mul,one_mul,rankCoeff_add,rankCoeff_add,rankCoeff_X_mul,← add_assoc]
    have de j : rankCoeff (comparisonPoly (D::ds)) j = (1+m)*v j+m*v (j-1) :=
      factor_update D.card (comparisonPoly ds) j
    simp only [nu,de,add_sub_cancel_right]
    constructor
    · linarith only [fj i, gd i, gd (i-1)]
    · have lc := product_logConcave (ds.map Finset.card) i i le_rfl
      change v (i-1)*v (i+1) ≤ v i*v i at lc
      have prev : g i*v (i-1) ≤ g (i-1)*v i := by simpa only [sub_add_cancel] using gr (i-1)
      rcases (vpos i).eq_or_lt with h|h
      · have ze : v i = 0 := h.symm
        have gz : g i = 0 := le_antisymm (by simpa [ze] using gd i) (gpos i)
        have fz : f i = 0 := le_antisymm (by simpa [ze] using fj i) (rank_nonneg ..)
        rw [ze,mul_zero] at lc
        rcases eq_zero_or_eq_zero_of_mul_eq_zero (le_antisymm lc (mul_nonneg (vpos _) (vpos _))) with z|z
        · simp only [ze,gz,fz,z,mul_zero,add_zero,zero_add]
          exact mul_nonneg (gpos _) (mul_nonneg (by positivity) (vpos _))
        · have gp : g (i+1) = 0 := le_antisymm (by simpa [z] using gd (i+1)) (gpos _)
          have fp : f (i+1) = 0 := le_antisymm (by simpa [z] using fj (i+1)) (rank_nonneg ..)
          simp [ze,gz,fp,gp,z]
      · apply fiber_ratio_step h (vpos _) (vpos _) (by positivity) mpos lc _ prev
        · linarith only [gj i]
        · linarith only [fr i,gr i]

theorem clique_partition_rank_ratio [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliquePartition G ds Finset.univ) (k : ℕ) :
    let b := ((ZZUnimodality.indepPoly G).comp (X+1)).coeff
    let v := (comparisonPoly ds).coeff
    b k ≤ v k ∧ b (k+1)*v k ≤ b k*v (k+1) := by
  have h := partial_ratio cover ∅ (k:ℤ)
  rw [partialPoly_univ] at h
  simpa only [← Nat.cast_one (R := ℤ), ← Nat.cast_add,rankCoeff_nat,← Nat.cast_mul,
    Nat.cast_le] using h

theorem clique_partition_mode_tail [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliquePartition G ds Finset.univ) (h : ℕ)
    (mode : ∀ j, (comparisonPoly ds).coeff j ≤ (comparisonPoly ds).coeff h)
    (k : ℕ) (hk : h ≤ k) :
    let b := ((ZZUnimodality.indepPoly G).comp (X+1)).coeff
    b (k+1) ≤ b k := by
  let v := (comparisonPoly ds).coeff
  let b := ((ZZUnimodality.indepPoly G).comp (X+1)).coeff
  change b (k+1) ≤ b k
  have rel := clique_partition_rank_ratio G cover k
  have next := (clique_partition_rank_ratio G cover (k+1)).1
  change b (k+1) ≤ v (k+1) at next
  change _ ∧ b (k+1)*v k ≤ b k*v (k+1) at rel
  by_cases he : h=k
  · subst k
    by_cases z : v h = 0
    · have := mode (h+1); change v (h+1) ≤ v h at this; omega
    · exact Nat.le_of_mul_le_mul_right (rel.2.trans (Nat.mul_le_mul_left _ (mode _))) (by omega)
  have lc := product_logConcave (ds.map Finset.card) ((h:ℤ)+1) k (by omega)
  rw [add_sub_cancel_right] at lc
  change rankCoeff (comparisonPoly ds) _ * _ ≤ _ * _ at lc
  simp only [← Nat.cast_one (R := ℤ), ← Nat.cast_add, rankCoeff_nat, ← Nat.cast_mul, Nat.cast_le] at lc
  change v h*v (k+1) ≤ v (h+1)*v k at lc
  have htop := mode (h+1)
  change v (h+1) ≤ v h at htop
  by_cases hz : v h = 0
  · have := mode (k+1); change v (k+1) ≤ v h at this; omega
  have tail := Nat.le_of_mul_le_mul_left (lc.trans (Nat.mul_le_mul_right _ htop)) (by omega)
  by_cases zk : v k = 0
  · omega
  exact Nat.le_of_mul_le_mul_right (rel.2.trans (Nat.mul_le_mul_left _ tail)) (by omega)

end ZZCatacondensedUnimod
