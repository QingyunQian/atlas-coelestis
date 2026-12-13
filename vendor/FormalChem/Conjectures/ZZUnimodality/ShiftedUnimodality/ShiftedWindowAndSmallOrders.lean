import Conjectures.ZZUnimodality.ShiftedUnimodality.SmallFiberBounds
import Conjectures.ZZUnimodality.ShiftedUnimodality.GraphFibers

/-!
For every finite simple graph on at most 24 vertices, `small_graph_unimodal` proves
weak unimodality of its shifted independence polynomial unconditionally. Its only
numerical certificate is the 25 × 13 fiber bound in `SmallFiberBounds`, checked by
`decide +kernel`. The graph fiber expansion turns this bound into a coefficient inequality.
-/

namespace ZZUnimodalityProof
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem gap_sum {α : Type*} (s : Finset α) (f : α → ℕ[X]) (k w : ℕ) :
    gapValue k w (∑ a ∈ s, f a).coeff = ∑ a ∈ s, gapValue k w (f a).coeff := by
  simp only [gapValue,finsetSum_coeff,Nat.cast_sum,Finset.sum_sub_distrib,Finset.mul_sum]

private theorem gap_fiber (k w j m : ℕ) : gapValue k w (fiberPoly j m).coeff = fiberGap k w j m := by
  simp only [gapValue,fiberGap,fiber_coefficient]

private theorem uniform_lower {V : Type*} (O : Finset V) {d k w : ℕ} (ho : O.card ≤ 24-d) :
    uniformBound d k w ≤ ∑ J ∈ O.powerset, (if J.card=0 then fiberGap k w 0 d else worst d k w J.card) := by
  let f (j : ℕ) : ℤ := if j=0 then fiberGap k w 0 d else worst d k w j
  change _ ≤ ∑ J ∈ O.powerset, f J.card
  rw [Finset.sum_powerset]
  simp_rw [Finset.sum_powersetCard _ _ f]
  rw [Finset.sum_range_succ', uniformBound, list_range_sum]
  simp [f,add_comm,← Nat.choose_eq_fast_choose]
  have neg j : (O.card.choose (j+1) : ℤ)*worst d k w (j+1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (worst_nonpos ..)
  calc
    _ ≤ ∑ i ∈ Finset.range (24-d), (O.card.choose (i+1) : ℤ)*worst d k w (i+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.choose_le_choose (i+1) ho) (worst_nonpos ..)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono ho) (fun i _ _ => neg i)

/-- All finite simple graphs of order at most 24 satisfy the shifted conclusion. -/
theorem small_graph_unimodal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 24) : WeaklyUnimodal ((ZZUnimodality.indepPoly G).comp (X+1)) := by
  classical
  let fam := ZZUnimodality.independentSets G
  have empty : ∅ ∈ fam := by simp [fam,ZZUnimodality.independentSets]
  obtain ⟨I,hi,maxI⟩ := Finset.exists_max_image fam Finset.card ⟨∅,empty⟩
  let d := I.card
  let O : Finset V := Finset.univ \ I
  have hd : d ≤ 24 := (Finset.card_le_univ I).trans hn
  have ho : O.card ≤ 24-d := by
    dsimp [O,d]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  let P := ZZUnimodality.indepPoly G
  have deg : P.natDegree ≤ d := by
    unfold P ZZUnimodality.indepPoly
    exact natDegree_sum_le_of_forall_le _ _ (fun J hJ => (natDegree_X_pow_le _).trans (maxI J hJ))
  let part (J : Finset V) : ℕ[X] :=
    if J ∈ fam then fiberPoly J.card (freeVertices G I J).card else 0
  have expan : P.comp (X+1) = ∑ J ∈ O.powerset, part J := graph_fiber_expansion G hi
  apply unimodal_of_no_reascent
  intro i hdec
  by_cases tail : d ≤ 2*(i+1)+1
  · exact ZZUnimodality.right_half_antitone P (i+1) (deg.trans tail)
  obtain ⟨w, hw, pos⟩ := uniform_fiber_witness hd (k := i+1) (by omega) (by omega)
  have e : 0 < gapValue (i+1) w (P.comp (X+1)).coeff := by
    rw [expan,gap_sum]
    apply pos.trans_le ((uniform_lower O ho).trans _)
    apply Finset.sum_le_sum
    intro J hJ
    have jO := Finset.mem_powerset.mp hJ
    by_cases je : J = ∅
    · subst J
      have free : freeVertices G I ∅ = I := by simp [freeVertices]
      simp [part,empty,free,d,gap_fiber]
    · have hjn : J.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr je)
      simp only [hjn, ↓reduceIte, part]
      split
      next ji =>
        rw [gap_fiber]
        apply worst_le
        have bound := maxI _ (free_union_independent hi ji)
        have dis : Disjoint J (freeVertices G I J) := Finset.disjoint_left.mpr
          (fun j hj hj' => (Finset.mem_sdiff.mp (jO hj)).2 (Finset.mem_filter.mp hj').1)
        rw [Finset.card_union_of_disjoint dis] at bound
        exact bound
      next _ => simpa [gapValue] using worst_nonpos d (i+1) w J.card
  let b := (P.comp (X+1)).coeff
  change b (i+1) ≤ b i at hdec
  change b (i+2) ≤ b (i+1)
  by_contra! bad
  change 0 < 64*(b (i+1) : ℤ)-w*(b i : ℤ)-(64-w : ℕ)*(b (i+2) : ℤ) at e
  have lower : (b (i+1) : ℤ) ≤ b i := by exact_mod_cast hdec
  have upper : (b (i+1) : ℤ) ≤ b (i+2) := by exact_mod_cast bad.le
  rw [Nat.cast_sub hw] at e
  norm_num at e
  linarith only [e, mul_le_mul_of_nonneg_left lower (by positivity : (0:ℤ) ≤ w),
    mul_le_mul_of_nonneg_left upper (show (0:ℤ) ≤ 64-(w:ℤ) by omega)]

end
end ZZUnimodalityProof
