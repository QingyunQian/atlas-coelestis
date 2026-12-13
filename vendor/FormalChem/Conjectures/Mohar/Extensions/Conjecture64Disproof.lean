import Conjectures.Mohar.General.GraphMoments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Matrix MoharGeneral Finset

namespace MoharExtensions

private def petersenEdges : List (ℕ × ℕ) :=
  [(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6),
   (2, 8), (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)]

private def petersenRookAdj (u v : Fin 26) : Prop :=
  u ≠ v ∧
    ((min u.val v.val, max u.val v.val) ∈ petersenEdges ∨
      (10 ≤ u.val ∧ 10 ≤ v.val ∧
        ((u.val - 10) / 4 = (v.val - 10) / 4 ∨
         (u.val - 10) % 4 = (v.val - 10) % 4)))

/-- The disjoint union of the Petersen graph and the four-by-four rook graph. -/
def petersenRookGraph : SimpleGraph (Fin 26) where
  Adj := petersenRookAdj
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, h.elim (fun he => Or.inl ?_) (fun hr => Or.inr ?_)⟩
    · rwa [min_comm, max_comm]
    · exact ⟨hr.2.1, hr.1, hr.2.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel petersenRookGraph.Adj := fun u v => by
  change Decidable (petersenRookAdj u v)
  unfold petersenRookAdj
  infer_instance

theorem petersenRook_degree_sum : ∑ v : Fin 26, petersenRookGraph.degree v = 126 := by
  decide

theorem petersenRook_average_degree :
    (∑ v, (petersenRookGraph.degree v : ℝ)) / 26 = 63 / 13 := by
  have h : (∑ v, (petersenRookGraph.degree v : ℝ)) = 126 := by
    exact_mod_cast petersenRook_degree_sum
  rw [h]
  norm_num

theorem petersenRook_average_degree_range : (2 : ℝ) ≤ 63 / 13 ∧ (63 : ℝ) / 13 < 5 := by
  norm_num

private def petersenVectors : Fin 4 → Fin 10 → ℤ :=
  ![![0, -1, -1, -1, 1, 1, 1, 0, 0, 0],
    ![-1, -1, -1, -3, 2, 2, 0, 2, 0, 0],
    ![-1, 1, -1, 1, 0, -2, 0, 0, 2, 0],
    ![-1, -1, 1, 1, -2, 0, 0, 0, 0, 2]]

private def coordinateDifference (i x : ℕ) : ℤ :=
  (if x = i then 1 else 0) - (if x = 0 then 1 else 0)

/-- Four vectors on Petersen, followed by the nine tensor products on the rook graph. -/
def petersenRookVectorInt (i : Fin 13) (v : Fin 26) : ℤ :=
  if hi : i.val < 4 then
    if hv : v.val < 10 then petersenVectors ⟨i.val, hi⟩ ⟨v.val, hv⟩ else 0
  else if 10 ≤ v.val then
    coordinateDifference ((i.val - 4) / 3 + 1) ((v.val - 10) / 4) *
    coordinateDifference ((i.val - 4) % 3 + 1) ((v.val - 10) % 4)
  else 0

noncomputable def petersenRookVector (i : Fin 13) (v : Fin 26) : ℝ :=
  petersenRookVectorInt i v

private def pivot (i : Fin 13) : Fin 26 :=
  if i.val < 4 then ⟨i.val + 6, by omega⟩
  else ⟨10 + 4 * ((i.val - 4) / 3 + 1) + ((i.val - 4) % 3 + 1), by omega⟩

private def pivotWeight (i : Fin 13) : ℤ :=
  if 0 < i.val ∧ i.val < 4 then 2 else 1

private theorem vectorInt_pivot :
    ∀ i j : Fin 13, petersenRookVectorInt i (pivot j) = (if i = j then pivotWeight i else 0) := by
  decide

private theorem vectorInt_eigen :
    ∀ (i : Fin 13) (v : Fin 26),
      (petersenRookGraph.adjMatrix ℤ *ᵥ petersenRookVectorInt i) v =
        -2 * petersenRookVectorInt i v := by
  decide

theorem petersenRookVector_eigen (i : Fin 13) :
    petersenRookGraph.adjMatrix ℝ *ᵥ petersenRookVector i = (-2 : ℝ) • petersenRookVector i := by
  ext v
  have h := congrArg (fun z : ℤ => (z : ℝ)) (vectorInt_eigen i v)
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul, petersenRookVector] at h ⊢
  convert h using 3
  split <;> norm_num

theorem petersenRookVector_independent : LinearIndependent ℝ petersenRookVector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrFun hc (pivot j)
  have hp (i : Fin 13) :
      petersenRookVector i (pivot j) = (if i = j then (pivotWeight i : ℝ) else 0) := by
    simp only [petersenRookVector, vectorInt_pivot]
    split <;> norm_num
  have hz : c j * (pivotWeight j : ℝ) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp, mul_ite] using h
  have hw : (pivotWeight j : ℝ) ≠ 0 := by
    unfold pivotWeight
    split <;> norm_num
  exact (mul_eq_zero.mp hz).resolve_right hw

private theorem petersenRook_card_eigenvalues₀_eq :
    13 ≤ #{i | (adjHermitian petersenRookGraph).eigenvalues₀ i = -2} := by
  classical
  let A := petersenRookGraph.adjMatrix ℝ
  let hA := adjHermitian petersenRookGraph
  let S := Module.End.eigenspace A.toEuclideanLin (-2)
  let w (i : Fin 13) : S := ⟨WithLp.toLp 2 (petersenRookVector i), by
    rw [Module.End.mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    simpa [A, Matrix.toLpLin_apply] using petersenRookVector_eigen i⟩
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp (f := S.subtype)
    exact petersenRookVector_independent.map' (WithLp.linearEquiv 2 ℝ (Fin 26 → ℝ)).symm.toLinearMap
      (LinearMap.ker_eq_bot_of_injective (WithLp.linearEquiv 2 ℝ (Fin 26 → ℝ)).symm.injective)
  change 13 ≤ #{i | (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues _ i = -2}
  have hcard := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 26)) (-2 : ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcard
  rw [hcard]
  simpa using hw.fintype_card_le_finrank

theorem petersenRook_card_eigenvalues_le_neg_two :
    13 ≤ Fintype.card {i : Fin 26 // (adjHermitian petersenRookGraph).eigenvalues i ≤ -2} := by
  classical
  let reorder : Fin (Fintype.card (Fin 26)) ≃ Fin 26 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : {i // (adjHermitian petersenRookGraph).eigenvalues₀ i = -2}) :
      {i : Fin 26 // (adjHermitian petersenRookGraph).eigenvalues i ≤ -2} :=
    ⟨reorder i.val, by simpa [reorder, Matrix.IsHermitian.eigenvalues] using i.property.le⟩
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (reorder.injective (congrArg Subtype.val h))
  have hcard : 13 ≤ Fintype.card {i // (adjHermitian petersenRookGraph).eigenvalues₀ i = -2} := by
    rw [Fintype.card_subtype]
    exact petersenRook_card_eigenvalues₀_eq
  exact hcard.trans (Fintype.card_le_of_injective f hf)

theorem petersenRook_lower_median_le_neg_two :
    (adjHermitian petersenRookGraph).eigenvalues₀ ⟨13, by decide⟩ ≤ -2 := by
  classical
  by_contra! h
  let hA := adjHermitian petersenRookGraph
  let reorder : Fin (Fintype.card (Fin 26)) ≃ Fin 26 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let index (i : Fin 26) := reorder.symm i
  let f (i : {i : Fin 26 // hA.eigenvalues i ≤ -2}) : Fin 12 :=
    ⟨(index i.val).val - 14, by
      have hi : (index i.val).val < 26 := by
        simpa only [Fintype.card_fin] using (index i.val).isLt
      omega⟩
  have hgt (i : {i : Fin 26 // hA.eigenvalues i ≤ -2}) : 13 < (index i.val).val := by
    by_contra! hle
    have hm := hA.eigenvalues₀_antitone (show index i.val ≤ ⟨13, by decide⟩ from hle)
    have hi : hA.eigenvalues₀ (index i.val) ≤ -2 := i.property
    exact (not_lt_of_ge (hm.trans hi)) h
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hgt i
    have hj := hgt j
    have heq := congrArg Fin.val hij
    change (index i.val).val - 14 = (index j.val).val - 14 at heq
    apply Subtype.ext
    apply reorder.symm.injective
    apply Fin.ext
    change (index i.val).val = (index j.val).val
    omega
  have hcard : Fintype.card {i : Fin 26 // hA.eigenvalues i ≤ -2} ≤ 12 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  exact (by decide : ¬ 13 ≤ 12) (petersenRook_card_eigenvalues_le_neg_two.trans hcard)

/-- The same graph disproves Conjecture 6.4 for every parameter in the given interval. -/
theorem conjecture64_disproved :
    ∀ d : ℝ, (63 : ℝ) / 13 ≤ d → d < 5 →
      ∃ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
        (∑ v, (G.degree v : ℝ)) / n ≤ d ∧
        Real.sqrt (d - 1) <
          |(@adjHermitian _ G dec).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩| := by
  intro d hlo hhi
  refine ⟨26, by decide, petersenRookGraph, inferInstance, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, petersenRook_average_degree] using hlo
  · have hs : Real.sqrt (d - 1) < 2 := by
      apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr
      norm_num
      linarith
    have hm := petersenRook_lower_median_le_neg_two
    exact hs.trans_le (by linarith [neg_le_abs ((adjHermitian petersenRookGraph).eigenvalues₀
      ⟨13, by decide⟩)])

theorem not_conjecture64 :
    ¬ (∀ d : ℝ, 2 ≤ d → ∀ {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
        [DecidableRel G.Adj], (∑ v, (G.degree v : ℝ)) / n ≤ d →
          |(adjHermitian G).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩| ≤
            Real.sqrt (d - 1)) := by
  intro h
  obtain ⟨n, hn, G, dec, hdeg, hlt⟩ :=
    conjecture64_disproved (63 / 13) le_rfl petersenRook_average_degree_range.2
  exact (not_lt_of_ge (h (63 / 13) petersenRook_average_degree_range.1 hn G hdeg)) hlt

end MoharExtensions
