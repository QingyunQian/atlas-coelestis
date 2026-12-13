import Conjectures.Mohar.General.GraphMoments
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Matrix MoharGeneral Finset

namespace MoharExtensions

private def connectedEdges : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (0, 7), (0, 8), (0, 11), (0, 12),
   (1, 3), (1, 5), (1, 10), (1, 12), (1, 14), (2, 5),
   (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 12),
   (3, 13), (3, 15), (4, 11), (4, 14), (4, 15), (5, 11),
   (6, 7), (6, 10), (6, 11), (6, 13), (7, 9), (7, 11),
   (7, 12), (8, 10), (8, 13), (9, 14), (9, 15), (10, 13),
   (10, 14), (13, 15), (14, 15)]

private def connectedAdj (u v : Fin 16) : Prop :=
  u ≠ v ∧ (min u.val v.val, max u.val v.val) ∈ connectedEdges

/-- A connected graph obtained from sixteen roots of `E₈` with inner products zero or one. -/
def connectedWitness : SimpleGraph (Fin 16) where
  Adj := connectedAdj
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    exact ⟨hne.symm, by rwa [min_comm, max_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel connectedWitness.Adj := fun u v => by
  change Decidable (connectedAdj u v)
  unfold connectedAdj
  infer_instance

theorem connectedWitness_connected : connectedWitness.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact (show connectedWitness.Adj 0 12 by decide).reachable.trans
      (show connectedWitness.Adj 12 1 by decide).reachable
  · exact (show connectedWitness.Adj 0 2 by decide).reachable
  · exact (show connectedWitness.Adj 0 12 by decide).reachable.trans
      (show connectedWitness.Adj 12 3 by decide).reachable
  · exact (show connectedWitness.Adj 0 4 by decide).reachable
  · exact (show connectedWitness.Adj 0 2 by decide).reachable.trans
      (show connectedWitness.Adj 2 5 by decide).reachable
  · exact (show connectedWitness.Adj 0 7 by decide).reachable.trans
      (show connectedWitness.Adj 7 6 by decide).reachable
  · exact (show connectedWitness.Adj 0 7 by decide).reachable
  · exact (show connectedWitness.Adj 0 8 by decide).reachable
  · exact (show connectedWitness.Adj 0 2 by decide).reachable.trans
      (show connectedWitness.Adj 2 9 by decide).reachable
  · exact (show connectedWitness.Adj 0 8 by decide).reachable.trans
      (show connectedWitness.Adj 8 10 by decide).reachable
  · exact (show connectedWitness.Adj 0 11 by decide).reachable
  · exact (show connectedWitness.Adj 0 12 by decide).reachable
  · exact (show connectedWitness.Adj 0 8 by decide).reachable.trans
      (show connectedWitness.Adj 8 13 by decide).reachable
  · exact (show connectedWitness.Adj 0 4 by decide).reachable.trans
      (show connectedWitness.Adj 4 14 by decide).reachable
  · exact (show connectedWitness.Adj 0 4 by decide).reachable.trans
      (show connectedWitness.Adj 4 15 by decide).reachable

theorem connectedWitness_degree_sum : ∑ v : Fin 16, connectedWitness.degree v = 78 := by
  decide

theorem connectedWitness_average_degree :
    (∑ v, (connectedWitness.degree v : ℝ)) / 16 = 39 / 8 := by
  have h : (∑ v, (connectedWitness.degree v : ℝ)) = 78 := by
    exact_mod_cast connectedWitness_degree_sum
  rw [h]
  norm_num

private def connectedVectorInt : Fin 8 → Fin 16 → ℤ :=
  ![![-2, -1, -4, -1, 1, 3, -2, 4, 3, 0, 0, 0, 0, 0, 0, 0],
    ![4, -1, -4, -1, -2, 3, 1, -2, 0, 3, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, -1, -3, -1, -1, 0, 0, 0, 3, 0, 0, 0, 0],
    ![-2, -1, 2, -1, 1, 0, 1, -2, 0, 0, 0, 0, 3, 0, 0, 0],
    ![0, 0, -1, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, -1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![1, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private noncomputable def connectedVector (i : Fin 8) (v : Fin 16) : ℝ :=
  connectedVectorInt i v

private def pivot (i : Fin 8) : Fin 16 := ⟨i.val + 8, by omega⟩

private def pivotWeight : Fin 8 → ℤ :=
  ![3, 3, 1, 3, 3, 1, 1, 1]

private theorem vectorInt_pivot :
    ∀ i j : Fin 8, connectedVectorInt i (pivot j) = (if i = j then pivotWeight i else 0) := by
  decide

private theorem vectorInt_eigen :
    ∀ (i : Fin 8) (v : Fin 16),
      (connectedWitness.adjMatrix ℤ *ᵥ connectedVectorInt i) v =
        -2 * connectedVectorInt i v := by
  decide

private theorem connectedVector_eigen (i : Fin 8) :
    connectedWitness.adjMatrix ℝ *ᵥ connectedVector i = (-2 : ℝ) • connectedVector i := by
  ext v
  have h := congrArg (fun z : ℤ => (z : ℝ)) (vectorInt_eigen i v)
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul, connectedVector] at h ⊢
  convert h using 3
  split <;> norm_num

private theorem connectedVector_independent : LinearIndependent ℝ connectedVector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrFun hc (pivot j)
  have hp (i : Fin 8) :
      connectedVector i (pivot j) = (if i = j then (pivotWeight i : ℝ) else 0) := by
    simp only [connectedVector, vectorInt_pivot]
    split <;> norm_num
  have hz : c j * (pivotWeight j : ℝ) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp, mul_ite] using h
  have hw : (pivotWeight j : ℝ) ≠ 0 := by
    fin_cases j <;> norm_num [pivotWeight]
  exact (mul_eq_zero.mp hz).resolve_right hw

private theorem connectedWitness_card_eigenvalues₀_eq :
    8 ≤ #{i | (adjHermitian connectedWitness).eigenvalues₀ i = -2} := by
  classical
  let A := connectedWitness.adjMatrix ℝ
  let hA := adjHermitian connectedWitness
  let S := Module.End.eigenspace A.toEuclideanLin (-2)
  let w (i : Fin 8) : S := ⟨WithLp.toLp 2 (connectedVector i), by
    rw [Module.End.mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    simpa [A, Matrix.toLpLin_apply] using connectedVector_eigen i⟩
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp (f := S.subtype)
    exact connectedVector_independent.map' (WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).symm.toLinearMap
      (LinearMap.ker_eq_bot_of_injective (WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).symm.injective)
  change 8 ≤ #{i | (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues _ i = -2}
  have hcard := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 16)) (-2 : ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcard
  rw [hcard]
  simpa using hw.fintype_card_le_finrank

theorem connectedWitness_card_eigenvalues_le_neg_two :
    8 ≤ Fintype.card {i : Fin 16 // (adjHermitian connectedWitness).eigenvalues i ≤ -2} := by
  classical
  let reorder : Fin (Fintype.card (Fin 16)) ≃ Fin 16 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : {i // (adjHermitian connectedWitness).eigenvalues₀ i = -2}) :
      {i : Fin 16 // (adjHermitian connectedWitness).eigenvalues i ≤ -2} :=
    ⟨reorder i.val, by simpa [reorder, Matrix.IsHermitian.eigenvalues] using i.property.le⟩
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (reorder.injective (congrArg Subtype.val h))
  have hcard : 8 ≤ Fintype.card {i // (adjHermitian connectedWitness).eigenvalues₀ i = -2} := by
    rw [Fintype.card_subtype]
    exact connectedWitness_card_eigenvalues₀_eq
  exact hcard.trans (Fintype.card_le_of_injective f hf)

theorem connectedWitness_lower_median_le_neg_two :
    (adjHermitian connectedWitness).eigenvalues₀ ⟨8, by decide⟩ ≤ -2 := by
  classical
  by_contra! h
  let hA := adjHermitian connectedWitness
  let reorder : Fin (Fintype.card (Fin 16)) ≃ Fin 16 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let index (i : Fin 16) := reorder.symm i
  let f (i : {i : Fin 16 // hA.eigenvalues i ≤ -2}) : Fin 7 :=
    ⟨(index i.val).val - 9, by
      have hi : (index i.val).val < 16 := by
        simpa only [Fintype.card_fin] using (index i.val).isLt
      omega⟩
  have hgt (i : {i : Fin 16 // hA.eigenvalues i ≤ -2}) : 8 < (index i.val).val := by
    by_contra! hle
    have hm := hA.eigenvalues₀_antitone (show index i.val ≤ ⟨8, by decide⟩ from hle)
    have hi : hA.eigenvalues₀ (index i.val) ≤ -2 := i.property
    exact (not_lt_of_ge (hm.trans hi)) h
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hgt i
    have hj := hgt j
    have heq := congrArg Fin.val hij
    change (index i.val).val - 9 = (index j.val).val - 9 at heq
    apply Subtype.ext
    apply reorder.symm.injective
    apply Fin.ext
    change (index i.val).val = (index j.val).val
    omega
  have hcard : Fintype.card {i : Fin 16 // hA.eigenvalues i ≤ -2} ≤ 7 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  exact (by decide : ¬ 8 ≤ 7) (connectedWitness_card_eigenvalues_le_neg_two.trans hcard)


private def scaledRoots : Matrix (Fin 16) (Fin 8) ℤ :=
  ![![0, 0, 2, 0, 0, 0, -2, 0],
    ![-1, -1, -1, 1, -1, 1, -1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![0, 0, -2, 0, 0, 0, -2, 0],
    ![-1, 1, 1, 1, -1, -1, -1, 1],
    ![-1, -1, -1, -1, -1, 1, -1, 1],
    ![0, 2, 0, 0, 0, 2, 0, 0],
    ![1, 1, 1, -1, -1, 1, -1, -1],
    ![1, -1, 1, 1, 1, 1, -1, 1],
    ![2, 0, 0, 0, -2, 0, 0, 0],
    ![0, 0, 0, 2, 0, 2, 0, 0],
    ![-1, 1, 1, -1, -1, 1, -1, 1],
    ![0, 0, 0, 0, 0, 0, -2, -2],
    ![1, 1, -1, 1, 1, 1, -1, 1],
    ![0, 0, 0, 2, -2, 0, 0, 0],
    ![1, 1, -1, 1, -1, -1, -1, 1]]

private theorem scaledRoots_gram_int :
    ∀ (i j : Fin 16),
      (scaledRoots * scaledRootsᵀ) i j = 4 * connectedWitness.adjMatrix ℤ i j +
          (if i = j then 8 else 0) := by
  decide

private noncomputable def realRoots : Matrix (Fin 16) (Fin 8) ℝ :=
  fun i j => (scaledRoots i j : ℝ) / 2

private theorem realRoots_gram :
    realRoots * realRootsᴴ = connectedWitness.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix _ _ ℝ) := by
  ext i j
  have h := congrArg (fun z : ℤ => (z : ℝ)) (scaledRoots_gram_int i j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, SimpleGraph.adjMatrix_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, realRoots,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
  have hsum :
      (∑ k : Fin 8, (scaledRoots i k : ℝ) / 2 * ((scaledRoots j k : ℝ) / 2)) =
        (∑ k : Fin 8, (scaledRoots i k : ℝ) * (scaledRoots j k : ℝ)) / 4 := by
    rw [Finset.sum_div]
    congr 1
    ext k
    ring
  rw [hsum, h]
  split <;> split <;> norm_num

private theorem connectedWitness_eigenvalues_ge_neg_two (i : Fin 16) :
    -2 ≤ (adjHermitian connectedWitness).eigenvalues i := by
  let hA := adjHermitian connectedWitness
  have hpos : (connectedWitness.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix _ _ ℝ)).PosSemidef := by
    rw [← realRoots_gram]
    exact Matrix.posSemidef_self_mul_conjTranspose realRoots
  let x : Fin 16 → ℝ := ⇑(hA.eigenvectorBasis i)
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have hdot : 0 < x ⬝ᵥ x := by
    apply lt_of_le_of_ne
    · simpa only [star_trivial] using dotProduct_star_self_nonneg x
    · intro hz
      exact hx (dotProduct_self_eq_zero.mp hz.symm)
  have h := hpos.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    show connectedWitness.adjMatrix ℝ *ᵥ x = hA.eigenvalues i • x from hA.mulVec_eigenvectorBasis i,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at h
  by_contra! hlt
  have hmul := mul_neg_of_neg_of_pos (show hA.eigenvalues i + 2 < 0 by linarith) hdot
  linarith

theorem connectedWitness_lower_median_eq_neg_two :
    (adjHermitian connectedWitness).eigenvalues₀ ⟨8, by decide⟩ = -2 := by
  apply le_antisymm connectedWitness_lower_median_le_neg_two
  let reorder : Fin (Fintype.card (Fin 16)) ≃ Fin 16 := Fintype.equivOfCardEq (Fintype.card_fin _)
  simpa [reorder, Matrix.IsHermitian.eigenvalues] using
    connectedWitness_eigenvalues_ge_neg_two (reorder ⟨8, by decide⟩)

/-- The same connected graph disproves the average-degree conjecture on this interval. -/
theorem conjecture64_connected_disproved (d : ℝ) (hlo : (39 : ℝ) / 8 ≤ d) (hhi : d < 5) :
    ∃ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
      G.Connected ∧ (∑ v, (G.degree v : ℝ)) / n ≤ d ∧
        Real.sqrt (d - 1) <
          |(@adjHermitian _ G dec).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩| := by
  refine ⟨16, by decide, connectedWitness, inferInstance, connectedWitness_connected, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, connectedWitness_average_degree] using hlo
  · have hs : Real.sqrt (d - 1) < 2 := by
      apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr
      norm_num
      linarith
    have hm := connectedWitness_lower_median_eq_neg_two.le
    exact hs.trans_le (by linarith [neg_le_abs ((adjHermitian connectedWitness).eigenvalues₀
      ⟨8, by decide⟩)])

theorem not_conjecture64_connected :
    ¬ (∀ d : ℝ, 2 ≤ d → ∀ {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
        [DecidableRel G.Adj], G.Connected → (∑ v, (G.degree v : ℝ)) / n ≤ d →
          |(adjHermitian G).eigenvalues₀ ⟨n / 2, by rw [Fintype.card_fin]; omega⟩|
            ≤ Real.sqrt (d - 1)) := by
  intro h
  obtain ⟨n, hn, G, dec, hc, hdeg, hlt⟩ :=
    conjecture64_connected_disproved (39 / 8) le_rfl (by norm_num)
  exact (not_lt_of_ge (h (39 / 8) (by norm_num) hn G hc hdeg)) hlt

end MoharExtensions
