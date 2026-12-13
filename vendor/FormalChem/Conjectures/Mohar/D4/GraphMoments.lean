import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

open scoped BigOperators
open Matrix Unitary

namespace MoharD4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adjHermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.transpose_adjMatrix

noncomputable def eigenvalue (i : V) : ℝ := (adjHermitian G).eigenvalues i

theorem abs_eigenvalue_le_four (hdeg : ∀ v, G.degree v ≤ 4) (i : V) :
    |eigenvalue G i| ≤ 4 := by
  let hA := adjHermitian G
  let v : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    exact WithLp.ofLp_injective _ h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) ⟨i, by simp⟩
  have hjpos : 0 < |v j| := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact (abs_pos.mpr hk).trans_le (hj k (by simp))
  have he := congrFun (hA.mulVec_eigenvectorBasis i) j
  change (G.adjMatrix ℝ *ᵥ v) j = eigenvalue G i * v j at he
  rw [G.adjMatrix_mulVec_apply] at he
  apply le_of_mul_le_mul_right _ hjpos
  calc
    |eigenvalue G i| * |v j| = |∑ k ∈ G.neighborFinset j, v k| := by rw [← abs_mul, he]
    _ ≤ ∑ k ∈ G.neighborFinset j, |v k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _k ∈ G.neighborFinset j, |v j| :=
      Finset.sum_le_sum fun k _ => hj k (by simp)
    _ = (G.degree j : ℝ) * |v j| := by simp
    _ ≤ 4 * |v j| := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg j) (abs_nonneg _)

theorem trace_adj_pow_eq (k : ℕ) :
    (G.adjMatrix ℝ ^ k).trace = ∑ i, eigenvalue G i ^ k := by
  let hA := adjHermitian G
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ)
  have hd : G.adjMatrix ℝ = conjStarAlgAut ℝ _ U D := hA.spectral_theorem
  rw [hd, ← map_pow, conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp [D, Matrix.diagonal_pow, Matrix.trace, eigenvalue]

theorem sum_eigenvalue : ∑ i, eigenvalue G i = 0 := by
  simpa using ((trace_adj_pow_eq G 1).symm.trans (by simp))

theorem sum_eigenvalue_sq : ∑ i, eigenvalue G i ^ 2 = ∑ v, (G.degree v : ℝ) := by
  rw [← trace_adj_pow_eq, pow_two]
  simp only [Matrix.trace, Matrix.diag, G.adjMatrix_mul_self_apply_self]

theorem sum_eigenvalue_sq_le (hdeg : ∀ v, G.degree v ≤ 4) :
    ∑ i, eigenvalue G i ^ 2 ≤ 4 * (Fintype.card V : ℝ) := by
  rw [sum_eigenvalue_sq]
  calc
    _ ≤ ∑ _v : V, (4 : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hdeg v
    _ = _ := by simp [mul_comm]

theorem sum_degree_sq_le_eigenvalue_fourth :
    ∑ v, (2 * (G.degree v : ℝ) ^ 2 - G.degree v) ≤ ∑ i, eigenvalue G i ^ 4 := by
  let A := G.adjMatrix ℝ
  let B := A * A
  have hsym : B.IsSymm := by
    simpa only [pow_two] using (G.isSymm_adjMatrix (α := ℝ)).pow 2
  have hdiag (v : V) : B v v = G.degree v := G.adjMatrix_mul_self_apply_self v
  have hb (v w : V) : B v w ≤ B v w ^ 2 := by
    rw [show B v w = (Fintype.card ({p : G.Walk v w | p.length = 2} : Set _) : ℝ) from by
      simpa only [B, A, pow_two] using G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) 2 v w]
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hrow (v : V) : ∑ w, B v w = ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
    simp only [B, A, G.adjMatrix_mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    have h := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
    simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using h
  have htotal : ∑ v, ∑ w, B v w = ∑ v, (G.degree v : ℝ) ^ 2 := by
    simp only [hrow, G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    simp_rw [show ∀ v, G.Adj v u ↔ G.Adj u v from fun v => G.adj_comm v u]
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp [pow_two]
  have hbound (v : V) : (G.degree v : ℝ) ^ 2 - G.degree v + (∑ w, B v w) ≤
      ∑ w, B v w ^ 2 := by
    rw [← Finset.sum_erase_add _ (fun w => B v w) (Finset.mem_univ v),
      ← Finset.sum_erase_add _ (fun w => B v w ^ 2) (Finset.mem_univ v), hdiag]
    linarith [Finset.sum_le_sum (s := Finset.univ.erase v) fun w _ => hb v w]
  have H := Finset.sum_le_sum (s := Finset.univ) fun v _ => hbound v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, htotal] at H
  rw [← trace_adj_pow_eq, show G.adjMatrix ℝ ^ 4 = B * B from by
    change A ^ 4 = (A * A) * (A * A)
    noncomm_ring]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hentry (v w : V) : B v w * B w v = B v w ^ 2 := by
    rw [pow_two, hsym.apply v w]
  simp_rw [hentry]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem sum_eigenvalue_moment_bound :
    ∑ i, (15 * eigenvalue G i ^ 2 - eigenvalue G i ^ 4) ≤
      32 * (Fintype.card V : ℝ) := by
  have h := sum_degree_sq_le_eigenvalue_fourth G
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eigenvalue_sq]
  have h' : ∑ v, (15 * (G.degree v : ℝ) - (2 * (G.degree v : ℝ) ^ 2 - G.degree v)) ≤
      ∑ _v : V, (32 : ℝ) := by
    exact Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg ((G.degree v : ℝ) - 4)]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h'
  linarith

theorem int_charpoly_map :
    (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1
  ext i j
  by_cases h : G.Adj i j <;> simp [Matrix.map_apply, h]

end MoharD4
