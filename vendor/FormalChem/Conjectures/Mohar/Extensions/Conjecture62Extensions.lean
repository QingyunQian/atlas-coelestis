import Conjectures.Mohar.General.Integrality
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Matrix MoharGeneral

namespace MoharExtensions

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem quadratic_in_eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (z : V → ℝ) (s : ℝ) :
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    s * ((U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z))) =
      ∑ i, (s * hA.eigenvalues i) * z i ^ 2 := by
  dsimp only
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAU : A * U = U * D := by
    calc
      A * U = (U * D * star U) * U := by
        congr 1
        exact hA.spectral_theorem
      _ = U * D := by rw [mul_assoc, hU, mul_one]
  have htranspose : Uᵀ = star U := by simp [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [mulVec_mulVec, hAU, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, htranspose, mulVec_mulVec, hU, one_mulVec]
  simp only [dotProduct, mulVec_diagonal, D, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem eigenbasis_preserves_squares {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (z : V → ℝ) :
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    ∑ i, (U *ᵥ z) i ^ 2 = ∑ i, z i ^ 2 := by
  dsimp only
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  change ∑ i, (U *ᵥ z) i ^ 2 = _
  simpa only [dotProduct, pow_two] using
    (show (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec])

/-- A subspace on which the quadratic form is at most the threshold has
codimension at least the size of the strict spectral tail. -/
theorem card_eigenvalue_tail_add_finrank_le {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : W →ₗ[ℝ] V → ℝ) (hf : Function.Injective f) (s t : ℝ)
    (hform : ∀ y : W, s * (f y ⬝ᵥ (A *ᵥ f y)) ≤ t * ∑ i, (f y i) ^ 2) :
    Fintype.card {i : V // t < s * hA.eigenvalues i} + Module.finrank ℝ W ≤
      Fintype.card V := by
  classical
  let T := {i : V // t < s * hA.eigenvalues i}
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let E : (T → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.pi fun i =>
    if hi : t < s * hA.eigenvalues i then LinearMap.proj (⟨i, hi⟩ : T) else 0
  have e_apply (z : T → ℝ) (i : V) :
      E z i = if hi : t < s * hA.eigenvalues i then z ⟨i, hi⟩ else 0 := by
    by_cases hi : t < s * hA.eigenvalues i <;> simp [E, hi]
  let g := U.mulVecLin.comp E
  have g_apply (z : T → ℝ) : g z = U *ᵥ E z := rfl
  have g_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hz' : E z = 0 := by
      have := congrArg (fun x => star U *ᵥ x) hz
      simpa [g_apply, mulVec_mulVec, hU] using this
    funext i
    simpa [e_apply, i.property] using congrFun hz' i
  have hstrict (z : T → ℝ) (hz : z ≠ 0) :
      t * ∑ i, (g z i) ^ 2 < s * (g z ⬝ᵥ (A *ᵥ g z)) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    rw [g_apply, quadratic_in_eigenbasis hA (E z) s,
      eigenbasis_preserves_squares hA (E z), Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : t < s * hA.eigenvalues i
      · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      · simp [e_apply, hi]
    · refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right j.property ?_⟩
      exact sq_pos_of_ne_zero (by simpa [e_apply, j.property] using hj)
  have hdisjoint : Disjoint (LinearMap.range g) (LinearMap.range f) := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨⟨z, rfl⟩, ⟨y, hy⟩⟩
    by_cases hz : z = 0
    · simp [hz]
    · exact False.elim ((hstrict z hz).not_ge (hy ▸ hform y))
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdisjoint
  simpa [LinearMap.finrank_range_of_inj g_inj, LinearMap.finrank_range_of_inj hf, T] using hdim

/-- A principal quadratic-form bound limits the strict spectral tail to the
number of omitted coordinates. -/
theorem card_eigenvalue_tail_le_compl {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (S : Finset V) (s t : ℝ)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      s * (x ⬝ᵥ (A *ᵥ x)) ≤ t * ∑ i, x i ^ 2) :
    Fintype.card {i : V // t < s * hA.eigenvalues i} ≤ Fintype.card V - S.card := by
  classical
  let E : (S → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.pi fun i =>
    if hi : i ∈ S then LinearMap.proj (⟨i, hi⟩ : S) else 0
  have e_apply (z : S → ℝ) (i : V) : E z i = if hi : i ∈ S then z ⟨i, hi⟩ else 0 := by
    by_cases hi : i ∈ S <;> simp [E, hi]
  have hinj : Function.Injective E := by
    intro x y hxy
    funext i
    simpa [e_apply, i.property] using congrFun hxy i
  have hdim := card_eigenvalue_tail_add_finrank_le hA E hinj s t fun y =>
    hform _ fun i hi => by simp [e_apply, hi]
  have hcard : Module.finrank ℝ (S → ℝ) = S.card := by simp
  omega

section GraphBounds

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem upper_median_of_tail [Nonempty V] (s : ℝ)
    (htail : 2 * Fintype.card {i : V // s < eigenvalue G i} < Fintype.card V) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ ≤ s := by
  classical
  let n := Fintype.card V
  let hA := adjHermitian G
  let m : Fin n := ⟨(n-1)/2, by have := Fintype.card_pos (α := V); omega⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  change hA.eigenvalues₀ m ≤ s
  by_contra! h
  let f (j : Fin (m.val + 1)) : {i : V // s < eigenvalue G i} :=
    ⟨reorder ⟨j.val, by have := m.isLt; omega⟩, by
      change s < hA.eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact h.trans_le (hA.eigenvalues₀_antitone (show _ ≤ m from Nat.lt_succ_iff.mp j.isLt))⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := reorder.injective (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun i : Fin n => i.val) he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, m] at hc
  omega

private theorem median_abs_of_tails [Nonempty V] (s : ℝ)
    (hpos : 2 * Fintype.card {i : V // s < eigenvalue G i} < Fintype.card V)
    (hneg : 2 * Fintype.card {i : V // eigenvalue G i < -s} < Fintype.card V) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s := by
  have hu := upper_median_of_tail G s hpos
  have hl := lower_median_of_neg_tail_lt G (-s) hneg
  have hm := (adjHermitian G).eigenvalues₀_antitone
    (show (⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ :
      Fin (Fintype.card V)) ≤ ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩
      from Nat.div_le_div_right (Nat.sub_le _ _))
  exact ⟨abs_le.mpr ⟨hl.trans hm, hu⟩, abs_le.mpr ⟨hl, hm.trans hu⟩⟩

/-- Both central adjacency eigenvalues lie in the symmetric interval. -/
def MedianAbsLe [Nonempty V] (t : ℝ) : Prop :=
  |(adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ t ∧
  |(adjHermitian G).eigenvalues₀
      ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ t

/-- A strict majority supporting a bounded principal form controls both medians. -/
theorem median_abs_le_of_principal_form [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ t * ∑ i, x i ^ 2) :
    MedianAbsLe G t := by
  have hp := card_eigenvalue_tail_le_compl (adjHermitian G) S 1 t
    fun x hx => by simpa using (le_abs_self _).trans (hform x hx)
  have hn := card_eigenvalue_tail_le_compl (adjHermitian G) S (-1) t
    fun x hx => by simpa using (neg_le_abs _).trans (hform x hx)
  change Fintype.card {i : V // t < 1 * eigenvalue G i} ≤ _ at hp
  change Fintype.card {i : V // t < (-1) * eigenvalue G i} ≤ _ at hn
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul, lt_neg] at hn
  have := Finset.card_le_univ S
  exact median_abs_of_tails G t (by omega) (by omega)

/-- A lower quadratic bound on a majority principal submatrix bounds the
lower median, independently of the upper tail. -/
theorem lower_median_of_principal_form [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      -t * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) :
    -t ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V/2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  have hn := card_eigenvalue_tail_le_compl (adjHermitian G) S (-1) t
    fun x hx => by simpa [neg_mul] using neg_le_neg (hform x hx)
  change Fintype.card {i : V // t < (-1) * eigenvalue G i} ≤ _ at hn
  simp only [neg_mul, one_mul, lt_neg] at hn
  have := Finset.card_le_univ S
  exact lower_median_of_neg_tail_lt G (-t) (by omega)

/-- When the majority induced subgraph is a disjoint union of cliques,
its adjacency plus the identity is a Gram matrix. -/
theorem lower_median_ge_neg_one_of_induced_cliques [Nonempty V] (S : Finset V)
    (hsize : Fintype.card V < 2 * S.card) (label : V → V)
    (hclique : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ i ≠ j ∧ label i = label j) :
    -(1 : ℝ) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V/2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  apply lower_median_of_principal_form G S 1 hsize
  intro x hx
  let B : Matrix V V ℝ := Matrix.of fun c i => if c = label i then 1 else 0
  have hB (i j : V) : (Bᵀ * B) i j = if label i = label j then 1 else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
    rw [Finset.sum_eq_single (label i)]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have he (i j : V) (hi : i ∈ S) (hj : j ∈ S) :
      (G.adjMatrix ℝ + 1) i j = (Bᵀ * B) i j := by
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.adjMatrix_apply, hB]
    · simp [SimpleGraph.adjMatrix_apply, hclique i hi j hj, hij, hB]
  have hquad :
      x ⬝ᵥ ((G.adjMatrix ℝ + 1) *ᵥ x) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    simp only [Matrix.dot_mulVec_eq_sum_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [he i j hi hj]
    · simp [hx j hj]
    · simp [hx i hi]
    · simp [hx i hi]
  have hnn : 0 ≤ x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← hquad, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at hnn
  have hsq : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, pow_two]
  linarith

omit [DecidableEq V] in
private theorem quad_supported (S : Finset V) (x : V → ℝ) (hx : ∀ i ∉ S, x i = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), x i * x j := by
  classical
  simp only [dotProduct, G.adjMatrix_mulVec_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx i hi])]
  apply Finset.sum_congr rfl
  intro i _
  apply (Finset.sum_subset (show S.filter (G.Adj i) ⊆ G.neighborFinset i from by
    intro j hj
    exact (G.mem_neighborFinset i j).mpr (Finset.mem_filter.mp hj).2) _).symm
  intro j hj hnot
  have hjs : j ∉ S :=
    fun h => hnot (Finset.mem_filter.mpr ⟨h, (G.mem_neighborFinset i j).mp hj⟩)
  simp [hx j hjs]

omit [Fintype V] [DecidableEq V] in
private theorem sum_adj_swap (S : Finset V) (f : V → V → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j) =
      ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f j i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h, G.adj_comm]

/-- Positive row weights certify a majority induced subgraph. -/
theorem median_abs_le_of_weighted_adjacency [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card) (w : V → ℝ)
    (hw : ∀ i ∈ S, 0 < w i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S.filter (G.Adj i), w j ≤ t * w i) :
    MedianAbsLe G t := by
  classical
  apply median_abs_le_of_principal_form G S t hsize
  intro x hx
  rw [quad_supported G S x hx]
  let f (i j : V) : ℝ := w j / w i * x i ^ 2
  have hAM (i j : V) (hi : i ∈ S) (hj : j ∈ S) :
      2 * |x i * x j| ≤ f i j + f j i := by
    apply le_of_mul_le_mul_right _ (mul_pos (hw i hi) (hw j hj))
    have h : (f i j + f j i) * (w i * w j) = (w j * x i)^2 + (w i * x j)^2 := by
      dsimp [f]
      field_simp [ne_of_gt (hw i hi), ne_of_gt (hw j hj)]
    rw [h, abs_mul, mul_pow, mul_pow, ← sq_abs (x i), ← sq_abs (x j)]
    nlinarith only [sq_nonneg (w j * |x i| - w i * |x j|)]
  have hsum : 2 * (∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), |x i * x j|) ≤
      2 * ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j := by
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), (f i j + f j i) := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hAM i j hi (Finset.mem_filter.mp hj).1
      _ = _ := by
        simp only [Finset.sum_add_distrib, two_mul]
        rw [← sum_adj_swap G S f]
  have hsq : ∑ i ∈ S, x i ^ 2 = ∑ i, x i ^ 2 :=
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx i hi])
  calc
    _ ≤ ∑ i ∈ S, |∑ j ∈ S.filter (G.Adj i), x i * x j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), |x i * x j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j := by linarith
    _ ≤ ∑ i ∈ S, t * x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (x i))
      dsimp [f]
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
      exact (div_le_iff₀ (hw i hi)).mpr (by convert h using 1; ring)
    _ = _ := by rw [← Finset.mul_sum, hsq]

/-- The local hypotheses describe precisely disjoint isolated vertices, edges and
three-vertex paths in the induced subgraph on the majority set. -/
theorem median_abs_le_sqrt_two_of_induced_paths [Nonempty V] (S : Finset V)
    (hsize : Fintype.card V < 2 * S.card)
    (hdeg : ∀ i ∈ S, (S.filter (G.Adj i)).card ≤ 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j →
      (S.filter (G.Adj i)).card = 2 → (S.filter (G.Adj j)).card ≠ 2) :
    MedianAbsLe G (Real.sqrt 2) := by
  let t := Real.sqrt (2 : ℝ)
  have ht : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have ht1 : 1 ≤ t := by nlinarith
  let w (i : V) : ℝ := if (S.filter (G.Adj i)).card = 2 then t else 1
  apply median_abs_le_of_weighted_adjacency G S t hsize w
  · intro i _
    dsimp [w]
    split <;> positivity
  · intro i hi
    by_cases hw : (S.filter (G.Adj i)).card = 2
    · have hsum : (∑ j ∈ S.filter (G.Adj i), w j) = 2 := by
        rw [show (∑ j ∈ S.filter (G.Adj i), w j) =
            ∑ _j ∈ S.filter (G.Adj i), (1 : ℝ) from by
          apply Finset.sum_congr rfl
          intro j hj
          obtain ⟨hjs, ha⟩ := Finset.mem_filter.mp hj
          simp [w, hsep i hi j hjs ha hw]]
        simp [hw]
      simpa [w, hw, hsum, pow_two] using ht.ge
    · have hc : (S.filter (G.Adj i)).card ≤ 1 := by have := hdeg i hi; omega
      have hreal : ((S.filter (G.Adj i)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      calc
        _ ≤ ∑ _j ∈ S.filter (G.Adj i), t := by
          exact Finset.sum_le_sum fun j _ => by by_cases hj : (S.filter (G.Adj j)).card = 2 <;>
            simp [w, hj, ht1]
        _ = ((S.filter (G.Adj i)).card : ℝ) * t := by simp
        _ ≤ t * w i := by simp only [w, hw, ite_false, mul_one]; nlinarith

end GraphBounds

section BlockInertia

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- With one zero diagonal block, a single vector in the other block certifies
an additional direction on either side of the threshold. The absolute value
term accounts for edges within the other part. -/
theorem block_tail_le_of_one_vector (B : Matrix U W ℝ) (C : Matrix W W ℝ)
    (hC : C.IsHermitian) (z : W → ℝ) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t)
    (hlocal : (∑ i, (B *ᵥ z) i ^ 2) + t * |z ⬝ᵥ (C *ᵥ z)| ≤
      t ^ 2 * ∑ i, z i ^ 2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let A := Matrix.fromBlocks (0 : Matrix U U ℝ) B Bᵀ C
    let hA : A.IsHermitian :=
      Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
        (Matrix.conjTranspose_eq_transpose_of_trivial B) hC
    Fintype.card {i // t < s * hA.eigenvalues i} + 1 ≤ Fintype.card W := by
  classical
  let A := Matrix.fromBlocks (0 : Matrix U U ℝ) B Bᵀ C
  let hA : A.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
      (Matrix.conjTranspose_eq_transpose_of_trivial B) hC
  let E : ((U → ℝ) × ℝ) →ₗ[ℝ] (U ⊕ W → ℝ) := LinearMap.pi fun i =>
    match i with
    | Sum.inl i => (LinearMap.proj i).comp (LinearMap.fst ℝ (U → ℝ) ℝ)
    | Sum.inr i => z i • LinearMap.snd ℝ (U → ℝ) ℝ
  have el (x : (U → ℝ) × ℝ) (i : U) : E x (.inl i) = x.1 i := rfl
  have er (x : (U → ℝ) × ℝ) (i : W) : E x (.inr i) = x.2 * z i := by
    change z i * x.2 = x.2 * z i
    ring
  have hinj : Function.Injective E := by
    intro x y he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    apply Prod.ext
    · funext i
      simpa only [el] using congrFun he (.inl i)
    · exact mul_right_cancel₀ (by simpa using hj) (by simpa only [er] using congrFun he (.inr j))
  have hfsq : s^2 = 1 := by rcases hs with h | h <;> norm_num [h]
  have hsgn : s * (z ⬝ᵥ (C *ᵥ z)) ≤ |z ⬝ᵥ (C *ᵥ z)| := by
    rcases hs with h | h
    · simpa [h] using le_abs_self (z ⬝ᵥ (C *ᵥ z))
    · simpa [h] using neg_le_abs (z ⬝ᵥ (C *ᵥ z))
  have hform (y : (U → ℝ) × ℝ) :
      s * (E y ⬝ᵥ (A *ᵥ E y)) ≤ t * ∑ i, E y i ^ 2 := by
    obtain ⟨x, a⟩ := y
    let b := B *ᵥ z
    have hx : E (x, a) = Sum.elim x (a • z) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact er (x, a) i
    have hquad : E (x, a) ⬝ᵥ (A *ᵥ E (x, a)) =
        2*a*(x ⬝ᵥ b) + a^2*(z ⬝ᵥ (C *ᵥ z)) := by
      have hcross : z ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ b := dotProduct_transpose_mulVec B z x
      have hl : (Sum.elim x (a • z)) ∘ Sum.inl = x := rfl
      have hr : (Sum.elim x (a • z)) ∘ Sum.inr = a • z := rfl
      rw [hx, fromBlocks_mulVec, hl, hr, sumElim_dotProduct_sumElim]
      simp only [zero_mulVec, zero_add, mulVec_smul, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, b]
      ring
    have hnorm : ∑ i, E (x, a) i ^ 2 = (∑ i, x i ^ 2) + a^2*(∑ j, z j^2) := by
      rw [Fintype.sum_sum_type]
      simp only [el, er, mul_pow, ← Finset.mul_sum]
    have hsq : 0 ≤ ∑ i, (t * x i - s * a * b i)^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq' : 0 ≤ t^2 * (∑ i, x i^2) - 2*t*s*a*(x ⬝ᵥ b) +
        a^2 * (∑ i, b i^2) := by
      refine hsq.trans_eq ?_
      calc
        _ = ∑ i, (t^2*x i^2 - (2*t*s*a)*(x i*b i) + a^2*b i^2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sub_sq, show (s*a*b i)^2 = a^2*b i^2 by simp [mul_pow, hfsq]]
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            dotProduct]
    have hbound : a^2 * ((∑ i, b i ^ 2) + t * (s * (z ⬝ᵥ (C *ᵥ z)))) ≤
        a^2 * (t ^ 2 * ∑ i, z i ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((add_le_add_right (mul_le_mul_of_nonneg_left hsgn ht.le) _).trans hlocal) (sq_nonneg a)
    rw [hquad, hnorm]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hsq', hbound]
  have hdim := card_eigenvalue_tail_add_finrank_le hA E hinj s t hform
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_sum] at hdim
  change Fintype.card {i // t < s * hA.eigenvalues i} + 1 ≤ Fintype.card W
  omega

/-- With an independent first part, any single vector satisfying the
one-vector bound certifies both medians even for a balanced partition. -/
theorem median_abs_le_of_independent_part_vector [Nonempty (U ⊕ W)]
    (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj]
    (hind : ∀ i j : U, ¬ G.Adj (.inl i) (.inl j))
    (hsize : Fintype.card W ≤ Fintype.card U + 1)
    (z : W → ℝ) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t)
    (hlocal :
      let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
      let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
      (∑ i, (B *ᵥ z) i ^ 2) + t * |z ⬝ᵥ (C *ᵥ z)| ≤ t ^ 2 * ∑ i, z i ^ 2) :
    MedianAbsLe G t := by
  classical
  let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
  let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
  have hG := adjHermitian G
  have hsym := G.isSymm_adjMatrix (α := ℝ)
  have hC : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact hsym.apply (Sum.inr i) (Sum.inr j)
  have hmat : Matrix.fromBlocks 0 B Bᵀ C = G.adjMatrix ℝ := by
    ext (i | i) (j | j)
    · simp [SimpleGraph.adjMatrix_apply, hind]
    · rfl
    · exact hsym.apply (Sum.inr i) (Sum.inl j)
    · rfl
  have htail (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Fintype.card {i : U ⊕ W // t < s * eigenvalue G i} + 1 ≤ Fintype.card W := by
    have hh := block_tail_le_of_one_vector B C hC z hz t ht hlocal s hs
    have he (i : U ⊕ W) : (show (Matrix.fromBlocks 0 B Bᵀ C).IsHermitian from
        Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
          (Matrix.conjTranspose_eq_transpose_of_trivial B) hC).eigenvalues i =
          eigenvalue G i := by
      let Q₁ : {A : Matrix (U ⊕ W) (U ⊕ W) ℝ // A.IsHermitian} :=
        ⟨_, Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
          (Matrix.conjTranspose_eq_transpose_of_trivial B) hC⟩
      let Q₂ : {A : Matrix (U ⊕ W) (U ⊕ W) ℝ // A.IsHermitian} := ⟨_, hG⟩
      exact congrArg (fun Q => Q.property.eigenvalues i) (show Q₁ = Q₂ from Subtype.ext hmat)
    simpa only [he] using hh
  have hp := htail 1 (Or.inl rfl)
  have hn := htail (-1) (Or.inr rfl)
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul, lt_neg] at hn
  apply median_abs_of_tails G t <;> rw [Fintype.card_sum] <;> omega

/-- A nonadjacent pair on the other side can supply the extra direction.
Each differing cross-neighbor contributes one to the squared difference. -/
theorem median_abs_le_sqrt_two_of_cross_neighbor_difference [Nonempty (U ⊕ W)]
    (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj]
    (hind : ∀ i j : U, ¬ G.Adj (.inl i) (.inl j))
    (hsize : Fintype.card W ≤ Fintype.card U + 1)
    {u v : W} (huv : u ≠ v) (hno : ¬ G.Adj (.inr u) (.inr v))
    (hdiff : ∑ i : U, (G.adjMatrix ℝ (.inl i) (.inr u) -
      G.adjMatrix ℝ (.inl i) (.inr v)) ^ 2 ≤ 4) :
    MedianAbsLe G (Real.sqrt 2) := by
  let z : W → ℝ := Pi.single u 1 - Pi.single v 1
  have hz : z ≠ 0 := by
    intro h
    have hu := congrFun h u
    simp [z, Pi.single_eq_of_ne huv] at hu
  apply median_abs_le_of_independent_part_vector G hind hsize z hz _
    (Real.sqrt_pos.2 (by norm_num))
  dsimp only
  let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
  let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
  change (∑ i, (B *ᵥ z) i ^ 2) + Real.sqrt 2 * |z ⬝ᵥ (C *ᵥ z)| ≤
    (Real.sqrt 2)^2 * ∑ i, z i^2
  have hc : z ⬝ᵥ (C *ᵥ z) = 0 := by
    have huv' : ¬ G.Adj (Sum.inr v) (Sum.inr u) := fun h => hno h.symm
    simp [z, C, mulVec_sub, sub_dotProduct, dotProduct_sub,
      SimpleGraph.adjMatrix_apply, hno, huv']
  have hb (i : U) : (B *ᵥ z) i = G.adjMatrix ℝ (.inl i) (.inr u) -
      G.adjMatrix ℝ (.inl i) (.inr v) := by
    simp [z, B, Matrix.mulVec_sub]
  have hzi (i : W) : z i^2 = (if i = u then (1:ℝ) else 0) + if i = v then 1 else 0 := by
    by_cases hi : i = u
    · subst i
      simp [z, huv]
    · by_cases hj : i = v
      · subst i
        simp [z, huv.symm]
      · simp [z, hi, hj]
  have hznorm : ∑ i, z i ^ 2 = 2 := by
    simp_rw [hzi, Finset.sum_add_distrib]
    norm_num
  rw [hc, abs_zero, mul_zero, add_zero, Real.sq_sqrt (by norm_num), hznorm]
  simpa only [hb, show (2:ℝ)*2 = 4 by norm_num] using hdiff

end BlockInertia

section LineGraphs

open Polynomial
open scoped Sym2

variable (H : SimpleGraph V) [DecidableRel H.Adj]

private theorem card_le_sum_of_indicator {ι : Type*} [Fintype ι]
    (test : ι → Prop) [DecidablePred test] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hone : ∀ i, test i → 1 ≤ p i) :
    (Fintype.card {i // test i} : ℝ) ≤ ∑ i, p i := by
  classical
  calc
    _ = ∑ i, if test i then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_of_subtype (Finset.univ.filter test) (by simp)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact hone i hi
      · exact hp i

private theorem cubic_moment_two (hdeg : ∀ v, H.degree v = 3) :
    ∑ i, eigenvalue H i ^ 2 = 3 * Fintype.card V := by
  rw [sum_eigenvalue_sq]
  simp [hdeg, mul_comm]

/-- The thresholds here are for root-graph eigenvalues. The upper certificate
uses the second and third moments. The lower certificate also uses the fourth. -/
theorem cubic_adjacency_tail_counts [Nonempty V] (hdeg : ∀ v, H.degree v = 3)
    (hfour : (H.adjMatrix ℝ ^ 4).trace ≤ (63/4 : ℝ) * Fintype.card V) :
    4 * Fintype.card {i : V // (2/5 : ℝ) < eigenvalue H i} < 3 * Fintype.card V ∧
    4 * Fintype.card {i : V // eigenvalue H i < (-12/5 : ℝ)} < Fintype.card V := by
  classical
  let x := eigenvalue H
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := V)
  have h₂ : ∑ i, x i ^ 2 = 3*n := cubic_moment_two H hdeg
  have h₃ : 0 ≤ ∑ i, x i ^ 3 := sum_eigenvalue_cube_nonneg H
  have h₄ : ∑ i, x i ^ 4 ≤ (63/4)*n := by
    simpa only [trace_adj_pow_eq, x, n] using hfour
  have hb (i : V) : |x i| ≤ 3 := abs_eigenvalue_le H (by simp [hdeg]) i
  have hx : ∑ i, x i = 0 := sum_eigenvalue H
  constructor
  · let p (y : ℝ) := (5*y+12)^2 * (10543-2665*y)
    have hpos (i : V) : 0 ≤ p (x i) := by
      exact mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp (hb i)).2])
    have hmajor (i : V) (hi : (2/5 : ℝ) < x i) : 1857492 ≤ p (x i) := by
      have hf : p (x i) - 1857492 =
          (5*x i-2)*(3-x i)*(13325*x i+56550) := by dsimp [p]; ring
      have hf' : 0 ≤ (5*x i-2)*(3-x i)*(13325*x i+56550) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith [(abs_le.mp (hb i)).2])) (by linarith)
      linarith
    have hs : ∑ i, p (x i) ≤ 1349517*n := by
      simp_rw [show ∀ y : ℝ, p y = -66625*y^3 - 56225*y^2 + 881400*y + 1518192 from by
        intro y; dsimp [p]; ring, sub_eq_add_neg, ← neg_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx, h₂]
      simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n] at *
      linarith
    have hc := card_le_sum_of_indicator (fun i => (2/5 : ℝ) < x i)
      (fun i => p (x i) / 1857492) (fun i => div_nonneg (hpos i) (by norm_num))
      (fun i hi => (le_div_iff₀ (by norm_num)).mpr (by linarith [hmajor i hi]))
    simp only [← Finset.sum_div] at hc
    have hh : (4:ℝ) * (Fintype.card {i : V // (2/5 : ℝ) < eigenvalue H i} : ℝ) <
        3 * (Fintype.card V : ℝ) := by
      change (Fintype.card {i : V // (2/5 : ℝ) < x i} : ℝ) ≤ _ at hc
      change _ < 3*n
      linarith
    exact_mod_cast hh
  · let p (y : ℝ) := (3*y+1)^2*(y-2)^2
    have hmajor (i : V) (hi : x i < (-12/5 : ℝ)) : (744:ℝ) ≤ p (x i) := by
      have h1 : (961/25 : ℝ) ≤ (3*x i+1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ -3*x i-1-31/5 by linarith)
          (show 0 ≤ -3*x i-1+31/5 by linarith)]
      have h2 : (484/25 : ℝ) ≤ (x i-2)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2-x i-22/5 by linarith)
          (show 0 ≤ 2-x i+22/5 by linarith)]
      calc
        _ ≤ (961/25 : ℝ) * (484/25) := by norm_num
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
    have hs : ∑ i, p (x i) ≤ (739/4)*n := by
      simp_rw [show ∀ y : ℝ, p y = 9*y^4 - 30*y^3 + 13*y^2 + 20*y + 4 from by
        intro y; dsimp [p]; ring, sub_eq_add_neg, ← neg_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx, h₂]
      simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n] at *
      linarith
    have hc := card_le_sum_of_indicator (fun i => x i < (-12/5 : ℝ))
      (fun i => p (x i) / (744 : ℝ)) (fun i => by dsimp [p]; positivity)
      (fun i hi => (le_div_iff₀ (by norm_num)).mpr (by linarith [hmajor i hi]))
    simp only [← Finset.sum_div] at hc
    have hh : (4:ℝ) * (Fintype.card {i : V // eigenvalue H i < (-12/5 : ℝ)} : ℝ) <
        (Fintype.card V : ℝ) := by
      change (Fintype.card {i : V // x i < (-12/5 : ℝ)} : ℝ) ≤ _ at hc
      change _ < n
      linarith
    exact_mod_cast hh

/-- The unsigned incidence matrix restricted to actual edges. -/
def edgeIncidence : Matrix V H.edgeSet ℝ :=
  (H.incMatrix ℝ).submatrix id Subtype.val

/-- The vertex Gram matrix is the signless Laplacian. -/
theorem edgeIncidence_mul_transpose :
    edgeIncidence H * (edgeIncidence H)ᵀ =
      H.adjMatrix ℝ + Matrix.diagonal (fun v => (H.degree v : ℝ)) := by
  classical
  have hsum (i j : V) :
      (edgeIncidence H * (edgeIncidence H)ᵀ) i j =
        (H.incMatrix ℝ * (H.incMatrix ℝ)ᵀ) i j := by
    change (∑ e : H.edgeSet, H.incMatrix ℝ i e * H.incMatrix ℝ j e) =
      ∑ e : Sym2 V, H.incMatrix ℝ i e * H.incMatrix ℝ j e
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H.edgeSet))
      (fun _ => by simp) (fun e => H.incMatrix ℝ i e * H.incMatrix ℝ j e)]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro e _ he
    have hno : e ∉ H.edgeSet := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [H.incMatrix_of_notMem_incidenceSet (fun h => hno h.1), zero_mul]
  ext i j
  rw [hsum, H.incMatrix_mul_transpose]
  by_cases hij : i = j
  · subst j
    simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, hij]

/-- The edge Gram matrix is the line-graph adjacency matrix shifted by two. -/
theorem edgeIncidence_transpose_mul [DecidableRel H.lineGraph.Adj] :
    (edgeIncidence H)ᵀ * edgeIncidence H =
      H.lineGraph.adjMatrix ℝ + Matrix.scalar H.edgeSet 2 := by
  classical
  ext i j
  change (∑ v : V, H.incMatrix ℝ v i * H.incMatrix ℝ v j) = _
  simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [SimpleGraph.irrefl, ite_false, ite_true, zero_add]
    simpa [Matrix.mul_apply, H.incMatrix_apply', Matrix.transpose_apply]
      using (H.incMatrix_transpose_mul_diag (R := ℝ) (e := (i : Sym2 V))).trans
        (ite_eq_left i.property)
  · have ha : H.lineGraph.Adj i j ↔ ∃ v : V, v ∈ (i : Sym2 V) ∧ v ∈ (j : Sym2 V) := by
      rw [H.lineGraph_adj_iff_exists]
      exact and_iff_right hij
    have hprod (v : V) : H.incMatrix ℝ v ↑i * H.incMatrix ℝ v ↑j =
        if v ∈ (i : Sym2 V) ∧ v ∈ (j : Sym2 V) then 1 else 0 := by
      by_cases hi : v ∈ (i : Sym2 V) <;> by_cases hj : v ∈ (j : Sym2 V) <;>
        simp [H.incMatrix_apply', SimpleGraph.incidenceSet, hi, hj, i.property, j.property]
    simp only [hij, ite_false, add_zero, ha, hprod]
    split_ifs with hex
    · obtain ⟨v, hv⟩ := hex
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro w _ hw
        have hnot : ¬ (w ∈ (i : Sym2 V) ∧ w ∈ (j : Sym2 V)) := by
          intro h
          apply hij
          exact Subtype.ext (Sym2.eq_of_ne_mem hw h.1 hv.1 h.2 hv.2)
        exact ite_eq_right hnot
      · simp
    · exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hex ⟨v, h⟩)

private theorem shifted_charpoly {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + Matrix.scalar V c).charpoly =
      ∏ i, (X - C (hA.eigenvalues i + c)) := by
  rw [show A + Matrix.scalar V c = A - Matrix.scalar V (-c) by
    rw [map_neg, sub_neg_eq_add], Matrix.charpoly_sub_scalar, hA.charpoly_eq,
    Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    RCLike.ofReal_real_eq_id, id_eq, map_add, map_neg]
  ring

private theorem roots_shifted_charpoly {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + Matrix.scalar V c).charpoly.roots =
      Finset.univ.val.map (fun i => hA.eigenvalues i + c) := by
  rw [shifted_charpoly hA]
  classical
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, Polynomial.roots_mul (by
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem hv, Multiset.map_cons]
    rfl

private theorem card_spectrum_filter {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    ((Finset.univ.val.map f).filter p).card = Fintype.card {i // p (f i)} := by
  classical
  rw [Multiset.filter_map, Multiset.card_map]
  exact (Fintype.card_of_subtype (Finset.univ.filter (p ∘ f)) (by simp)).symm

/-- A cubic root graph with the stated fourth-trace budget has a line graph with
both median eigenvalues in the strict improvement interval `[-7/5, 7/5]`. -/
theorem lineGraph_median_abs_le_seven_fifths [Nonempty V] [Nonempty H.edgeSet]
    [DecidableRel H.lineGraph.Adj] (hdeg : ∀ v, H.degree v = 3)
    (hfour : (H.adjMatrix ℝ ^ 4).trace ≤ (63/4 : ℝ) * Fintype.card V) :
    MedianAbsLe H.lineGraph (7/5) := by
  classical
  let n := Fintype.card V
  let m := Fintype.card H.edgeSet
  have hmn : 2*m = 3*n := by
    have h := H.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hm : H.edgeFinset.card = Fintype.card H.edgeSet := by
      simp [SimpleGraph.edgeFinset]
    change 2 * Fintype.card H.edgeSet = 3 * Fintype.card V
    rw [← hm]
    exact h.symm.trans (Nat.mul_comm _ _)
  let B := edgeIncidence H
  have hpoly := Matrix.charpoly_mul_comm_of_le Bᵀ B (show n ≤ m by omega)
  change (Bᵀ * B).charpoly = X ^ (m-n) * (B * Bᵀ).charpoly at hpoly
  have hdiag : (Matrix.diagonal fun v => (H.degree v : ℝ)) = Matrix.scalar V 3 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.scalar_apply, hdeg]
  rw [edgeIncidence_transpose_mul H, edgeIncidence_mul_transpose H, hdiag] at hpoly
  have hr := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_pow, Polynomial.roots_X,
    roots_shifted_charpoly (adjHermitian H.lineGraph), roots_shifted_charpoly (adjHermitian H)] at hr
  obtain ⟨hup, hlo⟩ := cubic_adjacency_tail_counts H hdeg hfour
  apply median_abs_of_tails H.lineGraph (7/5)
  · have hc := congrArg (fun s : Multiset ℝ => (s.filter (fun x => (17/5 : ℝ) < x)).card) hr
    have hz : ¬ ((17/5 : ℝ) < 0) := by norm_num
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_nsmul,
      Multiset.filter_singleton, hz, ite_false, Multiset.card_nsmul, card_spectrum_filter] at hc
    have hzcard : (∅ : Multiset ℝ).card = 0 := rfl
    rw [hzcard, mul_zero, zero_add] at hc
    have he : Fintype.card {i : H.edgeSet // (17/5 : ℝ) < eigenvalue H.lineGraph i + 2} =
        Fintype.card {i : H.edgeSet // (7/5 : ℝ) < eigenvalue H.lineGraph i} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    have he' : Fintype.card {i : V // (17/5 : ℝ) < eigenvalue H i + 3} =
        Fintype.card {i : V // (2/5 : ℝ) < eigenvalue H i} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    change Fintype.card {i : H.edgeSet // (17/5 : ℝ) < eigenvalue H.lineGraph i + 2} =
      Fintype.card {i : V // (17/5 : ℝ) < eigenvalue H i + 3} at hc
    omega
  · have hc := congrArg (fun s : Multiset ℝ => (s.filter (fun x => x < (3/5 : ℝ))).card) hr
    have hz : (0 : ℝ) < 3/5 := by norm_num
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_nsmul,
      Multiset.filter_singleton, hz, ite_true, Multiset.card_nsmul, Multiset.card_singleton,
      mul_one, card_spectrum_filter] at hc
    have he : Fintype.card {i : H.edgeSet // eigenvalue H.lineGraph i + 2 < (3/5 : ℝ)} =
        Fintype.card {i : H.edgeSet // eigenvalue H.lineGraph i < -(7/5 : ℝ)} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    have he' : Fintype.card {i : V // eigenvalue H i + 3 < (3/5 : ℝ)} =
        Fintype.card {i : V // eigenvalue H i < (-12/5 : ℝ)} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    change Fintype.card {i : H.edgeSet // eigenvalue H.lineGraph i + 2 < (3/5 : ℝ)} =
      m - n + Fintype.card {i : V // eigenvalue H i + 3 < (3/5 : ℝ)} at hc
    omega

/-- Fourth closed-walk count at a vertex of a square-free regular graph. -/
theorem squareFree_regular_fourth_diag {d : ℕ} (hdeg : ∀ v, H.degree v = d)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    ∀ i : V, (H.adjMatrix ℝ ^ 4) i i = 2*(d : ℝ)^2-d := by
  classical
  let A := H.adjMatrix ℝ
  let B := A * A
  have hbdiag (i : V) : B i i = (d : ℝ) := by
    simpa [B, A, hdeg] using H.adjMatrix_mul_self_apply_self (α := ℝ) i
  have ha : A *ᵥ (fun _ => 1) = fun _ => (d : ℝ) := by
    ext i
    simp [A, H.adjMatrix_mulVec_apply, hdeg]
  have hbrow (i : V) : ∑ j, B i j = (d : ℝ)^2 := by
    calc
      _ = (B *ᵥ (fun _ => 1)) i := by simp [mulVec, dotProduct]
      _ = _ := by
        simp [B, ← mulVec_mulVec, ha, A, H.adjMatrix_mulVec_apply, hdeg, pow_two]
  have hboff (i j : V) (hij : i ≠ j) : B i j ^ 2 = B i j := by
    have hb : B i j = ∑ k : V, if H.Adj i k ∧ H.Adj j k then (1 : ℝ) else 0 := by
      change (∑ k : V, H.adjMatrix ℝ i k * H.adjMatrix ℝ k j) = _
      simp only [H.adjMatrix_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : H.Adj i k <;> by_cases h2 : H.Adj j k <;>
        simp [h1, h2, H.adj_comm k j]
    rw [hb]
    by_cases hex : ∃ k : V, H.Adj i k ∧ H.Adj j k
    · obtain ⟨k, hk⟩ := hex
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        exact ite_eq_right (fun h => hl (huniq hij h.1 h.2 hk.1 hk.2))
      · simp
    · have hz : (∑ k : V, if H.Adj i k ∧ H.Adj j k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (fun h => hex ⟨k, h⟩)
      simp [hz]
  have hsq (i j : V) : B i j ^ 2 = B i j + if i = j then (d : ℝ)^2-d else 0 := by
    rcases eq_or_ne i j with rfl | h
    · rw [hbdiag]; simp
    · simp [h, hboff i j h]
  have hsym : B.IsSymm := by
    simpa only [B, A, pow_two] using (H.isSymm_adjMatrix (α := ℝ)).pow 2
  intro i
  change (A ^ 4) i i = _
  rw [show A ^ 4 = B*B by dsimp [B]; noncomm_ring]
  change (∑ j, B i j * B j i) = _
  calc
    _ = ∑ j, B i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, hsym.apply i j]
    _ = _ := by
      simp_rw [hsq, Finset.sum_add_distrib, hbrow]
      simp
      ring

/-- The fourth trace in the cubic square-free case. -/
theorem cubic_squareFree_fourth_trace (hdeg : ∀ v, H.degree v = 3)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    (H.adjMatrix ℝ ^ 4).trace = 15 * Fintype.card V := by
  simp only [Matrix.trace, Matrix.diag, squareFree_regular_fourth_diag H hdeg huniq]
  norm_num [mul_comm]

/-- In particular, line graphs of square-free cubic graphs have both median
eigenvalues in `[-7/5, 7/5]`. -/
theorem lineGraph_squareFree_cubic_median_abs_le_seven_fifths [Nonempty V]
    [Nonempty H.edgeSet] [DecidableRel H.lineGraph.Adj] (hdeg : ∀ v, H.degree v = 3)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    MedianAbsLe H.lineGraph (7/5) := by
  apply lineGraph_median_abs_le_seven_fifths H hdeg
  rw [cubic_squareFree_fourth_trace H hdeg huniq]
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  linarith

end LineGraphs

section LocalPolynomial

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The expanded projective-plane polynomial `(A² - 3 I) (A² - 16 I)`. -/
noncomputable def projectivePlanePolynomial : Matrix V V ℝ :=
  G.adjMatrix ℝ ^ 4 - (19 : ℝ) • (G.adjMatrix ℝ ^ 2) + (48 : ℝ) • 1

/-- The diagonal vanishes for every square-free quartic graph. -/
theorem projectivePlanePolynomial_diagonal_zero (hdeg : ∀ v, G.degree v = 4)
    (huniq : ∀ {u v a b : V}, u ≠ v → G.Adj u a → G.Adj v a →
      G.Adj u b → G.Adj v b → a = b) (i : V) :
    projectivePlanePolynomial G i i = 0 := by
  have h2 : (G.adjMatrix ℝ ^ 2) i i = 4 := by
    simpa [pow_two, hdeg] using G.adjMatrix_mul_self_apply_self (α := ℝ) i
  rw [projectivePlanePolynomial, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    squareFree_regular_fourth_diag G hdeg huniq, h2]
  norm_num

/-- A nonzero projective-plane polynomial in a square-free quartic graph
has a positive and a negative quadratic direction. -/
theorem projectivePlanePolynomial_indefinite (hdeg : ∀ v, G.degree v = 4)
    (huniq : ∀ {u v a b : V}, u ≠ v → G.Adj u a → G.Adj v a →
      G.Adj u b → G.Adj v b → a = b)
    (hnz : projectivePlanePolynomial G ≠ 0) :
    (∃ x : V → ℝ, 0 < x ⬝ᵥ (projectivePlanePolynomial G *ᵥ x)) ∧
      (∃ x : V → ℝ, x ⬝ᵥ (projectivePlanePolynomial G *ᵥ x) < 0) := by
  let P := projectivePlanePolynomial G
  have hdiag (i : V) : P i i = 0 := projectivePlanePolynomial_diagonal_zero G hdeg huniq i
  have hsym : P.IsSymm := by
    change (projectivePlanePolynomial G)ᵀ = _
    simp [P, projectivePlanePolynomial, transpose_pow, G.transpose_adjMatrix]
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    apply hnz
    ext i j
    exact h i j
  have hq (a : ℝ) :
      let x : V → ℝ := Pi.single i 1 + Pi.single j a
      x ⬝ᵥ (P *ᵥ x) = 2*a*P i j := by
    dsimp only
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
      Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, hdiag i, hdiag j,
      hsym.apply i j, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    ring
  have hp : (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 + Pi.single j 1)) = 2 * P i j := by simpa using hq 1
  have hm : (Pi.single i 1 + Pi.single j (-1)) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 + Pi.single j (-1))) = -(2 * P i j) := by
    simpa using hq (-1)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨_, by rw [hm]; linarith⟩, ⟨_, by rw [hp]; linarith⟩⟩
  · exact ⟨⟨_, by rw [hp]; linarith⟩, ⟨_, by rw [hm]; linarith⟩⟩

end LocalPolynomial

section ExactMomentObstruction

/-- The normalized traces of powers zero through eight in the 78-vertex example. -/
def degreeEightMoment (k : Fin 9) : ℚ :=
  (![78, 0, 312, 0, 2184, 0, 24624, 56, 343880] : Fin 9 → ℚ) k / 78

private def degreeEightPoints (upper : Bool) : Fin 10 → ℚ :=
  if upper then
    ![(-3999 / 1000), (-3353 / 1000), (-3351 / 1000), (-853 / 500), (-341 / 200), (283 / 200), (59 / 25), (2361 / 1000), (3999 / 1000), 4]
  else
    ![(-3999 / 1000), (-593 / 250), (-2371 / 1000), (-283 / 200), (427 / 250), (1709 / 1000), (1683 / 500), (421 / 125), (3999 / 1000), 4]

private def degreeEightWeights (upper : Bool) : Fin 10 → ℚ :=
  if upper then
    ![(97706358451884810256613225 / 3759717377586244404365612928),
      (123555043882672132166375 / 6520980337904138328428544),
      (1558530567083427130121 / 156389315126367435630336),
      (32584305017767568728310 / 475584693174132572396457),
      (130972843024427246053331 / 356925106897260845119488),
      (177754636569082057777745437 / 539643517522288734571720704),
      (18114550724711336498587 / 637360495176232994156298),
      (623524359664784179137775 / 5186050562433685864727808),
      (71427951755685487707119471 / 3805041258194224009401183744),
      (1 / 78)]
  else
    ![(185750576784924163943501377 / 5895976633334060277572977266),
      (9668199612259306897327 / 189431794909425370482180),
      (10544427110957970727271 / 110344336225933876286220),
      (288836674659722233502111219 / 870036278742359812101084066),
      (5289801816153132423851 / 455885787464428364435340),
      (255637792967581729623 / 602627509711334487380),
      (91022781952032995806552 / 3930811741884818883653379),
      (466015906767917182603 / 93650116537623236990490),
      (23614712057709267981524984 / 1795208721499827703477564065),
      (1 / 78)]

def degreeEightTail (upper : Bool) (x : ℚ) : Prop :=
  (if upper then x else -x) > 0 ∧ x ^ 2 > 2

private instance (upper : Bool) (x : ℚ) : Decidable (degreeEightTail upper x) := by
  unfold degreeEightTail
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The moment tuple of the stored 78-vertex example admits positive rational
measures with more than half of their mass in either chosen strict tail.
Both measures keep a single normalized mass of `1/78` at `4`. -/
theorem degreeEight_moment_matching_tail_obstruction (upper : Bool) :
    ∃ x w : Fin 10 → ℚ,
      (∀ i, 0 < w i ∧ -4 < x i ∧ x i ≤ 4) ∧
      (∀ k : Fin 9, ∑ i, w i * (x i) ^ k.val = degreeEightMoment k) ∧
      (∀ i, x i = 4 ↔ i = 9) ∧ w 9 = 1/78 ∧
      (1/2 : ℚ) < ∑ i, if degreeEightTail upper (x i) then w i else 0 := by
  refine ⟨degreeEightPoints upper, degreeEightWeights upper, ?_⟩
  cases upper <;> decide +kernel

/-- Even with these exact moments, no real polynomial majorant of degree
at most eight can give a strict half-mass bound for the chosen tail. -/
theorem no_degreeEight_tail_majorant (upper : Bool) (a : Fin 9 → ℝ)
    (hnonneg : ∀ y : ℚ, -4 < y → y ≤ 4 → 0 ≤ ∑ k, a k * (y : ℝ)^k.val)
    (hmajor : ∀ y : ℚ, -4 < y → y ≤ 4 → degreeEightTail upper y →
      1 ≤ ∑ k, a k * (y : ℝ)^k.val) :
    (1/2 : ℝ) < ∑ k, a k * (degreeEightMoment k : ℝ) := by
  obtain ⟨x, w, hs, hm, _, _, ht⟩ := degreeEight_moment_matching_tail_obstruction upper
  let p (y : ℚ) := ∑ k : Fin 9, a k * (y : ℝ)^k.val
  have ht' : (1/2 : ℝ) < ∑ i, ((if degreeEightTail upper (x i) then w i else 0 : ℚ) : ℝ) := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr ht
    push_cast at hh
    exact hh
  refine ht'.trans_le ?_
  calc
    _ ≤ ∑ i, (w i : ℝ) * p (x i) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hw, hlo, hhi⟩ := hs i
      have hw' : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw.le
      by_cases hi : degreeEightTail upper (x i)
      · simpa [hi] using mul_le_mul_of_nonneg_left (hmajor (x i) hlo hhi hi) hw'
      · simpa [hi] using mul_nonneg hw' (hnonneg (x i) hlo hhi)
    _ = ∑ k : Fin 9, a k * ∑ i, (w i : ℝ) * (x i : ℝ)^k.val := by
      simp only [p, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      exact_mod_cast hm k

end ExactMomentObstruction

end MoharExtensions
