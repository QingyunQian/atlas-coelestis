import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matrix alternatives over the reals and the integers

Eliminating one nonnegative coefficient at a time gives a finite half-space
description over any linearly ordered field. Applying the same result over
the rationals yields exact certificates on a prescribed support.
-/

namespace ChemPaperLib.Foundations.Farkas

open Matrix
open scoped BigOperators

variable {ι κ K : Type*} [Fintype ι] [Fintype κ]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The feasible interval is nonempty precisely when every lower bound,
including zero, lies below every upper bound. -/
private theorem eliminateCoeff {α : Type*} (s : Finset α) (c d : α → K) :
    (∃ t : K, 0 ≤ t ∧ ∀ i ∈ s, t * c i ≤ d i) ↔
    (∀ i ∈ s, 0 ≤ c i → 0 ≤ d i) ∧
    (∀ i ∈ s, c i < 0 → ∀ j ∈ s, 0 < c j → d i / c i ≤ d j / c j) := by
  classical
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨fun i hi hci => (mul_nonneg ht hci).trans (h i hi), ?_⟩
    intro i hi hci j hj hcj
    exact ((div_le_iff_of_neg hci).2 (h i hi)).trans ((le_div_iff₀ hcj).2 (h j hj))
  · rintro ⟨hz, hp⟩
    let lower := insert 0 ((s.filter (fun i => c i < 0)).image (fun i => d i / c i))
    have h0 : (0 : K) ∈ lower := Finset.mem_insert_self ..
    let t := lower.max' ⟨0, h0⟩
    refine ⟨t, lower.le_max' 0 h0, ?_⟩
    intro j hj
    rcases lt_trichotomy (c j) 0 with hn | he | hpos
    · apply (div_le_iff_of_neg hn).1
      exact lower.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, hn⟩)))
    · simpa [he] using hz j hj he.ge
    · apply (le_div_iff₀ hpos).1
      apply lower.max'_le
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact div_nonneg (hz j hj hpos.le) hpos.le
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
        exact hp i hi hn j hj hpos

private def generated (v : κ → ι → K) (s : Finset κ) (b : ι → K) : Prop :=
  ∃ x : κ → K, (∀ j, 0 ≤ x j) ∧ ∑ j ∈ s, x j • v j = b

omit [Fintype κ] in
/-- Fourier–Motzkin elimination on the generating columns. -/
private theorem finiteHalfspaces (v : κ → ι → K) (s : Finset κ) :
    ∃ H : Finset (ι → K), ∀ b, generated v s b ↔ ∀ y ∈ H, 0 ≤ y ⬝ᵥ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e (i : ι) : ι → K := Pi.single i (1 : K)
    refine ⟨Finset.univ.image e ∪ Finset.univ.image (fun i => -e i), ?_⟩
    intro b
    constructor
    · rintro ⟨x, _, hx⟩
      simp only [Finset.sum_empty] at hx
      simp [← hx]
    · intro h
      refine ⟨0, fun _ => le_rfl, ?_⟩
      ext i
      have hp := h (e i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hn := h (-e i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      simp [e] at hp hn
      simpa using le_antisymm hp hn
  | @insert j s hj ih =>
    obtain ⟨H, hH⟩ := ih
    let c (y : ι → K) := y ⬝ᵥ v j
    let nonneg := H.filter (fun y => 0 ≤ c y)
    let neg := H.filter (fun y => c y < 0)
    let pos := H.filter (fun y => 0 < c y)
    let normal (p : (ι → K) × (ι → K)) := (c p.2)⁻¹ • p.2 - (c p.1)⁻¹ • p.1
    refine ⟨nonneg ∪ (neg ×ˢ pos).image normal, ?_⟩
    intro b
    have step : generated v (insert j s) b ↔ ∃ t : K, 0 ≤ t ∧ generated v s (b - t • v j) := by
      constructor
      · rintro ⟨x, hx, h⟩
        refine ⟨x j, hx j, x, hx, ?_⟩
        rw [Finset.sum_insert hj] at h
        exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans h)
      · rintro ⟨t, ht, x, hx, h⟩
        refine ⟨Function.update x j t, ?_, ?_⟩
        · intro k
          by_cases hk : k = j <;> simp [Function.update, hk, ht, hx]
        · rw [Finset.sum_insert hj, Function.update_self]
          have hs : ∀ k ∈ s, Function.update x j t k = x k := fun k hk =>
            Function.update_of_ne (fun (hkj : k = j) => hj (hkj ▸ hk)) ..
          simp only [Finset.sum_congr rfl (fun k hk => congrArg (· • v k) (hs k hk)), h]
          abel
    rw [step]
    simp_rw [hH, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    rw [eliminateCoeff H c (fun y => y ⬝ᵥ b)]
    simp only [Finset.mem_union, or_imp, forall_and, Finset.forall_mem_image]
    simp [nonneg, neg, pos, normal, sub_dotProduct, smul_dotProduct, div_eq_inv_mul,
      sub_nonneg, and_imp, Prod.forall, Finset.mem_product]
    grind

private theorem orderedFarkas (A : Matrix ι κ K) (b : ι → K) :
    (∃ x : κ → K, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∀ y : ι → K, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ y ⬝ᵥ b := by
  classical
  let v (j : κ) (i : ι) := A i j
  have repr (x : κ → K) : ∑ j, x j • v j = A *ᵥ x := by
    ext i
    simp [v, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨H, hH⟩ := finiteHalfspaces v Finset.univ
  constructor
  · rintro ⟨x, hx, rfl⟩ y hy
    rw [dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hy j) (hx j))
  · intro h
    obtain ⟨x, hx, hb⟩ := (hH b).2 (by
      intro y hy
      apply h
      intro j
      have hv : generated v Finset.univ (v j) := by
        refine ⟨Pi.single j 1, fun k => ?_, ?_⟩
        · by_cases hkj : k = j <;> simp [hkj]
        · rw [repr, mulVec_single_one]
          rfl
      simpa [v, mulVec, dotProduct, mul_comm] using (hH (v j)).1 hv y hy)
    exact ⟨x, hx, (repr x).symm.trans hb⟩

/-- A nonnegative combination of the columns exists iff every dual test is nonnegative. -/
theorem farkas_eq (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    (∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∀ y : ι → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ dotProduct y b :=
  orderedFarkas A b

/-- Every finitely generated cone in real coordinate space is closed. -/
theorem isClosed_nonnegImage (A : Matrix ι κ ℝ) :
    IsClosed {b | ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b} := by
  simp_rw [farkas_eq]
  simp_rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const (by unfold dotProduct; fun_prop)

/-- Inequality form for a nonnegative primal variable. The added identity
columns correspond to the nonnegative slack vector `b - A *ᵥ x`. -/
theorem farkas_le (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    (∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x ≤ b) ↔
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ dotProduct y b := by
  classical
  let B := fromCols A (1 : Matrix ι ι ℝ)
  have primal : (∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x ≤ b) ↔
      ∃ z : κ ⊕ ι → ℝ, (∀ j, 0 ≤ z j) ∧ B *ᵥ z = b := by
    constructor
    · rintro ⟨x, hx, hb⟩
      refine ⟨Sum.elim x (b - A *ᵥ x), ?_, ?_⟩
      · rintro (j | i)
        · exact hx j
        · exact sub_nonneg.mpr (hb i)
      · simp [B]
    · rintro ⟨z, hz, h⟩
      refine ⟨z ∘ Sum.inl, fun j => hz (.inl j), ?_⟩
      rw [← h]
      intro i
      simpa [B] using le_add_of_nonneg_right (a := (A *ᵥ (z ∘ Sum.inl)) i) (hz (.inr i))
  rw [primal, farkas_eq]
  simp [B, transpose_fromCols, fromRows_mulVec, Sum.forall]
  grind

/-- Rational data with a feasible real nonnegative solution have a feasible
rational solution: a rational separating normal would also separate over ℝ. -/
private theorem rationalFeasible (A : Matrix ι κ ℚ) (b : ι → ℚ)
    (h : ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ A.map Rat.cast *ᵥ x = fun i => (b i : ℝ)) :
    ∃ q : κ → ℚ, (∀ j, 0 ≤ q j) ∧ A *ᵥ q = b := by
  apply (orderedFarkas A b).2
  intro y hy
  have hr := (farkas_eq _ _).1 h (fun i => (y i : ℝ)) (by
    intro j
    change 0 ≤ ∑ i, (A i j : ℝ) * (y i : ℝ)
    exact_mod_cast hy j)
  change 0 ≤ ∑ i, (y i : ℝ) * (b i : ℝ) at hr
  change 0 ≤ ∑ i, y i * b i
  exact_mod_cast hr

/-- Transfer feasibility inside a rational box. The two blocks of unknowns
are the distances from the lower and upper faces of the box. -/
private theorem rationalKernelInBox (A : Matrix ι κ ℚ) (l u : κ → ℚ) (x : κ → ℝ)
    (hl : ∀ j, (l j : ℝ) ≤ x j) (hu : ∀ j, x j ≤ (u j : ℝ))
    (hAx : A.map Rat.cast *ᵥ x = 0) :
    ∃ q : κ → ℚ, (∀ j, l j ≤ q j ∧ q j ≤ u j) ∧ A *ᵥ q = 0 := by
  classical
  let B : Matrix (ι ⊕ κ) (κ ⊕ κ) ℚ := fromBlocks A 0 1 1
  let b : ι ⊕ κ → ℚ := Sum.elim (-(A *ᵥ l)) (u - l)
  let lr : κ → ℝ := fun j => l j
  let ur : κ → ℝ := fun j => u j
  let w : κ ⊕ κ → ℝ := Sum.elim (x - lr) (ur - x)
  have hB : B.map Rat.cast = fromBlocks (A.map Rat.cast) 0 1 (1 : Matrix κ κ ℝ) := by
    ext (i | i) (j | j) <;> simp [B]
    all_goals by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  obtain ⟨z, hz, he⟩ := rationalFeasible B b (by
    refine ⟨w, ?_, ?_⟩
    · rintro (j | j)
      · exact sub_nonneg.mpr (hl j)
      · exact sub_nonneg.mpr (hu j)
    · rw [hB, fromBlocks_mulVec]
      ext (i | j)
      · change ((A.map Rat.cast *ᵥ (x - lr)) + (0 : Matrix ι κ ℝ) *ᵥ (ur - x)) i =
          ((-((A *ᵥ l) i) : ℚ) : ℝ)
        simp [mulVec_sub, hAx, lr, mulVec, dotProduct]
      · change ((1 : Matrix κ κ ℝ) *ᵥ (x - lr) + (1 : Matrix κ κ ℝ) *ᵥ (ur - x)) j =
          ((u j - l j : ℚ) : ℝ)
        simp [ur, lr])
  have hzA : A *ᵥ (z ∘ Sum.inl) = -(A *ᵥ l) := by
    ext i
    simpa [B, b, fromBlocks_mulVec] using congrFun he (.inl i)
  have hzB (j : κ) : z (.inl j) + z (.inr j) = u j - l j := by
    simpa [B, b, fromBlocks_mulVec] using congrFun he (.inr j)
  refine ⟨(z ∘ Sum.inl) + l, fun j => ?_, by simp [mulVec_add, hzA]⟩
  change l j ≤ z (.inl j) + l j ∧ z (.inl j) + l j ≤ u j
  exact ⟨le_add_of_nonneg_left (hz _), by linarith [hz (.inr j), hzB j]⟩

/-- Rational points approximate a nonnegative real kernel vector on its
exact support. The rational box fixes every coordinate outside that support
to zero and has a strictly positive lower bound on each supported coordinate. -/
theorem exists_rat_kernel_approx (A : Matrix ι κ ℤ) (x : κ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hAx : A.map Int.cast *ᵥ x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : κ → ℚ, (∀ j, 0 ≤ q j) ∧ (∀ j, 0 < q j ↔ 0 < x j) ∧
      (A.map Int.cast) *ᵥ q = 0 ∧ ∀ j, |(q j : ℝ) - x j| < ε := by
  classical
  have bounds (j : κ) : ∃ l u : ℚ,
      (l : ℝ) ≤ x j ∧ x j ≤ (u : ℝ) ∧ x j - ε < l ∧ (u : ℝ) < x j + ε ∧
      (0 < x j → 0 < l) ∧ (x j = 0 → l = 0 ∧ u = 0) := by
    rcases (hx j).eq_or_lt with he | hj
    · exact ⟨0, 0, by simp [← he, hε]⟩
    · obtain ⟨l, hl, hlx⟩ := exists_rat_btwn (max_lt hj (sub_lt_self (x j) hε))
      obtain ⟨u, hxu, hu⟩ := exists_rat_btwn (lt_add_of_pos_right (x j) hε)
      exact ⟨l, u, hlx.le, hxu.le, (le_max_right ..).trans_lt hl, hu,
        fun _ => by exact_mod_cast (le_max_left ..).trans_lt hl, fun he => (hj.ne' he).elim⟩
  choose l u hl hu hlow hupp hpos hzero using bounds
  let M : Matrix ι κ ℚ := A.map Int.cast
  have castM : M.map (Rat.cast : ℚ → ℝ) = A.map Int.cast := by ext; simp [M]
  obtain ⟨q, hbox, hq⟩ := rationalKernelInBox M l u x hl hu (by rwa [castM])
  have hs (j : κ) : (0 < x j → 0 < q j) ∧ (x j = 0 → q j = 0) := by
    refine ⟨fun hj => (hpos j hj).trans_le (hbox j).1, fun hj => ?_⟩
    exact le_antisymm ((hbox j).2.trans (hzero j hj).2.le) ((hzero j hj).1.ge.trans (hbox j).1)
  refine ⟨q, fun j => ?_, fun j => ?_, hq, fun j => ?_⟩
  · rcases (hx j).eq_or_lt with he | hp
    · exact ((hs j).2 he.symm).ge
    · exact ((hs j).1 hp).le
  · exact ⟨fun hp => (hx j).lt_of_ne (fun he => hp.ne' ((hs j).2 he.symm)), (hs j).1⟩
  · have hlo : (l j : ℝ) ≤ q j := by exact_mod_cast (hbox j).1
    have hhi : (q j : ℝ) ≤ u j := by exact_mod_cast (hbox j).2
    exact abs_lt.mpr ⟨by linarith [hlow j], by linarith [hupp j]⟩

/-- A rational kernel witness with precisely the positive coordinates of the
given real witness. -/
theorem exists_rat_kernel_pos_of_real (A : Matrix ι κ ℤ) (x : κ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hAx : A.map Int.cast *ᵥ x = 0) :
    ∃ q : κ → ℚ, (∀ j, 0 ≤ q j) ∧ (∀ j, 0 < q j ↔ 0 < x j) ∧
      (A.map Int.cast) *ᵥ q = 0 := by
  obtain ⟨q, hq, hs, hker, _⟩ := exists_rat_kernel_approx A x hx hAx 1 one_pos
  exact ⟨q, hq, hs, hker⟩

/-- Clearing a single positive common denominator preserves the support and
gives the row identities in ℤ. -/
theorem exists_nat_kernel_pos_of_real (A : Matrix ι κ ℤ) (x : κ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hAx : A.map Int.cast *ᵥ x = 0) :
    ∃ k : κ → ℕ, (∀ j, 0 < k j ↔ 0 < x j) ∧
      ∀ i, ∑ j, A i j * (k j : ℤ) = 0 := by
  obtain ⟨q, hq, hsupport, hAq⟩ := exists_rat_kernel_pos_of_real A x hx hAx
  let Q := replicateRow Unit q
  have hden : (0 : ℚ) < Q.den := by exact_mod_cast Nat.pos_of_ne_zero Q.den_ne_zero
  let z (j : κ) := Q.num () j
  have hz (j : κ) : (z j : ℚ) = q j * Q.den :=
    (div_eq_iff hden.ne').mp (Q.num_div_den () j)
  have hn (j : κ) : 0 ≤ z j := by
    exact_mod_cast (hz j ▸ mul_nonneg (hq j) hden.le : (0 : ℚ) ≤ z j)
  refine ⟨fun j => (z j).toNat, fun j => ?_, fun i => ?_⟩
  · have he : (0 : ℚ) < z j ↔ 0 < q j := by rw [hz, mul_pos_iff_of_pos_right hden]
    simpa using (he.trans (hsupport j))
  · simp only [Int.toNat_of_nonneg (hn _)]
    have h : ∑ j, (A i j : ℚ) * (z j : ℚ) = 0 := by
      simp only [hz, ← mul_assoc, ← Finset.sum_mul]
      change ((A.map Int.cast *ᵥ q) i) * Q.den = 0
      simp [hAq]
    exact_mod_cast h

private theorem kernelOrthogonal (A : Matrix ι κ ℤ) (k : κ → ℕ)
    (hk : ∀ i, ∑ j, A i j * (k j : ℤ) = 0) (y : ι → ℝ) :
    ((A.map Int.cast)ᵀ *ᵥ y) ⬝ᵥ (fun j => (k j : ℝ)) = 0 := by
  have h : A.map Int.cast *ᵥ (fun j => (k j : ℝ)) = 0 := by
    ext i
    change ∑ j, (A i j : ℝ) * (k j : ℝ) = 0
    exact_mod_cast hk i
  rw [mulVec_transpose, ← dotProduct_mulVec, h, dotProduct_zero]

/-- Gordan's alternative: a nonzero nonnegative integer kernel vector
exists exactly when no row functional is strictly positive on every column. -/
theorem gordan_int (A : Matrix ι κ ℤ) :
    (∃ k : κ → ℕ, (∃ j, 0 < k j) ∧ (∀ i, ∑ j, A i j * (k j : ℤ) = 0)) ↔
      ¬ ∃ y : ι → ℝ, ∀ j, 0 < ((A.map Int.cast)ᵀ *ᵥ y) j := by
  classical
  let M : Matrix ι κ ℝ := A.map Int.cast
  constructor
  · rintro ⟨k, ⟨j, hj⟩, hk⟩ ⟨y, hy⟩
    have hp : 0 < (Mᵀ *ᵥ y) ⬝ᵥ (fun j => (k j : ℝ)) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hy i).le (Nat.cast_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (hy j) (Nat.cast_pos.mpr hj)⟩
    exact (kernelOrthogonal A k hk y).not_gt hp
  · intro h
    -- The additional row normalizes the sum of the coordinates to one.
    let U := replicateRow Unit (1 : κ → ℝ)
    let B := fromRows M U
    let b : ι ⊕ Unit → ℝ := Sum.elim 0 1
    obtain ⟨x, hx, hb⟩ := (farkas_eq B b).2 (by
      intro y hy
      have heval : y ⬝ᵥ b = y (.inr ()) := by simp [dotProduct, b, Fintype.sum_sum_type]
      rw [heval]
      by_contra! hneg
      apply h
      refine ⟨y ∘ Sum.inl, fun j => ?_⟩
      have hj := hy j
      simp only [B, transpose_fromRows, fromCols_mulVec, Pi.add_apply] at hj
      have hu : (Uᵀ *ᵥ (y ∘ Sum.inr)) j = y (.inr ()) := by
        simp [U, mulVec, dotProduct, replicateRow]
      rw [hu] at hj
      change 0 < (Mᵀ *ᵥ (y ∘ Sum.inl)) j
      linarith)
    have hAx : M *ᵥ x = 0 := by
      ext i
      exact congrFun hb (.inl i)
    have hsum : ∑ j, x j = 1 := by
      simpa [B, b, U, mulVec, dotProduct, replicateRow] using congrFun hb (.inr ())
    have hp : ∃ j, 0 < x j := by
      by_contra! hzero
      have hz (j) := le_antisymm (hzero j) (hx j)
      simp [hz] at hsum
    obtain ⟨k, hs, hk⟩ := exists_nat_kernel_pos_of_real A x hx hAx
    obtain ⟨j, hj⟩ := hp
    exact ⟨k, ⟨j, (hs j).2 hj⟩, hk⟩

/-- Stiemke's alternative: a coordinatewise positive integer kernel vector
exists exactly when the row space contains no nonzero nonnegative vector. -/
theorem stiemke_int (A : Matrix ι κ ℤ) :
    (∃ k : κ → ℕ, (∀ j, 0 < k j) ∧ (∀ i, ∑ j, A i j * (k j : ℤ) = 0)) ↔
      ¬ ∃ y : ι → ℝ, (∀ j, 0 ≤ ((A.map Int.cast)ᵀ *ᵥ y) j) ∧
        (∃ j, 0 < ((A.map Int.cast)ᵀ *ᵥ y) j) := by
  classical
  let M : Matrix ι κ ℝ := A.map Int.cast
  constructor
  · rintro ⟨k, hpos, hk⟩ ⟨y, hy, j, hj⟩
    have hp : 0 < (Mᵀ *ᵥ y) ⬝ᵥ (fun j => (k j : ℝ)) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hy i) (Nat.cast_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos hj (Nat.cast_pos.mpr (hpos j))⟩
    exact (kernelOrthogonal A k hk y).not_gt hp
  · intro h
    obtain ⟨u, hu, hMu⟩ := (farkas_eq M (-(M *ᵥ (1 : κ → ℝ)))).2 (by
      intro y hy
      have hz : Mᵀ *ᵥ y = 0 := by
        ext j
        exact le_antisymm (le_of_not_gt (fun hj => h ⟨y, hy, j, hj⟩)) (hy j)
      simp [dotProduct_mulVec, ← mulVec_transpose, hz])
    have hp (j : κ) : 0 < (u + 1) j := add_pos_of_nonneg_of_pos (hu j) one_pos
    have hker : M *ᵥ (u + 1) = 0 := by simp [mulVec_add, hMu]
    obtain ⟨k, hs, hk⟩ := exists_nat_kernel_pos_of_real A _ (fun j => (hp j).le) hker
    exact ⟨k, fun j => (hs j).2 (hp j), hk⟩

end ChemPaperLib.Foundations.Farkas
