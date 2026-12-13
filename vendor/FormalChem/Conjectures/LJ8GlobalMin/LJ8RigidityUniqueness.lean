import Conjectures.LJ8GlobalMin.LJ8SoundnessKernel

set_option autoImplicit false

/-! The distance, rigidity, and global assembly inequalities for the eight-particle problem. -/

open scoped BigOperators
open Matrix Set MeasureTheory
open LJ8SoundnessKernel

namespace LJ8RigidityUniqueness

noncomputable section

variable {N K : ℕ}

abbrev Points (N : ℕ) := Matrix (Fin N) (Fin 3) ℝ

def energyUpper : ℝ := -1982148919215 / 100000000000

def weakEdges (X : Points 8) : Finset (Fin 8 × Fin 8) := by
  classical
  exact (unorderedPairs 8).filter fun p => -(1 / 4 : ℝ) ≤ ljPair (sqDist X p.1 p.2)

theorem lj8_energy_ge_weak_edge_count (X : Points 8) :
    -28 + (3 / 4 : ℝ) * (weakEdges X).card ≤ ljEnergy X := by
  classical
  have hcard : (unorderedPairs 8).card = 28 := by decide
  let b : Fin 8 × Fin 8 → ℝ := fun p =>
    -1 + if -(1 / 4 : ℝ) ≤ ljPair (sqDist X p.1 p.2) then 3 / 4 else 0
  have hsum : (∑ p ∈ unorderedPairs 8, b p) ≤ ljEnergy X := by
    apply Finset.sum_le_sum
    intro p _
    by_cases h : -(1 / 4 : ℝ) ≤ ljPair (sqDist X p.1 p.2)
    · simp only [b, ite_eq_left h]
      linarith only [h]
    · simpa only [b, ite_eq_right h, add_zero] using ljPair_ge_neg_one (sqDist X p.1 p.2)
  have hb : ∑ p ∈ unorderedPairs 8, b p = -28 + (3 / 4 : ℝ) * (weakEdges X).card := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.sum_filter, weakEdges]
    ring
  rwa [← hb]

theorem lj8_at_most_ten_weak_edges (X : Points 8) (h : ljEnergy X ≤ energyUpper) :
    (weakEdges X).card ≤ 10 := by
  by_contra! hm
  have hn : (11 : ℝ) ≤ (weakEdges X).card := by exact_mod_cast Nat.succ_le_of_lt hm
  have he := lj8_energy_ge_weak_edge_count X
  unfold energyUpper at h
  linarith only [hn, he, h]

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

private theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSq_eq_trace (A : Matrix ι κ ℝ) : frobSq A = trace (Aᵀ * A) := by
  simp only [frobSq, trace, diag, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_smul (a : ℝ) (A : Matrix ι κ ℝ) : frobSq (a • A) = a ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem projector_left_contraction [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) (A : Matrix ι κ ℝ) :
    frobSq (P * A) ≤ frobSq A := by
  have hQ : (1 - P)ᵀ = 1 - P := by simp [hP]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have heq : frobSq (P * A) + frobSq ((1 - P) * A) = frobSq A := by
    simp only [frobSq_eq_trace, transpose_mul, hP, hQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P A, hi, ← Matrix.mul_assoc (1 - P) (1 - P) A, hQi,
      ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul]
    simp
  linarith only [heq, frobSq_nonneg ((1 - P) * A)]

theorem projector_frobenius_contraction [DecidableEq ι] (P A : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) :
    frobSq (P * A * P) ≤ frobSq A := by
  calc
    _ = frobSq (P * (P * A)ᵀ) := by rw [← frobSq_transpose ((P * A) * P), transpose_mul, hP]
    _ ≤ frobSq (P * A)ᵀ := projector_left_contraction P hP hi _
    _ = frobSq (P * A) := frobSq_transpose _
    _ ≤ _ := projector_left_contraction P hP hi _

def centered (X : Points N) : Prop := ∀ a, ∑ i, X i a = 0

def squaredDistances (X : Points N) : Matrix (Fin N) (Fin N) ℝ := sqDist X

def gram (X : Points N) : Matrix (Fin N) (Fin N) ℝ := X * Xᵀ

def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of (fun _ _ => (N : ℝ)⁻¹)

private theorem centering_transpose (N : ℕ) : (centering N)ᵀ = centering N := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

omit [Fintype κ] in
private theorem centering_mul (A : Matrix (Fin N) κ ℝ) (i : Fin N) (a : κ) :
    (centering N * A) i a = A i a - (N : ℝ)⁻¹ * ∑ j, A j a := by
  rw [centering, Matrix.sub_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, Finset.mul_sum]

private theorem centering_idempotent (N : ℕ) : centering N * centering N = centering N := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  rw [centering_mul]
  simp [centering, Matrix.one_apply, Finset.sum_sub_distrib, hN]

private theorem centering_gram (X : Points N) (hc : centered X) :
    centering N * gram X * centering N = gram X := by
  have hleft : centering N * X = X := by
    ext i a
    simp [centering_mul, hc a]
  have hright : (X : Matrix (Fin N) (Fin 3) ℝ)ᵀ * centering N = Xᵀ := by
    simpa only [transpose_mul, centering_transpose] using congrArg Matrix.transpose hleft
  rw [gram, ← Matrix.mul_assoc _ X Xᵀ, hleft, Matrix.mul_assoc, hright]

private theorem dist_expansion (X : Points N) :
    squaredDistances X = Matrix.of (fun i j => (∑ a : Fin 3, X i a ^ 2) +
        ∑ a : Fin 3, X j a ^ 2) - (2 : ℝ) • gram X := by
  ext i j
  simp only [squaredDistances, sqDist, Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, gram,
    Matrix.mul_apply, transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem centering_annihilates_norms (u : Fin N → ℝ) :
    centering N * Matrix.of (fun i j => u i + u j) * centering N = 0 := by
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ j => u j)
  have hL : centering N * L = 0 := by
    ext i a
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
    rw [centering_mul]
    simp [L, nsmul_eq_mul, hN]
  have hLt : Lᵀ * centering N = 0 := by
    simpa only [transpose_mul, centering_transpose, transpose_zero] using
      congrArg Matrix.transpose hL
  have heq : Matrix.of (fun i j => u i + u j) = Lᵀ + L := rfl
  rw [heq, Matrix.mul_add, Matrix.add_mul, hL, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc, hLt, Matrix.mul_zero]

theorem gram_from_squared_distances (X : Points N) (hc : centered X) :
    gram X = (-(1 / 2 : ℝ)) • (centering N * squaredDistances X * centering N) := by
  rw [dist_expansion, Matrix.mul_sub, Matrix.sub_mul, centering_annihilates_norms,
    Matrix.mul_smul, Matrix.smul_mul, centering_gram X hc, zero_sub, smul_neg, smul_smul]
  norm_num

def distanceError (X Y : Points N) : ℝ :=
  ∑ p ∈ unorderedPairs N, (sqDist X p.1 p.2 - sqDist Y p.1 p.2) ^ 2

private theorem sqDist_symm (X : Points N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem sum_symmetric_over_pairs (q : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, q i j = q j i) (hdiag : ∀ i, q i i = 0) :
    (∑ i, ∑ j, q i j) = 2 * ∑ p ∈ unorderedPairs N, q p.1 p.2 := by
  have hsplit (i : Fin N) : ∑ j, q i j =
      (∑ j, if i < j then q i j else 0) + ∑ j, if j < i then q j i else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h, hsym i j]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => if j < i then q j i else 0)]
  simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type, two_mul]

private theorem dist_frob_eq_twice (X Y : Points N) :
    frobSq (squaredDistances X - squaredDistances Y) = 2 * distanceError X Y := by
  exact sum_symmetric_over_pairs
    (fun i j => (sqDist X i j - sqDist Y i j) ^ 2)
    (fun i j => by rw [sqDist_symm X i j, sqDist_symm Y i j])
    (fun i => by simp [sqDist])

theorem gram_frob_le_half_dist_sq (X Y : Points N) (hx : centered X) (hy : centered Y) :
    frobSq (gram X - gram Y) ≤ (1 / 4 : ℝ) *
      frobSq (squaredDistances X - squaredDistances Y) ∧
    (1 / 4 : ℝ) * frobSq (squaredDistances X - squaredDistances Y) =
      (1 / 2 : ℝ) * distanceError X Y := by
  constructor
  · rw [gram_from_squared_distances X hx, gram_from_squared_distances Y hy, ← smul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, frobSq_smul]
    convert mul_le_mul_of_nonneg_left
      (projector_frobenius_contraction (centering N) (squaredDistances X - squaredDistances Y)
        (centering_transpose N) (centering_idempotent N)) (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
    norm_num
  · rw [dist_frob_eq_twice]
    ring

def midpoint (X Y : Points N) : Points N := (1 / 2 : ℝ) • (X + Y)

theorem gram_diff_eq_sym_product (X Y : Points N) :
    gram X - gram Y = midpoint X Y * (X - Y)ᵀ + (X - Y) * (midpoint X Y)ᵀ := by
  ext i j
  simp only [gram, midpoint, Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

def quadratic (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

def gramLower (a : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ v, a * (v ⬝ᵥ v) ≤ quadratic A v

private theorem quadratic_gram (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadratic (Aᵀ * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [quadratic, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem quadratic_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A - B) v = quadratic A v - quadratic B v := by
  simp only [quadratic, sub_mulVec, dotProduct_sub]

private theorem quadratic_add (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A + B) v = quadratic A v + quadratic B v := by
  simp only [quadratic, add_mulVec, dotProduct_add]

private theorem quadratic_smul (a : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (a • A) v = a * quadratic A v := by
  simp only [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dot_sq_le (v w : ι → ℝ) :
    (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private theorem trace_gram_product (M D : Matrix ι κ ℝ) :
    trace ((Mᵀ * M) * (Dᵀ * D)) = frobSq (M * Dᵀ) := by
  rw [frobSq_eq_trace, transpose_mul, transpose_transpose]
  calc
    _ = trace (D * ((Mᵀ * M) * Dᵀ)) := by
      rw [trace_mul_comm D]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem sym_product_frob_identity [DecidableEq κ] (M D : Matrix ι κ ℝ)
    (hs : (Mᵀ * D)ᵀ = Mᵀ * D) :
    frobSq (M * Dᵀ + D * Mᵀ) =
      2 * trace ((Mᵀ * M) * (Dᵀ * D)) + 2 * trace ((Mᵀ * D) ^ 2) := by
  let Z := M * Dᵀ
  have hz : Zᵀ = D * Mᵀ := by simp [Z, transpose_mul]
  have hcross : trace (Z * Z) = trace ((Mᵀ * D) ^ 2) := by
    have hs' : Dᵀ * M = Mᵀ * D := by simpa only [transpose_mul, transpose_transpose] using hs
    rw [show Z * Z = M * ((Dᵀ * M) * Dᵀ) by simp only [Z, Matrix.mul_assoc],
      trace_mul_comm M, Matrix.mul_assoc (Dᵀ * M) Dᵀ M, hs', pow_two]
  have hzsq : trace (Zᵀ * Z) = trace ((Mᵀ * M) * (Dᵀ * D)) :=
    (frobSq_eq_trace Z).symm.trans (trace_gram_product M D).symm
  rw [← hz]
  change frobSq (Z + Zᵀ) = _
  rw [frobSq_eq_trace, transpose_add, transpose_transpose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, hzsq, trace_mul_comm Z Zᵀ, trace_transpose_mul, hcross]
  ring

theorem sym_product_frobenius_lower [DecidableEq κ] (M D : Matrix ι κ ℝ) {μ : ℝ}
    (hs : (Mᵀ * D)ᵀ = Mᵀ * D) (hM : gramLower μ (Mᵀ * M)) :
    frobSq (M * Dᵀ + D * Mᵀ) =
      2 * trace ((Mᵀ * M) * (Dᵀ * D)) + 2 * trace ((Mᵀ * D) ^ 2) ∧
    2 * μ * frobSq D ≤ frobSq (M * Dᵀ + D * Mᵀ) := by
  have hid := sym_product_frob_identity M D hs
  refine ⟨hid, ?_⟩
  have hsq : 0 ≤ trace ((Mᵀ * D) ^ 2) := by
    simpa only [frobSq_eq_trace, hs, pow_two] using frobSq_nonneg (Mᵀ * D)
  have hbound : μ * frobSq D ≤ frobSq (M * Dᵀ) := by
    rw [← frobSq_transpose (M * Dᵀ), transpose_mul, transpose_transpose, frobSq, frobSq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hM (D i)
    rw [quadratic_gram] at hi
    simpa only [dotProduct, pow_two, mulVec, Matrix.mul_apply, transpose_apply, mul_comm] using hi
  rw [hid, trace_gram_product]
  linarith only [hsq, hbound]

private theorem midpoint_cross_symmetric (X Y : Points N)
    (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    ((midpoint X Y)ᵀ * (X - Y))ᵀ = (midpoint X Y)ᵀ * (X - Y) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  simp only [midpoint, transpose_mul, transpose_smul, transpose_sub, transpose_add,
    transpose_transpose, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, hxy]

private theorem midpoint_gram (X Y : Points N) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    (midpoint X Y)ᵀ * midpoint X Y =
      (1 / 4 : ℝ) • ((Xᵀ * X + Yᵀ * Y) + (Xᵀ * Y + Xᵀ * Y)) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  have hcoef : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [midpoint, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoef]
  congr 1
  simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, hxy]
  abel

private theorem midpoint_lower (X Y : Points N) {lam ε : ℝ}
    (he : 0 ≤ ε) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y)
    (hx : gramLower (lam - ε) (Xᵀ * X)) (hy : gramLower lam (Yᵀ * Y))
    (hc : gramLower (lam - ε) (Xᵀ * Y)) :
    gramLower (lam - ε) ((midpoint X Y)ᵀ * midpoint X Y) := by
  intro v
  rw [midpoint_gram X Y hs, quadratic_smul, quadratic_add, quadratic_add, quadratic_add]
  linarith only [hx v, hy v, hc v, mul_nonneg he (dot_self_nonneg v)]

def frobNorm (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frobSq A)

open scoped Matrix.Norms.Frobenius in
theorem frobNorm_triangle (A B : Matrix ι κ ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  simpa only [Matrix.frobenius_norm_def, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    ← Real.sqrt_eq_rpow, frobNorm, frobSq] using norm_add_le A B

private theorem frobNorm_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

private theorem quadratic_bound (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |quadratic A v| ≤ frobNorm A * (v ⬝ᵥ v) := by
  have hq : quadratic A v = ∑ p : ι × ι, A p.1 p.2 * (v p.1 * v p.2) := by
    simp only [quadratic, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => A p.1 p.2) (fun p => v p.1 * v p.2)
  have hv : (∑ p : ι × ι, (v p.1 * v p.2) ^ 2) = (v ⬝ᵥ v) ^ 2 := by
    simp only [Fintype.sum_prod_type, pow_two, dotProduct, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ha : (∑ p : ι × ι, A p.1 p.2 ^ 2) = frobSq A := Fintype.sum_prod_type _
  rw [← hq, ha, hv, ← frobNorm_sq A, ← mul_pow] at hcs
  have hn : 0 ≤ frobNorm A * (v ⬝ᵥ v) := mul_nonneg (Real.sqrt_nonneg _) (dot_self_nonneg v)
  simpa only [abs_of_nonneg hn] using (sq_le_sq.mp hcs)

private theorem cross_gram_lower (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε) :
    ∀ v, (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤
      ((Xᵀ * Y) *ᵥ v) ⬝ᵥ ((Xᵀ * Y) *ᵥ v) := by
  intro v
  let u := Y *ᵥ v
  have hub := neg_abs_le (quadratic (gram X - gram Y) u)
  have he := mul_le_mul_of_nonneg_right hε (dot_self_nonneg u)
  have hb := quadratic_bound (gram X - gram Y) u
  -- Rayleigh on the image of Y: use Cauchy–Schwarz on v and YᵀYv.
  have hd : v ⬝ᵥ (Yᵀ *ᵥ u) = u ⬝ᵥ u := by
    simp only [dotProduct_mulVec, vecMul_transpose, u]
  have hl := hY v
  rw [quadratic_gram] at hl
  change lam * (v ⬝ᵥ v) ≤ u ⬝ᵥ u at hl
  have hcs := dot_sq_le v (Yᵀ *ᵥ u)
  rw [hd] at hcs
  have hgram : lam * (u ⬝ᵥ u) ≤ (Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u) := by
    by_cases hz : v = 0
    · simp [hz, u]
    · have hv : 0 < v ⬝ᵥ v :=
        lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
      apply le_of_mul_le_mul_right _ hv
      calc
        _ ≤ (u ⬝ᵥ u) ^ 2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hl (dot_self_nonneg u)]
        _ ≤ _ := by simpa only [mul_comm ((Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u))] using hcs
  rw [quadratic_sub] at hub hb
  have hg (A : Points N) : quadratic (gram A) u = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
    simpa only [gram, transpose_transpose] using quadratic_gram Aᵀ u
  rw [hg X, hg Y] at hub hb
  rw [← Matrix.mulVec_mulVec]
  change (lam - ε) * (u ⬝ᵥ u) ≤ (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u)
  nlinarith only [hub, hb, he, hgram]

private theorem cross_mulVec_injective (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : Function.Injective (Xᵀ * Y).mulVec := by
  have hlampos : 0 < lam := (Real.sqrt_nonneg _).trans hε |>.trans_lt hlam
  intro v w h
  have hz : (Xᵀ * Y) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
  have hb := cross_gram_lower X Y hY hε (v - w)
  rw [hz, zero_dotProduct] at hb
  have h0 : (Y *ᵥ (v - w)) ⬝ᵥ (Y *ᵥ (v - w)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hlam)) (dot_self_nonneg _)
  have hv := hY (v - w)
  rw [quadratic_gram, h0] at hv
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hv hlampos) (dot_self_nonneg _)))

theorem procrustes_configuration_gram_lower (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : gramLower (lam - ε) (Xᵀ * X) := by
  intro w
  have hu := mulVec_injective_iff_isUnit.mp (cross_mulVec_injective X Y hY hε hlam)
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu w
  let z := (Xᵀ * Y) *ᵥ v
  change (lam - ε) * (z ⬝ᵥ z) ≤ quadratic (Xᵀ * X) z
  rw [quadratic_gram]
  have hz : (X *ᵥ z) ⬝ᵥ (Y *ᵥ v) = z ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec, ← X.transpose_transpose, vecMul_transpose, Matrix.mulVec_mulVec]
  have hcs := dot_sq_le (X *ᵥ z) (Y *ᵥ v)
  rw [hz] at hcs
  have hb := cross_gram_lower X Y hY hε v
  change (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤ z ⬝ᵥ z at hb
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hp : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (dot_self_nonneg z) (Ne.symm (mt dotProduct_self_eq_zero.mp hz0))
    apply le_of_mul_le_mul_right _ hp
    have hl := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hlam.le)
    have hr := mul_le_mul_of_nonneg_right hb (dot_self_nonneg (X *ᵥ z))
    nlinarith only [hl, hr]

theorem procrustes_cross_gram_square_lower (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    (Xᵀ * Y) ^ 2 = Yᵀ * gram X * Y ∧ gramLower (lam * (lam - ε)) ((Xᵀ * Y) ^ 2) := by
  let C := Xᵀ * Y
  have ht : Cᵀ = Yᵀ * X := by simp only [C, transpose_mul, transpose_transpose]
  change C ^ 2 = _ ∧ _
  constructor
  · calc
      C ^ 2 = Cᵀ * C := by rw [pow_two, hs]
      _ = Yᵀ * gram X * Y := by simp only [ht, C, gram, Matrix.mul_assoc]
  · intro v
    have hy := hY v
    rw [quadratic_gram] at hy
    rw [pow_two, show C * C = Cᵀ * C by rw [hs], quadratic_gram]
    calc
      _ ≤ (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hlam.le)]
      _ ≤ _ := cross_gram_lower X Y hY hε v

section MatrixOrder

open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem lower_iff_smul_one_le [DecidableEq ι] {a : ℝ} {A : Matrix ι ι ℝ}
    (hA : Aᵀ = A) : gramLower a A ↔ a • (1 : Matrix ι ι ℝ) ≤ A := by
  have hsym : (A - a • (1 : Matrix ι ι ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_smul, hA]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, gramLower, quadratic]

theorem procrustes_cross_gram_lower (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    gramLower (Real.sqrt (lam * (lam - ε))) (Xᵀ * Y) := by
  let C := Xᵀ * Y
  have hs : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have hlampos : 0 < lam := (Real.sqrt_nonneg _).trans hε |>.trans_lt hlam
  have ha : 0 ≤ lam * (lam - ε) := mul_nonneg hlampos.le (sub_nonneg.mpr hlam.le)
  have hsq : gramLower (lam * (lam - ε)) (C * C) := by
    simpa only [C, pow_two] using (procrustes_cross_gram_square_lower X Y hY hε hlam hs).2
  let a := Real.sqrt (lam * (lam - ε))
  let hHerm := hc.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := hHerm.eigenvectorUnitary
  have hEig (i : Fin 3) : a ≤ hHerm.eigenvalues i := by
    let v : Fin 3 → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hv : v ≠ 0 := (WithLp.ofLp_eq_zero (p := 2)).not.mpr
      (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
    have hp : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    have hev : C *ᵥ v = hHerm.eigenvalues i • v := hHerm.mulVec_eigenvectorBasis i
    have hq := hsq v
    rw [quadratic, ← Matrix.mulVec_mulVec, hev, mulVec_smul, hev, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hq
    have hpow : lam * (lam - ε) ≤ (hHerm.eigenvalues i) ^ 2 := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hq]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (hc.eigenvalues_nonneg i)).mp
      (by simpa only [a, Real.sq_sqrt ha] using hpow)
  have hUU : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hSpectral : C = U * diagonal hHerm.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hHerm.spectral_theorem
  apply (lower_iff_smul_one_le hs).mpr
  rw [Matrix.le_iff]
  have hdiag : diagonal (fun i => hHerm.eigenvalues i - a) =
      diagonal hHerm.eigenvalues - a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hpos : (diagonal (fun i => hHerm.eigenvalues i - a)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hEig i)
  have hcong := hpos.mul_mul_conjTranspose_same U
  rw [conjTranspose_eq_transpose_of_trivial, hdiag, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hSpectral] at hcong
  exact hcong

theorem procrustes_midpoint_gram_lower (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    gramLower (lam - ε) ((midpoint X Y)ᵀ * midpoint X Y) := by
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans hε
  have hs : (Xᵀ * Y)ᵀ = Xᵀ * Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  apply midpoint_lower X Y he hs (procrustes_configuration_gram_lower X Y hY hε hlam) hY
  intro v
  refine (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)).trans
    (procrustes_cross_gram_lower X Y hY hε hlam hc v)
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_nonneg he (sub_nonneg.mpr hlam.le)]

end MatrixOrder

theorem procrustes_displacement_bound (X Y : Points N) {lam ε R : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    2 * (lam - ε) * frobSq (X - Y) ≤ frobSq (gram X - gram Y) ∧
    frobSq (gram X - gram Y) ≤ ε ^ 2 ∧
    (0 ≤ R → ε ^ 2 ≤ 2 * R ^ 2 * (lam - ε) → frobNorm (X - Y) ≤ R) := by
  have hs : (Xᵀ * Y)ᵀ = Xᵀ * Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have hlow := (sym_product_frobenius_lower (midpoint X Y) (X - Y)
    (midpoint_cross_symmetric X Y hs) (procrustes_midpoint_gram_lower X Y hY hε hlam hc)).2
  rw [← gram_diff_eq_sym_product] at hlow
  have hu : frobSq (gram X - gram Y) ≤ ε ^ 2 := by
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hε 2
  refine ⟨hlow, hu, fun hR hrad => ?_⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hR, le_of_mul_le_mul_left ?_ (show 0 < 2 * (lam - ε) by positivity)⟩
  calc
    _ ≤ frobSq (gram X - gram Y) := hlow
    _ ≤ ε ^ 2 := hu
    _ ≤ 2 * R ^ 2 * (lam - ε) := hrad
    _ = _ := by ring

def rigidSlice (Y D : Points N) : Prop :=
  centered D ∧ (∑ i, D i ⨯₃ Y i) = 0

theorem procrustes_orthogonal_to_rigid_motions (X Y : Points N)
    (hx : centered X) (hy : centered Y) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    rigidSlice Y (X - Y) := by
  constructor
  · intro a
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hx a, hy a, sub_self]
  · have hsym (a b : Fin 3) :
      ∑ i, X i a * Y i b = ∑ i, X i b * Y i a :=
        (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A a b) hs).symm
    have hzero (a b : Fin 3) :
        ∑ i, ((X i a - Y i a) * Y i b - (X i b - Y i b) * Y i a) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, hsym a b, mul_comm (Y _ b) (Y _ a),
        sub_self]
    funext a
    fin_cases a
    · simpa [cross_apply, Finset.sum_apply, Matrix.sub_apply] using hzero 1 2
    · simpa [cross_apply, Finset.sum_apply, Matrix.sub_apply] using hzero 2 0
    · simpa [cross_apply, Finset.sum_apply, Matrix.sub_apply] using hzero 0 1

def sliceEndpoint (K k : ℕ) : ℝ := (k : ℝ) / K

def sliceWeight (K k : ℕ) : ℝ := (2 * (K : ℝ) - 2 * (k : ℝ) - 1) / (2 * (K : ℝ) ^ 2)

private theorem integral_taylor_weight {a b c : ℝ} :
    (∫ t in a..b, (1 - t) * c) = c * (b - b ^ 2 / 2) - c * (a - a ^ 2 / 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hi := hasDerivAt_id t
    have hpoly : c * (1 - (2 * t ^ (2 - 1) * 1) / 2) = (1 - t) * c := by
      norm_num
      ring
    have hder := (hi.sub ((hi.pow 2).div_const 2)).const_mul c
    change HasDerivAt (fun b : ℝ => c * (b - b ^ 2 / 2))
      (c * (1 - (2 * t ^ (2 - 1) * 1) / 2)) t at hder
    exact hpoly ▸ hder
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) * c).intervalIntegrable a b

theorem taylor_second_order_integral_remainder (f f' f'' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (1 - t) * f'' t) = f 1 - f 0 - f' 0 := by
  have hinterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc' : ContinuousOn f' (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => 1 - t) (u' := fun _ => -1) (v := f') (v' := f'')
    (a := 0) (b := 1) (by fun_prop) (hinterval ▸ hc')
    (fun t _ => by simpa using (hasDerivAt_id t).const_sub 1)
    (fun t ht => hd t ⟨(by simpa using ht.1 : 0 < t).le, (by simpa using ht.2 : t < 1).le⟩)
    (continuous_const.intervalIntegrable _ _) ((hinterval ▸ hc).intervalIntegrable)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t ht => hf t (hinterval ▸ ht))
    ((hinterval ▸ hc').intervalIntegrable)
  simp only [neg_one_mul, intervalIntegral.integral_neg, hFTC, sub_self, zero_mul,
    sub_zero, zero_sub, one_mul] at hIBP
  linarith only [hIBP]

theorem taylor_second_order_integral_coercivity
    (f f' f'' : ℝ → ℝ) (c : ℕ → ℝ) (hK : 0 < K)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) (hstat : f' 0 = 0)
    (hs : ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)), c k ≤ f'' t) :
    ∑ k ∈ Finset.range K, sliceWeight K k * c k ≤ f 1 - f 0 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmain : (∫ t in (0 : ℝ)..1, (1 - t) * f'' t) = f 1 - f 0 := by
    rw [taylor_second_order_integral_remainder f f' f'' hf hd hc, hstat, sub_zero]
  have ha (k : ℕ) (hk : k < K) :
      sliceEndpoint K k ≤ sliceEndpoint K (k + 1) ∧
      Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    unfold sliceEndpoint
    have hlast : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hKr.le,
      Icc_subset_Icc (by positivity) ((div_le_iff₀ hKr).2 (by simpa using hlast))⟩
  have hint (k : ℕ) (hk : k < K) :
      IntervalIntegrable (fun t : ℝ => (1 - t) * f'' t) volume
        (sliceEndpoint K k) (sliceEndpoint K (k + 1)) :=
    (((continuous_const.sub continuous_id).continuousOn.mul hc).mono
      (by simpa only [uIcc_of_le (ha k hk).1] using (ha k hk).2)).intervalIntegrable
  rw [← hmain]
  have hjoin := intervalIntegral.sum_integral_adjacent_intervals (a := sliceEndpoint K) hint
  have hstart : sliceEndpoint K 0 = 0 := by simp [sliceEndpoint]
  have hend : sliceEndpoint K K = 1 := by simp [sliceEndpoint, hKr.ne']
  rw [hstart, hend] at hjoin
  rw [← hjoin]
  apply Finset.sum_le_sum
  intro k hkm
  have hk := Finset.mem_range.mp hkm
  have hmono := intervalIntegral.integral_mono_on (ha k hk).1
    (f := fun t : ℝ => (1 - t) * c k) (g := fun t : ℝ => (1 - t) * f'' t)
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) * c k).intervalIntegrable _ _)
    (hint k hk) (fun t ht => mul_le_mul_of_nonneg_left (hs k hk t ht)
      (sub_nonneg.mpr ((ha k hk).2 ht).2))
  convert hmono using 1
  rw [integral_taylor_weight]
  unfold sliceEndpoint sliceWeight
  push_cast
  field_simp
  ring

def strictlyDiagonallyDominant (A : Matrix ι ι ℝ) : Prop := by
  classical
  exact ∀ i, (∑ j, if i = j then 0 else |A i j|) < A i i

theorem gershgorin_posDef (A : Matrix ι ι ℝ) (hs : Aᵀ = A)
    (hd : strictlyDiagonallyDominant A) : A.PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hs) ?_
  intro v hv
  simp only [star_trivial]
  let w (i j : ι) : ℝ := if i = j then 0 else |A i j|
  have hA (i j : ι) : A i j = A j i :=
    (congrArg (fun B : Matrix ι ι ℝ => B i j) hs).symm
  have hw (i j : ι) : w i j = w j i := by simp [w, eq_comm, hA i j]
  have hterm (i j : ι) : (if i = j then A i i * v i ^ 2 else 0) -
      w i j * ((v i ^ 2 + v j ^ 2) / 2) ≤ v i * (A i j * v j) := by
    by_cases h : i = j
    · subst j
      simp [w, pow_two, mul_left_comm, mul_comm]
    · have hbound : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have ha := mul_le_mul_of_nonneg_left hbound (abs_nonneg (A i j))
      have hn := neg_abs_le (v i * (A i j * v j))
      rw [abs_mul, abs_mul] at hn
      simp only [w, ite_eq_right h, zero_sub]
      linarith only [ha, hn, show |A i j| * (|v i| * |v j|) = |v i| * (|A i j| * |v j|) by ring]
  have hpairs : (∑ i, ∑ j, w i j * ((v i ^ 2 + v j ^ 2) / 2)) =
      ∑ i, (∑ j, w i j) * v i ^ 2 := by
    have hswap : (∑ i, ∑ j, w i j * v j ^ 2) = ∑ i, ∑ j, w i j * v i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hw j i]
    simp only [add_div, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
      hswap, ← Finset.sum_mul]
    ring
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hterm i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hpairs,
    ← Finset.mul_sum] at hsum
  unfold dotProduct mulVec
  have hmargin : 0 < ∑ i, (A i i - ∑ j, w i j) * v i ^ 2 := by
    have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sub_nonneg.mpr (hd j).le) (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (sub_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩
  simp only [sub_mul, Finset.sum_sub_distrib] at hmargin
  exact lt_of_lt_of_le hmargin hsum

private theorem quadratic_congruence (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadratic (Pᵀ * A * P) v = quadratic A (P *ᵥ v) := by
  rw [quadratic, quadratic, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

def integratedHessian (K : ℕ) (H : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range K, sliceWeight K k • H k

private theorem quadratic_sum (s : Finset ℕ) (H : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (∑ k ∈ s, H k) v = ∑ k ∈ s, quadratic (H k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadratic]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quadratic_add, ih]

def flatten (D : Points N) (p : Fin N × Fin 3) : ℝ := D p.1 p.2

/-- The projected integrated Hessian and the directional bounds on its slices. -/
structure SlicedHessianCertificate (E : Points N → ℝ) (Y : Points N) (R : ℝ)
    (K : ℕ) (κ : Type*) [Fintype κ] where
  H : ℕ → Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ
  P : Matrix (Fin N × Fin 3) κ ℝ
  span_slice : ∀ D, rigidSlice Y D → ∃ v, P *ᵥ v = flatten D
  symmetric : (Pᵀ * integratedHessian K H * P)ᵀ = Pᵀ * integratedHessian K H * P
  diagonal_dominance : strictlyDiagonallyDominant (Pᵀ * integratedHessian K H * P)
  path_bounds : ∀ D, rigidSlice Y D → frobNorm D ≤ R →
      ∃ f' : ℝ → ℝ, ∃ T : ℝ → Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => E (Y + t • D)) (f' t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (quadratic (T t) (flatten D)) t) ∧
        ContinuousOn (fun t => quadratic (T t) (flatten D)) (Icc (0 : ℝ) 1) ∧
        f' 0 = 0 ∧
        ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)),
          quadratic (H k) (flatten D) ≤ quadratic (T t) (flatten D)

theorem sliced_hessian_strict_minimum (E : Points N → ℝ) (Y : Points N)
    {R : ℝ} (hK : 0 < K) (cert : SlicedHessianCertificate E Y R K κ)
    (D : Points N) (hs : rigidSlice Y D) (hR : frobNorm D ≤ R) (hD : D ≠ 0) :
    E Y < E (Y + D) := by
  obtain ⟨H, P, hspan, hsym, hdom, hpath⟩ := cert
  obtain ⟨v, hv⟩ := hspan D hs
  have hv0 : v ≠ 0 := by
    intro heq
    rw [heq, mulVec_zero] at hv
    apply hD
    ext i j
    exact (congrFun hv (i, j)).symm
  have hp := (gershgorin_posDef _ hsym hdom).dotProduct_mulVec_pos hv0
  change 0 < quadratic (Pᵀ * integratedHessian K H * P) v at hp
  simp only [quadratic_congruence, hv, integratedHessian, quadratic_sum, quadratic_smul] at hp
  obtain ⟨f', T, hf, hd, hc, hstat, hslice⟩ := hpath D hs hR
  have hb := taylor_second_order_integral_coercivity _ f' (fun t => quadratic (T t) (flatten D))
    (fun k => quadratic (H k) (flatten D)) hK hf hd hc hstat hslice
  simp only [one_smul, zero_smul, add_zero] at hb
  linarith only [hp, hb]

def lambdaZero : ℝ := 8524462 / 10000000

def radiusMax : ℝ := 403 / 10000

def epsilonMax : ℝ :=
  74567703466829592062431309512894095783802733625 / 1461501637330902918203684832716283019655932542976

def distanceMax : ℝ :=
  118891895548773518859280558688087399473031155 / 22835963083295358096932575511191922182123945984

def gramMax : ℝ :=
  1390085600079257490743566029862016023445287649482808289812033087326391679230625317931896611561 /
  533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144

def referenceErrorSq : ℝ := 7 / 365375409332725729550921208179070754913983135744

theorem certificate_procrustes_constants :
    0 < epsilonMax ∧ epsilonMax < lambdaZero ∧ 0 < radiusMax ∧
    epsilonMax ^ 2 ≤ 2 * radiusMax ^ 2 * (lambdaZero - epsilonMax) := by
  norm_num [epsilonMax, lambdaZero, radiusMax]

theorem certificate_thirty_two_slice_weights :
    (∑ k ∈ Finset.range 32, sliceWeight 32 k) = 1 / 2 := by
  norm_num [sliceWeight, Finset.sum_range_succ]

theorem certificate_reference_error_margin :
    Real.sqrt distanceMax + Real.sqrt referenceErrorSq ≤ epsilonMax * Real.sqrt 2 := by
  have ha : 0 ≤ distanceMax := by norm_num [distanceMax]
  have hb : 0 ≤ referenceErrorSq := by norm_num [referenceErrorSq]
  have hc : 0 ≤ 2 * epsilonMax ^ 2 - distanceMax - referenceErrorSq := by
    norm_num [epsilonMax, distanceMax, referenceErrorSq]
  have hd : 4 * distanceMax * referenceErrorSq ≤
      (2 * epsilonMax ^ 2 - distanceMax - referenceErrorSq) ^ 2 := by
    norm_num [epsilonMax, distanceMax, referenceErrorSq]
  have hcross : 2 * Real.sqrt distanceMax * Real.sqrt referenceErrorSq ≤
      2 * epsilonMax ^ 2 - distanceMax - referenceErrorSq := by
    apply (sq_le_sq₀ (by positivity) hc).mp
    calc
      _ = 4 * (Real.sqrt distanceMax) ^ 2 * (Real.sqrt referenceErrorSq) ^ 2 := by ring
      _ = 4 * distanceMax * referenceErrorSq := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ ≤ _ := hd
  apply (sq_le_sq₀ (by positivity) (mul_nonneg certificate_procrustes_constants.1.le
    (Real.sqrt_nonneg 2))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hcross, Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem certificate_gram_error_margin :
    Real.sqrt gramMax + Real.sqrt (referenceErrorSq / 2) ≤ epsilonMax := by
  -- The reference radius rounded upward on the certificate's 160-bit grid.
  let r : ℝ := 4523386223022818649090963 / 1461501637330902918203684832716283019655932542976
  have hr : Real.sqrt (referenceErrorSq / 2) ≤ r :=
    Real.sqrt_le_iff.mpr (by norm_num [r, referenceErrorSq])
  have hg : Real.sqrt gramMax ≤ epsilonMax - r :=
    Real.sqrt_le_iff.mpr (by norm_num [gramMax, epsilonMax, r])
  exact (add_le_add hg hr).trans_eq (sub_add_cancel _ _)

def distVector (X : Points N) (e : Edge N) : ℝ := sqDist X e.val.1 e.val.2

def referenceError (X : Points N) (ref : Edge N → ℝ) : ℝ :=
  ∑ e, (distVector X e - ref e) ^ 2

def refDistMatrix (ref : Edge N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
  if hij : i < j then ref ⟨(i, j), hij⟩ else if hji : j < i then ref ⟨(j, i), hji⟩ else 0

def gramRef (ref : Edge N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (-(1 / 2 : ℝ)) • (centering N * refDistMatrix ref * centering N)

theorem gram_ref_frob_le (Y : Points N) (ref : Edge N → ℝ) (hy : centered Y) :
    frobSq (gram Y - gramRef ref) ≤ (1 / 2 : ℝ) * referenceError Y ref := by
  let q (i j : Fin N) := (sqDist Y i j - refDistMatrix ref i j) ^ 2
  have hsym (i j : Fin N) : q i j = q j i := by
    dsimp only [q]
    rw [sqDist_symm Y i j]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [refDistMatrix, h, not_lt_of_gt h]
    · rfl
    · simp [refDistMatrix, h, not_lt_of_gt h]
  have hpairs : ∑ p ∈ unorderedPairs N, q p.1 p.2 = referenceError Y ref := by
    calc
      _ = ∑ e : Edge N, q e.val.1 e.val.2 := by
        apply Finset.sum_subtype
        intro p
        simp [unorderedPairs]
      _ = _ := Finset.sum_congr rfl fun e _ => by simp [q, refDistMatrix, distVector, e.property]
  have hd : frobSq (squaredDistances Y - refDistMatrix ref) = 2 * referenceError Y ref := by
    exact (sum_symmetric_over_pairs q hsym (fun i => by simp [q, sqDist, refDistMatrix])).trans
      (congrArg (2 * ·) hpairs)
  rw [gram_from_squared_distances Y hy, gramRef, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
    frobSq_smul]
  have hc := projector_frobenius_contraction (centering N) (squaredDistances Y - refDistMatrix ref)
    (centering_transpose N) (centering_idempotent N)
  linarith only [hc, hd]

theorem frobNorm_of_gram_bounds (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hG : frobSq (gram X - gramRef ref) ≤ gramMax)
    (hY : referenceError Y ref ≤ referenceErrorSq) :
    frobNorm (gram X - gram Y) ≤ epsilonMax := by
  have hR : frobSq (gramRef ref - gram Y) ≤ referenceErrorSq / 2 := by
    have heq : frobSq (gramRef ref - gram Y) = frobSq (gram Y - gramRef ref) := by
      simp only [frobSq, Matrix.sub_apply, sub_sq_comm (gramRef ref _ _) (gram Y _ _)]
    rw [heq]
    linarith only [gram_ref_frob_le Y ref hy, hY]
  rw [gram_from_squared_distances X hx] at hG ⊢
  calc
    _ = frobNorm ((_ - gramRef ref) + (gramRef ref - gram Y)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := frobNorm_triangle _ _
    _ ≤ Real.sqrt gramMax + Real.sqrt (referenceErrorSq / 2) :=
      add_le_add (Real.sqrt_le_sqrt hG) (Real.sqrt_le_sqrt hR)
    _ ≤ _ := certificate_gram_error_margin

private theorem distanceError_eq_reference (X Y : Points N) :
    distanceError X Y = referenceError X (distVector Y) := by
  classical
  unfold distanceError referenceError
  apply Finset.sum_subtype
  intro p
  simp [unorderedPairs]

theorem distance_error_triangle (X Y : Points N) (ref : Edge N → ℝ) :
    Real.sqrt (distanceError X Y) ≤
      Real.sqrt (referenceError X ref) + Real.sqrt (referenceError Y ref) := by
  let x : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 (distVector X)
  let y : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 (distVector Y)
  let r : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 ref
  have hn (a b : EuclideanSpace ℝ (Edge N)) :
      ‖a - b‖ = Real.sqrt (∑ e, (a e - b e) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [distanceError_eq_reference]
  simpa only [dist_eq_norm, hn, referenceError, x, y, r, WithLp.ofLp_toLp]
    using (dist_triangle x r y).trans_eq (congrArg (dist x r + ·) (dist_comm r y))

private theorem frobNorm_of_reference_bounds (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hX : referenceError X ref ≤ distanceMax)
    (hY : referenceError Y ref ≤ referenceErrorSq) :
    frobNorm (gram X - gram Y) ≤ epsilonMax := by
  have hg := gram_frob_le_half_dist_sq X Y hx hy
  have hs := hg.1.trans_eq hg.2
  have hD := (distance_error_triangle X Y ref).trans
    (add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY))
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hD.trans certificate_reference_error_margin) 2
  have hd0 : 0 ≤ distanceError X Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hd0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
  apply (Real.sqrt_le_iff).mpr
  exact ⟨certificate_procrustes_constants.1.le, by linarith only [he, hs]⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_orthogonal_procrustes (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ ((X * Q)ᵀ * Y).PosSemidef := by
  let C := Xᵀ * Y
  let S := CFC.sqrt (Cᵀ * C)
  have hC : IsUnit C := mulVec_injective_iff_isUnit.mp (cross_mulVec_injective X Y hY hε hlam)
  have hCt : IsUnit Cᵀ := (isUnit_transpose (A := C)).mpr hC
  have hCtC : (Cᵀ * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSt : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSS : S * S = Cᵀ * C := CFC.sqrt_mul_sqrt_self _ hCtC.nonneg
  have hSd : IsUnit S.det := by
    have hdet := congrArg Matrix.det hSS
    rw [det_mul] at hdet
    exact isUnit_of_mul_isUnit_left (hdet ▸ (isUnit_iff_isUnit_det _).mp (hCt.mul hC))
  let Q := C * S⁻¹
  have hQt : Qᵀ = S⁻¹ * Cᵀ := by simp only [Q, transpose_mul, transpose_nonsing_inv, hSt]
  have hQc : Qᵀ * C = S := by
    rw [hQt, Matrix.mul_assoc, ← hSS, nonsing_inv_mul_cancel_left _ _ hSd]
  have hQ : Qᵀ * Q = 1 := by
    rw [show Qᵀ * Q = Qᵀ * (C * S⁻¹) from rfl, ← Matrix.mul_assoc, hQc, mul_nonsing_inv _ hSd]
  refine ⟨Q, mul_eq_one_comm.mp hQ, ?_⟩
  rwa [transpose_mul, Matrix.mul_assoc, hQc]

private theorem gram_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) :
    gram (X * Q) = gram X := by
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, gram]

private theorem squaredDistances_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q * Qᵀ = 1) : squaredDistances (X * Q) = squaredDistances X := by
  have hrow (Z : Points N) (i : Fin N) : gram Z i i = ∑ a : Fin 3, Z i a ^ 2 := by
    simp only [gram, Matrix.mul_apply, transpose_apply, pow_two]
  rw [dist_expansion, dist_expansion]
  simp_rw [← hrow, gram_rotate X Q hQ]

def relabel (σ : Equiv.Perm (Fin N)) (X : Points N) : Points N := Matrix.of fun i => X (σ i)

def translate (b : Fin 3 → ℝ) (X : Points N) : Points N := Matrix.of fun i a => X i a + b a

def centerShift (X : Points N) (a : Fin 3) : ℝ := -(N : ℝ)⁻¹ * ∑ i, X i a

private theorem centered_translate (X : Points N) : centered (translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring

private theorem centered_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hc : centered X) : centered (X * Q) := by
  intro a
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, hc j, zero_mul]

private theorem sqDist_translate (b : Fin 3 → ℝ) (X : Points N) (i j : Fin N) :
    sqDist (translate b X) i j = sqDist X i j := by
  change (∑ a : Fin 3, ((X i a + b a) - (X j a + b a)) ^ 2) = _
  simp only [sqDist, add_sub_add_right_eq_sub]

def gramReferenceError (X : Points N) (ref : Edge N → ℝ) : ℝ :=
  frobSq (gram (translate (centerShift X) X) - gramRef ref)

theorem gramReferenceError_eq_double_centering (X : Points N) (ref : Edge N → ℝ) :
    gramReferenceError X ref = frobSq ((-(1 / 2 : ℝ)) •
      (centering N * (squaredDistances X - refDistMatrix ref) * centering N)) := by
  have hd : squaredDistances (translate (centerShift X) X) = squaredDistances X := by
    ext i j
    exact sqDist_translate _ _ i j
  rw [gramReferenceError, gram_from_squared_distances _ (centered_translate X), hd, gramRef,
    ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]

private theorem energy_of_eq_distances {X Y : Points N} (h : ∀ i j, sqDist X i j = sqDist Y i j) :
    ljEnergy X = ljEnergy Y := by
  unfold ljEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [h]

private theorem energy_relabel (σ : Equiv.Perm (Fin N)) (X : Points N) :
    ljEnergy (relabel σ X) = ljEnergy X := by
  classical
  let q (Z : Points N) (i j : Fin N) := ljPair (sqDist Z i j)
  have hdouble (Z : Points N) : ∑ i, ∑ j, q Z i j = 2 * ljEnergy Z :=
    sum_symmetric_over_pairs (q Z) (fun i j => by simp only [q, sqDist_symm Z i j])
      (fun i => by simp [q, sqDist, ljPair])
  have heq : ∑ i, ∑ j, q (relabel σ X) i j = ∑ i, ∑ j, q X i j := by
    change (∑ i, ∑ j, q X (σ i) (σ j)) = _
    simp_rw [Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun i => ∑ j, q X i j)
  rw [hdouble, hdouble] at heq
  linarith only [heq]

def congruent (X Y : Points N) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (b : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ),
    Q * Qᵀ = 1 ∧ translate b (relabel σ X) * Q = Y

def separated (X : Points 8) : Prop :=
  ∀ i j, i ≠ j → (9013 / 10000 : ℝ) ^ 2 < sqDist X i j

def globalMinimizer (X : Points 8) : Prop :=
  CollisionFree X ∧ ∀ Z : Points 8, CollisionFree Z → ljEnergy X ≤ ljEnergy Z

private theorem csAlignment (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hY : centered Y) (hgram : gramLower lambdaZero (Yᵀ * Y))
    (hRef : referenceError Y ref ≤ referenceErrorSq)
    (σ : Equiv.Perm (Fin 8)) (hleaf : referenceError (relabel σ X) ref ≤ distanceMax ∨
      gramReferenceError (relabel σ X) ref ≤ gramMax) :
    ∃ Z : Points 8, (∃ (b : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q * Qᵀ = 1 ∧ Z = translate b (relabel σ X) * Q) ∧
      ljEnergy Z = ljEnergy X ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ radiusMax := by
  let W := relabel σ X
  let T := translate (centerShift W) W
  have hT : centered T := centered_translate W
  have hf : frobNorm (gram T - gram Y) ≤ epsilonMax := by
    rcases hleaf with hD | hG
    · apply frobNorm_of_reference_bounds T Y ref hT hY _ hRef
      simpa only [referenceError, distVector, T, sqDist_translate] using hD
    · exact frobNorm_of_gram_bounds T Y ref hT hY hG hRef
  obtain ⟨Q, hQ, hC⟩ := exists_orthogonal_procrustes T Y hgram hf
    certificate_procrustes_constants.2.1
  let Z := T * Q
  have hZ : centered Z := centered_rotate T Q hT
  have hgf : frobNorm (gram Z - gram Y) ≤ epsilonMax := by
    simpa only [Z, gram_rotate T Q hQ] using hf
  have hsym : (Zᵀ * Y)ᵀ = Zᵀ * Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have he : ljEnergy Z = ljEnergy X := by
    calc
      _ = ljEnergy T := energy_of_eq_distances fun i j =>
        congrArg (fun A : Matrix (Fin 8) (Fin 8) ℝ => A i j) (squaredDistances_rotate T Q hQ)
      _ = ljEnergy W := energy_of_eq_distances (sqDist_translate _ _)
      _ = _ := energy_relabel σ X
  exact ⟨Z, ⟨centerShift W, Q, hQ, rfl⟩, he,
    procrustes_orthogonal_to_rigid_motions Z Y hZ hY hsym,
    (procrustes_displacement_bound Z Y hgram hgf certificate_procrustes_constants.2.1 hC).2.2
      certificate_procrustes_constants.2.2.1.le certificate_procrustes_constants.2.2.2⟩

/-- Edges of the canonical weak graph with mask 223711232 in lexicographic edge order. -/
def csWeakEdges : Finset (Fin 8 × Fin 8) :=
  {(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)}

/-- Incident weak-edge bounds used to reduce the graph census. -/
def passesIncidentFilters (X : Points 8) : Prop :=
  ∀ S : Finset (Fin 8),
    let m := ((weakEdges X).filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card
    (S.card = 1 → m ≤ 4) ∧ (S.card = 2 → m ≤ 7) ∧ (S.card = 3 → m ≤ 9)

/-- A leaf can bound the distance or centered Gram error in the reference labeling.
The local certificate refers to the exact centered critical point. -/
theorem lj8_global_uniqueness_assembly
    (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hmin : globalMinimizer X) (hYfree : CollisionFree Y) (hYupper : ljEnergy Y ≤ energyUpper)
    (hY : centered Y) (hgram : gramLower lambdaZero (Yᵀ * Y))
    (hRef : referenceError Y ref ≤ referenceErrorSq)
    (hsep : ∀ W, globalMinimizer W → separated W)
    (hincident : ∀ W, globalMinimizer W → ljEnergy W ≤ energyUpper → passesIncidentFilters W)
    (hexclude : ∀ W, globalMinimizer W → separated W → (weakEdges W).card ≤ 10 →
      passesIncidentFilters W →
      (∀ σ : Equiv.Perm (Fin 8), weakEdges (relabel σ W) ≠ csWeakEdges) →
      energyUpper < ljEnergy W)
    (hleaves : ∀ W, globalMinimizer W → separated W → weakEdges W = csWeakEdges →
      energyUpper < ljEnergy W ∨
        ∃ τ : Equiv.Perm (Fin 8), weakEdges (relabel τ W) = csWeakEdges ∧
          (referenceError (relabel τ W) ref ≤ distanceMax ∨
           gramReferenceError (relabel τ W) ref ≤ gramMax))
    (cert : SlicedHessianCertificate ljEnergy Y radiusMax 32 κ) :
    ljEnergy X = ljEnergy Y ∧ congruent X Y := by
  have hle := hmin.2 Y hYfree
  have hsub := hle.trans hYupper
  have hs := hsep X hmin
  have hw := lj8_at_most_ten_weak_edges X hsub
  have hcs : ∃ σ : Equiv.Perm (Fin 8), weakEdges (relabel σ X) = csWeakEdges := by
    by_contra! hn
    exact (not_lt_of_ge hsub) (hexclude X hmin hs hw (hincident X hmin hsub) hn)
  obtain ⟨σ, hσ⟩ := hcs
  have hsr : separated (relabel σ X) := fun i j hij => hs (σ i) (σ j) (σ.injective.ne hij)
  have hrfree : CollisionFree (relabel σ X) :=
    fun i j hij => hmin.1 (σ i) (σ j) (σ.injective.ne hij)
  have hrmin : globalMinimizer (relabel σ X) := by
    refine ⟨hrfree, fun W hW => ?_⟩
    rw [energy_relabel]
    exact hmin.2 W hW
  obtain ⟨τ, _, hleaf⟩ := (hleaves _ hrmin hsr hσ).resolve_left
    (by simpa only [energy_relabel] using (not_lt_of_ge hsub))
  obtain ⟨Z, ⟨b, Q, hQ, hZ⟩, he, hsZ, hrad⟩ :=
    csAlignment X Y ref hY hgram hRef (τ.trans σ) hleaf
  have heq : Z = Y := by
    by_contra hn
    have hh := sliced_hessian_strict_minimum ljEnergy Y (by norm_num) cert
      (Z - Y) hsZ hrad (sub_ne_zero.mpr hn)
    rw [add_comm Y (Z - Y), sub_add_cancel, he] at hh
    exact (not_lt_of_ge hle) hh
  exact ⟨he.symm.trans (congrArg ljEnergy heq), ⟨τ.trans σ, b, Q, hQ, hZ.symm.trans heq⟩⟩

end

end LJ8RigidityUniqueness
