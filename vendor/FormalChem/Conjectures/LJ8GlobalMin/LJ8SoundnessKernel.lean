import Mathlib

/-! Exact finite-dimensional inequalities for Lennard–Jones certificates. -/

open scoped BigOperators

namespace LJ8SoundnessKernel

noncomputable section

abbrev Config (N : ℕ) := Fin N → Fin 3 → ℝ

def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

abbrev Edge (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

variable {N : ℕ}

def sqDist (X : Config N) (i j : Fin N) : ℝ :=
  ∑ k : Fin 3, (X i k - X j k) ^ 2

def CollisionFree (X : Config N) : Prop :=
  ∀ i j, i ≠ j → 0 < sqDist X i j

def ljPair (q : ℝ) : ℝ := q⁻¹ ^ 6 - 2 * q⁻¹ ^ 3

def ljEnergy (X : Config N) : ℝ :=
  ∑ p ∈ unorderedPairs N, ljPair (sqDist X p.1 p.2)

def dilate (σ : ℝ) (X : Config N) : Config N :=
  fun i k => σ * X i k

theorem ljPair_eq_square (q : ℝ) :
    ljPair q = (q⁻¹ ^ 3 - 1) ^ 2 - 1 := by
  unfold ljPair
  ring

theorem ljPair_ge_neg_one (q : ℝ) : -1 ≤ ljPair q := by
  rw [ljPair_eq_square]
  linarith [sq_nonneg (q⁻¹ ^ 3 - 1)]

private theorem sqDist_dilate (X : Config N) (σ : ℝ) (i j : Fin N) :
    sqDist (dilate σ X) i j = σ ^ 2 * sqDist X i j := by
  simp only [sqDist, dilate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact dilation formula. It also holds at zero for Lean's total inverse. -/
theorem ljEnergy_dilate (X : Config N) (σ : ℝ) :
    ljEnergy (dilate σ X) =
      ∑ p ∈ unorderedPairs N,
        (σ⁻¹ ^ 12 * (sqDist X p.1 p.2)⁻¹ ^ 6 -
          2 * σ⁻¹ ^ 6 * (sqDist X p.1 p.2)⁻¹ ^ 3) := by
  unfold ljEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [sqDist_dilate]
  simp only [ljPair, mul_inv_rev, ← inv_pow]
  ring

theorem ljEnergy_hasDerivAt_dilate_one (X : Config N) :
    HasDerivAt (fun σ => ljEnergy (dilate σ X))
      (-12 * ∑ p ∈ unorderedPairs N,
        ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) 1 := by
  have hinv : HasDerivAt (fun σ : ℝ => σ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpair (q : ℝ) :
      HasDerivAt (fun σ : ℝ => σ⁻¹ ^ 12 * q⁻¹ ^ 6 - 2 * σ⁻¹ ^ 6 * q⁻¹ ^ 3)
        (-12 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)) 1 := by
    convert ((hinv.pow 12).mul_const (q⁻¹ ^ 6)).sub
      (((hinv.pow 6).const_mul 2).mul_const (q⁻¹ ^ 3)) using 1
    norm_num
    ring
  have hsum := HasDerivAt.fun_sum (u := unorderedPairs N)
    (fun p _ => hpair (sqDist X p.1 p.2))
  simp_rw [ljEnergy_dilate]
  simpa only [Finset.mul_sum] using hsum

theorem dilation_stationary_of_isLocalExtr (X : Config N)
    (hext : IsLocalExtr (fun σ => ljEnergy (dilate σ X)) 1) :
    HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1 := by
  have hderiv := ljEnergy_hasDerivAt_dilate_one X
  rwa [hext.hasDerivAt_eq_zero hderiv] at hderiv

theorem stationary_virial_identity (X : Config N)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1) :
    (∑ p ∈ unorderedPairs N,
      ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := by
  have heq := (ljEnergy_hasDerivAt_dilate_one X).unique hstat
  linarith

theorem ljEnergy_virial_shift (X : Config N)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1) (shift : ℝ) :
    ljEnergy X = ∑ p ∈ unorderedPairs N,
      ((1 + shift) * (sqDist X p.1 p.2)⁻¹ ^ 6 -
        (2 + shift) * (sqDist X p.1 p.2)⁻¹ ^ 3) := by
  have hv := stationary_virial_identity X hstat
  calc
    ljEnergy X = ljEnergy X + shift * (∑ p ∈ unorderedPairs N,
        ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) := by rw [hv, mul_zero, add_zero]
    _ = _ := by
      simp only [ljEnergy, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold ljPair
      ring

def coordDot (x y : Fin 3 → ℝ) : ℝ := ∑ a, x a * y a

def edgeVec (X : Config N) (e : Edge N) : Fin 3 → ℝ :=
  fun a => X e.val.1 a - X e.val.2 a

def edgeSqDist (X : Config N) (e : Edge N) : ℝ := sqDist X e.val.1 e.val.2

def tracelessTensor (X : Config N) (e : Edge N) (a b : Fin 3) : ℝ :=
  edgeVec X e a * edgeVec X e b - (if a = b then edgeSqDist X e / 3 else 0)

theorem edge_inner_eq_sqDist (X : Config N) (e f : Edge N) :
    coordDot (edgeVec X e) (edgeVec X f) =
      (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
        sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) / 2 := by
  simp only [coordDot, edgeVec, sqDist, Fin.sum_univ_three]
  ring

private theorem tensor_contraction (X : Config N) (e f : Edge N) :
    (∑ a : Fin 3, ∑ b : Fin 3, tracelessTensor X e a b * tracelessTensor X f a b) =
      coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3 := by
  simp only [tracelessTensor, edgeSqDist, sqDist, coordDot, edgeVec, Fin.sum_univ_three]
  norm_num
  ring

private theorem weighted_gram_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (w : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (∑ a, v i a * v j a)) =
      ∑ a, (∑ i, w i * v i a) ^ 2 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, (w i * v i a) * (w j * v j a) := by
      congr 1
      funext i
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

theorem traceless_tensor_gram_sum_squares (X : Config N) (α : Edge N → ℝ) :
    (∑ e, ∑ f, α e * α f *
      (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3)) =
        ∑ a : Fin 3, ∑ b : Fin 3, (∑ e, α e * tracelessTensor X e a b) ^ 2 := by
  simp_rw [← tensor_contraction]
  simpa only [Fintype.sum_prod_type] using weighted_gram_eq (fun e (ab : Fin 3 × Fin 3) => tracelessTensor X e ab.1 ab.2) α

theorem traceless_tensor_gram_psd (X : Config N) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3) := by
  rw [traceless_tensor_gram_sum_squares]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The edge represented by an ordered pair, with a diagonal pair represented by none. -/
def edgeOf (i j : Fin N) : Option (Edge N) :=
  if h : i < j then some ⟨(i, j), h⟩
  else if h : j < i then some ⟨(j, i), h⟩
  else none

/-- Extend an edge-indexed lift to ordered pairs by symmetry and diagonal zeros. -/
def liftEntry (W : Edge N → Edge N → ℝ) (p r : Fin N × Fin N) : ℝ :=
  match edgeOf p.1 p.2, edgeOf r.1 r.2 with
  | some e, some f => W e f
  | _, _ => 0

private def distanceContrast (F : (Fin N × Fin N) → ℝ) (e f : Edge N) : ℝ :=
  F (e.val.1, f.val.2) + F (e.val.2, f.val.1) - F (e.val.1, f.val.1) - F (e.val.2, f.val.2)

/-- The coefficient of a pair of weights in the lifted tensor Gram cut. -/
def liftedTensorEntry (W : Edge N → Edge N → ℝ) (e f : Edge N) : ℝ :=
  distanceContrast (fun p => distanceContrast (liftEntry W p) e f) e f / 4 - W e f / 3

private theorem sqDist_comm (X : Config N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem edgeOf_distance (X : Config N) (i j : Fin N) :
    (edgeOf i j).elim 0 (edgeSqDist X) = sqDist X i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeOf, h, edgeSqDist]
  · simp [edgeOf, sqDist]
  · simp [edgeOf, not_lt_of_gt h, h, edgeSqDist, sqDist_comm X j i]

private theorem liftEntry_eq (X : Config N) (p r : Fin N × Fin N) :
    liftEntry (fun e f => edgeSqDist X e * edgeSqDist X f) p r =
      sqDist X p.1 p.2 * sqDist X r.1 r.2 := by
  rw [← edgeOf_distance X p.1 p.2, ← edgeOf_distance X r.1 r.2]
  unfold liftEntry
  cases edgeOf p.1 p.2 <;> cases edgeOf r.1 r.2 <;> simp

theorem collisionFree_iff_pair_positive (X : Config N) :
    CollisionFree X ↔ ∀ p ∈ unorderedPairs N, 0 < sqDist X p.1 p.2 := by
  constructor
  · intro h p hp
    exact h p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  · intro h i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h (i, j) (by simpa [unorderedPairs] using hij)
    · rw [sqDist_comm X i j]
      exact h (j, i) (by simpa [unorderedPairs] using hji)

theorem lifted_tensor_entry_eq (X : Config N) (e f : Edge N) :
    liftedTensorEntry (fun g h => edgeSqDist X g * edgeSqDist X h) e f =
      coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3 := by
  simp only [liftedTensorEntry, distanceContrast, liftEntry_eq, edge_inner_eq_sqDist]
  ring

theorem traceless_tensor_lifted_cut_nonneg (X : Config N) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      liftedTensorEntry (fun g h => edgeSqDist X g * edgeSqDist X h) e f := by
  simpa only [lifted_tensor_entry_eq] using traceless_tensor_gram_psd X α

def centered (X : Config N) (i : Fin N) (a : Fin 3) : ℝ :=
  X i a - (∑ j, X j a) / N

def centeredGram (X : Config N) (i j : Fin N) : ℝ := coordDot (centered X i) (centered X j)

theorem centered_gram_psd (X : Config N) (u : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j * centeredGram X i j := by
  unfold centeredGram coordDot
  rw [weighted_gram_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem centered_gram_sqDist (X : Config N) (i j : Fin N) :
    sqDist X i j = centeredGram X i i + centeredGram X j j - 2 * centeredGram X i j := by
  simp only [centeredGram, coordDot, sqDist, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold centered
  ring

private theorem sum_centered (X : Config N) (hN : 0 < N) (a : Fin 3) :
    ∑ i, centered X i a = 0 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_gram_row_sum (X : Config N) (hN : 0 < N) (i : Fin N) :
    ∑ j, centeredGram X i j = 0 := by
  simp only [centeredGram, coordDot]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_centered X hN]

private theorem centered_gram_symm (X : Config N) (i j : Fin N) :
    centeredGram X i j = centeredGram X j i := by
  simp [centeredGram, coordDot, mul_comm]

private theorem two_mul_sum_unordered {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ p ∈ unorderedPairs N, F p.1 p.2) = ∑ i, ∑ j, F i j := by
  classical
  rw [unorderedPairs, Finset.sum_filter, ← Fintype.sum_prod_type' F]
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then F p.1 p.2 else 0
  have hpoint (p : Fin N × Fin N) : F p.1 p.2 = lower p + lower p.swap := by
    obtain ⟨i, j⟩ := p
    rcases lt_trichotomy i j with h | rfl | h
    · simp [lower, h, not_lt_of_gt h]
    · simp [lower, hdiag]
    · simp [lower, h, not_lt_of_gt h, hsymm j i]
  change 2 * (∑ p, lower p) = _
  rw [show (∑ p : Fin N × Fin N, F p.1 p.2) = ∑ p, (lower p + lower p.swap) from
    Finset.sum_congr rfl fun p _ => hpoint p]
  rw [Finset.sum_add_distrib, show (∑ p : Fin N × Fin N, lower p.swap) = ∑ p, lower p from
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) lower]
  ring

private theorem finite_cauchy_schwarz {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f

private def covariance (X : Config N) (a b : Fin 3) : ℝ :=
  ∑ i, centered X i a * centered X i b

private theorem gram_squares_eq_covariance_squares (X : Config N) :
    (∑ i, ∑ j, centeredGram X i j ^ 2) = ∑ a, ∑ b, covariance X a b ^ 2 := by
  simp only [centeredGram, coordDot, covariance, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
        (centered X i a * centered X i b) * (centered X j a * centered X j b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

theorem centered_gram_trace_sq_le (X : Config N) :
    (∑ i, centeredGram X i i) ^ 2 ≤ 3 * ∑ i, ∑ j, centeredGram X i j ^ 2 := by
  rw [gram_squares_eq_covariance_squares]
  have htrace : ∑ i, centeredGram X i i = ∑ a, covariance X a a := by
    unfold centeredGram coordDot covariance
    rw [Finset.sum_comm]
  have hdiag : (∑ a, covariance X a a ^ 2) ≤ ∑ a, ∑ b, covariance X a b ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum
      (f := fun b => covariance X a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  rw [htrace]
  have hcs := finite_cauchy_schwarz fun a => covariance X a a
  norm_num at hcs
  linarith

theorem sum_sqDist (X : Config N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) = N * ∑ i, centeredGram X i i := by
  have h := two_mul_sum_unordered
    (F := sqDist X) (sqDist_comm X) (fun i => by simp [sqDist])
  conv at h =>
    rhs
    simp only [centered_gram_sqDist, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      centered_gram_row_sum X hN, mul_zero, Finset.sum_const_zero, sub_zero]
  linarith

theorem sum_sqDist_sq (X : Config N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) =
      2 * (∑ i, ∑ j, centeredGram X i j ^ 2) +
        N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2 := by
  have h := two_mul_sum_unordered
    (F := fun i j => sqDist X i j ^ 2) (fun i j => by rw [sqDist_comm X i j]) (fun i => by simp [sqDist])
  let g := centeredGram X
  have hrow (i : Fin N) : ∑ j, g i j = 0 := centered_gram_row_sum X hN i
  have hcol (j : Fin N) : ∑ i, g i j = 0 := by
    simp only [show ∀ i, g i j = g j i from fun i => centered_gram_symm X i j]
    exact hrow j
  have hcross : (∑ i, ∑ j, g j j * g i j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hcol]
  have hpoly (i j : Fin N) :
      sqDist X i j ^ 2 =
        g i i ^ 2 + g j j ^ 2 + 4 * g i j ^ 2 + 2 * (g i i * g j j) -
          4 * (g i i * g i j) - 4 * (g j j * g i j) := by
    rw [centered_gram_sqDist]
    change (g i i + g j j - 2 * g i j) ^ 2 = _
    ring
  conv at h =>
    rhs
    simp only [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hrow, mul_zero, Finset.sum_const_zero,
      sub_zero, hcross]
  rw [pow_two]
  change _ = 2 * (∑ i, ∑ j, g i j ^ 2) + N * (∑ i, g i i ^ 2) + _
  linarith

theorem rank3_distance_moment_ineq (X : Config N) (hN : 0 < N) :
    8 * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) ^ 2 ≤
      3 * (N : ℝ) ^ 2 * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) := by
  rw [sum_sqDist X hN, sum_sqDist_sq X hN]
  have htrace := centered_gram_trace_sq_le X
  have hdiag := finite_cauchy_schwarz fun i => centeredGram X i i
  simp only [Fintype.card_fin] at hdiag
  have hmoment : 8 * (∑ i, centeredGram X i i) ^ 2 ≤
      3 * (2 * (∑ i, ∑ j, centeredGram X i j ^ 2) +
        N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hmoment (sq_nonneg (N : ℝ))]

theorem rank3_distance_moment_ineq_eight (X : Config 8) :
    (∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2) ^ 2 ≤
      24 * (∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2 ^ 2) := by
  have h := rank3_distance_moment_ineq X (by decide)
  norm_num at h
  linarith

theorem rank3_distance_moment_ineq_seven (X : Config 7) :
    8 * (∑ p ∈ unorderedPairs 7, sqDist X p.1 p.2) ^ 2 ≤
      147 * (∑ p ∈ unorderedPairs 7, sqDist X p.1 p.2 ^ 2) := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 7 ^ 2 = 147 by norm_num] using
    rank3_distance_moment_ineq X (by decide)

/-- A box-constrained LP lower bound from any nonnegative dual vector. -/
theorem lp_dual_certificate_sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (b : κ → ℝ) (ℓ u c : ι → ℝ) (μ : κ → ℝ) (z : ι → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hM : ∀ k, (∑ i, M k i * z i) ≤ b k)
    (hbox : ∀ i, ℓ i ≤ z i ∧ z i ≤ u i) :
    -(∑ k, μ k * b k) +
      (∑ i, min ((c i + ∑ k, μ k * M k i) * ℓ i)
        ((c i + ∑ k, μ k * M k i) * u i)) ≤ ∑ i, c i * z i := by
  let ξ (i : ι) : ℝ := c i + ∑ k, μ k * M k i
  have hmin (i : ι) : min (ξ i * ℓ i) (ξ i * u i) ≤ ξ i * z i := by
    rcases le_total 0 (ξ i) with hp | hn
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hbox i).1 hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hbox i).2 hn)
  have hconstraints : (∑ k, μ k * (∑ i, M k i * z i)) ≤ ∑ k, μ k * b k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (hμ k)
  have hexpand : (∑ i, ξ i * z i) =
      (∑ i, c i * z i) + ∑ k, μ k * (∑ i, M k i * z i) := by
    simp only [ξ, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  rw [hexpand] at hsum
  change -(∑ k, μ k * b k) + (∑ i, min (ξ i * ℓ i) (ξ i * u i)) ≤ _
  linarith

def inducedPairs (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S

def incidentPairs (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => ¬ (p.1 ∈ S ∧ p.2 ∈ S)

def inducedEnergy (X : Config N) (S : Finset (Fin N)) : ℝ :=
  ∑ p ∈ inducedPairs S, ljPair (sqDist X p.1 p.2)

theorem vertex_deletion_sound (X : Config N) (S : Finset (Fin N)) :
    ljEnergy X = inducedEnergy X S +
      (∑ p ∈ incidentPairs S, ljPair (sqDist X p.1 p.2)) := by
  exact (Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
    (fun p => p.1 ∈ S ∧ p.2 ∈ S) (fun p => ljPair (sqDist X p.1 p.2))).symm

private theorem inv_pow_mul_pow {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    q⁻¹ ^ n * q ^ n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]

private theorem inv_cube_mul_sixth {q : ℝ} (hq : q ≠ 0) :
    q⁻¹ ^ 3 * q ^ 6 = q ^ 3 := by
  calc
    _ = (q⁻¹ ^ 3 * q ^ 3) * q ^ 3 := by ring
    _ = _ := by rw [inv_pow_mul_pow hq, one_mul]

/-- Weak-edge bound at the exact threshold, expressed in the cube of the squared distance. -/
theorem ljPair_ge_neg_quarter (q : ℝ) (hq : 0 < q)
    (hweak : 4 + 2 * Real.sqrt 3 ≤ q ^ 3) : -(1 / 4 : ℝ) ≤ ljPair q := by
  have hx : 2 * Real.sqrt 3 ≤ q ^ 3 - 4 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 3) hx 2
  have hroot := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  have hpoly : 0 ≤ q ^ 6 - 8 * q ^ 3 + 4 := by nlinarith only [hsq, hroot]
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hq 6)
  rw [ljPair, sub_mul, mul_assoc, inv_pow_mul_pow hq.ne', inv_cube_mul_sixth hq.ne']
  linarith only [hpoly]

/-- Any certified lower bound on the retained cluster gives a lower bound on the full energy. -/
theorem vertex_deletion_lower_bound (X : Config N) (S : Finset (Fin N))
    (W : Finset (Fin N × Fin N)) (L : ℝ) (hL : L ≤ inducedEnergy X S)
    (hweak : ∀ p ∈ incidentPairs S, p ∈ W → -(1 / 4 : ℝ) ≤ ljPair (sqDist X p.1 p.2)) :
    L - ((incidentPairs S).filter fun p => p ∉ W).card -
      ((incidentPairs S).filter fun p => p ∈ W).card / 4 ≤ ljEnergy X := by
  have hstrong_sum : -(((incidentPairs S).filter fun p => p ∉ W).card : ℝ) ≤
      ∑ p ∈ (incidentPairs S).filter (fun p => p ∉ W), ljPair (sqDist X p.1 p.2) := by
    simpa using Finset.sum_le_sum
      (s := (incidentPairs S).filter fun p => p ∉ W)
      (fun p _ => ljPair_ge_neg_one (sqDist X p.1 p.2))
  have hweak_sum : -(((incidentPairs S).filter fun p => p ∈ W).card : ℝ) / 4 ≤
      ∑ p ∈ (incidentPairs S).filter (fun p => p ∈ W), ljPair (sqDist X p.1 p.2) := by
    simpa [div_eq_mul_inv, mul_comm] using Finset.sum_le_sum
      (s := (incidentPairs S).filter fun p => p ∈ W)
      (fun p hp => hweak p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  rw [vertex_deletion_sound X S, ← Finset.sum_filter_add_sum_filter_not (incidentPairs S)
    (fun p => p ∈ W) (fun p => ljPair (sqDist X p.1 p.2))]
  linarith

/-- The quadratic support has tangency at 49/50 and contact at 5329/2500. -/
def zeroLongCurvature : ℝ := 109834307917621096969862312500000000 / 15532697400626060872872764058593329
def zeroLongSlope : ℝ := -335255065375691679655314135325000000 / 15532697400626060872872764058593329
def zeroLongOffset : ℝ := 611240121313846392289094456000000 / 45284832071796095839279195506103

private def zeroLongResidualFactor (q : ℝ) : ℝ :=
  18750000 / 12794929 +
    (12288750000000 / 3341024655409) * q +
    (5498874515625000000 / 872411699045053489) * q ^ 2 +
    (1647262489906573475000000 / 227805015266343412101169) * q ^ 3 +
    (437126806729626497702500000000 / 59484673391362858111269350449) * q ^ 4 +
    zeroLongCurvature * q ^ 5

theorem lj8_zero_long_pair_lower (q : ℝ) (hq : 0 < q) (hmax : q ≤ 5329 / 2500) :
    zeroLongCurvature * q ^ 2 + zeroLongSlope * q + zeroLongOffset ≤
      3 * q⁻¹ ^ 6 - 4 * q⁻¹ ^ 3 := by
  have hfactor :
      3 - 4 * q ^ 3 - (zeroLongCurvature * q ^ 2 + zeroLongSlope * q + zeroLongOffset) * q ^ 6 =
        (q - 49 / 50) ^ 2 * (5329 / 2500 - q) * zeroLongResidualFactor q := by
    unfold zeroLongResidualFactor zeroLongCurvature zeroLongSlope zeroLongOffset
    ring
  have hpos : 0 ≤ zeroLongResidualFactor q := by
    unfold zeroLongResidualFactor zeroLongCurvature
    positivity
  have hres := mul_nonneg (mul_nonneg (sq_nonneg (q - 49 / 50)) (sub_nonneg.mpr hmax)) hpos
  rw [← hfactor] at hres
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hq 6)
  rw [sub_mul, mul_assoc, mul_assoc, inv_pow_mul_pow hq.ne', inv_cube_mul_sixth hq.ne']
  simpa only [mul_one] using sub_nonneg.mp hres

theorem lj8_zero_long_stationary_energy_gt (X : Config 8)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hbox : ∀ p ∈ unorderedPairs 8, 0 < sqDist X p.1 p.2 ∧
      sqDist X p.1 p.2 ≤ (73 / 50 : ℝ) ^ 2) :
    -(87 / 5 : ℝ) < ljEnergy X := by
  let S₁ := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2
  let S₂ := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2 ^ 2
  have hmoment : S₁ ^ 2 ≤ 24 * S₂ := rank3_distance_moment_ineq_eight X
  have hK : 0 < zeroLongCurvature := by norm_num [zeroLongCurvature]
  have hcard : (unorderedPairs 8).card = 28 := by decide
  have hsupport :
      zeroLongCurvature * S₂ + zeroLongSlope * S₁ + 28 * zeroLongOffset ≤ ljEnergy X := by
    have hsum := Finset.sum_le_sum (s := unorderedPairs 8) (fun p hp =>
      lj8_zero_long_pair_lower (sqDist X p.1 p.2) (hbox p hp).1
        ((hbox p hp).2.trans_eq (by norm_num)))
    rw [ljEnergy_virial_shift X hstat 2]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_ofNat, show (1 : ℝ) + 2 = 3 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num,
      S₁, S₂] using hsum
  have hcomplete :
      zeroLongCurvature / 24 * S₁ ^ 2 + zeroLongSlope * S₁ + 28 * zeroLongOffset =
        zeroLongCurvature / 24 * (S₁ + 12 * zeroLongSlope / zeroLongCurvature) ^ 2 +
          (28 * zeroLongOffset - 6 * zeroLongSlope ^ 2 / zeroLongCurvature) := by
    field_simp [hK.ne']
    ring
  have hexact : -(87 / 5 : ℝ) < 28 * zeroLongOffset - 6 * zeroLongSlope ^ 2 / zeroLongCurvature := by
    norm_num [zeroLongCurvature, zeroLongSlope, zeroLongOffset]
  have hnonneg : 0 ≤ zeroLongCurvature / 24 * (S₁ + 12 * zeroLongSlope / zeroLongCurvature) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hmoment' : S₁ ^ 2 / 24 ≤ S₂ :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr (by simpa only [mul_comm] using hmoment)
  have hquad : zeroLongCurvature / 24 * S₁ ^ 2 ≤ zeroLongCurvature * S₂ := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmoment' hK.le
  calc
    _ < 28 * zeroLongOffset - 6 * zeroLongSlope ^ 2 / zeroLongCurvature := hexact
    _ ≤ _ := le_add_of_nonneg_left hnonneg
    _ = _ := hcomplete.symm
    _ ≤ _ := (add_le_add (add_le_add hquad le_rfl) le_rfl).trans hsupport

theorem lj8_zero_long_stationary_excluded (X : Config 8)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hbox : ∀ p ∈ unorderedPairs 8, 0 < sqDist X p.1 p.2 ∧
      sqDist X p.1 p.2 ≤ (73 / 50 : ℝ) ^ 2) :
    -(1982148919215 / 100000000000 : ℝ) < ljEnergy X :=
  (show -(1982148919215 / 100000000000 : ℝ) < -(87 / 5 : ℝ) by norm_num).trans
    (lj8_zero_long_stationary_energy_gt X hstat hbox)

end

end LJ8SoundnessKernel
