import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Ball–James martensite compatibility

For a real symmetric positive-definite (3 × 3) stretch (U ≠ I), a proper rotation (R)
gives a rank-one connection (RU - I = a ⊗ n) exactly when the middle principal stretch
is one. Mathlib orders the Hermitian eigenvalues from largest to smallest, so index one
in dimension three gives the middle stretch. This is the existence criterion in PT-10,
with no classification of the possible shear vectors or habit-plane normals.

In a principal basis, the rank-one update preserves the length of every vector in
the plane perpendicular to (n). This plane intersects both extreme coordinate
two-planes, giving the necessary condition. When the middle stretch is one, the
required rotation acts on the plane spanned by the other two principal axes.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Matrix

private def HasConnection (U : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ,
    ∃ a n : Fin 3 → ℝ, R * U - 1 = vecMulVec a n

private lemma orthogonal_dotProduct {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (x : Fin 3 → ℝ) : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hR, vecMul_one]

private lemma middle_eq_one_of_diagonal_connection (d : Fin 3 → ℝ)
    (hPos : ∀ i, 0 < d i) (hOrder : Antitone d) (hConnection : HasConnection (diagonal d)) :
    d 1 = 1 := by
  obtain ⟨R, hR, a, n, hConnection⟩ := hConnection
  have hOrth := mem_orthogonalGroup_iff' _ _ |>.mp
    (mem_specialOrthogonalGroup_iff.mp hR).1
  have hFixed (x : Fin 3 → ℝ) (hx : n ⬝ᵥ x = 0) : R *ᵥ (diagonal d *ᵥ x) = x := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M *ᵥ x) hConnection
    simpa only [sub_mulVec, ← mulVec_mulVec, one_mulVec, vecMulVec_mulVec, hx,
      MulOpposite.op_zero, zero_smul, sub_eq_zero] using h
  have hLength (x : Fin 3 → ℝ) (hx : n ⬝ᵥ x = 0) :
      (d 0 * x 0)^2 + (d 1 * x 1)^2 + (d 2 * x 2)^2 = x 0^2 + x 1^2 + x 2^2 := by
    have h := orthogonal_dotProduct hOrth (diagonal d *ᵥ x)
    rw [hFixed x hx] at h
    simpa [dotProduct, Fin.sum_univ_three, mulVec_diagonal, pow_two] using h.symm
  have hFirst : ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ n 0 * x + n 1 * y = 0 := by
    by_cases hn : n 0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hn]⟩
    · exact ⟨n 1, -n 0, Or.inr (neg_ne_zero.mpr hn), by ring⟩
  have hLast : ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ n 1 * x + n 2 * y = 0 := by
    by_cases hn : n 1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hn]⟩
    · exact ⟨n 2, -n 1, Or.inr (neg_ne_zero.mpr hn), by ring⟩
  apply le_antisymm
  · by_contra! hMid
    have hLargest : 1 < d 0 := hMid.trans_le (hOrder (by decide : (0 : Fin 3) ≤ 1))
    obtain ⟨x, y, hNonzero, hOrthogonal⟩ := hFirst
    have h := hLength ![x, y, 0] (by simpa [dotProduct, Fin.sum_univ_three] using hOrthogonal)
    have hEq : (d 0 * x)^2 + (d 1 * y)^2 = x^2 + y^2 := by simpa using h
    have hFirstPos : 0 < d 0 ^ 2 - 1 := by nlinarith
    have hMidPos : 0 < d 1 ^ 2 - 1 := by nlinarith
    rcases hNonzero with hx | hy
    · nlinarith [mul_pos hFirstPos (sq_pos_of_ne_zero hx), mul_nonneg hMidPos.le (sq_nonneg y)]
    · nlinarith [mul_nonneg hFirstPos.le (sq_nonneg x), mul_pos hMidPos (sq_pos_of_ne_zero hy)]
  · by_contra! hMid
    have hSmallest : d 2 < 1 := (hOrder (by decide : (1 : Fin 3) ≤ 2)).trans_lt hMid
    obtain ⟨x, y, hNonzero, hOrthogonal⟩ := hLast
    have h := hLength ![0, x, y] (by simpa [dotProduct, Fin.sum_univ_three] using hOrthogonal)
    have hEq : (d 1 * x)^2 + (d 2 * y)^2 = x^2 + y^2 := by simpa using h
    have hMidPos : 0 < 1 - d 1 ^ 2 := by nlinarith [mul_pos (hPos 1) (sub_pos.mpr hMid)]
    have hLastPos : 0 < 1 - d 2 ^ 2 := by nlinarith [mul_pos (hPos 2) (sub_pos.mpr hSmallest)]
    rcases hNonzero with hx | hy
    · nlinarith [mul_pos hMidPos (sq_pos_of_ne_zero hx), mul_nonneg hLastPos.le (sq_nonneg y)]
    · nlinarith [mul_nonneg hMidPos.le (sq_nonneg x), mul_pos hLastPos (sq_pos_of_ne_zero hy)]

private lemma diagonal_connection_of_middle_eq_one (d : Fin 3 → ℝ)
    (hPos : ∀ i, 0 < d i) (hOrder : Antitone d) (hMid : d 1 = 1) :
    HasConnection (diagonal d) := by
  have hLargest : 1 ≤ d 0 := hMid ▸ hOrder (by decide : (0 : Fin 3) ≤ 1)
  have hSmallest : d 2 ≤ 1 := hMid ▸ hOrder (by decide : (1 : Fin 3) ≤ 2)
  by_cases hLargestEq : d 0 = 1
  · refine ⟨1, Submonoid.one_mem _, ![0, 0, d 2 - 1], ![0, 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [vecMulVec, diagonal_apply, one_apply, hLargestEq, hMid]
  let c := (d 0 * d 2 + 1) / (d 0 + d 2)
  have hDen : 0 < d 0 + d 2 := add_pos (hPos 0) (hPos 2)
  have hCos : c * (d 0 + d 2) = d 0 * d 2 + 1 :=
    div_mul_cancel₀ _ hDen.ne'
  have hcPos : 0 ≤ c := div_nonneg (by linarith [mul_pos (hPos 0) (hPos 2)]) hDen.le
  have hcLe : c ≤ 1 := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hLargest) (sub_nonneg.mpr hSmallest)]
  let s := Real.sqrt (1 - c^2)
  have hSin : s^2 = 1 - c^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hcPos (sub_nonneg.mpr hcLe)])
  have hUnit : c^2 + s^2 = 1 := by linarith
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![c, 0, -s; 0, 1, 0; s, 0, c]
  have hPivot : c * d 0 - 1 ≠ 0 := by
    intro hz
    have heq : (c * d 0 - 1) * (d 0 + d 2) = d 2 * (d 0^2 - 1) := by
      linear_combination d 0 * hCos
    rw [hz, zero_mul] at heq
    have hSq : 0 < d 0^2 - 1 := by
      have hStrict : 1 < d 0 := lt_of_le_of_ne hLargest (Ne.symm hLargestEq)
      nlinarith
    exact (mul_pos (hPos 2) hSq).ne' heq.symm
  have hMinor : (c * d 0 - 1) * (c * d 2 - 1) = (s * d 0) * (-s * d 2) := by
    linear_combination (d 0 * d 2) * hUnit - hCos
  have hFactor : s * d 0 * (-s * d 2 / (c * d 0 - 1)) = c * d 2 - 1 := by
    rw [← mul_div_assoc, div_eq_iff hPivot]
    rw [mul_comm (c * d 2 - 1), hMinor]
  refine ⟨R, ?_, ![c * d 0 - 1, 0, s * d 0], ![1, 0, -s * d 2 / (c * d 0 - 1)], ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [R, Matrix.mul_apply, Fin.sum_univ_three, one_apply, ← pow_two] <;>
        first | exact hUnit | linarith
    · rw [det_fin_three]
      norm_num [R, ← pow_two]
      exact hUnit
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, Matrix.mul_diagonal, vecMul_diagonal, one_apply, vecMulVec, hMid]
    · field_simp [hPivot]
    · simpa [neg_mul] using hFactor.symm

private lemma conjugate_connection (U Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1)
    (h : HasConnection U) : HasConnection (Q * U * Qᵀ) := by
  obtain ⟨R, hR, a, n, h⟩ := h
  obtain ⟨hOrth, hDet⟩ := mem_specialOrthogonalGroup_iff.mp hR
  have hOrth := (mem_orthogonalGroup_iff' _ _).mp hOrth
  refine ⟨Q * R * Qᵀ, ?_, Q *ᵥ a, Q *ᵥ n, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · calc
        (Q * R * Qᵀ)ᵀ * (Q * R * Qᵀ) = Q * (Rᵀ * (Qᵀ * Q) * R) * Qᵀ := by
          simp only [transpose_mul, transpose_transpose, mul_assoc]
        _ = 1 := by rw [hLeft, mul_one, hOrth, mul_one, hRight]
    · calc
        (Q * R * Qᵀ).det = (Q * Qᵀ).det := by simp [det_mul, hDet]
        _ = 1 := by simp [hRight]
  · calc
      (Q * R * Qᵀ) * (Q * U * Qᵀ) - 1 =
          Q * (R * (Qᵀ * Q) * U) * Qᵀ - Q * Qᵀ := by
            simp only [mul_assoc, hRight]
      _ = Q * (R * U - 1) * Qᵀ := by rw [hLeft, mul_one, mul_sub, sub_mul, mul_one]
      _ = _ := by rw [h, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

private lemma conjugate_connection_iff (U Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hLeft : Qᵀ * Q = 1) (hRight : Q * Qᵀ = 1) :
    HasConnection (Q * U * Qᵀ) ↔ HasConnection U := by
  refine ⟨fun h => ?_, conjugate_connection U Q hLeft hRight⟩
  have h' := conjugate_connection _ Qᵀ (by simpa using hRight) (by simpa using hLeft) h
  have hConj : Qᵀ * (Q * U * Qᵀ) * (Qᵀ)ᵀ = U := by
    calc
      Qᵀ * (Q * U * Qᵀ) * (Qᵀ)ᵀ = (Qᵀ * Q) * U * (Qᵀ * Q) := by
        simp only [transpose_transpose, mul_assoc]
      _ = U := by simp [hLeft]
  rwa [hConj] at h'

private lemma reindex_connection (e : Fin 3 ≃ Fin 3) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (h : HasConnection U) : HasConnection (reindex e e U) := by
  obtain ⟨R, hR, a, n, h⟩ := h
  obtain ⟨hOrth, hDet⟩ := mem_specialOrthogonalGroup_iff.mp hR
  have hOrth := (mem_orthogonalGroup_iff' _ _).mp hOrth
  let f := reindexAlgEquiv ℝ ℝ e
  refine ⟨f R, ?_, a ∘ e.symm, n ∘ e.symm, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · have hTranspose : (f R)ᵀ = f Rᵀ := (transpose_reindex e e R).symm
      rw [hTranspose, ← map_mul, hOrth, map_one]
    · exact (det_reindex_self e R).trans hDet
  · change f R * f U - 1 = _
    rw [← map_mul, ← map_one f, ← map_sub, h]
    rfl

private lemma reindex_connection_iff (e : Fin 3 ≃ Fin 3) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    HasConnection (reindex e e U) ↔ HasConnection U := by
  refine ⟨fun h => ?_, reindex_connection e U⟩
  have h' := reindex_connection e.symm _ h
  simpa [reindex_apply, submatrix_submatrix] using h'

/-- A proper rotation connects a nonidentity positive-definite stretch to the identity
by a nonzero outer product exactly when the middle principal stretch equals one. -/
theorem ballJames_compatibility_iff
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.PosDef) (hNotIdentity : U ≠ 1) :
    (∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ a n : Fin 3 → ℝ, R * U - 1 = vecMulVec a n ∧ vecMulVec a n ≠ 0) ↔
    hU.isHermitian.eigenvalues₀ 1 = 1 := by
  let hHerm := hU.isHermitian
  let Q : Matrix (Fin 3) (Fin 3) ℝ := hHerm.eigenvectorUnitary
  let d := hHerm.eigenvalues
  have hLeft : Qᵀ * Q = 1 := by
    simp [Q, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  have hRight : Q * Qᵀ = 1 := by
    simp [Q, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  have hSpectral : U = Q * diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hHerm.spectral_theorem
  let eigenIndex : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let e : Fin 3 ≃ Fin 3 := eigenIndex.symm.trans (finCongr (Fintype.card_fin 3))
  let ordered := d ∘ e.symm
  have hOrdered (i : Fin 3) :
      ordered i = hHerm.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) := by
    let j := Fin.cast (Fintype.card_fin 3).symm i
    change hHerm.eigenvalues₀ (eigenIndex.symm (eigenIndex j)) = hHerm.eigenvalues₀ j
    exact congrArg hHerm.eigenvalues₀ (eigenIndex.symm_apply_apply j)
  have hPos (i : Fin 3) : 0 < ordered i := hU.eigenvalues_pos (e.symm i)
  have hOrder : Antitone ordered := by
    intro i j hij
    rw [hOrdered, hOrdered]
    exact hHerm.eigenvalues₀_antitone hij
  have hReindex : reindex e e (diagonal d) = diagonal ordered := submatrix_diagonal_equiv d e.symm
  calc
    (∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ a n : Fin 3 → ℝ,
        R * U - 1 = vecMulVec a n ∧ vecMulVec a n ≠ 0) ↔ HasConnection U := by
      constructor
      · rintro ⟨R, hR, a, n, h, _⟩
        exact ⟨R, hR, a, n, h⟩
      · rintro ⟨R, hR, a, n, h⟩
        refine ⟨R, hR, a, n, h, ?_⟩
        intro hZero
        have hRU : R * U = 1 := sub_eq_zero.mp (h.trans hZero)
        have hOrth := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hR).1
        have hSymm : Uᵀ = U := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using hHerm.eq
        have hSquare : U * U = 1 := calc
          U * U = (R * U)ᵀ * (R * U) := by
            rw [transpose_mul, hSymm, mul_assoc U Rᵀ, ← mul_assoc Rᵀ, hOrth, one_mul]
          _ = 1 := by simp [hRU]
        have hDiagSq : diagonal d * diagonal d = 1 := calc
          diagonal d * diagonal d = Qᵀ * (U * U) * Q := by
            nth_rw 1 [hSpectral, hSpectral]
            simp only [mul_assoc, ← mul_assoc Qᵀ Q, hLeft, one_mul, mul_one]
          _ = 1 := by simp [hSquare, hLeft]
        have hd (i : Fin 3) : d i = 1 := by
          have hdi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hDiagSq
          simp only [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at hdi
          nlinarith [hU.eigenvalues_pos i]
        apply hNotIdentity
        have hDiag : diagonal d = 1 := by simp [← diagonal_one, funext hd]
        calc
          U = Q * diagonal d * Qᵀ := hSpectral
          _ = 1 := by simp [hDiag, hRight]
    HasConnection U ↔ HasConnection (Q * diagonal d * Qᵀ) :=
      iff_of_eq (congrArg HasConnection hSpectral)
    _ ↔ HasConnection (diagonal d) := conjugate_connection_iff _ _ hLeft hRight
    _ ↔ HasConnection (diagonal ordered) := by rw [← reindex_connection_iff e, hReindex]
    _ ↔ ordered 1 = 1 := ⟨middle_eq_one_of_diagonal_connection ordered hPos hOrder,
      diagonal_connection_of_middle_eq_one ordered hPos hOrder⟩
    _ ↔ _ := by rw [hOrdered]; rfl

end Coelestis.PhaseTransformations
