import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Orientation of a tetrahedral stereocenter

## ModelAssumptions

* The four ligand positions around a single center are fixed in Cartesian coordinates.
  Bond relaxation and vibration are outside the model. For a noncoplanar configuration,
  the sign of the oriented volume describes the handedness for the given ligand order.
  The model does not distinguish multicenter diastereomers or multicenter meso configurations.
* A permutation reassigns the ligand indices. A spatial transformation acts linearly on
  column vectors and is assumed only to have determinant `-1`; it need not be orthogonal.
  Ligand coordinates occupy rows of the orientation matrix, so the corresponding right
  action on coordinate differences uses the transpose of the spatial transformation.
* A finite point group acts on the four sites. When ligand identities are specified, the
  action must preserve their labels. No classification of molecular point groups is assumed.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace ChemPaperLib.Structure.Stereochemistry

/-- Homogeneous coordinates with one ligand per row and a leading column of ones. -/
def orientMat (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if h : j = 0 then 1 else p i (j.pred h)

/-- Six times the signed volume of the ordered tetrahedron. -/
def orient (p : Fin 4 → Fin 3 → ℝ) : ℝ := (orientMat p).det

/-- Determinant of the three displacement rows based at ligand zero. -/
def diffDet (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i : Fin 3 => fun k : Fin 3 => p i.succ k - p 0 k)

/-- Sites equivalent to a given ligand site under the group action. -/
def LigandOrbit (G : Type*) [Group G] [MulAction G (Fin 4)] (i : Fin 4) : Set (Fin 4) :=
  MulAction.orbit G i

theorem orient_perm (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    orient (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) * orient p :=
  Matrix.det_permute σ (orientMat p)

theorem orient_eq_diffDet (p : Fin 4 → Fin 3 → ℝ) : orient p = diffDet p := by
  -- Subtract the base row from each other row, then expand down the first column.
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of <| Fin.cases (orientMat p 0)
    (fun i => Fin.cases 0 (fun k => p i.succ k - p 0 k))
  have hdet : A.det = orient p := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 (fun _ => -1)) 0 rfl
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [A]
    · refine Fin.cases ?_ (fun v => ?_) j <;> simp [A, orientMat, sub_eq_add_neg]
  rw [← hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [A, orientMat, diffDet, Matrix.submatrix, Fin.zero_succAbove]

theorem orient_reflection (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.det = -1) : orient (fun i => S.mulVec (p i)) = -orient p := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => p i.succ k - p 0 k
  have transform : (Matrix.of fun (i k : Fin 3) =>
      S.mulVec (p i.succ) k - S.mulVec (p 0) k) = D * Sᵀ := by
    ext i k
    change (S.mulVec (p i.succ) - S.mulVec (p 0)) k = (D * Sᵀ) i k
    rw [← Matrix.mulVec_sub, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose]
    rfl
  rw [orient_eq_diffDet, orient_eq_diffDet, diffDet, transform, Matrix.det_mul,
    Matrix.det_transpose, hS, mul_neg_one]
  rfl

theorem orient_perm_iff_even (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (orient (p ∘ σ) = orient p ↔ Equiv.Perm.sign σ = 1) := by
  rw [orient_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | ho
  · simp [he]
  · norm_num [ho]
    intro heq
    exact h (by linarith)

theorem chiralSign_wellDefined (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (0 < orient (p ∘ σ) ↔ 0 < orient p) ↔ Equiv.Perm.sign σ = 1 := by
  rw [orient_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | ho
  · simp [he]
  · rcases lt_or_gt_of_ne h with hn | hp
    · simp [ho, hn, not_lt_of_gt hn]
    · simp [ho, hp, not_lt_of_gt hp]

theorem achiral_even_is_planar (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 4)) (hS : S.det = -1)
    (hcomm : ∀ i, S.mulVec (p i) = p (σ i))
    (heven : Equiv.Perm.sign σ = 1) : orient p = 0 := by
  have heq := orient_reflection p S hS
  rw [show (fun i => S.mulVec (p i)) = p ∘ σ from funext hcomm, orient_perm, heven] at heq
  simp only [Units.val_one, Int.cast_one, one_mul] at heq
  linarith

/-- Exchanging two coordinate axes induces an odd permutation of a noncoplanar tetrahedron. -/
theorem meso_example :
    ∃ (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) (S : Matrix (Fin 3) (Fin 3) ℝ),
      S.det = -1 ∧ Equiv.Perm.sign σ = -1 ∧ (∀ i, S.mulVec (p i) = p (σ i)) ∧
        orient p ≠ 0 := by
  let p : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  refine ⟨p, Equiv.swap 1 2, S, ?_, Equiv.Perm.sign_swap (by decide), ?_, ?_⟩
  · norm_num [S, Matrix.det_fin_three]
  · intro i
    funext k
    fin_cases i <;> fin_cases k <;>
      norm_num [p, S, Equiv.swap_apply_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · have h : diffDet p = -16 := by norm_num [diffDet, p, Matrix.det_fin_three]
    rw [orient_eq_diffDet, h]
    norm_num

theorem orient_eq_zero_of_affine_dependent (p : Fin 4 → Fin 3 → ℝ)
    (h : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ i, c i) = 0 ∧ ∀ k, ∑ i, c i * p i k = 0) :
    orient p = 0 := by
  obtain ⟨c, hc, hsum, hpos⟩ := h
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨c, hc, funext fun j => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [Matrix.vecMul, dotProduct, orientMat] using hsum
  · simpa [Matrix.vecMul, dotProduct, orientMat] using hpos k

theorem orbit_stabilizer_general (G : Type*) [Group G] [Fintype G] [MulAction G (Fin 4)]
    (b : Fin 4) :
    Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G b

theorem orbit_stabilizer_label_preserving (G L : Type*) [Group G] [Fintype G]
    [MulAction G (Fin 4)] (label : Fin 4 → L)
    (hlabel : ∀ (g : G) (i : Fin 4), label (g • i) = label i) (b : Fin 4) :
    (∀ i ∈ MulAction.orbit G b, label i = label b) ∧
      Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
        Fintype.card G := by
  refine ⟨?_, orbit_stabilizer_general G b⟩
  rintro _ ⟨g, rfl⟩
  exact hlabel g b

theorem orbit_stabilizer (b : Fin 4) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) b) *
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) b) = 24 := by
  rw [orbit_stabilizer_general, Fintype.card_perm, Fintype.card_fin]
  decide

theorem stabilizer_card (b : Fin 4) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) b) = 6 := by
  have horbit : Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) b) = 4 := by
    simp [MulAction.orbit_eq_univ]
  have h := orbit_stabilizer b
  rw [horbit] at h
  omega

end ChemPaperLib.Structure.Stereochemistry
