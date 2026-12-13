import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# EA-04 · Finite Voigt–Reuss–Hill stiffness bounds (proof)

The constituents have real symmetric positive-definite stiffness matrices in a common
coordinate system. Their nonnegative weights sum to one. The arithmetic mean of
stiffnesses is Voigt's estimate, the inverse of the arithmetic mean of compliances is
Reuss's estimate, and their midpoint is Hill's estimate. The order is Loewner order.

The proof uses the Schur complement of the weighted sum of the constituent block
matrices. The scalar corollaries evaluate the corresponding quadratic forms at
volumetric strain and pure engineering shear strain. For isotropic estimates these
give bulk and shear moduli, respectively. Constituent matrices already include any
change of orientation. There is no continuum homogenization or isotropy assumption.
-/

namespace Coelestis.Elasticity

open Matrix
open scoped BigOperators MatrixOrder

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- Arithmetic mean of the constituent stiffness matrices. -/
noncomputable def voigtStiffness (w : ι → ℝ) (C : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i, w i • C i

/-- Harmonic mean of the constituent stiffness matrices. -/
noncomputable def reussStiffness [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  (∑ i, w i • (C i)⁻¹)⁻¹

/-- Hill midpoint of the Voigt and Reuss stiffness estimates. -/
noncomputable def hillStiffness [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (reussStiffness w C + voigtStiffness w C)

private theorem compliance_posDef [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    (∑ i, w i • (C i)⁻¹).PosDef := by
  classical
  have hExists : ∃ i, 0 < w i := by
    by_contra! h
    have hzero : ∀ i, w i = 0 := fun i => le_antisymm (h i) (hw i)
    simp [hzero] at hsum
  obtain ⟨j, hj⟩ := hExists
  have hrest := Matrix.posSemidef_sum (Finset.univ.erase j)
    (fun i _ => (hC i).inv.posSemidef.smul (hw i))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact Matrix.PosDef.posSemidef_add hrest ((hC j).inv.smul hj)

/-- For symmetric positive-definite constituents, the Reuss stiffness is bounded
above by the Voigt stiffness in Loewner order. -/
theorem reuss_le_voigt_stiffness [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    reussStiffness w C ≤ voigtStiffness w C := by
  let S : Matrix n n ℝ := ∑ i, w i • (C i)⁻¹
  let B (i : ι) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks (C i) 1 1 (C i)⁻¹
  have hS : S.PosDef := compliance_posDef w C hw hsum hC
  have hB (i : ι) : (B i).PosSemidef := by
    let := (hC i).isUnit.invertible
    simpa [B] using
      (Matrix.PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) ((C i)⁻¹) (hC i)).2 (by
        simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef))
  have hWeighted : (∑ i, w i • B i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => (hB i).smul (hw i))
  have hBlocks : (∑ i, w i • B i) = fromBlocks (voigtStiffness w C) 1 1 S := by
    ext (i | i) (j | j)
    · simp [B, voigtStiffness, Matrix.sum_apply]
    · simp [B, Matrix.sum_apply, ← Finset.sum_mul, hsum]
    · simp [B, Matrix.sum_apply, ← Finset.sum_mul, hsum]
    · simp [B, S, Matrix.sum_apply]
  rw [hBlocks] at hWeighted
  let := hS.isUnit.invertible
  exact Matrix.le_iff.mpr (by
    simpa [reussStiffness, S] using
      (Matrix.PosDef.fromBlocks₂₂ (voigtStiffness w C) (1 : Matrix n n ℝ) hS).1
        (by simpa using hWeighted))

/-- The Reuss and Voigt estimates bound the Hill midpoint in Loewner order. -/
theorem reuss_le_hill_le_voigt [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    reussStiffness w C ≤ hillStiffness w C ∧ hillStiffness w C ≤ voigtStiffness w C := by
  have hRV := Matrix.le_iff.mp (reuss_le_voigt_stiffness w C hw hsum hC)
  have hhalf := hRV.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hLower : hillStiffness w C - reussStiffness w C =
      (1 / 2 : ℝ) • (voigtStiffness w C - reussStiffness w C) := by
    unfold hillStiffness
    module
  have hUpper : voigtStiffness w C - hillStiffness w C =
      (1 / 2 : ℝ) • (voigtStiffness w C - reussStiffness w C) := by
    unfold hillStiffness
    module
  exact ⟨Matrix.le_iff.mpr (hLower ▸ hhalf), Matrix.le_iff.mpr (hUpper ▸ hhalf)⟩

/-- Engineering Voigt convention: xx, yy, zz, yz, xz, xy. The energy at unit
volumetric strain is half this volumetric stiffness. -/
noncomputable def volumetricStiffness (C : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  let v : Fin 6 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0]
  v ⬝ᵥ (C *ᵥ v)

/-- Volumetric stiffnesses satisfy the scalar Voigt–Reuss–Hill ordering. -/
theorem volumetricStiffness_reuss_le_hill_le_voigt
    (w : ι → ℝ) (C : ι → Matrix (Fin 6) (Fin 6) ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    volumetricStiffness (reussStiffness w C) ≤ volumetricStiffness (hillStiffness w C) ∧
      volumetricStiffness (hillStiffness w C) ≤ volumetricStiffness (voigtStiffness w C) := by
  have h := reuss_le_hill_le_voigt w C hw hsum hC
  have compare {A B : Matrix (Fin 6) (Fin 6) ℝ} (hAB : A ≤ B) :
      volumetricStiffness A ≤ volumetricStiffness B := by
    apply sub_nonneg.mp
    unfold volumetricStiffness
    simpa [Matrix.sub_mulVec, dotProduct_sub] using
      (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg (![1 / 3, 1 / 3, 1 / 3, 0, 0, 0])
  exact ⟨compare h.1, compare h.2⟩

/-- The energy at unit engineering shear in the yz, xz or xy plane is half
the corresponding diagonal element of the engineering Voigt stiffness. -/
def planeShearStiffness (C : Matrix (Fin 6) (Fin 6) ℝ) (plane : Fin 3) : ℝ :=
  C (plane.natAdd 3) (plane.natAdd 3)

/-- In each coordinate shear plane the scalar stiffnesses satisfy the
Voigt–Reuss–Hill ordering. -/
theorem planeShearStiffness_reuss_le_hill_le_voigt
    (w : ι → ℝ) (C : ι → Matrix (Fin 6) (Fin 6) ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef)
    (plane : Fin 3) :
    planeShearStiffness (reussStiffness w C) plane ≤
      planeShearStiffness (hillStiffness w C) plane ∧
    planeShearStiffness (hillStiffness w C) plane ≤
      planeShearStiffness (voigtStiffness w C) plane := by
  have h := reuss_le_hill_le_voigt w C hw hsum hC
  exact ⟨sub_nonneg.mp ((Matrix.le_iff.mp h.1).diag_nonneg (i := plane.natAdd 3)),
    sub_nonneg.mp ((Matrix.le_iff.mp h.2).diag_nonneg (i := plane.natAdd 3))⟩

end Coelestis.Elasticity
