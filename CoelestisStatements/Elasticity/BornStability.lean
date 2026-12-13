import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import OMAIElasticity

/-!
# EA-09 · Born stability criteria for a cubic crystal (statement)

**Theory.** A crystal is mechanically stable at zero stress when its elastic energy
`½ εᵀ C ε` is positive for every nonzero strain, i.e. when the `6 × 6` Voigt stiffness matrix `C`
is positive definite (Born). For cubic symmetry `C` has three independent constants
`C11, C12, C44` and splits into a `3 × 3` normal block and `C44` times the `3 × 3` identity on
the shear strains. Its eigenvalues are `C11 + 2 C12` (uniform dilation `(1,1,1,0,0,0)`,
multiplicity 1), `C11 − C12` (tetragonal shears `(1,−1,0,0,0,0)`, `(1,0,−1,0,0,0)`,
multiplicity 2) and `C44` (pure shears, multiplicity 3). Hence the Born criteria
`C11 − C12 > 0`, `C11 + 2 C12 > 0`, `C44 > 0`, and the bulk modulus `B = (C11 + 2 C12)/3` of a
stable cubic crystal is positive.

**Setting.** Finite-dimensional linear algebra over `ℝ`: Mathlib `Matrix.PosDef`,
`Matrix.charpoly`, `Matrix.fromBlocks`. Voigt order `xx, yy, zz, yz, xz, xy` (Lean indices
`0 … 5`) with engineering shear strains `ε₄ = 2 e_yz` etc.; the cube axes lie along the
Cartesian axes. The link to the fourth-rank tensor form reuses the vendored
`OMAI.PhyslibBridge.Elasticity` definitions (`cubic`, `strainEnergy` = `Σ C_abcd e_ab e_cd`,
`PosDef` on symmetric strains, `voigtBulk`) from openmaterials-ai `OMAIElasticity`.
EA-02 (Neumann principle: cubic symmetry leaves 3 constants) is not yet formalized, so the
cubic form of `C` is taken as the definition here rather than derived from the point group.

**Not covered here.** Non-cubic symmetries (hexagonal, tetragonal, … Born–Huang conditions),
crystals with axes rotated relative to the cube axes, finite-strain and stress-dependent
(Wallace / Birch) stability criteria under applied load, dynamical (phonon) stability, and the
derivation of the cubic form of `C` from symmetry (EA-02).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/BornStability.lean` under the same names.
-/

namespace Coelestis.Elasticity

open Matrix Polynomial

/-- The upper-left `3 × 3` block of the cubic Voigt stiffness matrix (normal stresses against
normal strains): `C11` on the diagonal and `C12` off it. -/
def cubicNormalBlock (c11 c12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c11, c12, c12;
     c12, c11, c12;
     c12, c12, c11]

/-- The `6 × 6` Voigt stiffness matrix of a cubic crystal with the cube axes along the
Cartesian axes. Voigt order `1 = xx, 2 = yy, 3 = zz, 4 = yz, 5 = xz, 6 = xy` (indices `0 … 5`
in Lean): `C11` on diagonal entries 1–3, `C12` off the diagonal in the upper-left `3 × 3` block,
`C44` on diagonal entries 4–6, zero elsewhere. -/
def cubicVoigt (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c11, c12, c12, 0, 0, 0;
     c12, c11, c12, 0, 0, 0;
     c12, c12, c11, 0, 0, 0;
     0, 0, 0, c44, 0, 0;
     0, 0, 0, 0, c44, 0;
     0, 0, 0, 0, 0, c44]

/-- Elastic energy density `½ εᵀ C ε` of a Voigt strain vector `ε`
(`ε₄, ε₅, ε₆` are the engineering shear strains `2 e_yz, 2 e_xz, 2 e_xy`). -/
noncomputable def voigtEnergy (C : Matrix (Fin 6) (Fin 6) ℝ) (ε : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ε ⬝ᵥ (C *ᵥ ε))

/-- The Voigt strain vector `(e_xx, e_yy, e_zz, 2 e_yz, 2 e_xz, 2 e_xy)` of a strain tensor. -/
def voigtStrain (e : OMAI.PhyslibBridge.Elasticity.Tensor2) : Fin 6 → ℝ :=
  ![e 0 0, e 1 1, e 2 2, 2 * e 1 2, 2 * e 0 2, 2 * e 0 1]

/-- **Block structure.** The cubic Voigt matrix is, after relabelling `Fin 6 ≃ Fin 3 ⊕ Fin 3`,
the block-diagonal matrix `diag(A, C44 · 1₃)` with `A` the normal block. -/
theorem cubicVoigt_eq_reindex_fromBlocks (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (cubicNormalBlock c11 c12) 0 0 (c44 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  sorry

/-- The cubic Voigt matrix is symmetric. -/
theorem cubicVoigt_isHermitian (c11 c12 c44 : ℝ) : (cubicVoigt c11 c12 c44).IsHermitian := by
  sorry

/-- **Born stability criteria (matrix form).** The cubic Voigt stiffness matrix is positive
definite iff `C11 − C12 > 0`, `C11 + 2 C12 > 0` and `C44 > 0`. -/
theorem cubicVoigt_posDef_iff (c11 c12 c44 : ℝ) :
    (cubicVoigt c11 c12 c44).PosDef ↔ 0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  sorry

/-- **Born stability criteria (energy form).** The elastic energy `½ εᵀ C ε` of a cubic crystal
is positive for every nonzero Voigt strain iff `C11 − C12 > 0`, `C11 + 2 C12 > 0`, `C44 > 0`. -/
theorem cubicVoigt_energy_pos_iff (c11 c12 c44 : ℝ) :
    (∀ ε : Fin 6 → ℝ, ε ≠ 0 → 0 < voigtEnergy (cubicVoigt c11 c12 c44) ε) ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  sorry

/-- **Bulk mode.** The uniform dilation `(1,1,1,0,0,0)` is an eigenvector with eigenvalue
`C11 + 2 C12`. -/
theorem cubicVoigt_mulVec_bulk (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![1, 1, 1, 0, 0, 0] = (c11 + 2 * c12) • ![1, 1, 1, 0, 0, 0] := by
  sorry

/-- **Tetragonal shear modes.** `(1,−1,0,0,0,0)` and `(1,0,−1,0,0,0)` are eigenvectors with
eigenvalue `C11 − C12`. -/
theorem cubicVoigt_mulVec_tetragonal (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![1, -1, 0, 0, 0, 0] = (c11 - c12) • ![1, -1, 0, 0, 0, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![1, 0, -1, 0, 0, 0] = (c11 - c12) • ![1, 0, -1, 0, 0, 0] := by
  sorry

/-- **Shear modes.** The three pure shear strains are eigenvectors with eigenvalue `C44`. -/
theorem cubicVoigt_mulVec_shear (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 1, 0, 0] = c44 • ![0, 0, 0, 1, 0, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 0, 1, 0] = c44 • ![0, 0, 0, 0, 1, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 0, 0, 1] = c44 • ![0, 0, 0, 0, 0, 1] := by
  sorry

/-- **Spectrum with multiplicities.** The characteristic polynomial of the cubic Voigt matrix is
`(X − (C11 + 2 C12)) (X − (C11 − C12))² (X − C44)³`. -/
theorem cubicVoigt_charpoly (c11 c12 c44 : ℝ) :
    (cubicVoigt c11 c12 c44).charpoly =
      (X - C (c11 + 2 * c12)) * (X - C (c11 - c12)) ^ 2 * (X - C c44) ^ 3 := by
  sorry

/-- **Bulk modulus.** If the cubic stiffness matrix is positive definite, the bulk modulus
`B = (C11 + 2 C12)/3`, which is the Voigt bulk modulus of the cubic stiffness tensor, is positive. -/
theorem bulkModulus_pos_of_posDef {c11 c12 c44 : ℝ} (h : (cubicVoigt c11 c12 c44).PosDef) :
    OMAI.PhyslibBridge.Elasticity.voigtBulk (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) =
        (c11 + 2 * c12) / 3 ∧ 0 < (c11 + 2 * c12) / 3 := by
  sorry

/-- **Failure of a Born condition.** If `C11 ≤ C12` the tetragonal strain `(1, −1, 0, 0, 0, 0)`
has non-positive energy. -/
theorem voigtEnergy_tetragonal_nonpos {c11 c12 : ℝ} (c44 : ℝ) (h : c11 ≤ c12) :
    ![(1 : ℝ), -1, 0, 0, 0, 0] ≠ 0 ∧
      voigtEnergy (cubicVoigt c11 c12 c44) ![1, -1, 0, 0, 0, 0] ≤ 0 := by
  sorry

/-- **Link to the tensor form.** For a symmetric strain tensor `e`, the tensor contraction
`Σ C_abcd e_ab e_cd` of the cubic fourth-rank stiffness tensor equals `εᵀ C ε` for the Voigt
strain vector `ε = (e_xx, e_yy, e_zz, 2 e_yz, 2 e_xz, 2 e_xy)` and the cubic Voigt matrix. -/
theorem strainEnergy_cubic_eq (c11 c12 c44 : ℝ) {e : OMAI.PhyslibBridge.Elasticity.Tensor2}
    (he : OMAI.PhyslibBridge.Elasticity.Symmetric e) :
    OMAI.PhyslibBridge.Elasticity.strainEnergy (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) e =
      voigtStrain e ⬝ᵥ (cubicVoigt c11 c12 c44 *ᵥ voigtStrain e) := by
  sorry

/-- **Born stability criteria (tensor form).** The cubic fourth-rank stiffness tensor stores
positive energy for every nonzero symmetric strain iff the Born conditions hold. -/
theorem cubic_posDef_iff (c11 c12 c44 : ℝ) :
    OMAI.PhyslibBridge.Elasticity.PosDef (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  sorry

end Coelestis.Elasticity
