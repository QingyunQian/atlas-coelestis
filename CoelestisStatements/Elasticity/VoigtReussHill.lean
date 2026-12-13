import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# EA-04 · Finite Voigt–Reuss–Hill stiffness bounds (statements)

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

/-- For symmetric positive-definite constituents, the Reuss stiffness is bounded
above by the Voigt stiffness in Loewner order. -/
theorem reuss_le_voigt_stiffness [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    reussStiffness w C ≤ voigtStiffness w C := by
  sorry

/-- The Reuss and Voigt estimates bound the Hill midpoint in Loewner order. -/
theorem reuss_le_hill_le_voigt [DecidableEq n]
    (w : ι → ℝ) (C : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hC : ∀ i, (C i).PosDef) :
    reussStiffness w C ≤ hillStiffness w C ∧ hillStiffness w C ≤ voigtStiffness w C := by
  sorry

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
  sorry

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
  sorry

end Coelestis.Elasticity
