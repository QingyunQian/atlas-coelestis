import OMAIElasticity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt

/-!
# EA-02 · Cubic and isotropic stiffness

Elastic stiffness is a fourth-rank Cartesian tensor with both minor symmetries supplied as
hypotheses. The cube axes are coordinate axes. A signed permutation acts on each of the
four tensor indices. Reflections can be included because multiplying a transformation by
`-I` does not change its action on this even-rank tensor.

The three constants are `C₀₀₀₀`, `C₀₀₁₁`, and `C₁₂₁₂`. In engineering Voigt notation
`(xx, yy, zz, yz, xz, xy)`, stiffness pairs ordinary shear stress with doubled shear
strain, so the last component is `C44` with no additional factor. Orthogonal
invariance reduces the cubic form to the two Lamé parameters. No positivity or
microscopic model for the stiffness is assumed. Sign reversals annihilate components
with odd multiplicity of an axis. Relabelling the remaining components gives the three
representatives. Comparing the longitudinal component before and after a 45-degree
rotation gives the isotropy relation, whose converse follows by contracting deltas.
-/

namespace Coelestis.Elasticity

open OMAI.PhyslibBridge.Elasticity

/-- Component form of invariance under the cube's signed permutation matrices. -/
def CubicInvariant (C : Stiffness) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i ^ 2 = 1) →
    ∀ a b c d, s a * s b * s c * s d * C (p a) (p b) (p c) (p d) = C a b c d

/-- Pull back all four Cartesian arguments by the rows of the coordinate transformation. -/
def rotateStiffness (Q : Matrix (Fin 3) (Fin 3) ℝ) (C : Stiffness) : Stiffness :=
  fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, Q a i * Q b j * Q c k * Q d l * C i j k l

/-- Invariance of the fourth-rank tensor under every orthogonal coordinate transformation. -/
def OrthogonallyInvariant (C : Stiffness) : Prop :=
  ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ), (∀ a b, (∑ i, Q a i * Q b i) = kron a b) →
    rotateStiffness Q C = C

/-- Signed permutation invariance is equivalent to the three-constant cubic form. The
displayed tensor entries recover its three parameters uniquely. -/
theorem cubicInvariant_iff (C : Stiffness)
    (hMinor : ∀ a b c d, C a b c d = C b a c d ∧ C a b c d = C a b d c) :
    CubicInvariant C ↔ C = cubic (C 0 0 0 0) (C 0 0 1 1) (C 1 2 1 2) := by
  sorry

/-- A cubic stiffness is isotropic exactly when `C11 = C12 + 2 C44`. -/
theorem orthogonallyInvariant_cubic_iff (c11 c12 c44 : ℝ) :
    OrthogonallyInvariant (cubic c11 c12 c44) ↔ c11 = c12 + 2 * c44 := by
  sorry

end Coelestis.Elasticity
