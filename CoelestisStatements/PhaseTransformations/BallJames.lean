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

/-- A proper rotation connects a nonidentity positive-definite stretch to the identity
by a nonzero outer product exactly when the middle principal stretch equals one. -/
theorem ballJames_compatibility_iff
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.PosDef) (hNotIdentity : U ≠ 1) :
    (∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ a n : Fin 3 → ℝ, R * U - 1 = vecMulVec a n ∧ vecMulVec a n ≠ 0) ↔
    hU.isHermitian.eigenvalues₀ 1 = 1 := by
  sorry

end Coelestis.PhaseTransformations
