import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# ES-05 · von Neumann–Wigner non-crossing rule, two-level local form (statement)

**Theory.** Von Neumann and Wigner (1929): an eigenvalue degeneracy of a real symmetric
Hamiltonian is cut out by two independent real conditions, and of a complex Hermitian
Hamiltonian by three. Along a one-parameter family two levels therefore generically avoid each
other ("non-crossing"): a crossing needs two (real) or three (complex) parameters to be tuned.

**Setting.** This file is the *two-level local form*: the 2×2 block of the two states that
approach each other.
* Real symmetric: `H = [[a, b], [b, d]]` with `a, b, d : ℝ`.
* Complex Hermitian: `H = [[a, b], [b̄, d]]` with real diagonal `a, d : ℝ` and `b : ℂ`.
There are no further assumptions. "Degenerate" means the spectrum (over `ℝ`, respectively `ℂ`)
is a single point. The eigenvalues are `E± = (a + d)/2 ± √((a − d)² + 4|b|²)/2`, the gap is
`√((a − d)² + 4|b|²)`, and degeneracy holds exactly when
* real case: `a = d ∧ b = 0` (two real conditions);
* Hermitian case: `a = d ∧ Re b = 0 ∧ Im b = 0` (three real conditions);
equivalently, exactly when `H` is a real multiple of the identity.

**Not covered here.** The general codimension statement — that the degenerate matrices form a
subset of codimension 2 (real symmetric) or 3 (Hermitian) in the manifold of all n×n such
matrices — and any genericity or transversality statement about parameter families. Nor the
reduction of an n-level problem near a near-degeneracy to its 2×2 block. "Two/three conditions"
is shown here as the number of real equations in an explicit conjunction, not as a dimension.
The crossing criterion for the real case in mean/splitting coordinates is also in the vendored
`lean_dft` (`QM.Finite.twoLevel_crossing_iff`, ES-06.1).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ExcitedStates/NonCrossing.lean` under the same names.
-/

namespace Coelestis.ExcitedStates

open Matrix

/-! ### Real symmetric two-level Hamiltonian -/

/-- The real symmetric two-level Hamiltonian `[[a, b], [b, d]]`. -/
def realTwoLevel (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, d]

/-- Lower eigenvalue `(a + d)/2 − √((a − d)² + 4b²)/2` of `realTwoLevel a b d`. -/
noncomputable def realLower (a b d : ℝ) : ℝ := (a + d) / 2 - √((a - d) ^ 2 + 4 * b ^ 2) / 2

/-- Upper eigenvalue `(a + d)/2 + √((a − d)² + 4b²)/2` of `realTwoLevel a b d`. -/
noncomputable def realUpper (a b d : ℝ) : ℝ := (a + d) / 2 + √((a - d) ^ 2 + 4 * b ^ 2) / 2

/-- `realTwoLevel a b d` is symmetric. -/
theorem realTwoLevel_isSymm (a b d : ℝ) : (realTwoLevel a b d).IsSymm := by
  sorry

/-- The spectrum of the real two-level Hamiltonian is `{E₋, E₊}`. -/
theorem realTwoLevel_spectrum (a b d E : ℝ) :
    E ∈ spectrum ℝ (realTwoLevel a b d) ↔ E = realLower a b d ∨ E = realUpper a b d := by
  sorry

/-- The gap between the two real eigenvalues is `√((a − d)² + 4b²)`. -/
theorem realTwoLevel_gap (a b d : ℝ) :
    realUpper a b d - realLower a b d = √((a - d) ^ 2 + 4 * b ^ 2) := by
  sorry

/-- **Non-crossing rule, real symmetric case.** The spectrum of `[[a, b], [b, d]]` is a single
point exactly when the two real conditions `a = d` and `b = 0` hold. -/
theorem realTwoLevel_degenerate_iff (a b d : ℝ) :
    (∃ E : ℝ, spectrum ℝ (realTwoLevel a b d) = {E}) ↔ a = d ∧ b = 0 := by
  sorry

/-- **Scalar form, real case.** The two conditions say exactly that the Hamiltonian is a real
multiple of the identity. -/
theorem realTwoLevel_scalar_iff (a b d : ℝ) :
    (∃ c : ℝ, realTwoLevel a b d = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ↔ a = d ∧ b = 0 := by
  sorry

/-! ### Complex Hermitian two-level Hamiltonian -/

/-- The complex Hermitian two-level Hamiltonian `[[a, b], [b̄, d]]` with real diagonal `a, d`
and complex coupling `b`. -/
def hermTwoLevel (a d : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; star b, (d : ℂ)]

/-- Lower eigenvalue `(a + d)/2 − √((a − d)² + 4|b|²)/2` of `hermTwoLevel a d b`. -/
noncomputable def hermLower (a d : ℝ) (b : ℂ) : ℝ :=
  (a + d) / 2 - √((a - d) ^ 2 + 4 * Complex.normSq b) / 2

/-- Upper eigenvalue `(a + d)/2 + √((a − d)² + 4|b|²)/2` of `hermTwoLevel a d b`. -/
noncomputable def hermUpper (a d : ℝ) (b : ℂ) : ℝ :=
  (a + d) / 2 + √((a - d) ^ 2 + 4 * Complex.normSq b) / 2

/-- `hermTwoLevel a d b` is Hermitian. -/
theorem hermTwoLevel_isHermitian (a d : ℝ) (b : ℂ) : (hermTwoLevel a d b).IsHermitian := by
  sorry

/-- The spectrum of the Hermitian two-level Hamiltonian is `{E₋, E₊}`, both real. -/
theorem hermTwoLevel_spectrum (a d : ℝ) (b z : ℂ) :
    z ∈ spectrum ℂ (hermTwoLevel a d b) ↔
      z = (hermLower a d b : ℂ) ∨ z = (hermUpper a d b : ℂ) := by
  sorry

/-- The gap between the two Hermitian eigenvalues is `√((a − d)² + 4|b|²)`. -/
theorem hermTwoLevel_gap (a d : ℝ) (b : ℂ) :
    hermUpper a d b - hermLower a d b = √((a - d) ^ 2 + 4 * Complex.normSq b) := by
  sorry

/-- **Non-crossing rule, Hermitian case.** The spectrum of `[[a, b], [b̄, d]]` is a single point
exactly when the three real conditions `a = d`, `Re b = 0` and `Im b = 0` hold. -/
theorem hermTwoLevel_degenerate_iff (a d : ℝ) (b : ℂ) :
    (∃ E : ℂ, spectrum ℂ (hermTwoLevel a d b) = {E}) ↔ a = d ∧ b.re = 0 ∧ b.im = 0 := by
  sorry

/-- **Scalar form, Hermitian case.** The three conditions say exactly that the Hamiltonian is a
real multiple of the identity. -/
theorem hermTwoLevel_scalar_iff (a d : ℝ) (b : ℂ) :
    (∃ c : ℝ, hermTwoLevel a d b = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      a = d ∧ b.re = 0 ∧ b.im = 0 := by
  sorry

end Coelestis.ExcitedStates
