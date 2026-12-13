import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# MF-03 · Finite-basis Roothaan–Hall equations

The columns of `C` give the occupied spatial orbitals of a closed shell in a finite
complex atomic-orbital basis. The overlap `S` is positive definite and `Cᴴ S C = 1`.
The Hermitian AO Fock matrix `F` is supplied at this density. The energy hypothesis is
the usual closed-shell differential `dE(C)[D] = 4 Re Tr(Dᴴ F C)` for every AO coefficient
direction `D`. Its evaluation from molecular integrals is outside the statement.

Stationarity means that this differential vanishes on the linearized orthonormality
constraint. Projecting the Euler residual onto the tangent space gives a unique
Hermitian occupied-space multiplier. The spectral theorem then gives a unitary
change of occupied orbitals to real diagonal orbital energies, preserving the AO
density and overlap normalization. The statements do not address SCF convergence,
a minimum, or virtual-orbital energies.
-/

namespace Coelestis.MeanField

open Matrix
open scoped ComplexOrder

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

/-- First-order stationarity on the constraint `Cᴴ S C = 1`. -/
def roothaanHallStationary (E : Matrix ao occ ℂ → ℝ)
    (S : Matrix ao ao ℂ) (C : Matrix ao occ ℂ) : Prop :=
  ∀ D : Matrix ao occ ℂ, Cᴴ * S * D + Dᴴ * S * C = 0 →
    HasDerivAt (fun t : ℝ => E (C + t • D)) 0 0

/-- **MF-03.1.** Constrained stationarity is equivalent to the occupied Euler equation
with the Hermitian multiplier `Cᴴ F C`. -/
theorem roothaanHall_multipliers (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    (Cᴴ * F * C).IsHermitian ∧
      (roothaanHallStationary E S C ↔ F * C = S * C * (Cᴴ * F * C)) := by
  sorry

/-- **MF-03.2.** Constrained stationarity is equivalent to the generalized eigenproblem
after an occupied unitary rotation preserving the overlap normalization and AO density. -/
theorem roothaanHall_canonical (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    roothaanHallStationary E S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          F * C' = S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  sorry

end Coelestis.MeanField
