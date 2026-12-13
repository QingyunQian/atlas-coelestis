import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination


/-!
# RQ-02 · Free Dirac Hamiltonian in momentum space: spectrum `±√(p²c² + m²c⁴)` (statement)

**Theory.** The free Dirac Hamiltonian in momentum space, `H(p) = c Σᵢ αᵢ pᵢ + β m c²`, squares
to `E_p² · 1` with `E_p = √(c²|p|² + m²c⁴)`, because the Dirac matrices satisfy the Clifford
relations `{αᵢ, αⱼ} = 2 δᵢⱼ`, `{αᵢ, β} = 0`, `β² = 1`. Hence its eigenvalues are `±E_p`; when
`E_p > 0` both signs occur, each with a two-dimensional eigenspace (the two spin states).

**Setting.** Finite-dimensional: for one fixed momentum `p ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`,
so `|p|` is the Euclidean norm), `H(p)` is a `4 × 4` complex matrix acting on `Fin 4 → ℂ`. The
matrices are written out explicitly in the Dirac (standard) representation,
`αᵢ = [[0, σᵢ], [σᵢ, 0]]` and `β = diag(1, 1, −1, −1)`, with the Pauli matrices
`σ₁ = [[0, 1], [1, 0]]`, `σ₂ = [[0, −i], [i, 0]]`, `σ₃ = [[1, 0], [0, −1]]`. The mass `m` and
the speed of light `c` are arbitrary reals; no sign is assumed. Eigenvalues are those of the
linear map `Matrix.toLin' H(p)` over `ℂ`. The only hypothesis is `E_p > 0` for the statements
that both signs occur with multiplicity two; it fails only when `c = 0`, or when `m = 0` and
`p = 0`, where `H(p) = 0`.

The physlib gamma matrices of RQ-01 are in the chiral representation. The tests check that
`γ⁰` and `γ⁰γⁱ` built from them satisfy the same relations and are conjugate to `β` and `αᵢ`
here by an explicit invertible matrix.

**Not covered here.** The interpretation of the negative-energy states (Dirac sea, hole
theory), the Foldy–Wouthuysen transformation (RQ-04), interactions with external fields, the
position-space Dirac operator, and spinor normalization conventions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Relativistic/DiracSpectrum.lean` under the same names.
-/

namespace Coelestis.Relativistic

open Matrix Complex Module Module.End

/-- The Dirac matrices `αᵢ = [[0, σᵢ], [σᵢ, 0]]` in the Dirac (standard) representation, built
from the Pauli matrices `σ₁, σ₂, σ₃`; index `0, 1, 2` stands for `x, y, z`. -/
def diracAlpha : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]]

/-- The Dirac matrix `β = diag(1, 1, −1, −1)` in the Dirac (standard) representation. -/
def diracBeta : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The free Dirac Hamiltonian in momentum space, `H(p) = c Σᵢ αᵢ pᵢ + β m c²`, a `4 × 4` complex
matrix for momentum `p ∈ ℝ³`, mass `m` and speed of light `c`. -/
noncomputable def diracHamiltonian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, ((c * p i : ℝ) : ℂ) • diracAlpha i + ((m * c ^ 2 : ℝ) : ℂ) • diracBeta

/-- The relativistic energy `E_p = √(c²|p|² + m²c⁴)`. -/
noncomputable def diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4)

/-- **Clifford relations for `α`.** `{αᵢ, αⱼ} = 2 δᵢⱼ 1`. -/
theorem diracAlpha_anticomm (i j : Fin 3) :
    diracAlpha i * diracAlpha j + diracAlpha j * diracAlpha i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  sorry

/-- **Clifford relations, mixed.** `{αᵢ, β} = 0`. -/
theorem diracAlpha_diracBeta_anticomm (i : Fin 3) :
    diracAlpha i * diracBeta + diracBeta * diracAlpha i = 0 := by
  sorry

/-- **Clifford relations for `β`.** `β² = 1`. -/
theorem diracBeta_mul_self : diracBeta * diracBeta = 1 := by
  sorry

/-- **Dispersion relation.** `H(p)² = (c²|p|² + m²c⁴) 1`. -/
theorem diracHamiltonian_mul_self (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p * diracHamiltonian c m p =
      ((c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  sorry

/-- The free Dirac Hamiltonian is Hermitian. -/
theorem diracHamiltonian_isHermitian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (diracHamiltonian c m p).IsHermitian := by
  sorry

/-- The free Dirac Hamiltonian is traceless, so its `±E_p` eigenvalues come in equal numbers. -/
theorem trace_diracHamiltonian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (diracHamiltonian c m p).trace = 0 := by
  sorry

/-- **Spectrum.** Every eigenvalue of `H(p)` is `E_p` or `−E_p`. -/
theorem eq_diracEnergy_or_neg_of_hasEigenvalue (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (μ : ℂ)
    (hμ : HasEigenvalue (Matrix.toLin' (diracHamiltonian c m p)) μ) :
    μ = (diracEnergy c m p : ℂ) ∨ μ = -(diracEnergy c m p : ℂ) := by
  sorry

/-- **Positive-energy eigenspace.** When `E_p > 0`, the eigenspace for `E_p` has dimension `2`. -/
theorem finrank_eigenspace_diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) :
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (diracEnergy c m p : ℂ)) =
      2 := by
  sorry

/-- **Negative-energy eigenspace.** When `E_p > 0`, the eigenspace for `−E_p` has dimension `2`. -/
theorem finrank_eigenspace_neg_diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) :
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (-(diracEnergy c m p : ℂ))) =
      2 := by
  sorry

/-- **Spectrum, both signs.** When `E_p > 0`, the eigenvalues of `H(p)` are exactly `±E_p`. -/
theorem hasEigenvalue_diracHamiltonian_iff (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) (μ : ℂ) :
    HasEigenvalue (Matrix.toLin' (diracHamiltonian c m p)) μ ↔
      μ = (diracEnergy c m p : ℂ) ∨ μ = -(diracEnergy c m p : ℂ) := by
  sorry

end Coelestis.Relativistic
