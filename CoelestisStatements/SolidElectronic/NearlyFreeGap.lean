import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# BS-03 · Nearly-free-electron gap `2|V_G|` at a Bragg plane (statement)

**Theory.** In a weak periodic potential, a free-electron state `k` mixes appreciably only with
the plane wave `k − G` whose kinetic energy is nearly the same. Restricting the Hamiltonian to
these two plane waves (two-wave degenerate perturbation theory) gives the Hermitian matrix
`H = [[ε₁, V], [conj V, ε₂]]`, with `ε₁ = ε_k`, `ε₂ = ε_{k−G}` the free-electron energies and
`V = V_G` the Fourier component of the potential. Its two eigenvalues are

  `E± = (ε₁ + ε₂)/2 ± √(((ε₁ − ε₂)/2)² + |V|²)`,

and their splitting `E₊ − E₋` is at least `2|V|`, with equality exactly at the Bragg condition
`ε₁ = ε₂` (the wavevector on the Bragg plane): the gap opened there is `2|V_G|`.

**Setting.** A `2 × 2` complex matrix indexed by `Fin 2`. The energies `ε₁, ε₂` are real by type
and `V` is an arbitrary complex number; no further hypothesis is needed. The eigenvalues are stated
through the characteristic polynomial: `H.charpoly = (X − E₋)(X − E₊)`, and equivalently
`det (H − μ) = 0` exactly when `μ = E₋` or `μ = E₊`. We chose this over Mathlib's
`Matrix.IsHermitian.eigenvalues` because that function returns the eigenvalues in an unspecified
order indexed by `Fin 2`, which would make the explicit formula awkward to state; the
characteristic polynomial identifies the same multiset of eigenvalues with no ordering choice.
Hermiticity of `H` is stated separately.

**Not covered here.** The multi-wave case (more than two reciprocal-lattice vectors), the actual
crystal potential and the derivation of the two-wave truncation from it, the size of the neglected
couplings, and band index bookkeeping across the Brillouin zone. The Kronig–Penney version of the
weak-potential gap is in the vendored `stoodfast-lean` (`Stoodfast.Materials.Bands`, `bandGap_weak`);
this entry is the general two-wave form.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/NearlyFreeGap.lean` under the same names.
-/

namespace Coelestis.SolidElectronic

open Polynomial

/-- The two-wave Hamiltonian `[[ε₁, V], [conj V, ε₂]]` on the plane waves `k` and `k − G`. -/
def twoWaveHamiltonian (ε₁ ε₂ : ℝ) (V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ε₁ : ℂ), V; star V, (ε₂ : ℂ)]

/-- Half the splitting, `√(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def halfSplitting (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  Real.sqrt (((ε₁ - ε₂) / 2) ^ 2 + ‖V‖ ^ 2)

/-- The lower eigenvalue `E₋ = (ε₁ + ε₂)/2 − √(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def lowerBand (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  (ε₁ + ε₂) / 2 - halfSplitting ε₁ ε₂ V

/-- The upper eigenvalue `E₊ = (ε₁ + ε₂)/2 + √(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def upperBand (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  (ε₁ + ε₂) / 2 + halfSplitting ε₁ ε₂ V

/-- The two-wave Hamiltonian is Hermitian. -/
theorem twoWaveHamiltonian_isHermitian (ε₁ ε₂ : ℝ) (V : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V).IsHermitian := by
  sorry

/-- **Eigenvalues.** The characteristic polynomial of the two-wave Hamiltonian is
`(X − E₋)(X − E₊)`. -/
theorem twoWaveHamiltonian_charpoly (ε₁ ε₂ : ℝ) (V : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V).charpoly =
      (X - C ((lowerBand ε₁ ε₂ V : ℝ) : ℂ)) * (X - C ((upperBand ε₁ ε₂ V : ℝ) : ℂ)) := by
  sorry

/-- **Eigenvalues, determinant form.** `det (H − μ) = 0` exactly when `μ` is `E₋` or `E₊`. -/
theorem det_sub_eq_zero_iff (ε₁ ε₂ : ℝ) (V : ℂ) (μ : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      μ = ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) ∨ μ = ((upperBand ε₁ ε₂ V : ℝ) : ℂ) := by
  sorry

/-- **Gap bound.** The splitting of the two levels is at least `2|V|`. -/
theorem two_norm_le_upperBand_sub_lowerBand (ε₁ ε₂ : ℝ) (V : ℂ) :
    2 * ‖V‖ ≤ upperBand ε₁ ε₂ V - lowerBand ε₁ ε₂ V := by
  sorry

/-- **Gap at the Bragg plane.** The splitting equals `2|V|` exactly at the Bragg condition
`ε₁ = ε₂`. -/
theorem upperBand_sub_lowerBand_eq_iff (ε₁ ε₂ : ℝ) (V : ℂ) :
    upperBand ε₁ ε₂ V - lowerBand ε₁ ε₂ V = 2 * ‖V‖ ↔ ε₁ = ε₂ := by
  sorry

end Coelestis.SolidElectronic
