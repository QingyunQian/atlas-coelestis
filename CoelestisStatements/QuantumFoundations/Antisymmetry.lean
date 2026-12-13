import QM.ManyBody.Symmetrizer
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# QM-13 · Identical-fermion antisymmetry in a finite orbital basis

For `M` orthonormal spin orbitals, `N`-particle tensor coordinates are complex
amplitudes on tuples `Fin N → Fin M`. The normalized signed permutation sum is
`QM.ManyBody.anti`. The pool of states has dimension `M.choose N` after projection,
and a product with repeated orbitals projects to zero. All natural numbers `M, N`
are allowed, including the empty tuple at `N = 0`. These claims concern the
finite-basis consequence of requiring fermionic exchange symmetry.
-/

namespace Coelestis.QuantumFoundations

open QM.ManyBody
open scoped BigOperators

/-- A product of one-particle orbitals vanishes under antisymmetrization if two slots
contain the same orbital. -/
theorem antisymmetrize_product_eq_zero {M N : ℕ} (φ : Fin N → Fin M → ℂ)
    {i j : Fin N} (hij : i ≠ j) (hφ : φ i = φ j) :
    anti (fun x : Fin N → Fin M => ∏ k, φ k (x k)) = 0 := by
  sorry

/-- The antisymmetric sector of `N` particles in `M` spin orbitals has dimension
`M.choose N`, including the vacuum and the zero sector for overfilling. -/
theorem finrank_antisymmetrizer_range (M N : ℕ) :
    Module.finrank ℂ (LinearMap.range
      (anti : ((Fin N → Fin M) → ℂ) →ₗ[ℂ] ((Fin N → Fin M) → ℂ))) = M.choose N := by
  sorry

end Coelestis.QuantumFoundations
