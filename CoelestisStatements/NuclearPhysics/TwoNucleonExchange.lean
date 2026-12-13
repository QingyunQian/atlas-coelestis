import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.NormNum

/-!
# NP-12 · Generalized Pauli principle for two nucleons

In the isospin model, proton and neutron are two states of one fermion. At fixed orbital angular
momentum `L`, spin `S` and isospin `T`, simultaneous exchange acts on the tensor product of the
three channel spaces. We take the orbital, spin and isospin exchange eigenvalues on those
spaces, `(-1)^L`, `(-1)^(S+1)` and `(-1)^(T+1)`, as hypotheses. Applying the tensor product of
the linear exchange maps multiplies the signs on pure tensors, and linearity extends this to
every state in the channel. For a nonzero state this gives fermionic antisymmetry exactly when
`L + S + T` is odd.

For the deuteron, take its `J = 1` and positive parity as inputs. The two spin-½ and two
isospin-½ couplings allow `S,T ∈ {0,1}`. The orbital parity law gives even `L`, and coupling `L`
and `S` to `J = 1` imposes the triangle inequalities. These constraints and antisymmetry allow
exactly `(L,S,T) = (0,1,0)` and `(2,1,0)`, the ³S₁ and ³D₁ channels. This calculation gives
channel labels. The representation-theoretic derivation of the input signs, deuteron binding,
and the amplitudes of the two channels are outside its scope.
-/

namespace Coelestis.NuclearPhysics

open scoped TensorProduct

variable {O Spin Iso : Type*}
  [AddCommGroup O] [Module ℂ O] [AddCommGroup Spin] [Module ℂ Spin]
  [AddCommGroup Iso] [Module ℂ Iso]

/-- Simultaneous exchange of the orbital, spin and isospin factors. -/
noncomputable def twoNucleonExchange (orbital : O →ₗ[ℂ] O) (spin : Spin →ₗ[ℂ] Spin)
    (isospin : Iso →ₗ[ℂ] Iso) : O ⊗[ℂ] (Spin ⊗[ℂ] Iso) →ₗ[ℂ] O ⊗[ℂ] (Spin ⊗[ℂ] Iso) :=
  TensorProduct.map orbital (TensorProduct.map spin isospin)

/-- The three exchange eigenvalues combine to give `(-1)^(L+S+T)` on the whole channel. -/
theorem twoNucleonExchange_eq_sign {L S T : ℕ}
    {orbital : O →ₗ[ℂ] O} {spin : Spin →ₗ[ℂ] Spin} {isospin : Iso →ₗ[ℂ] Iso}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    (hSpin : ∀ x, spin x = ((-1 : ℂ) ^ (S + 1)) • x)
    (hIsospin : ∀ x, isospin x = ((-1 : ℂ) ^ (T + 1)) • x)
    (ψ : O ⊗[ℂ] (Spin ⊗[ℂ] Iso)) :
    twoNucleonExchange orbital spin isospin ψ = ((-1 : ℂ) ^ (L + S + T)) • ψ := by
  sorry

/-- A nonzero state in a fixed channel is antisymmetric under exchange iff `L+S+T` is odd. -/
theorem twoNucleonExchange_antisymmetric_iff {L S T : ℕ}
    {orbital : O →ₗ[ℂ] O} {spin : Spin →ₗ[ℂ] Spin} {isospin : Iso →ₗ[ℂ] Iso}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    (hSpin : ∀ x, spin x = ((-1 : ℂ) ^ (S + 1)) • x)
    (hIsospin : ∀ x, isospin x = ((-1 : ℂ) ^ (T + 1)) • x)
    {ψ : O ⊗[ℂ] (Spin ⊗[ℂ] Iso)} (hψ : ψ ≠ 0) :
    twoNucleonExchange orbital spin isospin ψ = -ψ ↔ Odd (L + S + T) := by
  sorry

/-- Allowed deuteron channels from the spin and isospin ranges, positive parity, the `J = 1`
triangle inequalities, and the Pauli selection rule. -/
theorem deuteron_channels_iff (L S T : ℕ) :
    (S ≤ 1 ∧ T ≤ 1 ∧ Even L ∧ L ≤ S + 1 ∧ S ≤ L + 1 ∧ 1 ≤ L + S ∧ Odd (L + S + T)) ↔
      S = 1 ∧ T = 0 ∧ (L = 0 ∨ L = 2) := by
  sorry

end Coelestis.NuclearPhysics
