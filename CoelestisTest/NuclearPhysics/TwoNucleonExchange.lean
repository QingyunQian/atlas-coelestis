import Coelestis.NuclearPhysics.TwoNucleonExchange
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for NP-12 · Generalized Pauli principle for two nucleons

One-dimensional complex factors provide nonzero witnesses for restricted channel spaces.
An independent pure-tensor calculation tests the exchange maps for two choices of isospin.
The deuteron checks include both allowed channels and a Pauli-allowed channel of the wrong parity.
-/

namespace Coelestis.NuclearPhysics.Test

open scoped TensorProduct

private noncomputable def state : ℂ ⊗[ℂ] (ℂ ⊗[ℂ] ℂ) := (1 : ℂ) ⊗ₜ ((1 : ℂ) ⊗ₜ (1 : ℂ))

private theorem state_ne_zero : state ≠ 0 := by
  intro hZero
  have h : (1 : ℂ) = 0 := by
    simpa [state] using congrArg (fun x => TensorProduct.lid ℂ ℂ
      (TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ) x)) hZero
  exact one_ne_zero h

private noncomputable def identity : ℂ →ₗ[ℂ] ℂ := LinearMap.id

/-- `L=0, S=1, T=0`: symmetric orbital and spin factors and antisymmetric isospin. -/
example : twoNucleonExchange identity identity (-identity) state = -state := by
  simp [twoNucleonExchange, identity, state, TensorProduct.tmul_neg]

/-- `L=0, S=1, T=1`: changing the isospin sign changes total exchange to `+1`. -/
example : twoNucleonExchange identity identity identity state = state := by
  simp [twoNucleonExchange, identity, TensorProduct.map_id]

/-- The hypotheses have a nonzero witness, and the exchange test recovers the odd sum. -/
example : Odd (0 + 1 + 0 : ℕ) := by
  apply (twoNucleonExchange_antisymmetric_iff (L := 0) (S := 1) (T := 0)
    (orbital := identity) (spin := identity) (isospin := -identity)
    (by intro x; norm_num [identity]) (by intro x; norm_num [identity])
    (by intro x; norm_num [identity]) state_ne_zero).mp
  simp [twoNucleonExchange, identity, state, TensorProduct.tmul_neg]

/-- The ³S₁ and ³D₁ channels satisfy all deuteron inputs. -/
example : ∀ L ∈ ({0, 2} : Set ℕ),
    1 ≤ 1 ∧ 0 ≤ 1 ∧ Even L ∧ L ≤ 1 + 1 ∧ 1 ≤ L + 1 ∧ 1 ≤ L + 1 ∧ Odd (L + 1 + 0) := by
  intro L hL
  apply (deuteron_channels_iff L 1 0).mpr
  simpa using hL

/-- The ¹P₁ channel with `T=0` has odd `L+S+T` and the wrong orbital parity. -/
example : Odd (1 + 0 + 0 : ℕ) ∧ ¬ Even (1 : ℕ) := by decide

end Coelestis.NuclearPhysics.Test
