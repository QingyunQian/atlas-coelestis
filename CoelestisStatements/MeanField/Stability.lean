import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MF-07 · Hartree–Fock stability conditions (statement)

**Theory.** A Hartree–Fock solution is a stationary point of the energy on the manifold of Slater
determinants (MF-02). By Thouless' theorem (MF-06) nearby determinants are reached by orbital
rotations `exp(Σ κ_ai a_a† a_i − h.c.)` with one parameter per occupied–virtual pair `(i, a)`. At a
stationary point the energy to second order is
`E(κ) = E₀ + ½ [κ; κ*]† [[A, B], [B*, A*]] [κ; κ*] + O(κ³)`, so the solution is a local
minimum to second order exactly when the stability matrix `M = [[A, B], [B, A]]` (real case) is
positive semidefinite (Thouless 1960; Čížek and Paldus 1967).

**Conventions.** Spin-orbital indices `i, j` occupied, `a, b` virtual, real orbitals. The
matrices are `A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`, with
antisymmetrized two-electron integrals; for real orbitals both are real symmetric. This file takes
`A`, `B` as given real symmetric matrices over an index type `ι` (the `n_occ · n_virt` pairs); the
formula above is the identification with Hartree–Fock and is **not** formalized.

**What is formalized** (block-matrix linear algebra only):

* `stabilityMatrix A B = [[A, B], [B, A]]` (`Matrix.fromBlocks`), the change of basis
  `U = (1/√2)[[1, 1], [1, −1]]`, `Uᵀ U = 1` and `Uᵀ M U = diag(A + B, A − B)`.
* `secondOrderEnergy A B x y = ½ [x; y]ᵀ M [x; y]` and the identity
  `½ [x; y]ᵀ M [x; y] = ¼ (x+y)ᵀ(A+B)(x+y) + ¼ (x−y)ᵀ(A−B)(x−y)`.
* `M ⪰ 0 ↔ A + B ⪰ 0 ∧ A − B ⪰ 0` (`Matrix.PosSemidef`), and the same for `Matrix.PosDef`.
* Real rotations, `x = y = κ`: the second-order energy is `κᵀ(A + B)κ`, so stability against
  real rotations is `A + B ⪰ 0`.
* Complex rotations `κ = u + i v`: the standard expansion (not formalized) gives
  `uᵀ(A+B)u + vᵀ(A−B)v`, which is `secondOrderEnergy A B (u + v) (u − v)`. Over all real `(x, y)`
  the form is therefore the complex-rotation Hessian in rotated real coordinates, and `M ⪰ 0`
  is stability against real and imaginary rotations; `A − B ⪰ 0` is the extra condition that
  detects real → complex instabilities.
* Singlet and triplet channels. For a closed-shell RHF reference with spin-adapted rotations, the
  spin-orbital `A`, `B` split into separate singlet `(A_S, B_S)` and triplet `(A_T, B_T)` blocks,
  and a real rotation splits into a singlet part `κS` and a triplet part `κT`. Taking this
  splitting as given (it is not derived here), real stability is `A_S + B_S ⪰ 0`
  (RHF → RHF, real, singlet instability) together with `A_T + B_T ⪰ 0` (RHF → UHF, real, triplet
  instability). The complex criteria `A_S − B_S ⪰ 0` and `A_T − B_T ⪰ 0` follow from
  `stabilityMatrix_posSemidef_iff` applied to each channel.

**Assumptions.** `A` and `B` are symmetric (`Matrix.IsHermitian` over `ℝ`), stated as explicit
hypotheses where they are used. The algebraic identities hold without them.

**Not covered.** The derivation of `A` and `B` from the Hartree–Fock energy functional and the
two-electron integrals, the spin adaptation itself, the identification of the rotation
parametrization with the determinant manifold, higher-order terms of `E(κ)`, and the convergence
of SCF iterations or following of unstable directions to a lower solution.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MeanField/Stability.lean` under the same names.
-/

namespace Coelestis.MeanField

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The Hartree–Fock stability matrix `M = [[A, B], [B, A]]` on `ℝ^ι ⊕ ℝ^ι`. -/
def stabilityMatrix (A B : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A B B A

/-- The orthogonal change of basis `U = (1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def stabilityRotation [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (1 / Real.sqrt 2) • Matrix.fromBlocks 1 1 1 (-1)

/-- The second-order energy change `½ [x; y]ᵀ M [x; y]` along the rotation parameters `(x, y)`. -/
noncomputable def secondOrderEnergy (A B : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  (1 / 2) * (Sum.elim x y ⬝ᵥ (stabilityMatrix A B *ᵥ Sum.elim x y))

/-- **MF-07.1 (orthogonality).** The change of basis `U` is orthogonal: `Uᵀ U = 1`. -/
theorem stabilityRotation_orthogonal [DecidableEq ι] :
    (stabilityRotation (ι := ι))ᵀ * stabilityRotation = 1 := by
  sorry

/-- **MF-07.1 (block diagonalization).** `Uᵀ M U = diag(A + B, A − B)`. -/
theorem stabilityMatrix_blockDiagonal [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    (stabilityRotation (ι := ι))ᵀ * stabilityMatrix A B * stabilityRotation =
      Matrix.fromBlocks (A + B) 0 0 (A - B) := by
  sorry

/-- **MF-07.1 (quadratic-form identity).**
`½ [x; y]ᵀ M [x; y] = ¼ (x+y)ᵀ(A+B)(x+y) + ¼ (x−y)ᵀ(A−B)(x−y)`. -/
theorem secondOrderEnergy_eq (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    secondOrderEnergy A B x y =
      (1 / 4) * ((x + y) ⬝ᵥ ((A + B) *ᵥ (x + y))) +
        (1 / 4) * ((x - y) ⬝ᵥ ((A - B) *ᵥ (x - y))) := by
  sorry

/-- **MF-07.3 (real rotations).** Along a real rotation `x = y = κ` the second-order energy is
`κᵀ (A + B) κ`, i.e. `½ [κ; κ]ᵀ M [κ; κ] = κᵀ (A + B) κ`. -/
theorem secondOrderEnergy_real (A B : Matrix ι ι ℝ) (κ : ι → ℝ) :
    secondOrderEnergy A B κ κ = κ ⬝ᵥ ((A + B) *ᵥ κ) := by
  sorry

/-- **Complex rotations in real coordinates.** At `(x, y) = (u + v, u − v)` the second-order
energy is `uᵀ(A+B)u + vᵀ(A−B)v`, the value for the complex rotation `κ = u + i v`. -/
theorem secondOrderEnergy_complex (A B : Matrix ι ι ℝ) (u v : ι → ℝ) :
    secondOrderEnergy A B (u + v) (u - v) =
      u ⬝ᵥ ((A + B) *ᵥ u) + v ⬝ᵥ ((A - B) *ᵥ v) := by
  sorry

/-- **MF-07.2 (stability criterion).** For symmetric `A`, `B`, the stability matrix is positive
semidefinite iff `A + B` and `A − B` both are. -/
theorem stabilityMatrix_posSemidef_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (stabilityMatrix A B).PosSemidef ↔ (A + B).PosSemidef ∧ (A - B).PosSemidef := by
  sorry

/-- **MF-07.2 (strict version).** For symmetric `A`, `B`, the stability matrix is positive
definite iff `A + B` and `A − B` both are. -/
theorem stabilityMatrix_posDef_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (stabilityMatrix A B).PosDef ↔ (A + B).PosDef ∧ (A - B).PosDef := by
  sorry

/-- **MF-07.3 (real stability).** For symmetric `A`, `B`, the second-order energy is nonnegative
along every real rotation iff `A + B ⪰ 0`. -/
theorem real_stability_iff (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ κ : ι → ℝ, 0 ≤ secondOrderEnergy A B κ κ) ↔ (A + B).PosSemidef := by
  sorry

/-- **MF-07.4 (singlet and triplet channels).** For symmetric singlet blocks `A_S`, `B_S` and
triplet blocks `A_T`, `B_T`, the second-order energy of the real rotations of an RHF reference,
split into independent singlet `κS` and triplet `κT` parts, is nonnegative iff `A_S + B_S ⪰ 0`
(real RHF → real RHF) and `A_T + B_T ⪰ 0` (real RHF → real UHF, triplet). -/
theorem singlet_triplet_real_stability_iff (AS BS AT BT : Matrix ι ι ℝ)
    (hAS : AS.IsHermitian) (hBS : BS.IsHermitian) (hAT : AT.IsHermitian) (hBT : BT.IsHermitian) :
    (∀ κS κT : ι → ℝ, 0 ≤ secondOrderEnergy AS BS κS κS + secondOrderEnergy AT BT κT κT) ↔
      (AS + BS).PosSemidef ∧ (AT + BT).PosSemidef := by
  sorry

end Coelestis.MeanField
