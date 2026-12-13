import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# CR-03 · Löwdin partitioning (statement)

**Theory.** Split a finite basis into a model space `P` and its complement `Q`, and write the
Hamiltonian matrix in blocks
`H = [[H_PP, H_PQ], [H_QP, H_QQ]]`.
For an energy `E` that is not an eigenvalue of `H_QQ` the **effective Hamiltonian**
`H_eff(E) = H_PP + H_PQ (E − H_QQ)⁻¹ H_QP` acts on the model space only, and it reproduces the exact
eigenvalue problem (Löwdin, *J. Chem. Phys.* **19**, 1396 (1951); the same folding underlies
Feshbach projection and Brillouin–Wigner perturbation theory, CR-06):

1. `H v = E v` with `v = (x, y)` holds iff `H_eff(E) x = E x` and `y = (E − H_QQ)⁻¹ H_QP x`; the
   eigenvector `v` is nonzero iff its model-space part `x` is. Hence `E` is an eigenvalue of `H` iff it
   is an eigenvalue of `H_eff(E)` (the energy enters on both sides: a self-consistent condition).
2. `det(E − H) = det(E − H_QQ) · det(E − H_eff(E))` (Schur complement), so `E` lies in the spectrum
   of `H` iff it lies in the spectrum of `H_eff(E)`.
3. For Hermitian `H` and real `E`, `H_eff(E)` is Hermitian.
4. Energy dependence: `H_eff(E) − H_eff(E') = (E' − E) H_PQ (E − H_QQ)⁻¹ (E' − H_QQ)⁻¹ H_QP`, so
   (entrywise) `d H_eff / dE = −H_PQ (E − H_QQ)⁻² H_QP`, and for Hermitian `H` and real `E` the
   matrix `H_PQ (E − H_QQ)⁻² H_QP` is positive semidefinite. Thus the derivative is negative
   semidefinite at real energies outside the spectrum of `H_QQ`; this statement does not assert
   monotonicity across a pole.

**Setting.** Matrices over `ℂ` indexed by arbitrary finite types `P` (model space) and `Q`
(complement). The Hamiltonian on `P ⊕ Q` is Mathlib's block matrix `Matrix.fromBlocks A B C D` with
`A = H_PP`, `B = H_PQ`, `C = H_QP`, `D = H_QQ` (every matrix on `P ⊕ Q` has this form,
`Matrix.fromBlocks_toBlocks`). `E − H_QQ` is written `E • 1 - D`; the hypothesis
`(E • 1 - D).det ≠ 0` says that `E` is not an eigenvalue of `H_QQ`. `(E • 1 - D)⁻¹` is Mathlib's
matrix inverse (`Matrix.inv`), which is the true inverse under that hypothesis. A vector on `P ⊕ Q`
is `Sum.elim x y` with `x : P → ℂ`, `y : Q → ℂ`. Items 1, 2 and the energy-dependence identities hold
for any complex matrix `H` and complex `E`; Hermiticity is assumed only where it is needed (3, 4b).

**Not covered here.** Löwdin's iterative / perturbative expansion of `(E − H_QQ)⁻¹` (the
Brillouin–Wigner and Rayleigh–Schrödinger series, CR-06, CR-04), the energy-independent
(similarity-transformed) effective Hamiltonians, infinite-dimensional (operator) partitioning, the
counting of solutions of the self-consistent equation `E ∈ spec H_eff(E)` between poles, and
monotonicity of the eigenvalues of `H_eff(E)` in `E` (only the derivative of its matrix entries and
the sign of that derivative matrix are stated).

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Correlation/LowdinPartitioning.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.Correlation

open Matrix
open scoped ComplexOrder

/-- Löwdin's **effective (partitioned) Hamiltonian** on the model space `P`,
`H_eff(E) = H_PP + H_PQ (E − H_QQ)⁻¹ H_QP`, for the block Hamiltonian `fromBlocks A B C D`
(`A = H_PP`, `B = H_PQ`, `C = H_QP`, `D = H_QQ`). -/
noncomputable def effHam {P Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ) (E : ℂ) :
    Matrix P P ℂ :=
  A + B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C

/-! ### 1. Eigenvector correspondence -/

/-- **CR-03.1 (eigenvector correspondence).** If `E` is not an eigenvalue of `H_QQ`, then
`H (x, y) = E (x, y)` iff `H_eff(E) x = E x` and `y = (E − H_QQ)⁻¹ H_QP x`. -/
theorem lowdin_eigenvector_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) (x : P → ℂ) (y : Q → ℂ) :
    fromBlocks A B C D *ᵥ Sum.elim x y = E • Sum.elim x y ↔
      effHam A B C D E *ᵥ x = E • x ∧ y = (E • (1 : Matrix Q Q ℂ) - D)⁻¹ *ᵥ (C *ᵥ x) := by
  sorry

/-- **CR-03.2 (nonzero eigenvectors).** When the complement part is recovered from the model part,
`y = (E − H_QQ)⁻¹ H_QP x`, the full vector `(x, y)` is nonzero iff `x` is nonzero. -/
theorem lowdin_ne_zero_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ) (E : ℂ) (x : P → ℂ) (y : Q → ℂ)
    (hy : y = (E • (1 : Matrix Q Q ℂ) - D)⁻¹ *ᵥ (C *ᵥ x)) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 := by
  sorry

/-- **CR-03.3 (eigenvalues).** If `E` is not an eigenvalue of `H_QQ`, then `E` is an eigenvalue of
`H` (with a nonzero eigenvector) iff `E` is an eigenvalue of `H_eff(E)`. -/
theorem lowdin_eigenvalue_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    (∃ v : P ⊕ Q → ℂ, v ≠ 0 ∧ fromBlocks A B C D *ᵥ v = E • v) ↔
      ∃ x : P → ℂ, x ≠ 0 ∧ effHam A B C D E *ᵥ x = E • x := by
  sorry

/-! ### 2. Determinant (Schur complement) form -/

/-- **CR-03.4 (secular determinant factorizes).** If `E` is not an eigenvalue of `H_QQ`,
`det(E − H) = det(E − H_QQ) · det(E − H_eff(E))`. -/
theorem lowdin_det {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    (E • (1 : Matrix (P ⊕ Q) (P ⊕ Q) ℂ) - fromBlocks A B C D).det =
      (E • (1 : Matrix Q Q ℂ) - D).det * (E • (1 : Matrix P P ℂ) - effHam A B C D E).det := by
  sorry

/-- **CR-03.5 (spectrum).** If `E` is not an eigenvalue of `H_QQ`, then `E` is in the spectrum of
`H` iff it is in the spectrum of `H_eff(E)`. -/
theorem lowdin_spectrum_iff {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    E ∈ spectrum ℂ (fromBlocks A B C D) ↔ E ∈ spectrum ℂ (effHam A B C D E) := by
  sorry

/-! ### 3. Hermiticity -/

/-- **CR-03.6 (Hermiticity).** For a Hermitian Hamiltonian and a real energy `E`, the effective
Hamiltonian `H_eff(E)` is Hermitian. (No condition on `E` is needed: when `E` is an eigenvalue of
`H_QQ`, Mathlib's inverse is `0` and `H_eff(E) = H_PP`.) -/
theorem effHam_isHermitian {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (hH : (fromBlocks A B C D).IsHermitian) (E : ℝ) :
    (effHam A B C D (E : ℂ)).IsHermitian := by
  sorry

/-! ### 4. Energy dependence -/

/-- **CR-03.7 (energy dependence, resolvent identity).** For `E`, `E'` not eigenvalues of `H_QQ`,
`H_eff(E) − H_eff(E') = (E' − E) H_PQ (E − H_QQ)⁻¹ (E' − H_QQ)⁻¹ H_QP`. -/
theorem effHam_sub {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E E' : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0)
    (hE' : (E' • (1 : Matrix Q Q ℂ) - D).det ≠ 0) :
    effHam A B C D E - effHam A B C D E' =
      (E' - E) • (B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E' • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) := by
  sorry

/-- **CR-03.8 (energy derivative).** If `E` is not an eigenvalue of `H_QQ`, every matrix entry of
`H_eff` is complex-differentiable at `E`, with
`d H_eff / dE = −H_PQ (E − H_QQ)⁻¹ (E − H_QQ)⁻¹ H_QP`. -/
theorem effHam_hasDerivAt {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (E : ℂ) (hE : (E • (1 : Matrix Q Q ℂ) - D).det ≠ 0) (i j : P) :
    HasDerivAt (fun E' => effHam A B C D E' i j)
      (-(B * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * (E • (1 : Matrix Q Q ℂ) - D)⁻¹ * C) i j) E := by
  sorry

/-- **CR-03.9 (the energy derivative is negative semidefinite away from poles).** For a Hermitian Hamiltonian
and real `E`, `H_PQ (E − H_QQ)⁻¹ (E − H_QQ)⁻¹ H_QP` is positive semidefinite, so the derivative
`d H_eff / dE` of CR-03.8 is negative semidefinite. -/
theorem effHam_coupling_posSemidef {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (A : Matrix P P ℂ) (B : Matrix P Q ℂ) (C : Matrix Q P ℂ) (D : Matrix Q Q ℂ)
    (hH : (fromBlocks A B C D).IsHermitian) (E : ℝ) :
    (B * ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ * ((E : ℂ) • (1 : Matrix Q Q ℂ) - D)⁻¹ *
      C).PosSemidef := by
  sorry

end Coelestis.Correlation
