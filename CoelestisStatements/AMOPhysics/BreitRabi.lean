import Stoodfast.Fields.Quantum.Spectra
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# AM-08 · Breit–Rabi formula for hyperfine levels in a magnetic field (J = 1/2) (statement)

**Theory.** An atom with electronic angular momentum `J = 1/2` and nuclear spin `I` in a static
field `B` along `z` has the Hamiltonian
`H = A I·J + g_J μ_B B J_z + g_I μ_N B I_z`. The nuclear coefficient `g_I` is signed
according to this displayed plus-sign convention; other conventions may absorb a minus sign.
It conserves `m = m_I + m_J`. For `|m| < I + 1/2` the `m` sector is spanned by
`|m_I = m − 1/2, m_J = +1/2⟩` (index `0`) and `|m_I = m + 1/2, m_J = −1/2⟩` (index `1`). With
`I·J = I_z J_z + (I₊J₋ + I₋J₊)/2` and the standard ladder elements
`⟨j, m_j + 1| j₊ |j, m_j⟩ = √(j(j + 1) − m_j(m_j + 1))`, the 2×2 block `breitRabiBlock` has
diagonal entries `A m_I m_J + g_J μ_B B m_J + g_I μ_N B m_I` and off-diagonal entry
`(A/2) √(I(I + 1) − (m − 1/2)(m + 1/2)) · √(½·(3/2) − (−½)(½))`. Its eigenvalues are given by the
Breit–Rabi formula
`E_± = −ΔE/(2(2I + 1)) + g_I μ_N B m ± (ΔE/2) √(1 + 4 m x/(2I + 1) + x²)`,
`ΔE = A(I + 1/2)`, `x = (g_J μ_B − g_I μ_N) B / ΔE`.
The stretched states `|m| = I + 1/2` (`m_I = σ I`, `m_J = σ/2`, `σ = ±1`) form 1×1 blocks. Their
energy is the linear function `−ΔE/(2(2I + 1)) + g_I μ_N B m + (ΔE/2)(1 + σ x)`, which is one of
the two branches of the formula.

**Setting.** Finite-dimensional. Everything is stated on the explicit real 2×2 block and on the
explicit 1×1 stretched energies. The derivation of these blocks from tensor-product spin operators
on `ℂ^{2I+1} ⊗ ℂ²` is described above in words only. `A`, `g_J`, `μ_B`, `g_I`, `μ_N` and `B` are
arbitrary reals. The nuclear spin `I` and the quantum number `m` are reals. Assumptions, all
explicit hypotheses:
* `hA : A ≠ 0`, so that `ΔE ≠ 0` and `x` is defined;
* `hm : |m| < I + 1/2` for the 2×2 sector. This also gives `2I + 1 > 0`;
* `hI : 0 ≤ I` and `hσ : σ = 1 ∨ σ = -1` for the stretched states.
The quantization conditions `2I ∈ ℕ` and `m + I + 1/2 ∈ ℤ` are not needed by the algebra and
are not assumed. Because the eigenvalues are stated as a pair `s = ±1`, the sign of `A` is
irrelevant.

The spectrum of the block is stated three ways: the characteristic polynomial factors as
`(E − E₊)(E − E₋)`, each `E_±` has a nonzero eigenvector, and every eigenvalue is `E₊` or `E₋`.

**Agreement with Stoodfast.** `Stoodfast.Fields.Quantum.breitRabi` (vendored in
`vendor/stoodfast-lean`) defines the Breit–Rabi energy without deriving it, with `hν` for `ΔE`
and nuclear g-factor measured in Bohr magnetons. `breitRabiEnergy_eq_stoodfast` shows that our
`E₊` equals it when `A(I + 1/2) = hν` and `μ_N = μ_B`.

**Not covered here.** `J > 1/2`; the electric-quadrupole and higher hyperfine terms; the
tensor-product derivation of the blocks; the labelling of branches by `F = I ± 1/2` at weak
field; and the quantization of `I` and `m`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/BreitRabi.lean` under the same names.

Catalogue id: AM-08.
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- The raising-operator matrix element `⟨j, m_j + 1| j₊ |j, m_j⟩ = √(j(j + 1) − m_j(m_j + 1))`.
It also equals the lowering element `⟨j, m_j| j₋ |j, m_j + 1⟩`. -/
noncomputable def ladderUp (j mj : ℝ) : ℝ := Real.sqrt (j * (j + 1) - mj * (mj + 1))

/-- The hyperfine–Zeeman Hamiltonian `A I·J + g_J μ_B B J_z + g_I μ_N B I_z` for `J = 1/2`,
restricted to the `m = m_I + m_J` sector. Index `0` is `|m_I = m − 1/2, m_J = +1/2⟩` and index `1`
is `|m_I = m + 1/2, m_J = −1/2⟩`. The off-diagonal entry is
`(A/2) ⟨m − 1/2| I₋ |m + 1/2⟩ ⟨+1/2| J₊ |−1/2⟩`. -/
noncomputable def breitRabiBlock (A I gJ μB gI μN B m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A * (m - 1 / 2) * (1 / 2) + gJ * μB * B * (1 / 2) + gI * μN * B * (m - 1 / 2),
      A / 2 * (ladderUp I (m - 1 / 2) * ladderUp (1 / 2) (-1 / 2));
    A / 2 * (ladderUp I (m - 1 / 2) * ladderUp (1 / 2) (-1 / 2)),
      A * (m + 1 / 2) * (-1 / 2) + gJ * μB * B * (-1 / 2) + gI * μN * B * (m + 1 / 2)]

/-- The zero-field hyperfine splitting `ΔE = A(I + 1/2)` for `J = 1/2`. -/
noncomputable def hfsSplitting (A I : ℝ) : ℝ := A * (I + 1 / 2)

/-- The Breit–Rabi field parameter `x = (g_J μ_B − g_I μ_N) B / ΔE`. -/
noncomputable def breitRabiX (A I gJ μB gI μN B : ℝ) : ℝ :=
  (gJ * μB - gI * μN) * B / hfsSplitting A I

/-- The Breit–Rabi energy
`−ΔE/(2(2I + 1)) + g_I μ_N B m + s (ΔE/2) √(1 + 4 m x/(2I + 1) + x²)`.
Sign `s = 1` gives `E₊` and `s = −1` gives `E₋`. -/
noncomputable def breitRabiEnergy (A I gJ μB gI μN B m s : ℝ) : ℝ :=
  -hfsSplitting A I / (2 * (2 * I + 1)) + gI * μN * B * m +
    s * (hfsSplitting A I / 2) *
      Real.sqrt (1 + 4 * m * breitRabiX A I gJ μB gI μN B / (2 * I + 1) +
        breitRabiX A I gJ μB gI μN B ^ 2)

/-- The energy of the stretched state `|m_I = σ I, m_J = σ/2⟩` (`σ = ±1`, `m = σ(I + 1/2)`), the
diagonal entry `A m_I m_J + g_J μ_B B m_J + g_I μ_N B m_I` of its 1×1 block. -/
noncomputable def stretchedEnergy (A I gJ μB gI μN B σ : ℝ) : ℝ :=
  A * (σ * I) * (σ / 2) + gJ * μB * B * (σ / 2) + gI * μN * B * (σ * I)

/-- **Characteristic polynomial.** In a two-state sector `|m| < I + 1/2`, the characteristic
polynomial of the block evaluated at `E` factors as `(E − E₊)(E − E₋)` with the Breit–Rabi
energies `E_±`. -/
theorem breitRabiBlock_charpoly_eval (A I gJ μB gI μN B m E : ℝ) (hA : A ≠ 0)
    (hm : |m| < I + 1 / 2) :
    (breitRabiBlock A I gJ μB gI μN B m).charpoly.eval E =
      (E - breitRabiEnergy A I gJ μB gI μN B m 1) *
        (E - breitRabiEnergy A I gJ μB gI μN B m (-1)) := by
  sorry

/-- **Breit–Rabi eigenstates.** In a two-state sector `|m| < I + 1/2`, each Breit–Rabi energy
`E_s` (`s = ±1`) is an eigenvalue of the block: it has a nonzero eigenvector. -/
theorem breitRabiBlock_hasEigenvector (A I gJ μB gI μN B m s : ℝ) (hA : A ≠ 0)
    (hm : |m| < I + 1 / 2) (hs : s = 1 ∨ s = -1) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      breitRabiBlock A I gJ μB gI μN B m *ᵥ v = breitRabiEnergy A I gJ μB gI μN B m s • v := by
  sorry

/-- **Completeness of the Breit–Rabi spectrum.** In a two-state sector `|m| < I + 1/2`, every
eigenvalue of the block is `E₊` or `E₋`. -/
theorem breitRabiBlock_eigenvalue_eq (A I gJ μB gI μN B m E : ℝ) (hA : A ≠ 0)
    (hm : |m| < I + 1 / 2) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (hEig : breitRabiBlock A I gJ μB gI μN B m *ᵥ v = E • v) :
    E = breitRabiEnergy A I gJ μB gI μN B m 1 ∨ E = breitRabiEnergy A I gJ μB gI μN B m (-1) := by
  sorry

/-- **Stretched states, linear form.** For `σ = ±1` the stretched state
`|m_I = σ I, m_J = σ/2⟩` (`m = σ(I + 1/2)`) has energy
`−ΔE/(2(2I + 1)) + g_I μ_N B m + (ΔE/2)(1 + σ x)`, linear in `B`. -/
theorem stretchedEnergy_eq (A I gJ μB gI μN B σ : ℝ) (hA : A ≠ 0) (hI : 0 ≤ I)
    (hσ : σ = 1 ∨ σ = -1) :
    stretchedEnergy A I gJ μB gI μN B σ =
      -hfsSplitting A I / (2 * (2 * I + 1)) + gI * μN * B * (σ * (I + 1 / 2)) +
        hfsSplitting A I / 2 * (1 + σ * breitRabiX A I gJ μB gI μN B) := by
  sorry

/-- **Stretched states lie on a Breit–Rabi branch.** For `σ = ±1` the stretched-state energy
equals `E₊` or `E₋` of the Breit–Rabi formula at `m = σ(I + 1/2)`. The branch is `E₊` when
`1 + σ x ≥ 0` and `E₋` otherwise. -/
theorem stretchedEnergy_eq_breitRabi (A I gJ μB gI μN B σ : ℝ) (hA : A ≠ 0) (hI : 0 ≤ I)
    (hσ : σ = 1 ∨ σ = -1) :
    stretchedEnergy A I gJ μB gI μN B σ = breitRabiEnergy A I gJ μB gI μN B (σ * (I + 1 / 2)) 1 ∨
      stretchedEnergy A I gJ μB gI μN B σ =
        breitRabiEnergy A I gJ μB gI μN B (σ * (I + 1 / 2)) (-1) := by
  sorry

/-- **Agreement with Stoodfast's Breit–Rabi energy.** When `ΔE = A(I + 1/2) = hν` and the
nuclear g-factor is measured in Bohr magnetons (`μ_N = μ_B`), the derived plus-sign branch `E₊`
equals `Stoodfast.Fields.Quantum.breitRabi h ν I g_J g_I μ_B m B`. -/
theorem breitRabiEnergy_eq_stoodfast (A I gJ μB gI B m h ν : ℝ)
    (hΔ : hfsSplitting A I = h * ν) :
    breitRabiEnergy A I gJ μB gI μB B m 1 =
      Stoodfast.Fields.Quantum.breitRabi h ν I gJ gI μB m B := by
  sorry

end Coelestis.AMOPhysics
