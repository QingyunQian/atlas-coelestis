import Mathlib.Analysis.Matrix.Spectrum

/-!
# VR-07 · Teller–Redlich product rule (statement)

**Theory.** This is a restricted mass-weighted matrix identity related to the Teller–Redlich
rule. For a positive mass matrix and a symmetric, nonsingular force-constant matrix `K`, the
eigenvalues of `M^{-1/2} K M^{-1/2}` have product `det K / det M`. At a stable harmonic
equilibrium they are squared mode frequencies. For two mass choices with the same `K`,
their product ratio is
`Π_k ω'_k² / Π_k ω_k² = Π_i m_i / m'_i`.

**Setting.** `n` Cartesian (or other mass-diagonal) coordinates, indexed by `Fin n`.
* Masses `m i`, with the explicit hypothesis `0 < m i` for every `i`; the mass matrix is
  `M = diagonal m`, so `det M = Π_i m i`.
* A real symmetric force-constant matrix `K` (`hK : K.IsHermitian`; over `ℝ` this is
  symmetry), the same for both isotopologues.
* `massWeightedHessian m K = Dᴴ K D` with `D = diagonal (1 / √m_i)`, which is `M^{-1/2} K M^{-1/2}`.
* `sqFrequencies m K hK` are the real eigenvalues of that symmetric matrix, taken from Mathlib's
  `Matrix.IsHermitian.eigenvalues`. Interpreting them as real squared frequencies requires
  additional stability assumptions, which are not hypotheses of these identities.
* For the ratio, `K.det ≠ 0`: no zero-frequency modes.

This file uses the diagonal mass matrix rather than a general Wilson `G` matrix; the GF version
with a general positive-definite `G` is not stated here.

**Not covered here.** This is the vibrational-only, nonsingular-`K` version. The textbook
Teller–Redlich rule for Cartesian coordinates of a whole molecule, where `K` has six (five for
linear molecules) zero eigenvalues from translations and rotations and the rule is expressed
through the atomic masses, the total molecular mass and the principal moments of inertia, is not
stated; nor are symmetry-block versions, anharmonic corrections or the reality and positivity of
the frequencies themselves (`K` is not assumed positive definite, so `ω_k²` may be negative).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/VibrationRotation/TellerRedlich.lean` under the same names.
-/

namespace Coelestis.VibrationRotation

open Matrix

/-- The mass-weighted Hessian `M^{-1/2} K M^{-1/2}` for the diagonal mass matrix `M = diagonal m`,
written as `Dᴴ K D` with `D = diagonal (1 / √m_i)`. -/
noncomputable def massWeightedHessian {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (diagonal fun i => (Real.sqrt (m i))⁻¹)ᴴ * K * diagonal fun i => (Real.sqrt (m i))⁻¹

/-- Eigenvalues of the symmetric mass-weighted Hessian; squared frequencies under stability. -/
noncomputable def sqFrequencies {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) : Fin n → ℝ :=
  (isHermitian_conjTranspose_mul_mul (diagonal fun i => (Real.sqrt (m i))⁻¹) hK).eigenvalues

/-- **Product of normal-mode frequencies.** `Π_k ω_k² = det K / det M`. -/
theorem prod_sqFrequencies {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) (hm : ∀ i, 0 < m i) :
    ∏ k, sqFrequencies m K hK k = K.det / ∏ i, m i := by
  sorry

/-- **Teller–Redlich product rule** (vibrational, nonsingular `K`). Two isotopologues with masses
`m` and `m'` and the same force constants `K` satisfy `Π_k ω'_k² / Π_k ω_k² = Π_i m_i / m'_i`. -/
theorem tellerRedlich {n : ℕ} (m m' : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) (hm : ∀ i, 0 < m i) (hm' : ∀ i, 0 < m' i) (hdetK : K.det ≠ 0) :
    (∏ k, sqFrequencies m' K hK k) / (∏ k, sqFrequencies m K hK k) = ∏ i, m i / m' i := by
  sorry

end Coelestis.VibrationRotation
