import Mathlib.Analysis.Matrix.Spectrum

/-!
# VR-07 · Teller–Redlich product rule (proof)

Proofs of the statements in `CoelestisStatements/VibrationRotation/TellerRedlich.lean`, under the
same names. Catalogue id VR-07. Vibrational-only, nonsingular-`K` version with a diagonal mass
matrix; the rule with translations and rotations removed (moments of inertia) is not covered.

**Proof sketch.** The determinant of a Hermitian matrix is the product of its eigenvalues
(`Matrix.IsHermitian.det_eq_prod_eigenvalues`), so `Π_k ω_k² = det (Dᴴ K D)
= det D · det K · det D = (Π_i 1/√m_i)² det K = det K / Π_i m_i`, using `√m_i² = m_i` for
`m_i > 0`. For two mass sets the ratio is `(det K / Π m') / (det K / Π m) = Π m / Π m'` once
`det K ≠ 0`, and `Π m / Π m' = Π (m / m')`.
-/

namespace Coelestis.VibrationRotation

open Matrix

/-- The mass-weighted Hessian `M^{-1/2} K M^{-1/2}` for the diagonal mass matrix `M = diagonal m`,
written as `Dᴴ K D` with `D = diagonal (1 / √m_i)`. -/
noncomputable def massWeightedHessian {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (diagonal fun i => (Real.sqrt (m i))⁻¹)ᴴ * K * diagonal fun i => (Real.sqrt (m i))⁻¹

/-- The squared normal-mode frequencies `ω_k²`: the eigenvalues of the symmetric mass-weighted
Hessian. -/
noncomputable def sqFrequencies {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) : Fin n → ℝ :=
  (isHermitian_conjTranspose_mul_mul (diagonal fun i => (Real.sqrt (m i))⁻¹) hK).eigenvalues

/-- **Product of normal-mode frequencies.** `Π_k ω_k² = det K / det M`. -/
theorem prod_sqFrequencies {n : ℕ} (m : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) (hm : ∀ i, 0 < m i) :
    ∏ k, sqFrequencies m K hK k = K.det / ∏ i, m i := by
  have hdet := (isHermitian_conjTranspose_mul_mul
    (diagonal fun i => (Real.sqrt (m i))⁻¹) hK).det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hdet
  rw [sqFrequencies, ← hdet, det_mul, det_mul, det_conjTranspose, det_diagonal]
  have hsq : ∀ i, (Real.sqrt (m i))⁻¹ * (Real.sqrt (m i))⁻¹ = (m i)⁻¹ := fun i => by
    rw [← mul_inv, Real.mul_self_sqrt (hm i).le]
  simp only [star_trivial]
  rw [mul_comm _ K.det, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hsq, Finset.prod_inv_distrib, div_eq_mul_inv]

/-- **Teller–Redlich product rule** (vibrational, nonsingular `K`). Two isotopologues with masses
`m` and `m'` and the same force constants `K` satisfy `Π_k ω'_k² / Π_k ω_k² = Π_i m_i / m'_i`. -/
theorem tellerRedlich {n : ℕ} (m m' : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsHermitian) (hm : ∀ i, 0 < m i) (hm' : ∀ i, 0 < m' i) (hdetK : K.det ≠ 0) :
    (∏ k, sqFrequencies m' K hK k) / (∏ k, sqFrequencies m K hK k) = ∏ i, m i / m' i := by
  have hprod : (∏ i, m i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'
  have hprod' : (∏ i, m' i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm' i).ne'
  rw [prod_sqFrequencies m' K hK hm', prod_sqFrequencies m K hK hm, Finset.prod_div_distrib]
  field_simp

end Coelestis.VibrationRotation
