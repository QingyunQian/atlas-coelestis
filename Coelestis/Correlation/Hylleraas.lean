import Coelestis.QuantumFoundations.Variational

/-!
# CR-05 · Hylleraas functional: upper bound on the second-order energy (proof)

Proofs of the statements in `CoelestisStatements/Correlation/Hylleraas.lean`, under the same names.
Catalogue id CR-05.

**Proof sketch.** Write `A = H₀ − E₀`, `w = (V − E₁) ψ₀` and `χ = φ − ψ₁`. The first-order equation
`A ψ₁ = −w` and the symmetry of `A` give the exact identity `J[φ] = Re ⟨ψ₁, w⟩ + Re ⟨χ, A χ⟩`.
At `φ = ψ₁` the second term is zero. Orthogonality `⟨ψ₀, ψ₁⟩ = 0` and the symmetry of `V` turn
`Re ⟨ψ₁, w⟩` into `E₂ = Re ⟨ψ₀, V ψ₁⟩`. When `E₀` is the least eigenvalue, Rayleigh–Ritz (QM-02,
`Coelestis.QuantumFoundations.rayleigh_ritz`) gives `Re ⟨χ, A χ⟩ ≥ 0`.
-/

namespace Coelestis.Correlation

/-- First-order energy `E₁ = Re ⟨ψ₀, V ψ₀⟩`. -/
noncomputable def firstOrderEnergy {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ ψ₀ (V.toEuclideanLin ψ₀)).re

/-- Hylleraas functional `J[φ] = Re ⟨φ, H₀ φ⟩ − E₀ ‖φ‖² + 2 Re ⟨φ, V ψ₀ − E₁ ψ₀⟩`. -/
noncomputable def hylleraas {n : ℕ} (H₀ V : Matrix (Fin n) (Fin n) ℂ) (E₀ : ℝ)
    (ψ₀ φ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ φ (H₀.toEuclideanLin φ)).re - E₀ * ‖φ‖ ^ 2 +
    2 * (inner ℂ φ (V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀)).re

/-- The exact Hylleraas identity for a symmetric operator `T` and a solution of `T ψ₁ − E₀ ψ₁ = −w`. -/
private theorem hylleraas_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (E₀ : ℝ) (w ψ₁ φ : E)
    (hψ₁ : T ψ₁ - (E₀ : ℂ) • ψ₁ = -w) :
    (inner ℂ φ (T φ)).re - E₀ * ‖φ‖ ^ 2 + 2 * (inner ℂ φ w).re =
      (inner ℂ ψ₁ w).re + ((inner ℂ (φ - ψ₁) (T (φ - ψ₁))).re - E₀ * ‖φ - ψ₁‖ ^ 2) := by
  have hTψ : T ψ₁ = (E₀ : ℂ) • ψ₁ - w := by
    rw [sub_eq_iff_eq_add] at hψ₁; rw [hψ₁]; abel
  have hsymm : (inner ℂ ψ₁ (T φ)).re = (inner ℂ φ (T ψ₁)).re := by
    rw [← hT ψ₁ φ, ← inner_conj_symm, Complex.conj_re]
  have hB : (inner ℂ φ (T ψ₁)).re = E₀ * (inner ℂ φ ψ₁).re - (inner ℂ φ w).re := by
    rw [hTψ, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
  have hD : (inner ℂ ψ₁ (T ψ₁)).re = E₀ * ‖ψ₁‖ ^ 2 - (inner ℂ ψ₁ w).re := by
    rw [hTψ, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hχ : (inner ℂ (φ - ψ₁) (T (φ - ψ₁))).re = (inner ℂ φ (T φ)).re -
      (inner ℂ φ (T ψ₁)).re - (inner ℂ ψ₁ (T φ)).re + (inner ℂ ψ₁ (T ψ₁)).re := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re]
    ring
  have hnorm := norm_sub_sq (𝕜 := ℂ) φ ψ₁
  simp only [RCLike.re_to_complex] at hnorm
  rw [hχ, hnorm, hsymm, hB, hD]
  ring

/-- `Re ⟨ψ₁, (V − E₁) ψ₀⟩` is the second-order energy when `ψ₁ ⟂ ψ₀` and `V` is Hermitian. -/
private theorem secondOrder_eq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV : V.IsHermitian)
    (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin n)) (horth : inner ℂ ψ₀ ψ₁ = 0) :
    (inner ℂ ψ₁ (V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀)).re =
      (inner ℂ ψ₀ (V.toEuclideanLin ψ₁)).re := by
  have horth' : inner ℂ ψ₁ ψ₀ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  rw [inner_sub_right, inner_smul_right, horth', mul_zero, sub_zero,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hV) ψ₁ ψ₀, ← inner_conj_symm, Complex.conj_re]

theorem hylleraas_ge_secondOrder {n : ℕ} [Nonempty (Fin n)]
    (H₀ V : Matrix (Fin n) (Fin n) ℂ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (ψ₀ ψ₁ φ : EuclideanSpace ℂ (Fin n))
    (hψ₁ : H₀.toEuclideanLin ψ₁ - ((⨅ i, hH₀.eigenvalues i : ℝ) : ℂ) • ψ₁ =
      -(V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀))
    (horth : inner ℂ ψ₀ ψ₁ = 0) :
    (inner ℂ ψ₀ (V.toEuclideanLin ψ₁)).re ≤ hylleraas H₀ V (⨅ i, hH₀.eigenvalues i) ψ₀ φ := by
  rw [hylleraas, hylleraas_identity _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀) _ _ ψ₁ φ hψ₁,
    secondOrder_eq V hV ψ₀ ψ₁ horth, le_add_iff_nonneg_right, sub_nonneg]
  rcases eq_or_ne (φ - ψ₁) 0 with hχ | hχ
  · simp [hχ]
  · have h := Coelestis.QuantumFoundations.rayleigh_ritz H₀ hH₀ (φ - ψ₁) hχ
    rwa [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hχ) 2)] at h

theorem hylleraas_firstOrder {n : ℕ}
    (H₀ V : Matrix (Fin n) (Fin n) ℂ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (E₀ : ℝ)
    (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin n))
    (hψ₁ : H₀.toEuclideanLin ψ₁ - (E₀ : ℂ) • ψ₁ =
      -(V.toEuclideanLin ψ₀ - (firstOrderEnergy V ψ₀ : ℂ) • ψ₀))
    (horth : inner ℂ ψ₀ ψ₁ = 0) :
    hylleraas H₀ V E₀ ψ₀ ψ₁ = (inner ℂ ψ₀ (V.toEuclideanLin ψ₁)).re := by
  rw [hylleraas, hylleraas_identity _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀) _ _ ψ₁ ψ₁ hψ₁,
    secondOrder_eq V hV ψ₀ ψ₁ horth]
  simp

end Coelestis.Correlation
