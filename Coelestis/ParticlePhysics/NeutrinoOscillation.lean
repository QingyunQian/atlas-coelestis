import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PP-05 · Two-flavour neutrino oscillation probability (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/NeutrinoOscillation.lean`, under
the same names and with the same definitions (flavour basis `Fin 2`, `0 = e`, `1 = μ`; mixing matrix
`R(θ)`; `U(t) = R(θ) diag(e^{-iE₁t}, e^{-iE₂t}) R(θ)ᵀ`; `P(α → β; t) = |U(t)_{βα}|²`).

Proof sketch:
1. `R(θ) R(θ)ᵀ = 1`, so `R(θ)ᵀ = R(θ)⁻¹`; Mathlib's `Matrix.exp_conj` and `Matrix.exp_diagonal`
   give `e^{-iHt} = R e^{-it diag(E₁, E₂)} R⁻¹ = U(t)`.
2. Entries: `U_{ee} = cos²θ e^{-iE₁t} + sin²θ e^{-iE₂t}` and
   `U_{μe} = U_{eμ} = cos θ sin θ (e^{-iE₂t} - e^{-iE₁t})`.
3. `|e^{-ib} - e^{-ia}|² = 2 - 2 cos(b - a) = 4 sin²((b - a)/2)` and `4 cos²θ sin²θ = sin²(2θ)`
   give the oscillation formula; adding `|U_{ee}|²` gives `(cos²θ + sin²θ)² = 1`.
4. The baseline, ultrarelativistic, no-oscillation and full-conversion forms are substitutions;
   `P_eμ = P_μe` because `U(t)` is a symmetric matrix.

The link to QD-01 uses Mathlib's matrix exponential directly (the lean_dft `QM.Finite.evolution`
is stated for operators on a Hilbert space, not for matrices). Catalogue id PP-05 (propositions
PP-05.1–PP-05.8).
-/

namespace Coelestis.ParticlePhysics

open Matrix Complex

/-- The two-flavour mixing matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`: row `α` gives the
flavour state `ν_α` in the mass basis (`ν_e = cos θ ν₁ + sin θ ν₂`, `ν_μ = -sin θ ν₁ + cos θ ν₂`). -/
noncomputable def mixing (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- The flavour-basis Hamiltonian `H = R(θ) diag(E₁, E₂) R(θ)ᵀ`. -/
noncomputable def flavourHamiltonian (θ E₁ E₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mixing θ * diagonal ![(E₁ : ℂ), (E₂ : ℂ)] * (mixing θ)ᵀ

/-- The flavour-basis evolution operator `U(t) = R(θ) diag(e^{-iE₁t}, e^{-iE₂t}) R(θ)ᵀ`. -/
noncomputable def flavourEvolution (θ E₁ E₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mixing θ * diagonal ![cexp (-(E₁ * t : ℝ) * I), cexp (-(E₂ * t : ℝ) * I)] * (mixing θ)ᵀ

/-- The transition probability `P(α → β; t) = |⟨ν_β| U(t) |ν_α⟩|² = |U(t)_{βα}|²`. -/
noncomputable def transitionProb (θ E₁ E₂ t : ℝ) (α β : Fin 2) : ℝ :=
  Complex.normSq (flavourEvolution θ E₁ E₂ t β α)

private lemma phase_re (x : ℝ) : (cexp (-(x : ℂ) * I)).re = Real.cos x := by
  rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re,
    Real.cos_neg]

private lemma phase_im (x : ℝ) : (cexp (-(x : ℂ) * I)).im = -Real.sin x := by
  rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
    Real.sin_neg]

private lemma conj_apply (θ : ℝ) (a b : ℂ) (i j : Fin 2) :
    (mixing θ * diagonal ![a, b] * (mixing θ)ᵀ) i j =
      mixing θ i 0 * a * mixing θ j 0 + mixing θ i 1 * b * mixing θ j 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

private lemma evo_00 (θ E₁ E₂ t : ℝ) : flavourEvolution θ E₁ E₂ t 0 0 =
    (Real.cos θ : ℂ) ^ 2 * cexp (-(E₁ * t : ℝ) * I) +
      (Real.sin θ : ℂ) ^ 2 * cexp (-(E₂ * t : ℝ) * I) := by
  rw [flavourEvolution, conj_apply]
  simp only [mixing, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  ring

private lemma evo_10 (θ E₁ E₂ t : ℝ) : flavourEvolution θ E₁ E₂ t 1 0 =
    (Real.cos θ : ℂ) * Real.sin θ * (cexp (-(E₂ * t : ℝ) * I) - cexp (-(E₁ * t : ℝ) * I)) := by
  rw [flavourEvolution, conj_apply]
  simp only [mixing, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  ring

private lemma evo_01 (θ E₁ E₂ t : ℝ) :
    flavourEvolution θ E₁ E₂ t 0 1 = flavourEvolution θ E₁ E₂ t 1 0 := by
  rw [flavourEvolution, conj_apply, conj_apply]; ring

private lemma mixing_mul_transpose (θ : ℝ) : mixing θ * (mixing θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixing, Matrix.mul_apply, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin] <;>
    first
      | ring1
      | (rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← pow_two, ← pow_two,
          Real.cos_sq_add_sin_sq, ofReal_one])
      | (rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← pow_two, ← pow_two,
          Real.sin_sq_add_cos_sq, ofReal_one])

theorem flavourEvolution_eq_exp (θ E₁ E₂ t : ℝ) :
    flavourEvolution θ E₁ E₂ t =
      NormedSpace.exp ((-(t : ℂ) * I) • flavourHamiltonian θ E₁ E₂) := by
  have hinv : (mixing θ)⁻¹ = (mixing θ)ᵀ := Matrix.inv_eq_right_inv (mixing_mul_transpose θ)
  have hunit : IsUnit (mixing θ) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (mixing_mul_transpose θ))
  have hsmul : (-(t : ℂ) * I) • (mixing θ * diagonal ![(E₁ : ℂ), (E₂ : ℂ)] * (mixing θ)⁻¹) =
      mixing θ * ((-(t : ℂ) * I) • diagonal ![(E₁ : ℂ), (E₂ : ℂ)]) * (mixing θ)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [flavourHamiltonian, ← hinv, hsmul, Matrix.exp_conj _ _ hunit,
    ← diagonal_smul, Matrix.exp_diagonal, flavourEvolution, hinv]
  have hd : ![cexp (-(E₁ * t : ℝ) * I), cexp (-(E₂ * t : ℝ) * I)] =
      NormedSpace.exp ((-(t : ℂ) * I) • ![(E₁ : ℂ), (E₂ : ℂ)]) := by
    ext i
    fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ] <;> ring_nf
  rw [hd]

theorem transitionProb_e_mu (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((E₂ - E₁) * t / 2) ^ 2 := by
  have hcos : Real.cos ((E₂ - E₁) * t) =
      Real.cos (E₂ * t) * Real.cos (E₁ * t) + Real.sin (E₂ * t) * Real.sin (E₁ * t) := by
    rw [sub_mul, Real.cos_sub]
  have hhalf : Real.sin ((E₂ - E₁) * t / 2) ^ 2 = (1 - Real.cos ((E₂ - E₁) * t)) / 2 := by
    have := Real.cos_sq_add_sin_sq ((E₂ - E₁) * t / 2)
    have h2 := Real.cos_two_mul' ((E₂ - E₁) * t / 2)
    rw [show 2 * ((E₂ - E₁) * t / 2) = (E₂ - E₁) * t by ring] at h2
    linarith
  rw [transitionProb, evo_10, Complex.normSq_apply, hhalf, hcos, Real.sin_two_mul]
  simp only [mul_re, mul_im, sub_re, sub_im, phase_re, phase_im, ofReal_re, ofReal_im]
  simp
  have h1 := Real.cos_sq_add_sin_sq (E₁ * t)
  have h2 := Real.cos_sq_add_sin_sq (E₂ * t)
  linear_combination (Real.cos θ ^ 2 * Real.sin θ ^ 2) * (h1 + h2)

theorem survival_add_transition (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 0 + transitionProb θ E₁ E₂ t 0 1 = 1 := by
  rw [transitionProb, transitionProb, evo_00, evo_10, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, phase_re, phase_im, ofReal_re,
    ofReal_im, pow_two]
  simp
  have h1 := Real.cos_sq_add_sin_sq (E₁ * t)
  have h2 := Real.cos_sq_add_sin_sq (E₂ * t)
  have h3 := Real.cos_sq_add_sin_sq θ
  set C := Real.cos θ; set S := Real.sin θ
  linear_combination (C ^ 4 + C ^ 2 * S ^ 2) * h1 + (S ^ 4 + C ^ 2 * S ^ 2) * h2 +
    (C ^ 2 + S ^ 2 + 1) * h3

theorem transition_baseline (θ E₁ E₂ E Δm2 L : ℝ) (hE : E ≠ 0)
    (hSplit : E₂ - E₁ = Δm2 / (2 * E)) :
    transitionProb θ E₁ E₂ L 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin (Δm2 * L / (4 * E)) ^ 2 := by
  rw [transitionProb_e_mu, hSplit]
  congr 3
  field_simp; ring

theorem transition_ultrarelativistic (θ p m₁ m₂ L : ℝ) (hp : p ≠ 0) :
    transitionProb θ (p + m₁ ^ 2 / (2 * p)) (p + m₂ ^ 2 / (2 * p)) L 0 1 =
      Real.sin (2 * θ) ^ 2 * Real.sin ((m₂ ^ 2 - m₁ ^ 2) * L / (4 * p)) ^ 2 :=
  transition_baseline θ _ _ p (m₂ ^ 2 - m₁ ^ 2) L hp (by field_simp; ring)

theorem transitionProb_eq_zero (θ E₁ E₂ t : ℝ) (hNo : θ = 0 ∨ E₁ = E₂) :
    transitionProb θ E₁ E₂ t 0 1 = 0 := by
  rw [transitionProb_e_mu]
  rcases hNo with rfl | rfl <;> simp

theorem full_conversion_maximal_mixing (E₁ E₂ E Δm2 : ℝ) (hE : E ≠ 0) (hΔ : Δm2 ≠ 0)
    (hSplit : E₂ - E₁ = Δm2 / (2 * E)) :
    transitionProb (Real.pi / 4) E₁ E₂ (2 * Real.pi * E / Δm2) 0 1 = 1 := by
  rw [transition_baseline _ E₁ E₂ E Δm2 _ hE hSplit,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show Δm2 * (2 * Real.pi * E / Δm2) / (4 * E) = Real.pi / 2 by field_simp; ring]
  simp

theorem transitionProb_symm (θ E₁ E₂ t : ℝ) :
    transitionProb θ E₁ E₂ t 0 1 = transitionProb θ E₁ E₂ t 1 0 := by
  rw [transitionProb, transitionProb, evo_01]

end Coelestis.ParticlePhysics
