import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# BS-03 · Nearly-free-electron gap `2|V_G|` at a Bragg plane (proof)

Proofs of the statements in `CoelestisStatements/SolidElectronic/NearlyFreeGap.lean`, under the
same names. Catalogue id BS-03.

**Proof sketch.** Write `m = (ε₁ + ε₂)/2`, `d = (ε₁ − ε₂)/2` and `s = √(d² + |V|²)`. Then
`E₋ + E₊ = 2m = ε₁ + ε₂` and `E₋ E₊ = m² − s² = ε₁ ε₂ − |V|²`, while `V · conj V = |V|²`.
For a `2 × 2` matrix the characteristic polynomial is `X² − tr H · X + det H`
(`Matrix.charpoly_fin_two`), with `tr H = ε₁ + ε₂` and `det H = ε₁ ε₂ − |V|²`; this is
`(X − E₋)(X − E₊)`. The determinant `det (H − μ) = (μ − E₋)(μ − E₊)` by the same identities, so it
vanishes exactly at the two roots. For the gap, `E₊ − E₋ = 2s` and `s ≥ √(|V|²) = |V|` because
`d² ≥ 0`, with equality iff `d² = 0`, i.e. `ε₁ = ε₂`.
-/

namespace Coelestis.SolidElectronic

open Polynomial

/-- The two-wave Hamiltonian `[[ε₁, V], [conj V, ε₂]]` on the plane waves `k` and `k − G`. -/
def twoWaveHamiltonian (ε₁ ε₂ : ℝ) (V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ε₁ : ℂ), V; star V, (ε₂ : ℂ)]

/-- Half the splitting, `√(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def halfSplitting (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  Real.sqrt (((ε₁ - ε₂) / 2) ^ 2 + ‖V‖ ^ 2)

/-- The lower eigenvalue `E₋ = (ε₁ + ε₂)/2 − √(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def lowerBand (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  (ε₁ + ε₂) / 2 - halfSplitting ε₁ ε₂ V

/-- The upper eigenvalue `E₊ = (ε₁ + ε₂)/2 + √(((ε₁ − ε₂)/2)² + |V|²)`. -/
noncomputable def upperBand (ε₁ ε₂ : ℝ) (V : ℂ) : ℝ :=
  (ε₁ + ε₂) / 2 + halfSplitting ε₁ ε₂ V

/-- `V · conj V = |V|²` as complex numbers. -/
private theorem mul_star_eq (V : ℂ) : V * star V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `E₋ + E₊ = ε₁ + ε₂`. -/
private theorem lower_add_upper (ε₁ ε₂ : ℝ) (V : ℂ) :
    lowerBand ε₁ ε₂ V + upperBand ε₁ ε₂ V = ε₁ + ε₂ := by
  unfold lowerBand upperBand; ring

/-- `E₋ E₊ = ε₁ ε₂ − |V|²`. -/
private theorem lower_mul_upper (ε₁ ε₂ : ℝ) (V : ℂ) :
    lowerBand ε₁ ε₂ V * upperBand ε₁ ε₂ V = ε₁ * ε₂ - ‖V‖ ^ 2 := by
  have hs : halfSplitting ε₁ ε₂ V ^ 2 = ((ε₁ - ε₂) / 2) ^ 2 + ‖V‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  unfold lowerBand upperBand
  linear_combination -hs

/-- The same two identities, cast to `ℂ`. -/
private theorem lower_add_upper_ℂ (ε₁ ε₂ : ℝ) (V : ℂ) :
    ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) + ((upperBand ε₁ ε₂ V : ℝ) : ℂ) = (ε₁ : ℂ) + ε₂ := by
  exact_mod_cast lower_add_upper ε₁ ε₂ V

private theorem lower_mul_upper_ℂ (ε₁ ε₂ : ℝ) (V : ℂ) :
    ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) * ((upperBand ε₁ ε₂ V : ℝ) : ℂ) =
      (ε₁ : ℂ) * ε₂ - V * star V := by
  rw [mul_star_eq]; exact_mod_cast lower_mul_upper ε₁ ε₂ V

/-- The two-wave Hamiltonian is Hermitian. -/
theorem twoWaveHamiltonian_isHermitian (ε₁ ε₂ : ℝ) (V : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoWaveHamiltonian]

/-- **Eigenvalues.** The characteristic polynomial of the two-wave Hamiltonian is
`(X − E₋)(X − E₊)`. -/
theorem twoWaveHamiltonian_charpoly (ε₁ ε₂ : ℝ) (V : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V).charpoly =
      (X - C ((lowerBand ε₁ ε₂ V : ℝ) : ℂ)) * (X - C ((upperBand ε₁ ε₂ V : ℝ) : ℂ)) := by
  have htr : (twoWaveHamiltonian ε₁ ε₂ V).trace =
      ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) + ((upperBand ε₁ ε₂ V : ℝ) : ℂ) := by
    rw [lower_add_upper_ℂ, Matrix.trace_fin_two]; simp [twoWaveHamiltonian]
  have hdet : (twoWaveHamiltonian ε₁ ε₂ V).det =
      ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) * ((upperBand ε₁ ε₂ V : ℝ) : ℂ) := by
    rw [lower_mul_upper_ℂ, twoWaveHamiltonian, Matrix.det_fin_two_of]
  rw [Matrix.charpoly_fin_two, htr, hdet, C_add, C_mul]
  ring

/-- **Eigenvalues, determinant form.** `det (H − μ) = 0` exactly when `μ` is `E₋` or `E₊`. -/
theorem det_sub_eq_zero_iff (ε₁ ε₂ : ℝ) (V : ℂ) (μ : ℂ) :
    (twoWaveHamiltonian ε₁ ε₂ V - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      μ = ((lowerBand ε₁ ε₂ V : ℝ) : ℂ) ∨ μ = ((upperBand ε₁ ε₂ V : ℝ) : ℂ) := by
  have hdet : (twoWaveHamiltonian ε₁ ε₂ V - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ - ((lowerBand ε₁ ε₂ V : ℝ) : ℂ)) * (μ - ((upperBand ε₁ ε₂ V : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [twoWaveHamiltonian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    simp only [Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero, one_ne_zero,
      zero_ne_one]
    linear_combination μ * (lower_add_upper_ℂ ε₁ ε₂ V) - (lower_mul_upper_ℂ ε₁ ε₂ V)
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Gap bound.** The splitting of the two levels is at least `2|V|`. -/
theorem two_norm_le_upperBand_sub_lowerBand (ε₁ ε₂ : ℝ) (V : ℂ) :
    2 * ‖V‖ ≤ upperBand ε₁ ε₂ V - lowerBand ε₁ ε₂ V := by
  have hle : ‖V‖ ≤ halfSplitting ε₁ ε₂ V :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((ε₁ - ε₂) / 2)])
  unfold upperBand lowerBand
  linarith

/-- **Gap at the Bragg plane.** The splitting equals `2|V|` exactly at the Bragg condition
`ε₁ = ε₂`. -/
theorem upperBand_sub_lowerBand_eq_iff (ε₁ ε₂ : ℝ) (V : ℂ) :
    upperBand ε₁ ε₂ V - lowerBand ε₁ ε₂ V = 2 * ‖V‖ ↔ ε₁ = ε₂ := by
  have hsub : upperBand ε₁ ε₂ V - lowerBand ε₁ ε₂ V = 2 * halfSplitting ε₁ ε₂ V := by
    unfold upperBand lowerBand; ring
  rw [hsub]
  constructor
  · intro h
    have hs : halfSplitting ε₁ ε₂ V = ‖V‖ := by linarith
    have hsq : halfSplitting ε₁ ε₂ V ^ 2 = ((ε₁ - ε₂) / 2) ^ 2 + ‖V‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hs] at hsq
    have hd : ((ε₁ - ε₂) / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd
    linarith
  · intro h
    subst h
    simp [halfSplitting, Real.sqrt_sq (norm_nonneg V)]

end Coelestis.SolidElectronic
