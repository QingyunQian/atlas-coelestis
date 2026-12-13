import Coelestis.Response.Polarizability

/-!
# Tests for RS-02, RS-03 · Static polarizability

1. **The hypotheses can hold together** (the statements are not vacuous): a two-level system with
   gap `Δ > 0` has a non-degenerate ground state, and the off-diagonal transition dipole
   `μ = [[0, m], [conj m, 0]]` is Hermitian for every complex `m`.
2. **Known answer**: for this two-level system (one field direction) the sum-over-states
   polarizability is `α = 2 |m|² / Δ`, the second-order energy is `E⁽²⁾(F) = −|m|² F² / Δ`, and `α`
   is the static polarizability in the sense of `IsStaticPolarizability`.
3. **Definition check**: the reduced resolvent inverts `H₀ − E₀` on the excited states,
   `(H₀ − E₀) R = 1 − |g⟩⟨g|`, and annihilates the ground state.
-/

namespace Coelestis.Response.Test

open Matrix

/-- Two levels with energies `0` and `Δ`. -/
def twoLevelEnergies (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- One field direction; transition dipole `⟨0|μ|1⟩ = m`, no permanent dipole. -/
def twoLevelDipole (m : ℂ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, m; (starRingEnd ℂ) m, 0]

theorem twoLevel_ground {Δ : ℝ} (hΔ : 0 < Δ) : IsSimpleGround (twoLevelEnergies Δ) 0 := by
  intro n hn
  fin_cases n
  · exact absurd rfl hn
  · simpa [twoLevelEnergies] using hΔ

theorem twoLevel_hermitian (m : ℂ) (a : Fin 1) : (twoLevelDipole m a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelDipole, conjTranspose_apply]

/-- Test 1: the hypotheses of RS-02.4 and RS-03 are satisfiable together. -/
example : ∃ (e : Fin 2 → ℝ) (μ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
    IsSimpleGround e 0 ∧ ∀ a, (μ a).IsHermitian :=
  ⟨twoLevelEnergies 1, twoLevelDipole 1, twoLevel_ground one_pos, twoLevel_hermitian 1⟩

/-- Test 2a: the two-level polarizability is `α = 2 |m|² / Δ`. -/
theorem twoLevel_alpha (Δ : ℝ) (m : ℂ) (a b : Fin 1) :
    sosPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0 a b =
      2 * Complex.normSq m / Δ := by
  have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp only [sosPolarizability, of_apply, huniv, Finset.sum_singleton, twoLevelDipole,
    twoLevelEnergies]
  simp [Complex.mul_conj, mul_div_assoc]

/-- Test 2b: the second-order energy in the field `F` is `−|m|² F² / Δ`. -/
example (Δ : ℝ) (m : ℂ) (F : Fin 1 → ℝ) :
    secondOrderFieldEnergy (twoLevelEnergies Δ) (twoLevelDipole m) 0 F =
      -(Complex.normSq m * F 0 ^ 2 / Δ) := by
  rw [secondOrderFieldEnergy_eq _ _ _ (twoLevel_hermitian m)]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, twoLevel_alpha]
  ring

/-- Test 2c: `2 |m|² / Δ` is the static polarizability (via RS-02.3), and it is nonnegative for
`Δ > 0` (RS-03.3). -/
example (Δ : ℝ) (hΔ : 0 < Δ) (m : ℂ) :
    IsStaticPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0
        (Matrix.of fun _ _ => 2 * Complex.normSq m / Δ) ∧
      0 ≤ 2 * Complex.normSq m / Δ := by
  refine ⟨(isStaticPolarizability_iff _ _ _ (twoLevel_hermitian m) _).mpr ?_, ?_⟩
  · ext a b
    rw [twoLevel_alpha, of_apply]
  · have := sosPolarizability_diag_nonneg _ _ _ (twoLevel_hermitian m) (twoLevel_ground hΔ) 0
    rwa [twoLevel_alpha] at this

/-- Test 3a: `(H₀ − E₀) R = 1 − |g⟩⟨g|` for a non-degenerate reference level. -/
theorem reducedResolvent_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (g : ι)
    (hGround : IsSimpleGround e g) :
    diagonal (fun n => ((e n - e g : ℝ) : ℂ)) * reducedResolvent e g = 1 - single g g 1 := by
  ext i j
  simp only [reducedResolvent, diagonal_mul_diagonal, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = g
    · subst hi; simp
    · have hgap : (e i : ℂ) - e g ≠ 0 := by exact_mod_cast (sub_pos.mpr (hGround i hi)).ne'
      simp [hi, Ne.symm hi, mul_inv_cancel₀ hgap]
  · simp only [hij, ite_false]
    by_cases hgi : g = i
    · subst hgi; simp [hij]
    · simp [hgi]

/-- Test 3b: the reduced resolvent annihilates the reference state. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (g : ι) :
    reducedResolvent e g *ᵥ Pi.single g 1 = 0 := by
  ext n
  by_cases h : n = g <;> simp [reducedResolvent, mulVec_diagonal, h]

end Coelestis.Response.Test
