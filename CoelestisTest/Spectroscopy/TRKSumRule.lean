import Coelestis.Spectroscopy.TRKSumRule

/-!
# Tests for SP-06 · Thomas–Reiche–Kuhn sum rule

Model: the lowest three levels of the harmonic oscillator, `E_k = ħω(k + ½)`, with the position
matrix `x = √(ħ/2mω)(a + a†)` truncated to these levels (`m, ħ, ω > 0`).

1. **The hypotheses can hold together** (the statements are not vacuous): `x` is Hermitian, level `0`
   is a non-degenerate ground state, and `⟨0|[x,[H,x]]|0⟩ = ħ²/m` exactly, because `x` couples `0`
   only to `1`.
2. **Known answer**: `f₁ = 1`, `f₂ = 0`, so the sum rule `f₁ + f₂ = 1` agrees with `trk_sum_rule`;
   each strength lies in `[0, 1]`.
3. **Known answer for the link to RS-02**: the ground-state polarizability is the classical
   `1/(mω²)`, both from `sosPolarizability` and from `(ħ²/m) Σ f_n/ΔE_n²`.
4. **Why the hypothesis is on one state**: at the truncated top level `⟨2|[x,[H,x]]|2⟩ = −2ħ²/m`, and
   `[x,[H,x]] ≠ (ħ²/m)·1` as an operator (trace argument, SP-06.3).
-/

namespace Coelestis.Spectroscopy.Test
open Matrix Coelestis.Response

/-- Truncated harmonic oscillator, levels `ħω(k + ½)`, `k = 0, 1, 2`. -/
noncomputable def hoEnergies (ħ ω : ℝ) : Fin 3 → ℝ := ![ħ * ω / 2, 3 * (ħ * ω) / 2, 5 * (ħ * ω) / 2]

/-- Position matrix of the harmonic oscillator in its lowest three levels:
`x = √(ħ/2mω) (a + a†)`, so `⟨1|x|0⟩ = √(ħ/2mω)` and `⟨2|x|1⟩ = √2 √(ħ/2mω)`. -/
noncomputable def hoPosition (m ħ ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) •
    !![0, 1, 0; 1, 0, ((Real.sqrt 2 : ℝ) : ℂ); 0, ((Real.sqrt 2 : ℝ) : ℂ), 0]

theorem hoPosition_hermitian (m ħ ω : ℝ) : (hoPosition m ħ ω).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hoPosition, conjTranspose_apply]

theorem ho_ground (ħ ω : ℝ) (hħ : 0 < ħ) (hω : 0 < ω) : IsSimpleGround (hoEnergies ħ ω) 0 := by
  have := mul_pos hħ hω
  intro n hn
  fin_cases n
  · exact absurd rfl hn
  · simp [hoEnergies]; linarith
  · simp [hoEnergies]; linarith

private lemma sq_sqrt_ho (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    Real.sqrt (ħ / (2 * m * ω)) ^ 2 = ħ / (2 * m * ω) :=
  Real.sq_sqrt (by positivity)

theorem ho_doubleCommutator (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    ⁅hoPosition m ħ ω, ⁅diagonal (fun n => (hoEnergies ħ ω n : ℂ)), hoPosition m ħ ω⁆⁆ 0 0 =
      ((ħ ^ 2 / m : ℝ) : ℂ) := by
  rw [doubleCommutator_apply_self _ _ (hoPosition_hermitian m ħ ω)]
  congr 1
  have huniv : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp [hoPosition, hoEnergies, Complex.normSq_apply, ← sq]
  rw [sq_sqrt_ho m ħ ω hm hħ hω]
  field_simp
  ring

/-- Test 1: the hypotheses of the TRK sum rule (`trk_sum_rule`, `oscillatorStrength_le_one`) hold
together, so the statements are not vacuous. -/
example : ∃ (e : Fin 3 → ℝ) (x : Matrix (Fin 3) (Fin 3) ℂ), x.IsHermitian ∧ IsSimpleGround e 0 ∧
    ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ 0 0 = ((1 ^ 2 / 1 : ℝ) : ℂ) :=
  ⟨hoEnergies 1 1, hoPosition 1 1 1, hoPosition_hermitian 1 1 1, ho_ground 1 1 one_pos one_pos,
    ho_doubleCommutator 1 1 1 one_pos one_pos one_pos⟩

/-- Test 2a: in the truncated oscillator the whole ground-state strength is in `0 → 1`:
`f₁ = 1` and `f₂ = 0`. -/
theorem ho_oscillatorStrength (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 1 = 1 ∧
      oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 2 = 0 := by
  constructor
  · simp [oscillatorStrength, hoPosition, hoEnergies, Complex.normSq_apply, ← sq]
    rw [sq_sqrt_ho m ħ ω hm hħ hω]
    field_simp
    ring
  · simp [oscillatorStrength, hoPosition]

/-- Test 2b: the sum rule itself for the truncated oscillator, `f₁ + f₂ = 1`, from `trk_sum_rule`,
agreeing with the direct values of test 2a. -/
example (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    ∑ n ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 n = 1 ∧
    oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 1 +
      oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 2 = 1 := by
  refine ⟨trk_sum_rule m ħ hm.ne' hħ.ne' _ _ (hoPosition_hermitian m ħ ω) 0
    (ho_doubleCommutator m ħ ω hm hħ hω), ?_⟩
  obtain ⟨h1, h2⟩ := ho_oscillatorStrength m ħ ω hm hħ hω
  rw [h1, h2]; norm_num

/-- Test 2c: each strength lies in `[0, 1]` (`oscillatorStrength_le_one`). -/
example (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) (n : Fin 3) :
    0 ≤ oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 n ∧
      oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 n ≤ 1 :=
  oscillatorStrength_le_one m ħ hm hħ.ne' _ _ (hoPosition_hermitian m ħ ω) 0 (ho_ground ħ ω hħ hω)
    (ho_doubleCommutator m ħ ω hm hħ hω) n

/-- Test 3: known answer for the link to RS-02. The static polarizability of the oscillator ground
state (unit charge) is the classical `1 / (m ω²)`, both from the sum-over-states formula and from
`ħ²/m Σ f_n / ΔE_n²`. -/
example (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    sosPolarizability (hoEnergies ħ ω) (fun _ : Fin 1 => hoPosition m ħ ω) 0 0 0 = 1 / (m * ω ^ 2) ∧
    ħ ^ 2 / m * ∑ n ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      oscillatorStrength m ħ (hoEnergies ħ ω) (hoPosition m ħ ω) 0 n /
        (hoEnergies ħ ω n - hoEnergies ħ ω 0) ^ 2 = 1 / (m * ω ^ 2) := by
  have hα : sosPolarizability (hoEnergies ħ ω) (fun _ : Fin 1 => hoPosition m ħ ω) 0 0 0 =
      1 / (m * ω ^ 2) := by
    have huniv : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    simp only [sosPolarizability, of_apply, huniv, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
    simp [hoPosition, hoEnergies, ← sq]
    rw [← Complex.ofReal_pow, Complex.ofReal_re, sq_sqrt_ho m ħ ω hm hħ hω]
    field_simp
    ring
  refine ⟨hα, ?_⟩
  rw [← hα, sosPolarizability_diag_eq_oscillatorStrength m ħ hm.ne' hħ.ne' _ _ 0 0
    (hoPosition_hermitian m ħ ω)]

/-- Test 4: the reference-state hypothesis cannot be strengthened to an operator identity. In the
same truncated oscillator the top level `2` gives `⟨2|[x,[H,x]]|2⟩ = −2ħ²/m`, not `ħ²/m`, and in
any finite dimension `[x,[H,x]] ≠ (ħ²/m) · 1` because its trace vanishes. -/
example (m ħ ω : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 < ω) :
    ⁅hoPosition m ħ ω, ⁅diagonal (fun n => (hoEnergies ħ ω n : ℂ)), hoPosition m ħ ω⁆⁆ 2 2 =
      ((-2 * (ħ ^ 2 / m) : ℝ) : ℂ) ∧
    ⁅hoPosition m ħ ω, ⁅diagonal (fun n => (hoEnergies ħ ω n : ℂ)), hoPosition m ħ ω⁆⁆ ≠
      ((ħ ^ 2 / m : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨?_, doubleCommutator_ne_smul_one _ _ _ (by exact_mod_cast (by positivity : ħ ^ 2 / m ≠ 0))⟩
  rw [doubleCommutator_apply_self _ _ (hoPosition_hermitian m ħ ω)]
  congr 1
  have huniv : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp [hoPosition, hoEnergies, Complex.normSq_apply, ← sq]
  rw [mul_pow, sq_sqrt_ho m ħ ω hm hħ hω, Real.sq_sqrt (by norm_num)]
  field_simp
  ring

/-- A genuinely complex Hermitian observable. Direct matrix expansion checks both the
positive ground-state and negative excited-state signs, independently of SP-06.1. -/
private def complexPosition : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -Complex.I, 0]

example : complexPosition.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexPosition, conjTranspose_apply]

example : ⁅complexPosition, ⁅diagonal (![0, 1] : Fin 2 → ℂ), complexPosition⁆⁆ 0 0 = 2 ∧
    ⁅complexPosition, ⁅diagonal (![0, 1] : Fin 2 → ℂ), complexPosition⁆⁆ 1 1 = -2 := by
  constructor <;> simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num [complexPosition, Matrix.diagonal_apply, Complex.I_mul_I]

end Coelestis.Spectroscopy.Test
