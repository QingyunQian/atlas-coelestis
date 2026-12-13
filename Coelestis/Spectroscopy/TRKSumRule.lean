import Coelestis.Response.Polarizability

/-!
# SP-06 · Thomas–Reiche–Kuhn sum rule (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/TRKSumRule.lean`, under the same
names; definitions, conventions and the setting are documented there. Reuses `IsSimpleGround` and
`sosPolarizability` from RS-02 (`Coelestis.Response.Polarizability`) and Mathlib's ring bracket
`⁅a, b⁆ = a * b − b * a`.

Proof sketch:
1. `⁅H, x⁆ i j = (E_i − E_j) x_ij` for `H = diagonal e`; expanding the `(g, g)` entry and using
   `x_gn = conj x_ng` gives `Σ_n 2 (E_n − E_g) |x_ng|²`, where the `n = g` term is zero (SP-06.1).
2. `Tr(ab − ba) = 0` (SP-06.2); `Tr(c·1) = c · dim ≠ 0` (SP-06.3).
3. Multiplying SP-06.1 by `m/ħ²` gives SP-06.4, and substituting the hypothesis gives SP-06.6.
4. From a ground state every factor of `f_n` is nonnegative (SP-06.5), and one nonnegative term is
   at most the sum, which is `1` (SP-06.7).
5. `Re(μ_gn μ_ng) = |μ_ng|²`, and `2|μ_ng|²/ΔE = (ħ²/m) f_n/ΔE²` term by term (SP-06.8).

Catalogue id SP-06 (propositions SP-06.1–SP-06.8).
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The oscillator strength of the transition `g → n` along the observable `x` (one Cartesian
coordinate of one particle of mass `m`):
`f_n = (2m/ħ²) (E_n − E_g) |⟨n|x|g⟩|²`. It is real and dimensionless. -/
noncomputable def oscillatorStrength (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) (g n : ι) : ℝ :=
  2 * m / ħ ^ 2 * (e n - e g) * Complex.normSq (x n g)

omit [Fintype ι] [DecidableEq ι] in
private lemma herm_conj {x : Matrix ι ι ℂ} (hx : x.IsHermitian) (g n : ι) :
    x g n = (starRingEnd ℂ) (x n g) := by
  have := congrFun (congrFun hx g) n
  rw [conjTranspose_apply] at this
  exact this.symm

/-- **SP-06.1 · Double commutator as a sum over states.** For `H = diagonal e` and Hermitian `x`,
for any reference level `g` (no ground-state hypothesis),
`⟨g|[x,[H,x]]|g⟩ = 2 Σ_{n≠g} (E_n − E_g) |⟨n|x|g⟩|²`, with `[a,b] = ab − ba`
(Mathlib's `⁅a, b⁆`). In particular the left side is real. -/
theorem doubleCommutator_apply_self (e : ι → ℝ) (x : Matrix ι ι ℂ) (hx : x.IsHermitian) (g : ι) :
    ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g =
      ((2 * ∑ n ∈ Finset.univ.erase g, (e n - e g) * Complex.normSq (x n g) : ℝ) : ℂ) := by
  have hfull : ∑ n ∈ Finset.univ.erase g, (e n - e g) * Complex.normSq (x n g) =
      ∑ n, (e n - e g) * Complex.normSq (x n g) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]; simp
  have hC : ∀ i j, ⁅diagonal (fun n => (e n : ℂ)), x⁆ i j = ((e i : ℂ) - e j) * x i j := by
    intro i j
    rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
    ring
  rw [hfull, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hC, hC, herm_conj hx g n, Complex.normSq_eq_conj_mul_self]
  ring

omit [DecidableEq ι] in
/-- **SP-06.2 · The double commutator is traceless.** For any square matrices `H` and `x`,
`Tr [x,[H,x]] = 0`. -/
theorem trace_doubleCommutator (H x : Matrix ι ι ℂ) : trace ⁅x, ⁅H, x⁆⁆ = 0 := by
  rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

/-- **SP-06.3 · No canonical commutator in finite dimension.** On a nonempty finite basis,
`[x,[H,x]]` is never a nonzero multiple of the identity; in particular the operator identity
`[x,[H,x]] = (ħ²/m)·1` of `H = p²/2m + V(x)` cannot hold. The TRK hypothesis is therefore stated
for the reference-state expectation only. -/
theorem doubleCommutator_ne_smul_one [Nonempty ι] (H x : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0) :
    ⁅x, ⁅H, x⁆⁆ ≠ c • (1 : Matrix ι ι ℂ) := by
  intro h
  have := trace_doubleCommutator H x
  rw [h, trace_smul, trace_one, smul_eq_mul] at this
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_ne_zero hc hcard this

/-- **SP-06.4 · Oscillator-strength sum as a double-commutator expectation.** For Hermitian `x`,
any reference level `g` and any real `m, ħ`,
`Σ_{n≠g} f_n = (m/ħ²) Re ⟨g|[x,[H,x]]|g⟩`. -/
theorem sum_oscillatorStrength_eq (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) (hx : x.IsHermitian)
    (g : ι) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e x g n =
      m / ħ ^ 2 * (⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g).re := by
  rw [doubleCommutator_apply_self e x hx g, Complex.ofReal_re, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [oscillatorStrength]
  ring

omit [Fintype ι] in
/-- **SP-06.5 · Absorption strengths from the ground state are nonnegative.** If `g` is a
non-degenerate ground state and `m ≥ 0`, then `f_n ≥ 0` for every level `n`. -/
theorem oscillatorStrength_nonneg (m ħ : ℝ) (hm : 0 ≤ m) (e : ι → ℝ) (x : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (n : ι) : 0 ≤ oscillatorStrength m ħ e x g n := by
  unfold oscillatorStrength
  by_cases hn : n = g
  · subst hn; simp
  · have := hGround n hn
    have h' : 0 ≤ e n - e g := by linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) h')
      (Complex.normSq_nonneg _)

/-- **SP-06.6 · Thomas–Reiche–Kuhn sum rule.** For Hermitian `x`, `m ≠ 0`, `ħ ≠ 0`, if the
reference state carries the canonical double-commutator value
`⟨g|[x,[H,x]]|g⟩ = ħ²/m` (that of `H = p²/2m + V(x)`), then `Σ_{n≠g} f_n = 1`. -/
theorem trk_sum_rule (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ) (x : Matrix ι ι ℂ)
    (hx : x.IsHermitian) (g : ι)
    (hTRK : ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ)) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e x g n = 1 := by
  rw [sum_oscillatorStrength_eq m ħ e x hx g, hTRK, Complex.ofReal_re]
  field_simp

/-- **SP-06.7 · Each ground-state oscillator strength lies in `[0, 1]`.** Under the TRK hypothesis
of SP-06.6, a non-degenerate ground state and `m > 0`, every `f_n` satisfies `0 ≤ f_n ≤ 1`. -/
theorem oscillatorStrength_le_one (m ħ : ℝ) (hm : 0 < m) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (x : Matrix ι ι ℂ) (hx : x.IsHermitian) (g : ι) (hGround : IsSimpleGround e g)
    (hTRK : ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ)) (n : ι) :
    0 ≤ oscillatorStrength m ħ e x g n ∧ oscillatorStrength m ħ e x g n ≤ 1 := by
  refine ⟨oscillatorStrength_nonneg m ħ hm.le e x g hGround n, ?_⟩
  by_cases hn : n = g
  · subst hn; simp [oscillatorStrength]
  · rw [← trk_sum_rule m ħ hm.ne' hħ e x hx g hTRK]
    exact Finset.single_le_sum (fun k _ => oscillatorStrength_nonneg m ħ hm.le e x g hGround k)
      (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)

/-- **SP-06.8 · Polarizability from oscillator strengths (link to RS-02).** For a Hermitian dipole
component `μ_a` (unit charge), `m ≠ 0`, `ħ ≠ 0`, the diagonal sum-over-states polarizability of RS-02
is `α_aa = (ħ²/m) Σ_{n≠g} f_n / (E_n − E_g)²`, with `f_n` the oscillator strengths of `μ_a`. -/
theorem sosPolarizability_diag_eq_oscillatorStrength [Fintype κ] (m ħ : ℝ) (hm : m ≠ 0)
    (hħ : ħ ≠ 0) (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (a : κ) (ha : (μ a).IsHermitian) :
    sosPolarizability e μ g a a =
      ħ ^ 2 / m * ∑ n ∈ Finset.univ.erase g,
        oscillatorStrength m ħ e (μ a) g n / (e n - e g) ^ 2 := by
  simp only [sosPolarizability, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [herm_conj ha g n, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [oscillatorStrength]
  by_cases h : e n - e g = 0
  · simp [h]
  · field_simp

end Coelestis.Spectroscopy
