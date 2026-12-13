import CoelestisStatements.Response.Polarizability

/-!
# SP-06 · Thomas–Reiche–Kuhn sum rule (statement)

**Theory (Thomas; Reiche & Kuhn, 1925).** For one particle of mass `m` with Hamiltonian
`H = p²/2m + V(x)`, the canonical commutator `[x, p] = iħ` gives `[H, x] = −iħ p/m` and the double
commutator `[x,[H,x]] = ħ²/m`. Taking its expectation in an eigenstate `|g⟩` and inserting a complete
set of eigenstates `|n⟩` of `H` gives

  `⟨g|[x,[H,x]]|g⟩ = 2 Σ_n (E_n − E_g) |⟨n|x|g⟩|²`,

so the oscillator strengths `f_n = (2m/ħ²)(E_n − E_g)|⟨n|x|g⟩|²` sum to one: `Σ_n f_n = 1` (the
Thomas–Reiche–Kuhn, or f-, sum rule). From the ground state every `f_n ≥ 0`, so each `f_n ≤ 1`.
For `N` electrons and `x = Σ_i x_i` the same argument gives `Σ_n f_n = N`.

**Setting.** Finite-dimensional, in the orthonormal eigenbasis of `H`, as in RS-02
(`Coelestis.Response.Polarizability`, whose `IsSimpleGround` and `sosPolarizability` are reused):
basis states are indexed by a finite type `ι`, `H = diagonal e` with real energies `e : ι → ℝ`, the
reference state is the basis vector `g`, and `x : Matrix ι ι ℂ` is a Hermitian observable with
`x n g = ⟨n|x|g⟩`. Commutators are Mathlib's ring bracket `⁅a, b⁆ = a * b − b * a`, so
`⁅x, ⁅H, x⁆⁆ = x(Hx − xH) − (Hx − xH)x`; with this sign the canonical value is `+ħ²/m`.
`m` and `ħ` are real parameters; `IsSimpleGround e g` says `e g < e n` for every `n ≠ g`.

**Why the hypothesis is on one state.** In finite dimension `[x,[H,x]]` has trace zero (SP-06.2),
so it is never `(ħ²/m)·1` (SP-06.3): the canonical commutation relation has no finite-dimensional
representation. The sum rule is therefore stated under the hypothesis
`⟨g|[x,[H,x]]|g⟩ = ħ²/m` on the reference state only. This hypothesis is satisfiable: the lowest
three levels of the harmonic oscillator with `x = √(ħ/2mω)(a + a†)` satisfy it at `g = 0`
(`CoelestisTest/Spectroscopy/TRKSumRule.lean`), while the truncated top level does not.

**Statements.**
* SP-06.1 `doubleCommutator_apply_self`: `⟨g|[x,[H,x]]|g⟩ = 2 Σ_{n≠g} (E_n − E_g)|⟨n|x|g⟩|²`, any `g`.
* SP-06.2 `trace_doubleCommutator`: `Tr [x,[H,x]] = 0`.
* SP-06.3 `doubleCommutator_ne_smul_one`: `[x,[H,x]] ≠ c·1` for `c ≠ 0`.
* SP-06.4 `sum_oscillatorStrength_eq`: `Σ_{n≠g} f_n = (m/ħ²) Re ⟨g|[x,[H,x]]|g⟩`, any `g`.
* SP-06.5 `oscillatorStrength_nonneg`: `f_n ≥ 0` from a non-degenerate ground state.
* SP-06.6 `trk_sum_rule`: `⟨g|[x,[H,x]]|g⟩ = ħ²/m` implies `Σ_{n≠g} f_n = 1`.
* SP-06.7 `oscillatorStrength_le_one`: under SP-06.6 and a ground state, `0 ≤ f_n ≤ 1`.
* SP-06.8 `sosPolarizability_diag_eq_oscillatorStrength`: the RS-02 polarizability is
  `α_aa = (ħ²/m) Σ_{n≠g} f_n / (E_n − E_g)²` (unit charge).

SP-06.1, 06.4 and 06.6 hold for any reference level; for an excited reference some `f_n` are
negative (stimulated emission) and the sum rule still holds. At degeneracy `E_n = E_g` the
corresponding `f_n` is zero, and Lean's `x / 0 = 0` makes the SP-06.8 terms zero as well.

**Relation to RS-07.** lean_dft's `QM.Finite.thermal_f_sum_rule` (RS-07) is the Gibbs-state
version in an arbitrary eigenbasis. SP-06 is the pure-state (zero-temperature) version proved
directly in the eigenbasis; the `β → ∞` limit of the thermal rule is not used or proved here.

**Not covered here.** The continuum operators `x`, `p` and the derivation of `[x,[H,x]] = ħ²/m`
from `[x,p] = iħ` (no finite-dimensional representation exists; QM-01 is not formalized); velocity
and acceleration forms of the sum rule; the many-electron count `Σ f_n = N` (only through the
general form SP-06.4 with `x = Σ_i x_i`); continuum (ionization) contributions; the Kuhn sum rules
for higher moments and the Bethe sum rule.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/TRKSumRule.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SP-06
(propositions SP-06.1–SP-06.8).
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The oscillator strength of the transition `g → n` along the observable `x` (one Cartesian
coordinate of one particle of mass `m`):
`f_n = (2m/ħ²) (E_n − E_g) |⟨n|x|g⟩|²`. It is real and dimensionless. -/
noncomputable def oscillatorStrength (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) (g n : ι) : ℝ :=
  2 * m / ħ ^ 2 * (e n - e g) * Complex.normSq (x n g)

/-- **SP-06.1 · Double commutator as a sum over states.** For `H = diagonal e` and Hermitian `x`,
for any reference level `g` (no ground-state hypothesis),
`⟨g|[x,[H,x]]|g⟩ = 2 Σ_{n≠g} (E_n − E_g) |⟨n|x|g⟩|²`, with `[a,b] = ab − ba`
(Mathlib's `⁅a, b⁆`). In particular the left side is real. -/
theorem doubleCommutator_apply_self (e : ι → ℝ) (x : Matrix ι ι ℂ) (hx : x.IsHermitian) (g : ι) :
    ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g =
      ((2 * ∑ n ∈ Finset.univ.erase g, (e n - e g) * Complex.normSq (x n g) : ℝ) : ℂ) := by
  sorry

omit [DecidableEq ι] in
/-- **SP-06.2 · The double commutator is traceless.** For any square matrices `H` and `x`,
`Tr [x,[H,x]] = 0`. -/
theorem trace_doubleCommutator (H x : Matrix ι ι ℂ) : trace ⁅x, ⁅H, x⁆⁆ = 0 := by
  sorry

/-- **SP-06.3 · No canonical commutator in finite dimension.** On a nonempty finite basis,
`[x,[H,x]]` is never a nonzero multiple of the identity; in particular the operator identity
`[x,[H,x]] = (ħ²/m)·1` of `H = p²/2m + V(x)` cannot hold. The TRK hypothesis is therefore stated
for the reference-state expectation only. -/
theorem doubleCommutator_ne_smul_one [Nonempty ι] (H x : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0) :
    ⁅x, ⁅H, x⁆⁆ ≠ c • (1 : Matrix ι ι ℂ) := by
  sorry

/-- **SP-06.4 · Oscillator-strength sum as a double-commutator expectation.** For Hermitian `x`,
any reference level `g` and any real `m, ħ`,
`Σ_{n≠g} f_n = (m/ħ²) Re ⟨g|[x,[H,x]]|g⟩`. -/
theorem sum_oscillatorStrength_eq (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) (hx : x.IsHermitian)
    (g : ι) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e x g n =
      m / ħ ^ 2 * (⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g).re := by
  sorry

omit [Fintype ι] in
/-- **SP-06.5 · Absorption strengths from the ground state are nonnegative.** If `g` is a
non-degenerate ground state and `m ≥ 0`, then `f_n ≥ 0` for every level `n`. -/
theorem oscillatorStrength_nonneg (m ħ : ℝ) (hm : 0 ≤ m) (e : ι → ℝ) (x : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (n : ι) : 0 ≤ oscillatorStrength m ħ e x g n := by
  sorry

/-- **SP-06.6 · Thomas–Reiche–Kuhn sum rule.** For Hermitian `x`, `m ≠ 0`, `ħ ≠ 0`, if the
reference state carries the canonical double-commutator value
`⟨g|[x,[H,x]]|g⟩ = ħ²/m` (that of `H = p²/2m + V(x)`), then `Σ_{n≠g} f_n = 1`. -/
theorem trk_sum_rule (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ) (x : Matrix ι ι ℂ)
    (hx : x.IsHermitian) (g : ι)
    (hTRK : ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ)) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e x g n = 1 := by
  sorry

/-- **SP-06.7 · Each ground-state oscillator strength lies in `[0, 1]`.** Under the TRK hypothesis
of SP-06.6, a non-degenerate ground state and `m > 0`, every `f_n` satisfies `0 ≤ f_n ≤ 1`. -/
theorem oscillatorStrength_le_one (m ħ : ℝ) (hm : 0 < m) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (x : Matrix ι ι ℂ) (hx : x.IsHermitian) (g : ι) (hGround : IsSimpleGround e g)
    (hTRK : ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ)) (n : ι) :
    0 ≤ oscillatorStrength m ħ e x g n ∧ oscillatorStrength m ħ e x g n ≤ 1 := by
  sorry

/-- **SP-06.8 · Polarizability from oscillator strengths (link to RS-02).** For a Hermitian dipole
component `μ_a` (unit charge), `m ≠ 0`, `ħ ≠ 0`, the diagonal sum-over-states polarizability of RS-02
is `α_aa = (ħ²/m) Σ_{n≠g} f_n / (E_n − E_g)²`, with `f_n` the oscillator strengths of `μ_a`. -/
theorem sosPolarizability_diag_eq_oscillatorStrength [Fintype κ] (m ħ : ℝ) (hm : m ≠ 0)
    (hħ : ħ ≠ 0) (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (a : κ) (ha : (μ a).IsHermitian) :
    sosPolarizability e μ g a a =
      ħ ^ 2 / m * ∑ n ∈ Finset.univ.erase g,
        oscillatorStrength m ħ e (μ a) g n / (e n - e g) ^ 2 := by
  sorry

end Coelestis.Spectroscopy
