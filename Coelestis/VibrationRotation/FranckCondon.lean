import BosonicLean.Fock.Ladder
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# VR-08 · Franck–Condon principle: Poisson factors of displaced oscillators (proof)

**Theory.** In an electronic transition the nuclei do not move while the electron jumps
(Franck 1926; Condon 1926), so the intensity of the band ending in vibrational level `n′` is
proportional to `|μ_el|² |⟨n′|0⟩|²`, the squared overlap of the initial vibrational ground state
`|0⟩` with the final vibrational state `|n′⟩` (the Franck–Condon factor). For two harmonic
potential curves with the **same frequency** whose minima are displaced by `d` (dimensionless
normal coordinate, natural units `ħ = m = ω = 1`), the initial ground state is a coherent state
of the final oscillator and the Franck–Condon factors form a Poisson distribution
`|⟨n′|0⟩|² = e^{-S} S^{n′} / n′!` with Huang–Rhys factor `S = d² / 2`. They sum to `1` and the
mean number of final-state vibrational quanta is `S` (and so is the variance).

**Setting (the model, stated explicitly).**
* One vibrational mode. States are coefficient families in the number basis `|n′⟩` of the
  *final* (upper) oscillator: BosonicLean's formal Fock space `FormalFock Unit ℂ` with one mode
  `()`, the coefficient of `|n′⟩` being `ψ.coeff (Finsupp.single () n′)`. Its ladder operators
  `annihilate ()` and `create ()` (`a′|n′⟩ = √n′ |n′-1⟩`, `a′†|n′⟩ = √(n′+1) |n′+1⟩`, the VR-03
  import) are reused, not redefined.
* Dimensionless position and momentum of the final oscillator, measured from its own minimum:
  `X = (a′ + a′†)/√2`, `P = -i (a′ - a′†)/√2` (`oscPosition`, `oscMomentum`).
* **Equal frequencies, displacement `d`:** the initial (lower) oscillator has the same frequency
  and its minimum at `X = -d`, so its lowering operator is `b = (X + d + iP)/√2`
  (`lowerLowering d`). Its vibrational ground state `|0⟩` is a state `ψ` with `b ψ = 0`, normalized
  by `Σ_{n′} |⟨n′|0⟩|² = 1` (a `HasSum` hypothesis, so `ψ` is square-summable).
* **Condon approximation:** the electronic transition dipole is taken to be independent of the
  nuclear coordinate, so the relative intensities of the vibronic bands are exactly the
  Franck–Condon factors `|⟨n′|0⟩|²`. This is the physical reading of the result; the Lean
  statements are about the overlaps themselves.
* Sign convention: displacing the final minimum by `+d` instead of `-d` changes `α = -d/√2` to
  `+d/√2` and leaves every Franck–Condon factor unchanged (they depend on `S = d²/2` only).

**What is assumed and what is derived.** Assumed: the harmonic, equal-frequency, displaced model
above (encoded in the definition of `lowerLowering`) and the normalization of `|0⟩`. Derived:
`b = a′ + d/√2` (`lowerLowering_eq`), so `a′|0⟩ = -(d/√2)|0⟩`, i.e. `|0⟩` is a coherent state of
the final oscillator; every normalized solution of `b ψ = 0` has `|⟨n′|0⟩|² = e^{-S} S^{n′}/n′!`
(`franckCondon`, uniqueness up to phase); the explicit coherent state `fcAmplitude d` with
`⟨n′|0⟩ = e^{-S/2} αⁿ′ / √n′!`, `α = -d/√2`, solves `b ψ = 0` (`lowerLowering_fcAmplitude`); its
factors are Poisson (`fcFactor_eq_poisson`), sum to `1` (`fcFactor_hasSum_one`, a consequence,
not an assumption), have mean `S` (`fcFactor_mean`) and variance `S` (`fcFactor_variance`).

**Not covered.** Different frequencies in the two states (frequency change, Duschinsky
rotation, several modes), thermal populations of initial vibrational levels (`T > 0`), non-Condon
(Herzberg–Teller) coordinate dependence of the transition dipole, anharmonic potentials, line
shapes, and the derivation of the harmonic potentials from the Born–Oppenheimer approximation
(QM-09). The canonical commutation relation of the reused ladder operators is BosonicLean's
`lie_annihilate_create`; it is not needed here.

**Proof sketch.** `b = a′ + d/√2` is algebra with `i·(-i) = 1` and `√2·√2 = 2`. From `b ψ = 0`
the coefficients obey `√(n+1) c_{n+1} = α c_n`, so `c_n = c_0 αⁿ/√n!` by induction and
`|c_n|² = |c_0|² Sⁿ/n!`; the exponential series `Σ Sⁿ/n! = e^S` (Mathlib) and the normalization
force `|c_0|² = e^{-S}`. The moments follow from the factorial moments
`Σ n(n-1)…(n-k+1) e^{-S}Sⁿ/n! = S^k`, obtained by shifting the summation index by `k`.

Proofs of the statements in `CoelestisStatements/VibrationRotation/FranckCondon.lean`, under the
same names. Catalogue id VR-08. Reused: BosonicLean's one-mode ladder operators
(`BosonicLean.Fock.FormalFock.annihilate`, `create`; VR-03) and Mathlib's exponential series.
-/

namespace Coelestis.VibrationRotation

open Complex BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Dimensionless position `X = (a′ + a′†)/√2` of the final oscillator, from its minimum. -/
noncomputable def oscPosition (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (annihilate () ψ + create () ψ)

/-- Dimensionless momentum `P = -i (a′ - a′†)/√2` of the final oscillator. -/
noncomputable def oscMomentum (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  (-I * (Real.sqrt 2 : ℂ)⁻¹) • (annihilate () ψ - create () ψ)

/-- Lowering operator `b = (X + d + iP)/√2` of the initial oscillator: same frequency, minimum
at `X = -d` in the final oscillator's coordinate. -/
noncomputable def lowerLowering (d : ℝ) (ψ : FormalFock Unit ℂ) : FormalFock Unit ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (oscPosition ψ + (d : ℂ) • ψ + I • oscMomentum ψ)

/-- Huang–Rhys factor `S = d²/2` (natural units). -/
noncomputable def huangRhys (d : ℝ) : ℝ := d ^ 2 / 2

/-- The coherent state `⟨n′|0⟩ = e^{-S/2} αⁿ′/√n′!` with `α = -d/√2`, as a one-mode Fock state. -/
noncomputable def fcAmplitude (d : ℝ) : FormalFock Unit ℂ :=
  ⟨fun m => (Real.exp (-huangRhys d / 2) * (-(d / Real.sqrt 2)) ^ m () /
    Real.sqrt (m ()).factorial : ℝ)⟩

/-- Franck–Condon factor `|⟨n′|0⟩|²` of the coherent state `fcAmplitude d`. -/
noncomputable def fcFactor (d : ℝ) (n : ℕ) : ℝ :=
  ‖(fcAmplitude d).coeff (Finsupp.single () n)‖ ^ 2

private lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : (0:ℝ) < Real.sqrt 2 := by positivity
  exact_mod_cast this.ne'

private lemma sqrt2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- **Displaced lowering operator.** `b = a′ + d/√2`: the two oscillators differ by a constant
shift of the ladder operator (equal frequencies). -/
theorem lowerLowering_eq (d : ℝ) (ψ : FormalFock Unit ℂ) :
    lowerLowering d ψ = annihilate () ψ + ((d / Real.sqrt 2 : ℝ) : ℂ) • ψ := by
  ext m
  simp only [lowerLowering, oscPosition, oscMomentum, coeff_smul, coeff_add, coeff_sub,
    smul_eq_mul]
  generalize (annihilate () ψ).coeff m = A
  generalize (create () ψ).coeff m = C
  have h2 := sqrt2_ne
  push_cast
  field_simp
  have hI : I * I = -1 := I_mul_I
  linear_combination (-(A - C)) * hI - A * sqrt2_mul

private lemma single_succ (n : ℕ) :
    Finsupp.single () n + Finsupp.single () 1 = Finsupp.single () (n + 1) :=
  (Finsupp.single_add () n 1).symm

private lemma single_apply_unit (n : ℕ) : (Finsupp.single () n) () = n := Finsupp.single_eq_same

private lemma sq_div_sqrt2 (d : ℝ) : (-(d / Real.sqrt 2)) ^ 2 = huangRhys d := by
  rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), huangRhys]

/-- **Poisson Franck–Condon factors.** `|⟨n′|0⟩|² = e^{-S} S^{n′}/n′!`. -/
theorem fcFactor_eq_poisson (d : ℝ) (n : ℕ) :
    fcFactor d n = Real.exp (-huangRhys d) * huangRhys d ^ n / n.factorial := by
  unfold fcFactor fcAmplitude
  simp only [single_apply_unit]
  have hf : (0:ℝ) ≤ n.factorial := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt hf,
    ← pow_mul, mul_comm n 2, pow_mul, sq_div_sqrt2, ← Real.exp_natCast_mul]
  norm_num
  ring_nf

/-- The Poisson weights `e^{-S} Sⁿ/n!` sum to `1` (exponential series). -/
theorem poisson_hasSum (S : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-S) * S ^ n / n.factorial) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp S).mul_left (Real.exp (-S))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  simpa [mul_div_assoc] using h

/-- **Sum rule.** `Σ_{n′} |⟨n′|0⟩|² = 1`. -/
theorem fcFactor_hasSum_one (d : ℝ) : HasSum (fcFactor d) 1 := by
  convert poisson_hasSum (huangRhys d) using 1
  funext n
  exact fcFactor_eq_poisson d n

private lemma poisson_shift (S : ℝ) (k n : ℕ) :
    (((n + k).descFactorial k : ℕ) : ℝ) * (Real.exp (-S) * S ^ (n + k) / (n + k).factorial) =
      S ^ k * (Real.exp (-S) * S ^ n / n.factorial) := by
  have hf : ((n + k).factorial : ℝ) = ((n + k).descFactorial k : ℝ) * n.factorial := by
    rw [← Nat.cast_mul, mul_comm, ← Nat.factorial_mul_descFactorial (by omega : k ≤ n + k)]
    simp
  have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (((n + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [hf, pow_add]
  field_simp

/-- Factorial moments of the Poisson weights: `Σ n(n-1)…(n-k+1) e^{-S}Sⁿ/n! = S^k`. -/
theorem poisson_factorialMoment (S : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => ((n.descFactorial k : ℕ) : ℝ) *
      (Real.exp (-S) * S ^ n / n.factorial)) (S ^ k) := by
  have h := (poisson_hasSum S).mul_left (S ^ k)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ Finset.range k, ((i.descFactorial k : ℕ) : ℝ) *
      (Real.exp (-S) * S ^ i / i.factorial) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    simp
  rw [hz, sub_zero]
  simpa only [poisson_shift] using h

/-- **Mean vibrational quantum number.** `Σ_{n′} n′ |⟨n′|0⟩|² = S`. -/
theorem fcFactor_mean (d : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * fcFactor d n) (huangRhys d) := by
  simpa [fcFactor_eq_poisson] using poisson_factorialMoment (huangRhys d) 1

/-- **Variance.** `Σ_{n′} (n′ - S)² |⟨n′|0⟩|² = S`. -/
theorem fcFactor_variance (d : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) - huangRhys d) ^ 2 * fcFactor d n) (huangRhys d) := by
  set S := huangRhys d
  have h0 := fcFactor_hasSum_one d
  have h1 := fcFactor_mean d
  have h2 : HasSum (fun n : ℕ => ((n.descFactorial 2 : ℕ) : ℝ) * fcFactor d n) (S ^ 2) := by
    simpa [fcFactor_eq_poisson] using poisson_factorialMoment S 2
  have h := ((h2.add (h1.mul_left (1 - 2 * S))).add (h0.mul_left (S ^ 2)))
  convert h using 1
  · funext n
    rcases n with _ | _ | n
    · simp
    · simp; ring
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      ring
  · ring

private lemma sqrt_factorial_succ (n : ℕ) :
    Real.sqrt ((n + 1).factorial) = Real.sqrt (n + 1) * Real.sqrt n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; ring_nf

/-- **The displaced ground state is a coherent state.** `fcAmplitude d` is annihilated by the
initial oscillator's lowering operator `b`. -/
theorem lowerLowering_fcAmplitude (d : ℝ) : lowerLowering d (fcAmplitude d) = 0 := by
  rw [lowerLowering_eq]
  ext m
  obtain ⟨n, rfl⟩ : ∃ n, m = Finsupp.single () n := ⟨m (), by ext; simp⟩
  simp only [coeff_add, coeff_annihilate, coeff_smul, coeff_zero, smul_eq_mul, sqrtC,
    single_apply_unit, single_succ]
  unfold fcAmplitude
  simp only [single_apply_unit]
  generalize d / Real.sqrt 2 = β
  have hf' : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (0:ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0:ℝ) < Real.sqrt n.factorial := Real.sqrt_pos.mpr hf'
  rw [sqrt_factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- Coefficients of an eigenvector of `a′` with eigenvalue `α`: `c_n = c_0 αⁿ/√n!`. -/
theorem eigen_coeff (α : ℂ) (v : ℕ → ℂ)
    (hEig : ∀ n : ℕ, (Real.sqrt ((n : ℝ) + 1) : ℂ) * v (n + 1) = α * v n) (n : ℕ) :
    v n = v 0 * α ^ n / (Real.sqrt n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hEig n
    have h1 : (0:ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
    have h2 : (0:ℝ) < Real.sqrt n.factorial :=
      Real.sqrt_pos.mpr (by exact_mod_cast n.factorial_pos)
    have h1c : (Real.sqrt (n + 1) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have h2c : (Real.sqrt n.factorial : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [sqrt_factorial_succ]
    push_cast at h ⊢
    rw [ih] at h
    field_simp at h ⊢
    linear_combination h

/-- **Franck–Condon principle for equal-frequency displaced oscillators.** Every normalized
ground state `ψ` of the initial oscillator (`b ψ = 0`, `Σ |⟨n′|ψ⟩|² = 1`) has Franck–Condon
factors `|⟨n′|ψ⟩|² = e^{-S} S^{n′}/n′!` with `S = d²/2`. -/
theorem franckCondon (d : ℝ) (ψ : FormalFock Unit ℂ) (hVac : lowerLowering d ψ = 0)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (n : ℕ) :
    ‖ψ.coeff (Finsupp.single () n)‖ ^ 2 =
      Real.exp (-huangRhys d) * huangRhys d ^ n / n.factorial := by
  set v : ℕ → ℂ := fun n => ψ.coeff (Finsupp.single () n) with hv
  change ‖v n‖ ^ 2 = _
  change HasSum (fun n => ‖v n‖ ^ 2) 1 at hNorm
  set α : ℂ := ((-(d / Real.sqrt 2) : ℝ) : ℂ)
  have hEig : ∀ m : ℕ, (Real.sqrt ((m : ℝ) + 1) : ℂ) * v (m + 1) = α * v m := by
    intro m
    have := congrArg (fun φ : FormalFock Unit ℂ => φ.coeff (Finsupp.single () m)) hVac
    simp only [lowerLowering_eq, coeff_add, coeff_annihilate, coeff_smul, coeff_zero,
      smul_eq_mul, sqrtC, single_apply_unit, single_succ] at this
    simp only [α, hv]
    push_cast at this ⊢
    linear_combination this
  have hα : ‖α‖ ^ 2 = huangRhys d := by
    simp only [α, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_div_sqrt2]
  have hnorm : ∀ m, ‖v m‖ ^ 2 = ‖v 0‖ ^ 2 * (huangRhys d ^ m / m.factorial) := by
    intro m
    have hf : (0:ℝ) ≤ m.factorial := by positivity
    have hn : ‖(Real.sqrt m.factorial : ℂ)‖ = Real.sqrt m.factorial := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [eigen_coeff α v hEig m, norm_div, norm_mul, norm_pow, hn, div_pow, mul_pow,
      Real.sq_sqrt hf, ← pow_mul, mul_comm m 2, pow_mul, hα]
    ring
  have hc : ‖v 0‖ ^ 2 = Real.exp (-huangRhys d) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (huangRhys d)).mul_left (‖v 0‖ ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    simp_rw [← hnorm] at h
    have := h.unique hNorm
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [hnorm, hc]
  ring

end Coelestis.VibrationRotation
