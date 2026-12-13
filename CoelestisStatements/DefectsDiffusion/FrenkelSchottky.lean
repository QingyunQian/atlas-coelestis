import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# DD-04 · Frenkel and Schottky pair concentrations (statement)

**Theory.** Thermal point defects in an ionic or covalent crystal form in pairs. A *Frenkel pair*
is an atom moved from a lattice site to an interstitial site; a *Schottky pair* is one cation and
one anion vacancy. Minimizing the Gibbs energy `G(n) = nE − kT ln W(n)` of `n` pairs with formation
energy `E` gives the textbook results `n ≈ √(NN') e^{−E/2kT}` (Frenkel) and `n ≈ N e^{−E/2kT}`
(Schottky); the factor `1/2` in the exponent comes from the two defects created per pair. This
file states the exact stationarity conditions of a Stirling model and the dilute forms as bounds;
it does not assert any formula as verified against the original papers.

**Setting: continuum ideal-mixing (Stirling) form, real `n`.**
* *Frenkel.* `N` lattice sites and `N'` interstitial sites, both fixed; `n` vacancies on the
  lattice sites and `n` interstitials on the interstitial sites, so `W = C(N,n) C(N',n)`. With
  Stirling's form `ln C(M,n) ≈ M ln M − n ln n − (M−n) ln(M−n)`,
  `G(n) = nE − kT [N ln N − n ln n − (N−n) ln(N−n) + N' ln N' − n ln n − (N'−n) ln(N'−n)]`
  on `0 < n < min N N'`.
* *Schottky.* A crystal of `N` cations and `N` anions; `n` vacancies on each sublattice, so each
  sublattice has `N + n` sites (the fixed-atom convention of DD-03) and `W = C(N+n,n)²`:
  `G(n) = nE − 2kT [(N+n) ln(N+n) − n ln n − N ln N]` for `n > 0`.

**Assumptions** (explicit hypotheses of the theorems): `N, N' > 0`, thermal energy `kT > 0`.
The pair energy `E` is a single real number independent of `n` (non-interacting defects) and of
temperature. Vibrational formation entropy is omitted; including it as a factor `e^{s/k}` amounts to
replacing `E` by the formation Gibbs energy `E − Ts`, which this file allows since `E` is
arbitrary. For Frenkel pairs every real `E` gives a unique stationary point in `(0, min N N')`; for
Schottky pairs `E > 0` is required (otherwise `e^{−E/2kT} ≥ 1` and there is no stationary point).

**Results.**
* *Frenkel.* `G'(n) = E + kT ln(n²/((N−n)(N'−n)))`; `G'(n) = 0` exactly when
  `n²/((N−n)(N'−n)) = e^{−E/kT}` (mass action); every such `n` satisfies the dilute bound
  `n < √(NN') e^{−E/2kT}` (because `(N−n)(N'−n) < NN'`); the exact stationary point is
  `n* = 2qNN' / (q(N+N') + √(q²(N−N')² + 4qNN'))` with `q = e^{−E/kT}`, it lies in
  `(0, min N N')`, it is the only stationary point there, and it is the strict minimum of `G` there.
* *Schottky.* `G'(n) = E + 2kT ln(n/(N+n))`; `G'(n) = 0` exactly when `n/(N+n) = e^{−E/2kT}`,
  equivalently `(n/(N+n))² = e^{−E/kT}`; for `E > 0` the unique stationary point
  `n* = N e^{−E/2kT}/(1 − e^{−E/2kT})` is the strict global minimum on `n > 0`, and
  `n* > N e^{−E/2kT}`.

**Exact versus dilute.** The textbook `n ≈ √(NN') e^{−E/2kT}` and `n ≈ N e^{−E/2kT}` are the
dilute limits `n ≪ N, N'` of the exact identities above; here they appear only as the strict
bounds `n* < √(NN') e^{−E/2kT}` (Frenkel) and `n* > N e^{−E/2kT}` (Schottky).

**Not covered here.** The exact combinatorial `ln C` (only the Stirling form is used); charged
defects and electroneutrality with electrons and holes (DD-13); defect association and clustering;
the temperature dependence of `E`; unequal cation and anion site numbers; and the alternative
fixed-site convention for Schottky pairs (`C(N,n)²`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/FrenkelSchottky.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Real Set

/-! ## Frenkel pairs -/

/-- Stirling Gibbs energy of `n` Frenkel pairs: `n` vacancies on `N` lattice sites and `n`
interstitials on `N'` interstitial sites, formation energy `E` per pair, thermal energy `kT`. -/
noncomputable def frenkelFreeEnergy (N N' kT E : ℝ) (n : ℝ) : ℝ :=
  n * E - kT * ((N * Real.log N - n * Real.log n - (N - n) * Real.log (N - n)) +
    (N' * Real.log N' - n * Real.log n - (N' - n) * Real.log (N' - n)))

/-- Exact stationary number of Frenkel pairs,
`n* = 2qNN' / (q(N+N') + √(q²(N−N')² + 4qNN'))` with `q = e^{−E/kT}`. -/
noncomputable def frenkelPairs (N N' kT E : ℝ) : ℝ :=
  2 * Real.exp (-E / kT) * N * N' /
    (Real.exp (-E / kT) * (N + N') +
      Real.sqrt (Real.exp (-E / kT) ^ 2 * (N - N') ^ 2 + 4 * Real.exp (-E / kT) * N * N'))

/-- `G'(n) = E + kT ln (n²/((N−n)(N'−n)))` on `0 < n < min N N'`. -/
theorem hasDerivAt_frenkelFreeEnergy {N N' kT E n : ℝ} (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') :
    HasDerivAt (frenkelFreeEnergy N N' kT E)
      (E + kT * Real.log (n ^ 2 / ((N - n) * (N' - n)))) n := by
  sorry

/-- Stationarity: `G'(n) = 0` exactly when `n²/((N−n)(N'−n)) = e^{−E/kT}`. -/
theorem deriv_frenkelFreeEnergy_eq_zero_iff {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n)
    (hnN : n < N) (hnN' : n < N') :
    deriv (frenkelFreeEnergy N N' kT E) n = 0 ↔
      n ^ 2 / ((N - n) * (N' - n)) = Real.exp (-E / kT) := by
  sorry

/-- **Dilute bound.** A stationary number of Frenkel pairs satisfies
`n < √(NN') e^{−E/2kT}`. -/
theorem frenkel_stationary_lt {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') (hstat : deriv (frenkelFreeEnergy N N' kT E) n = 0) :
    n < Real.sqrt (N * N') * Real.exp (-E / (2 * kT)) := by
  sorry

/-- The exact stationary number of Frenkel pairs is positive. -/
theorem frenkelPairs_pos {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    0 < frenkelPairs N N' kT E := by
  sorry

/-- The exact stationary number of Frenkel pairs is below `N`. -/
theorem frenkelPairs_lt_left {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E < N := by
  sorry

/-- The exact stationary number of Frenkel pairs is below `N'`. -/
theorem frenkelPairs_lt_right {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E < N' := by
  sorry

/-- **Frenkel mass action.** `n*²/((N−n*)(N'−n*)) = e^{−E/kT}` exactly. -/
theorem frenkelPairs_massAction {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E ^ 2 /
        ((N - frenkelPairs N N' kT E) * (N' - frenkelPairs N N' kT E)) =
      Real.exp (-E / kT) := by
  sorry

/-- **Uniqueness.** On `0 < n < min N N'` the only stationary point of `G` is `n*`. -/
theorem deriv_frenkelFreeEnergy_eq_zero_iff_eq {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n)
    (hnN : n < N) (hnN' : n < N') :
    deriv (frenkelFreeEnergy N N' kT E) n = 0 ↔ n = frenkelPairs N N' kT E := by
  sorry

/-- **Minimum.** On `0 < n < min N N'` every `n ≠ n*` has strictly larger Gibbs energy. -/
theorem frenkelFreeEnergy_lt {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') (hne : n ≠ frenkelPairs N N' kT E) :
    frenkelFreeEnergy N N' kT E (frenkelPairs N N' kT E) < frenkelFreeEnergy N N' kT E n := by
  sorry

/-- `n*` lies in `(0, min N N')` and minimizes the Frenkel Gibbs energy there. -/
theorem frenkelFreeEnergy_isMinOn {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') (hkT : 0 < kT) :
    frenkelPairs N N' kT E ∈ Ioo 0 (min N N') ∧
      IsMinOn (frenkelFreeEnergy N N' kT E) (Ioo 0 (min N N')) (frenkelPairs N N' kT E) := by
  sorry

/-! ## Schottky pairs -/

/-- Stirling Gibbs energy of `n` Schottky pairs (one cation and one anion vacancy each) in a crystal
of `N` cations and `N` anions, formation energy `E` per pair, thermal energy `kT`. -/
noncomputable def schottkyFreeEnergy (N kT E : ℝ) (n : ℝ) : ℝ :=
  n * E - 2 * kT * ((N + n) * Real.log (N + n) - n * Real.log n - N * Real.log N)

/-- Stationary number of Schottky pairs `n* = N e^{−E/2kT} / (1 − e^{−E/2kT})`. -/
noncomputable def schottkyPairs (N kT E : ℝ) : ℝ :=
  N * Real.exp (-E / (2 * kT)) / (1 - Real.exp (-E / (2 * kT)))

/-- `G'(n) = E + 2kT ln (n/(N+n))` for `n > 0`. -/
theorem hasDerivAt_schottkyFreeEnergy {N kT E n : ℝ} (hN : 0 < N) (hn : 0 < n) :
    HasDerivAt (schottkyFreeEnergy N kT E) (E + 2 * kT * Real.log (n / (N + n))) n := by
  sorry

/-- Stationarity: `G'(n) = 0` exactly when `n/(N+n) = e^{−E/2kT}`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ n / (N + n) = Real.exp (-E / (2 * kT)) := by
  sorry

/-- Stationarity in squared form: `G'(n) = 0` exactly when `(n/(N+n))² = e^{−E/kT}`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff_sq {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ (n / (N + n)) ^ 2 = Real.exp (-E / kT) := by
  sorry

/-- For a positive formation energy the stationary number of Schottky pairs is positive. -/
theorem schottkyPairs_pos {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    0 < schottkyPairs N kT E := by
  sorry

/-- **Schottky pair fraction.** `n*/(N + n*) = e^{−E/2kT}` exactly. -/
theorem schottkyPairs_fraction {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    schottkyPairs N kT E / (N + schottkyPairs N kT E) = Real.exp (-E / (2 * kT)) := by
  sorry

/-- **Dilute bound.** `n* > N e^{−E/2kT}`: the dilute form underestimates the exact one. -/
theorem schottkyPairs_gt_dilute {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    N * Real.exp (-E / (2 * kT)) < schottkyPairs N kT E := by
  sorry

/-- **Uniqueness.** `n*` is the only stationary point of `G` on `n > 0`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff_eq {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hE : 0 < E) (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ n = schottkyPairs N kT E := by
  sorry

/-- **Minimum.** Every other positive pair number has strictly larger Gibbs energy than `n*`. -/
theorem schottkyFreeEnergy_lt {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E)
    (hn : 0 < n) (hne : n ≠ schottkyPairs N kT E) :
    schottkyFreeEnergy N kT E (schottkyPairs N kT E) < schottkyFreeEnergy N kT E n := by
  sorry

/-- `n*` minimizes the Schottky Gibbs energy over all positive pair numbers. -/
theorem schottkyFreeEnergy_isMinOn {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    IsMinOn (schottkyFreeEnergy N kT E) (Ioi 0) (schottkyPairs N kT E) := by
  sorry

end Coelestis.DefectsDiffusion
