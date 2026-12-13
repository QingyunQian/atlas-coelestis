import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# DD-03 · Equilibrium vacancy concentration (statement)

**Theory.** A crystal of `N` atoms holding `n` vacancies has Gibbs energy
`G(n) = n g_f − kT ln W(n)` relative to the perfect crystal, where `g_f` is the Gibbs energy to
form one vacancy and `W(n)` counts the arrangements of `n` vacancies among `N + n` sites.
For the Stirling model below, minimizing `G` over `n` gives the equilibrium vacancy fraction
`n/(N+n) = e^{−g_f/kT}`. This is a result of the stated counting convention; it is not asserted
here as a formula verified against Frenkel's original paper.

**Setting: continuum ideal-mixing (Stirling) form.** The configurational entropy
`k ln C(N+n, n)` is replaced by its Stirling form
`k [(N+n) ln(N+n) − n ln n − N ln N]`, and `n` is treated as a real variable:
`G(n) = n g_f − kT [(N+n) ln(N+n) − n ln n − N ln N]` for real `n > 0`.

**Assumptions** (all explicit hypotheses of the theorems): `N > 0`, thermal energy `kT > 0`,
`g_f` real; for the equilibrium value `n* = N e^{−g_f/kT}/(1 − e^{−g_f/kT})` also `g_f > 0`
(otherwise `e^{−g_f/kT} ≥ 1` and `G` has no stationary point). `g_f` is treated as a constant
independent of `n` (non-interacting vacancies).

**Results.**
* `G'(n) = g_f + kT ln(n/(N+n))` for `n > 0`;
* the stationarity condition `G'(n) = 0` holds exactly when `n/(N+n) = e^{−g_f/kT}`, and, for
  `g_f > 0`, exactly when `n = n*`;
* `n* > 0`, `n*/(N + n*) = e^{−g_f/kT}` exactly, and `n*` is the strict global minimum of `G` on
  `n > 0`.

The familiar `n/N ≈ e^{−g_f/kT}` is the dilute approximation `n* ≪ N` of the exact identity
`n*/(N + n*) = e^{−g_f/kT}`; it is not stated as a theorem.

**Not covered here.** The exact combinatorial `ln C(N+n, n)` (only its Stirling form is used);
the split `g_f = h_f − T s_f` into formation enthalpy and vibrational formation entropy, which
gives `n/N ≈ e^{s_f/k} e^{−h_f/kT}` (here `g_f` is a single given number); divacancies and other
vacancy clusters or interactions; Frenkel and Schottky pairs (DD-04).
Also not covered is the alternative fixed-site convention with `N` total lattice sites and
`C(N, n)` configurations; its stationary fraction is `n/N = q/(1+q)`, where
`q = e^{−g_f/kT}`. Both conventions approach `q` in the dilute limit, but their exact formulas
and meanings of `N` differ.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/VacancyConcentration.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Real Set

/-- Stirling (ideal-mixing) Gibbs energy of `n` vacancies in a crystal of `N` atoms, relative to
the perfect crystal, with formation Gibbs energy `gf` and thermal energy `kT`. -/
noncomputable def configFreeEnergy (N kT gf : ℝ) (n : ℝ) : ℝ :=
  n * gf - kT * ((N + n) * Real.log (N + n) - n * Real.log n - N * Real.log N)

/-- Equilibrium vacancy number `n* = N e^{−g_f/kT} / (1 − e^{−g_f/kT})`. -/
noncomputable def equilibriumVacancies (N kT gf : ℝ) : ℝ :=
  N * Real.exp (-gf / kT) / (1 - Real.exp (-gf / kT))

/-- The derivative of the Stirling Gibbs energy is `G'(n) = g_f + kT ln(n/(N+n))`. -/
theorem hasDerivAt_configFreeEnergy {N kT gf n : ℝ} (hN : 0 < N) (hn : 0 < n) :
    HasDerivAt (configFreeEnergy N kT gf) (gf + kT * Real.log (n / (N + n))) n := by
  sorry

/-- Stationarity: `G'(n) = 0` exactly when the vacancy site fraction is `e^{−g_f/kT}`. -/
theorem deriv_configFreeEnergy_eq_zero_iff {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (configFreeEnergy N kT gf) n = 0 ↔ n / (N + n) = Real.exp (-gf / kT) := by
  sorry

/-- For a positive formation energy the equilibrium vacancy number is positive. -/
theorem equilibriumVacancies_pos {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    0 < equilibriumVacancies N kT gf := by
  sorry

/-- **Equilibrium vacancy fraction.** `n*/(N + n*) = e^{−g_f/kT}` exactly. -/
theorem equilibriumVacancies_fraction {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    equilibriumVacancies N kT gf / (N + equilibriumVacancies N kT gf) = Real.exp (-gf / kT) := by
  sorry

/-- Uniqueness: `n*` is the only stationary point of `G` on `n > 0`. -/
theorem deriv_configFreeEnergy_eq_zero_iff_eq {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hgf : 0 < gf) (hn : 0 < n) :
    deriv (configFreeEnergy N kT gf) n = 0 ↔ n = equilibriumVacancies N kT gf := by
  sorry

/-- **Minimum.** Every other positive vacancy number has strictly larger Gibbs energy than `n*`. -/
theorem configFreeEnergy_lt {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf)
    (hn : 0 < n) (hne : n ≠ equilibriumVacancies N kT gf) :
    configFreeEnergy N kT gf (equilibriumVacancies N kT gf) < configFreeEnergy N kT gf n := by
  sorry

/-- `n*` minimizes `G` over all positive vacancy numbers. -/
theorem configFreeEnergy_isMinOn {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    IsMinOn (configFreeEnergy N kT gf) (Ioi 0) (equilibriumVacancies N kT gf) := by
  sorry

end Coelestis.DefectsDiffusion
