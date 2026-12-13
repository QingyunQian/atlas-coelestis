import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# DD-03 · Equilibrium vacancy concentration (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/VacancyConcentration.lean`, under
the same names. Catalogue id DD-03.

**Proof sketch.** Differentiate term by term with `d/dx (x log x) = log x + 1`: the two `+1` terms
cancel and `G'(n) = g_f − kT (log (N+n) − log n) = g_f + kT log (n/(N+n))`. Because `kT > 0` and
`log` is a bijection from the positive reals onto `ℝ`, `G'(n) = 0` exactly when
`n/(N+n) = e^{−g_f/kT}`. With `q = e^{−g_f/kT} < 1` (from `g_f > 0`), `n = q (N+n)` is solved
uniquely by `n* = N q/(1 − q) > 0`. The fraction `n/(N+n)` is strictly increasing in `n`, so `G'`
is negative on `(0, n*)` and positive on `(n*, ∞)`. Hence `G` is strictly decreasing on `(0, n*]`
and strictly increasing on `[n*, ∞)`, and `n*` is the strict global minimum on `n > 0`.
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
  have hNn : 0 < N + n := by linarith
  have h1 : HasDerivAt (fun m : ℝ => (N + m) * Real.log (N + m)) (Real.log (N + n) + 1) n := by
    have := (Real.hasDerivAt_mul_log hNn.ne').comp n ((hasDerivAt_id n).const_add N)
    simpa [Function.comp_def] using this
  have h2 := Real.hasDerivAt_mul_log hn.ne'
  have h := (((hasDerivAt_id n).mul_const gf).sub
    (((h1.sub h2).sub_const (N * Real.log N)).const_mul kT))
  convert h using 1
  · funext m
    simp [configFreeEnergy]
  · rw [Real.log_div hn.ne' hNn.ne']
    ring

/-- Stationarity: `G'(n) = 0` exactly when the vacancy site fraction is `e^{−g_f/kT}`. -/
theorem deriv_configFreeEnergy_eq_zero_iff {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (configFreeEnergy N kT gf) n = 0 ↔ n / (N + n) = Real.exp (-gf / kT) := by
  have hr : 0 < n / (N + n) := div_pos hn (by linarith)
  rw [(hasDerivAt_configFreeEnergy (gf := gf) hN hn).deriv]
  constructor
  · intro h
    have hlog : Real.log (n / (N + n)) = -gf / kT := by
      field_simp
      linarith
    rw [← hlog, Real.exp_log hr]
  · intro h
    rw [h, Real.log_exp]
    field_simp
    ring

/-- The Boltzmann factor of a positive formation energy is below one. -/
private theorem boltzmann_lt_one {kT gf : ℝ} (hkT : 0 < kT) (hgf : 0 < gf) :
    Real.exp (-gf / kT) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hgf) hkT)

/-- For a positive formation energy the equilibrium vacancy number is positive. -/
theorem equilibriumVacancies_pos {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    0 < equilibriumVacancies N kT gf := by
  have hq := boltzmann_lt_one hkT hgf
  exact div_pos (mul_pos hN (Real.exp_pos _)) (by linarith)

/-- **Equilibrium vacancy fraction.** `n*/(N + n*) = e^{−g_f/kT}` exactly. -/
theorem equilibriumVacancies_fraction {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    equilibriumVacancies N kT gf / (N + equilibriumVacancies N kT gf) = Real.exp (-gf / kT) := by
  have hq := boltzmann_lt_one hkT hgf
  unfold equilibriumVacancies
  generalize Real.exp (-gf / kT) = q at hq ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  have hsum : N + N * q / (1 - q) = N / (1 - q) := by
    field_simp
    ring
  rw [hsum, div_div_div_cancel_right₀ h1q]
  field_simp

/-- Uniqueness: `n*` is the only stationary point of `G` on `n > 0`. -/
theorem deriv_configFreeEnergy_eq_zero_iff_eq {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hgf : 0 < gf) (hn : 0 < n) :
    deriv (configFreeEnergy N kT gf) n = 0 ↔ n = equilibriumVacancies N kT gf := by
  rw [deriv_configFreeEnergy_eq_zero_iff hN hkT hn]
  have hq := boltzmann_lt_one hkT hgf
  have hNn : N + n ≠ 0 := by linarith
  unfold equilibriumVacancies
  generalize Real.exp (-gf / kT) = q at hq ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  rw [div_eq_iff hNn, eq_div_iff h1q]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- `n/(N+n)` is strictly increasing on `n > 0`. -/
private theorem fraction_lt {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a < b) :
    a / (N + a) < b / (N + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Sign of the derivative relative to `n*`. -/
private theorem deriv_sign {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf)
    (hn : 0 < n) :
    (equilibriumVacancies N kT gf < n → 0 < deriv (configFreeEnergy N kT gf) n) ∧
    (n < equilibriumVacancies N kT gf → deriv (configFreeEnergy N kT gf) n < 0) := by
  have hs := equilibriumVacancies_pos hN hkT hgf
  have hfr := equilibriumVacancies_fraction hN hkT hgf
  have hr : 0 < n / (N + n) := div_pos hn (by linarith)
  rw [(hasDerivAt_configFreeEnergy (gf := gf) hN hn).deriv]
  have key : gf + kT * (-gf / kT) = 0 := by field_simp; ring
  constructor
  · intro hlt
    have h := fraction_lt hN hs hlt
    rw [hfr] at h
    have := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    nlinarith
  · intro hlt
    have h := fraction_lt hN hn hlt
    rw [hfr] at h
    have := Real.log_lt_log hr h
    rw [Real.log_exp] at this
    nlinarith

/-- **Minimum.** Every other positive vacancy number has strictly larger Gibbs energy than `n*`. -/
theorem configFreeEnergy_lt {N kT gf n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf)
    (hn : 0 < n) (hne : n ≠ equilibriumVacancies N kT gf) :
    configFreeEnergy N kT gf (equilibriumVacancies N kT gf) < configFreeEnergy N kT gf n := by
  set s := equilibriumVacancies N kT gf with hs_def
  have hs : 0 < s := equilibriumVacancies_pos hN hkT hgf
  have hcont : ∀ D : Set ℝ, D ⊆ Ioi 0 → ContinuousOn (configFreeEnergy N kT gf) D :=
    fun D hD x hx =>
      (hasDerivAt_configFreeEnergy (gf := gf) hN (hD hx)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hD : Icc n s ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hn hx.1
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc n s) (hcont _ hD) (by
      intro x hx
      rw [interior_Icc] at hx
      exact (deriv_sign hN hkT hgf (hn.trans hx.1)).2 hx.2)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hD : Ici s ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hs hx
    have hmono := strictMonoOn_of_deriv_pos (convex_Ici s) (hcont _ hD) (by
      intro x hx
      rw [interior_Ici] at hx
      exact (deriv_sign hN hkT hgf (hs.trans hx)).1 hx)
    exact hmono (mem_Ici.mpr le_rfl) hgt.le hgt

/-- `n*` minimizes `G` over all positive vacancy numbers. -/
theorem configFreeEnergy_isMinOn {N kT gf : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hgf : 0 < gf) :
    IsMinOn (configFreeEnergy N kT gf) (Ioi 0) (equilibriumVacancies N kT gf) := by
  intro n hn
  by_cases hne : n = equilibriumVacancies N kT gf
  · subst hne; exact le_refl (configFreeEnergy N kT gf _)
  · exact (configFreeEnergy_lt hN hkT hgf hn hne).le

end Coelestis.DefectsDiffusion
