import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# DD-04 · Frenkel and Schottky pair concentrations (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/FrenkelSchottky.lean`, under the
same names. Catalogue id DD-04.

**Proof sketch.**
* *Frenkel.* Differentiate the Stirling entropy with `d/dx (x log x) = log x + 1`; the `+1` terms
  cancel and `G'(n) = E + kT log (n²/((N−n)(N'−n)))`. As `kT > 0` and `log` is a bijection onto `ℝ`,
  `G'(n) = 0` exactly when `n²/((N−n)(N'−n)) = q := e^{−E/kT}`. The ratio is strictly increasing on
  `(0, min N N')` (numerator up, positive denominator down), so a stationary point is unique and
  `G'` changes sign from negative to positive there; the mean-value theorem then makes it the
  strict minimum. The point is `n* = 2qNN' / (q(N+N') + √D)` with `D = q²(N−N')² + 4qNN'`, the
  rationalized positive root of `(1−q)n² + q(N+N')n − qNN' = 0`; `n* < N` because
  `√D > |q(N'−N)|`, and the same for `N'`. The dilute bound follows from
  `(N−n)(N'−n) < NN'` and `√(e^{−E/kT}) = e^{−E/2kT}`.
* *Schottky.* `G'(n) = E + 2kT log (n/(N+n))`, so `G'(n) = 0` exactly when
  `n/(N+n) = p := e^{−E/2kT}`, equivalently `(n/(N+n))² = p² = e^{−E/kT}`. For `E > 0`, `p < 1` and
  `n* = Np/(1−p)` is the unique solution; `n/(N+n)` is strictly increasing, which gives the sign
  change of `G'` and the strict global minimum on `n > 0`. Finally `Np/(1−p) > Np` as `0 < 1−p < 1`.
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
  have hA : 0 < N - n := by linarith
  have hB : 0 < N' - n := by linarith
  have hsub : ∀ M : ℝ, 0 < M - n →
      HasDerivAt (fun m : ℝ => (M - m) * Real.log (M - m)) (-(Real.log (M - n) + 1)) n := by
    intro M hM
    have := (Real.hasDerivAt_mul_log hM.ne').comp n ((hasDerivAt_id n).const_sub M)
    simpa [Function.comp_def] using this
  have h2 := Real.hasDerivAt_mul_log hn.ne'
  have hS := ((((hasDerivAt_const n (N * Real.log N)).sub h2).sub (hsub N hA)).add
    (((hasDerivAt_const n (N' * Real.log N')).sub h2).sub (hsub N' hB)))
  have h := ((hasDerivAt_id n).mul_const E).sub (hS.const_mul kT)
  convert h using 1
  · funext m
    simp [frenkelFreeEnergy]
  · rw [Real.log_div (by positivity) (by positivity), Real.log_mul hA.ne' hB.ne', Real.log_pow]
    push_cast
    ring

/-- Stationarity: `G'(n) = 0` exactly when `n²/((N−n)(N'−n)) = e^{−E/kT}`. -/
theorem deriv_frenkelFreeEnergy_eq_zero_iff {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n)
    (hnN : n < N) (hnN' : n < N') :
    deriv (frenkelFreeEnergy N N' kT E) n = 0 ↔
      n ^ 2 / ((N - n) * (N' - n)) = Real.exp (-E / kT) := by
  have hr : 0 < n ^ 2 / ((N - n) * (N' - n)) :=
    div_pos (by positivity) (mul_pos (by linarith) (by linarith))
  rw [(hasDerivAt_frenkelFreeEnergy (kT := kT) (E := E) hn hnN hnN').deriv]
  constructor
  · intro h
    have hlog : Real.log (n ^ 2 / ((N - n) * (N' - n))) = -E / kT := by
      field_simp
      linarith
    rw [← hlog, Real.exp_log hr]
  · intro h
    rw [h, Real.log_exp]
    field_simp
    ring

/-- **Dilute bound.** A stationary number of Frenkel pairs satisfies
`n < √(NN') e^{−E/2kT}`. -/
theorem frenkel_stationary_lt {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') (hstat : deriv (frenkelFreeEnergy N N' kT E) n = 0) :
    n < Real.sqrt (N * N') * Real.exp (-E / (2 * kT)) := by
  rw [deriv_frenkelFreeEnergy_eq_zero_iff hkT hn hnN hnN'] at hstat
  have hA : 0 < N - n := by linarith
  have hB : 0 < N' - n := by linarith
  have hsq : n ^ 2 = Real.exp (-E / kT) * ((N - n) * (N' - n)) := by
    rw [← hstat]; field_simp
  have hlt : n ^ 2 < Real.exp (-E / kT) * (N * N') := by
    rw [hsq]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    nlinarith
  have hexp : Real.exp (-E / kT) = Real.exp (-E / (2 * kT)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp; ring
  have hNN : 0 ≤ N * N' := by nlinarith
  calc n = Real.sqrt (n ^ 2) := (Real.sqrt_sq hn.le).symm
    _ < Real.sqrt (Real.exp (-E / kT) * (N * N')) :=
        Real.sqrt_lt_sqrt (by positivity) hlt
    _ = Real.sqrt (N * N') * Real.exp (-E / (2 * kT)) := by
        rw [hexp, mul_comm, Real.sqrt_mul hNN, Real.sqrt_sq (Real.exp_pos _).le]

/-- Algebraic facts about `frenkelPairs`, with `q = e^{−E/kT}` generalized. -/
private theorem frenkelPairs_facts {N N' q : ℝ} (hN : 0 < N) (hN' : 0 < N') (hq : 0 < q) :
    let s := Real.sqrt (q ^ 2 * (N - N') ^ 2 + 4 * q * N * N')
    let x := 2 * q * N * N' / (q * (N + N') + s)
    0 < x ∧ x < N ∧ x < N' ∧ x ^ 2 = q * ((N - x) * (N' - x)) := by
  intro s x
  have hD : 0 ≤ q ^ 2 * (N - N') ^ 2 + 4 * q * N * N' := by positivity
  have hs2 : s ^ 2 = q ^ 2 * (N - N') ^ 2 + 4 * q * N * N' := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : 0 < q * (N + N') + s := by positivity
  -- `s > |q (N − N')|`
  have hsbig : (q * (N - N')) ^ 2 < s ^ 2 := by
    rw [hs2]; nlinarith [mul_pos (mul_pos hq hN) hN']
  have habs : |q * (N - N')| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((q * (N - N')) ^ 2) < Real.sqrt (s ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsbig
      _ = s := Real.sqrt_sq hs0
  have h1 := (abs_lt.mp habs).1
  have h2 := (abs_lt.mp habs).2
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith
  · have hxd : x * (q * (N + N') + s) = 2 * q * N * N' := div_mul_cancel₀ _ hden.ne'
    have hNx : (N - x) * (q * (N + N') + s) = N * (q * (N - N') + s) := by
      rw [sub_mul, hxd]; ring
    have hN'x : (N' - x) * (q * (N + N') + s) = N' * (s - q * (N - N')) := by
      rw [sub_mul, hxd]; ring
    have key : (x * (q * (N + N') + s)) ^ 2 =
        q * (((N - x) * (q * (N + N') + s)) * ((N' - x) * (q * (N + N') + s))) := by
      rw [hxd, hNx, hN'x]
      linear_combination (-(q * N * N')) * hs2
    have hden2 : (q * (N + N') + s) ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hden2
    linear_combination key

/-- The exact stationary number of Frenkel pairs is positive. -/
theorem frenkelPairs_pos {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    0 < frenkelPairs N N' kT E :=
  (frenkelPairs_facts hN hN' (Real.exp_pos (-E / kT))).1

/-- The exact stationary number of Frenkel pairs is below `N`. -/
theorem frenkelPairs_lt_left {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E < N :=
  (frenkelPairs_facts hN hN' (Real.exp_pos (-E / kT))).2.1

/-- The exact stationary number of Frenkel pairs is below `N'`. -/
theorem frenkelPairs_lt_right {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E < N' :=
  (frenkelPairs_facts hN hN' (Real.exp_pos (-E / kT))).2.2.1

/-- **Frenkel mass action.** `n*²/((N−n*)(N'−n*)) = e^{−E/kT}` exactly. -/
theorem frenkelPairs_massAction {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelPairs N N' kT E ^ 2 /
        ((N - frenkelPairs N N' kT E) * (N' - frenkelPairs N N' kT E)) =
      Real.exp (-E / kT) := by
  obtain ⟨-, hlt, hlt', hsq⟩ := frenkelPairs_facts hN hN' (Real.exp_pos (-E / kT))
  have hden : (N - frenkelPairs N N' kT E) * (N' - frenkelPairs N N' kT E) ≠ 0 :=
    (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt')).ne'
  rw [div_eq_iff hden]
  exact hsq

/-- `n²/((N−n)(N'−n))` is strictly increasing on `0 < n < min N N'`. -/
private theorem frenkelRatio_lt {N N' a b : ℝ} (ha : 0 < a) (hab : a < b) (hbN : b < N)
    (hbN' : b < N') :
    a ^ 2 / ((N - a) * (N' - a)) < b ^ 2 / ((N - b) * (N' - b)) := by
  have hbA : 0 < N - b := by linarith
  have hbB : 0 < N' - b := by linarith
  have hden_b : 0 < (N - b) * (N' - b) := mul_pos hbA hbB
  have hden_lt : (N - b) * (N' - b) < (N - a) * (N' - a) := by nlinarith
  rw [div_lt_div_iff₀ (by linarith) hden_b]
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  calc a ^ 2 * ((N - b) * (N' - b)) < b ^ 2 * ((N - b) * (N' - b)) :=
        mul_lt_mul_of_pos_right hsq hden_b
    _ < b ^ 2 * ((N - a) * (N' - a)) := mul_lt_mul_of_pos_left hden_lt (pow_pos (ha.trans hab) 2)

/-- **Uniqueness.** On `0 < n < min N N'` the only stationary point of `G` is `n*`. -/
theorem deriv_frenkelFreeEnergy_eq_zero_iff_eq {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n)
    (hnN : n < N) (hnN' : n < N') :
    deriv (frenkelFreeEnergy N N' kT E) n = 0 ↔ n = frenkelPairs N N' kT E := by
  have hN : 0 < N := hn.trans hnN
  have hN' : 0 < N' := hn.trans hnN'
  have hs := frenkelPairs_pos (kT := kT) (E := E) hN hN'
  have hsN := frenkelPairs_lt_left (kT := kT) (E := E) hN hN'
  have hsN' := frenkelPairs_lt_right (kT := kT) (E := E) hN hN'
  have hma := frenkelPairs_massAction (kT := kT) (E := E) hN hN'
  rw [deriv_frenkelFreeEnergy_eq_zero_iff hkT hn hnN hnN']
  constructor
  · intro h
    rcases lt_trichotomy n (frenkelPairs N N' kT E) with hlt | heq | hgt
    · have := frenkelRatio_lt hn hlt hsN hsN'
      rw [h, hma] at this; exact absurd this (lt_irrefl _)
    · exact heq
    · have := frenkelRatio_lt hs hgt hnN hnN'
      rw [h, hma] at this; exact absurd this (lt_irrefl _)
  · intro h
    rw [h, hma]

/-- Sign of the Frenkel derivative relative to `n*`. -/
private theorem frenkel_deriv_sign {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') :
    (frenkelPairs N N' kT E < n → 0 < deriv (frenkelFreeEnergy N N' kT E) n) ∧
    (n < frenkelPairs N N' kT E → deriv (frenkelFreeEnergy N N' kT E) n < 0) := by
  have hN : 0 < N := hn.trans hnN
  have hN' : 0 < N' := hn.trans hnN'
  have hs := frenkelPairs_pos (kT := kT) (E := E) hN hN'
  have hsN := frenkelPairs_lt_left (kT := kT) (E := E) hN hN'
  have hsN' := frenkelPairs_lt_right (kT := kT) (E := E) hN hN'
  have hma := frenkelPairs_massAction (kT := kT) (E := E) hN hN'
  have hr : 0 < n ^ 2 / ((N - n) * (N' - n)) :=
    div_pos (by positivity) (mul_pos (by linarith) (by linarith))
  rw [(hasDerivAt_frenkelFreeEnergy (kT := kT) (E := E) hn hnN hnN').deriv]
  have key : E + kT * (-E / kT) = 0 := by field_simp; ring
  constructor
  · intro hlt
    have h := frenkelRatio_lt hs hlt hnN hnN'
    rw [hma] at h
    have := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    nlinarith
  · intro hlt
    have h := frenkelRatio_lt hn hlt hsN hsN'
    rw [hma] at h
    have := Real.log_lt_log hr h
    rw [Real.log_exp] at this
    nlinarith

/-- **Minimum.** On `0 < n < min N N'` every `n ≠ n*` has strictly larger Gibbs energy. -/
theorem frenkelFreeEnergy_lt {N N' kT E n : ℝ} (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hnN' : n < N') (hne : n ≠ frenkelPairs N N' kT E) :
    frenkelFreeEnergy N N' kT E (frenkelPairs N N' kT E) < frenkelFreeEnergy N N' kT E n := by
  have hN : 0 < N := hn.trans hnN
  have hN' : 0 < N' := hn.trans hnN'
  set s := frenkelPairs N N' kT E with hs_def
  have hs : 0 < s := frenkelPairs_pos hN hN'
  have hsN : s < N := frenkelPairs_lt_left hN hN'
  have hsN' : s < N' := frenkelPairs_lt_right hN hN'
  have hcont : ∀ D : Set ℝ, (∀ x ∈ D, 0 < x ∧ x < N ∧ x < N') →
      ContinuousOn (frenkelFreeEnergy N N' kT E) D :=
    fun D hD x hx =>
      (hasDerivAt_frenkelFreeEnergy (kT := kT) (E := E) (hD x hx).1 (hD x hx).2.1
        (hD x hx).2.2).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hD : ∀ x ∈ Icc n s, 0 < x ∧ x < N ∧ x < N' := fun x hx =>
      ⟨hn.trans_le hx.1, hx.2.trans_lt hsN, hx.2.trans_lt hsN'⟩
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc n s) (hcont _ hD) (by
      intro x hx
      rw [interior_Icc] at hx
      exact (frenkel_deriv_sign hkT (hn.trans hx.1) (hx.2.trans hsN) (hx.2.trans hsN')).2 hx.2)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hD : ∀ x ∈ Icc s n, 0 < x ∧ x < N ∧ x < N' := fun x hx =>
      ⟨hs.trans_le hx.1, hx.2.trans_lt hnN, hx.2.trans_lt hnN'⟩
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc s n) (hcont _ hD) (by
      intro x hx
      rw [interior_Icc] at hx
      exact (frenkel_deriv_sign hkT (hs.trans hx.1) (hx.2.trans hnN) (hx.2.trans hnN')).1 hx.1)
    exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- `n*` lies in `(0, min N N')` and minimizes the Frenkel Gibbs energy there. -/
theorem frenkelFreeEnergy_isMinOn {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') (hkT : 0 < kT) :
    frenkelPairs N N' kT E ∈ Ioo 0 (min N N') ∧
      IsMinOn (frenkelFreeEnergy N N' kT E) (Ioo 0 (min N N')) (frenkelPairs N N' kT E) := by
  refine ⟨⟨frenkelPairs_pos hN hN', lt_min (frenkelPairs_lt_left hN hN')
    (frenkelPairs_lt_right hN hN')⟩, ?_⟩
  intro n hn
  have hnN : n < N := hn.2.trans_le (min_le_left _ _)
  have hnN' : n < N' := hn.2.trans_le (min_le_right _ _)
  by_cases hne : n = frenkelPairs N N' kT E
  · subst hne; exact le_refl (frenkelFreeEnergy N N' kT E _)
  · exact (frenkelFreeEnergy_lt hkT hn.1 hnN hnN' hne).le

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
  have hNn : 0 < N + n := by linarith
  have h1 : HasDerivAt (fun m : ℝ => (N + m) * Real.log (N + m)) (Real.log (N + n) + 1) n := by
    have := (Real.hasDerivAt_mul_log hNn.ne').comp n ((hasDerivAt_id n).const_add N)
    simpa [Function.comp_def] using this
  have h2 := Real.hasDerivAt_mul_log hn.ne'
  have h := (((hasDerivAt_id n).mul_const E).sub
    (((h1.sub h2).sub_const (N * Real.log N)).const_mul (2 * kT)))
  convert h using 1
  · funext m
    simp [schottkyFreeEnergy]
  · rw [Real.log_div hn.ne' hNn.ne']
    ring

/-- Stationarity: `G'(n) = 0` exactly when `n/(N+n) = e^{−E/2kT}`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ n / (N + n) = Real.exp (-E / (2 * kT)) := by
  have hr : 0 < n / (N + n) := div_pos hn (by linarith)
  rw [(hasDerivAt_schottkyFreeEnergy (kT := kT) (E := E) hN hn).deriv]
  constructor
  · intro h
    have hlog : Real.log (n / (N + n)) = -E / (2 * kT) := by
      field_simp
      linarith
    rw [← hlog, Real.exp_log hr]
  · intro h
    rw [h, Real.log_exp]
    field_simp
    ring

/-- Stationarity in squared form: `G'(n) = 0` exactly when `(n/(N+n))² = e^{−E/kT}`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff_sq {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ (n / (N + n)) ^ 2 = Real.exp (-E / kT) := by
  rw [deriv_schottkyFreeEnergy_eq_zero_iff hN hkT hn]
  have hexp : Real.exp (-E / kT) = Real.exp (-E / (2 * kT)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp; ring
  rw [hexp, pow_left_inj₀ (div_pos hn (by linarith)).le (Real.exp_pos _).le two_ne_zero]

/-- The Boltzmann factor of a positive energy is below one. -/
private theorem schottky_boltzmann_lt_one {kT E : ℝ} (hkT : 0 < kT) (hE : 0 < E) :
    Real.exp (-E / (2 * kT)) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hE) (by positivity))

/-- For a positive formation energy the stationary number of Schottky pairs is positive. -/
theorem schottkyPairs_pos {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    0 < schottkyPairs N kT E := by
  have hq := schottky_boltzmann_lt_one hkT hE
  exact div_pos (mul_pos hN (Real.exp_pos _)) (by linarith)

/-- **Schottky pair fraction.** `n*/(N + n*) = e^{−E/2kT}` exactly. -/
theorem schottkyPairs_fraction {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    schottkyPairs N kT E / (N + schottkyPairs N kT E) = Real.exp (-E / (2 * kT)) := by
  have hq := schottky_boltzmann_lt_one hkT hE
  unfold schottkyPairs
  generalize Real.exp (-E / (2 * kT)) = q at hq ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  have hsum : N + N * q / (1 - q) = N / (1 - q) := by
    field_simp
    ring
  rw [hsum, div_div_div_cancel_right₀ h1q]
  field_simp

/-- **Dilute bound.** `n* > N e^{−E/2kT}`: the dilute form underestimates the exact one. -/
theorem schottkyPairs_gt_dilute {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    N * Real.exp (-E / (2 * kT)) < schottkyPairs N kT E := by
  have hq := schottky_boltzmann_lt_one hkT hE
  have hq0 := Real.exp_pos (-E / (2 * kT))
  unfold schottkyPairs
  generalize Real.exp (-E / (2 * kT)) = q at hq hq0 ⊢
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos hN hq0]

/-- **Uniqueness.** `n*` is the only stationary point of `G` on `n > 0`. -/
theorem deriv_schottkyFreeEnergy_eq_zero_iff_eq {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT)
    (hE : 0 < E) (hn : 0 < n) :
    deriv (schottkyFreeEnergy N kT E) n = 0 ↔ n = schottkyPairs N kT E := by
  rw [deriv_schottkyFreeEnergy_eq_zero_iff hN hkT hn]
  have hq := schottky_boltzmann_lt_one hkT hE
  have hNn : N + n ≠ 0 := by linarith
  unfold schottkyPairs
  generalize Real.exp (-E / (2 * kT)) = q at hq ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  rw [div_eq_iff hNn, eq_div_iff h1q]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- `n/(N+n)` is strictly increasing on `n > 0`. -/
private theorem schottkyFraction_lt {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a < b) :
    a / (N + a) < b / (N + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Sign of the Schottky derivative relative to `n*`. -/
private theorem schottky_deriv_sign {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E)
    (hn : 0 < n) :
    (schottkyPairs N kT E < n → 0 < deriv (schottkyFreeEnergy N kT E) n) ∧
    (n < schottkyPairs N kT E → deriv (schottkyFreeEnergy N kT E) n < 0) := by
  have hs := schottkyPairs_pos hN hkT hE
  have hfr := schottkyPairs_fraction hN hkT hE
  have hr : 0 < n / (N + n) := div_pos hn (by linarith)
  rw [(hasDerivAt_schottkyFreeEnergy (kT := kT) (E := E) hN hn).deriv]
  have key : E + 2 * kT * (-E / (2 * kT)) = 0 := by field_simp; ring
  constructor
  · intro hlt
    have h := schottkyFraction_lt hN hs hlt
    rw [hfr] at h
    have := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    nlinarith
  · intro hlt
    have h := schottkyFraction_lt hN hn hlt
    rw [hfr] at h
    have := Real.log_lt_log hr h
    rw [Real.log_exp] at this
    nlinarith

/-- **Minimum.** Every other positive pair number has strictly larger Gibbs energy than `n*`. -/
theorem schottkyFreeEnergy_lt {N kT E n : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E)
    (hn : 0 < n) (hne : n ≠ schottkyPairs N kT E) :
    schottkyFreeEnergy N kT E (schottkyPairs N kT E) < schottkyFreeEnergy N kT E n := by
  set s := schottkyPairs N kT E with hs_def
  have hs : 0 < s := schottkyPairs_pos hN hkT hE
  have hcont : ∀ D : Set ℝ, D ⊆ Ioi 0 → ContinuousOn (schottkyFreeEnergy N kT E) D :=
    fun D hD x hx =>
      (hasDerivAt_schottkyFreeEnergy (kT := kT) (E := E) hN (hD hx)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hD : Icc n s ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hn hx.1
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc n s) (hcont _ hD) (by
      intro x hx
      rw [interior_Icc] at hx
      exact (schottky_deriv_sign hN hkT hE (hn.trans hx.1)).2 hx.2)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hD : Ici s ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hs hx
    have hmono := strictMonoOn_of_deriv_pos (convex_Ici s) (hcont _ hD) (by
      intro x hx
      rw [interior_Ici] at hx
      exact (schottky_deriv_sign hN hkT hE (hs.trans hx)).1 hx)
    exact hmono (mem_Ici.mpr le_rfl) hgt.le hgt

/-- `n*` minimizes the Schottky Gibbs energy over all positive pair numbers. -/
theorem schottkyFreeEnergy_isMinOn {N kT E : ℝ} (hN : 0 < N) (hkT : 0 < kT) (hE : 0 < E) :
    IsMinOn (schottkyFreeEnergy N kT E) (Ioi 0) (schottkyPairs N kT E) := by
  intro n hn
  by_cases hne : n = schottkyPairs N kT E
  · subst hne; exact le_refl (schottkyFreeEnergy N kT E _)
  · exact (schottkyFreeEnergy_lt hN hkT hE hn hne).le

end Coelestis.DefectsDiffusion
