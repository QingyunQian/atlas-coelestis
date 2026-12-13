import Stoodfast.Physics.ODE.FirstOrderLinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# MR-03 · Drude conductivity (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/Drude.lean`, under the same
names. Catalogue id MR-03.

**Proof sketch.** DC: the steady state is a linear equation in `v`. Relaxation: dividing the
equation of motion by `m` gives `v' = (v_ss − v)/τ`, and the vendored Stoodfast lemma
`Stoodfast.Physics.ODE.relaxation_unique` (integrating factor, uniqueness by the mean-value
theorem) gives the closed form; `exp(−t/τ) → 0` gives convergence. AC: the ansatz has derivative
`−iω v₀ e^{−iωt}`, so the equation holds at one (hence every) time iff
`(1 − iωτ) m v₀ = −eτE₀`; `1 − iωτ ≠ 0` because its real part is `1`. The properties of `σ(ω)`
are complex arithmetic: multiply numerator and denominator by `1 + iωτ`.
-/

namespace Coelestis.MaterialsResponse

open Real Complex Filter Topology

/-- DC Drude conductivity `σ₀ = n e² τ / m`. -/
noncomputable def drudeSigma0 (n e τ m : ℝ) : ℝ := n * e ^ 2 * τ / m

/-- AC Drude conductivity `σ(ω) = σ₀ / (1 − iωτ)` (time dependence `e^{−iωt}`). -/
noncomputable def drudeSigma (n e τ m ω : ℝ) : ℂ :=
  (drudeSigma0 n e τ m : ℂ) / (1 - I * ω * τ)

/-- Right-hand side of the Drude equation of motion divided by `m`:
`dv/dt = (−e E − m v / τ) / m` for an electron of charge `−e`, mass `m`, relaxation time `τ`
in the field `E`. -/
noncomputable def drudeAccel (e m τ E v : ℝ) : ℝ := (-(e * E) - m * v / τ) / m

/-- Steady-state (drift) velocity `v_ss = −e τ E / m`. -/
noncomputable def drudeDrift (e m τ E : ℝ) : ℝ := -(e * τ * E) / m

private theorem one_sub_I_mul_ne_zero (ω τ : ℝ) : (1 : ℂ) - I * ω * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **DC steady state.** The acceleration vanishes exactly at the drift velocity
`v = −eτE/m`. -/
theorem drude_steady_state_iff {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (E v : ℝ) :
    drudeAccel e m τ E v = 0 ↔ v = drudeDrift e m τ E := by
  unfold drudeAccel drudeDrift
  rw [div_eq_zero_iff, or_iff_left hm]
  constructor
  · intro h; field_simp; field_simp at h; linarith
  · intro h; subst h; field_simp; ring

/-- **DC conductivity.** The current density `j = −n e v_ss` of the drift velocity is
`σ₀ E` with `σ₀ = n e² τ / m`. -/
theorem drude_dc_current {n e m τ : ℝ} (hm : m ≠ 0) (E : ℝ) :
    -(n * e) * drudeDrift e m τ E = drudeSigma0 n e τ m * E := by
  unfold drudeDrift drudeSigma0
  field_simp

/-- **Relaxation to the steady state.** Under a constant field every solution of the Drude
equation `v' = (−eE − m v/τ)/m` is `v(t) = v_ss + (v(0) − v_ss) e^{−t/τ}`. -/
theorem drude_relaxation {e m τ E : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (drudeAccel e m τ E (v t)) t) (t : ℝ) :
    v t = drudeDrift e m τ E + (v 0 - drudeDrift e m τ E) * Real.exp (-t / τ) := by
  have h := Stoodfast.Physics.ODE.relaxation_unique (yinf := drudeDrift e m τ E) hτ
    (y := v) (fun s => (hv s).congr_deriv (by unfold drudeAccel drudeDrift; field_simp))
    0 t
  simpa using h

/-- **Existence.** The closed form `v_ss + c e^{−t/τ}` solves the Drude equation. -/
theorem drude_relaxation_solves {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (E c t : ℝ) :
    HasDerivAt (fun s => drudeDrift e m τ E + c * Real.exp (-s / τ))
      (drudeAccel e m τ E (drudeDrift e m τ E + c * Real.exp (-t / τ))) t := by
  have h := Stoodfast.Physics.ODE.relaxation_solves hτ (drudeDrift e m τ E) c 0 t
  simp only [sub_zero] at h
  convert h using 1
  unfold drudeAccel drudeDrift
  field_simp

/-- **Convergence.** With `τ > 0` every solution tends to the drift velocity as `t → ∞`. -/
theorem drude_tendsto_drift {e m τ E : ℝ} (hm : m ≠ 0) (hτ : 0 < τ) {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (drudeAccel e m τ E (v t)) t) :
    Tendsto v atTop (𝓝 (drudeDrift e m τ E)) := by
  have hfun : v = fun t => drudeDrift e m τ E + (v 0 - drudeDrift e m τ E) *
      Real.exp (-t / τ) := funext (drude_relaxation hm hτ.ne' hv)
  rw [hfun]
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t / τ)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -t / τ) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hτ)
    exact Real.tendsto_exp_atBot.comp this
  simpa using (hexp.const_mul (v 0 - drudeDrift e m τ E)).const_add (drudeDrift e m τ E)

/-- **AC response.** For the field `E(t) = E₀ e^{−iωt}` the ansatz `v(t) = v₀ e^{−iωt}` solves
the complex Drude equation `m v' = −e E(t) − m v/τ` at every time iff
`v₀ = −eτE₀ / (m (1 − iωτ))`. -/
theorem drude_ac_ansatz_iff {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (ω : ℝ) (E₀ v₀ : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      ((-(e * (E₀ * cexp (-(I * ω * t)))) - m * (v₀ * cexp (-(I * ω * t))) / τ) / m) t) ↔
    v₀ = -(e * τ * E₀) / (m * (1 - I * ω * τ)) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have hD := one_sub_I_mul_ne_zero ω τ
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      (v₀ * (cexp (-(I * ω * t)) * (-(I * ω)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -(I * ω * (s : ℂ))) (-(I * ω)) t := by
      have := ((hasDerivAt_id (t : ℂ)).const_mul (I * ω)).neg.comp_ofReal
      simpa using this
    exact h1.cexp.const_mul v₀
  constructor
  · intro h
    have h0 := (hder 0).unique (h 0)
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, one_mul] at h0
    field_simp at h0
    rw [eq_div_iff (mul_ne_zero hm' hD)]
    linear_combination h0
  · intro h t
    convert hder t using 1
    rw [h]
    field_simp
    ring

/-- **AC conductivity.** At the AC solution the current amplitude `j₀ = −n e v₀` equals
`σ(ω) E₀` with `σ(ω) = σ₀ / (1 − iωτ)`. -/
theorem drude_ac_current {n e m τ : ℝ} (hm : m ≠ 0) (ω : ℝ) (E₀ : ℂ) :
    -((n : ℂ) * e) * (-(e * τ * E₀) / (m * (1 - I * ω * τ))) = drudeSigma n e τ m ω * E₀ := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hD := one_sub_I_mul_ne_zero ω τ
  unfold drudeSigma drudeSigma0
  push_cast
  field_simp

/-- **Static limit.** `σ(0) = σ₀`. -/
theorem drudeSigma_zero (n e τ m : ℝ) : drudeSigma n e τ m 0 = drudeSigma0 n e τ m := by
  simp [drudeSigma]

private theorem drudeSigma_eq (n e τ m ω : ℝ) :
    drudeSigma n e τ m ω = ((drudeSigma0 n e τ m / (1 + ω ^ 2 * τ ^ 2) : ℝ) : ℂ) +
      ((drudeSigma0 n e τ m * ω * τ / (1 + ω ^ 2 * τ ^ 2) : ℝ) : ℂ) * I := by
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  have hD := one_sub_I_mul_ne_zero ω τ
  have hR : ((1 + ω ^ 2 * τ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  unfold drudeSigma
  push_cast at hR ⊢
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Real part (Lorentzian).** `Re σ(ω) = σ₀ / (1 + ω²τ²)`. -/
theorem drudeSigma_re (n e τ m ω : ℝ) :
    (drudeSigma n e τ m ω).re = drudeSigma0 n e τ m / (1 + ω ^ 2 * τ ^ 2) := by
  rw [drudeSigma_eq]
  simp only [add_re, ofReal_re, ofReal_im, mul_re, I_re, I_im]
  ring

/-- **Imaginary part.** `Im σ(ω) = σ₀ ωτ / (1 + ω²τ²)`. -/
theorem drudeSigma_im (n e τ m ω : ℝ) :
    (drudeSigma n e τ m ω).im = drudeSigma0 n e τ m * ω * τ / (1 + ω ^ 2 * τ ^ 2) := by
  rw [drudeSigma_eq]
  simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  ring

/-- **Dissipation is positive.** For `n > 0`, `e ≠ 0`, `τ > 0`, `m > 0`, `Re σ(ω) > 0`. -/
theorem drudeSigma_re_pos {n e τ m : ℝ} (hn : 0 < n) (he : e ≠ 0) (hτ : 0 < τ) (hm : 0 < m)
    (ω : ℝ) : 0 < (drudeSigma n e τ m ω).re := by
  rw [drudeSigma_re]
  unfold drudeSigma0
  have : 0 < e ^ 2 := by positivity
  positivity

/-- `1/ω^k → 0` used below. -/
private theorem tendsto_inv_pow_atTop (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun ω : ℝ => 1 / ω ^ k) atTop (𝓝 0) := by
  simpa [Pi.inv_def] using (tendsto_pow_atTop hk).inv_tendsto_atTop

/-- `ω^k / (1 + ω²τ²) = (ω^k/ω²) / (1/ω² + τ²)` for `ω ≠ 0`. -/
private theorem rewrite_large (τ ω : ℝ) (hω : ω ≠ 0) (a : ℝ) :
    a / (1 + ω ^ 2 * τ ^ 2) = (a / ω ^ 2) / (1 / ω ^ 2 + τ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ω ^ 2 * τ ^ 2 := by positivity
  have h2 : 0 < 1 / ω ^ 2 + τ ^ 2 := by positivity
  field_simp

private theorem tendsto_den {τ : ℝ} :
    Tendsto (fun ω : ℝ => 1 / ω ^ 2 + τ ^ 2) atTop (𝓝 (τ ^ 2)) := by
  simpa using (tendsto_inv_pow_atTop 2 two_ne_zero).add_const (τ ^ 2)

/-- **High-frequency limit.** For `τ ≠ 0`, `σ(ω) → 0` as `ω → ∞`. -/
theorem drudeSigma_tendsto_zero {n e τ m : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun ω => drudeSigma n e τ m ω) atTop (𝓝 0) := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  have hre : Tendsto (fun ω => (drudeSigma n e τ m ω).re) atTop (𝓝 0) := by
    simp_rw [drudeSigma_re]
    have : Tendsto (fun ω : ℝ => 1 + ω ^ 2 * τ ^ 2) atTop atTop := by
      apply tendsto_atTop_add_const_left
      exact (tendsto_pow_atTop two_ne_zero).atTop_mul_const (by positivity)
    exact this.const_div_atTop _
  have him : Tendsto (fun ω => (drudeSigma n e τ m ω).im) atTop (𝓝 0) := by
    simp_rw [drudeSigma_im]
    have hnum : Tendsto (fun ω : ℝ => drudeSigma0 n e τ m * τ * (1 / ω)) atTop
        (𝓝 (drudeSigma0 n e τ m * τ * 0)) :=
      (by simpa using tendsto_inv_pow_atTop 1 one_ne_zero : Tendsto (fun ω : ℝ => 1 / ω) atTop
        (𝓝 0)).const_mul _
    have h := hnum.div (tendsto_den (τ := τ)) hτ2
    rw [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω
    simp only [Pi.div_apply]
    rw [rewrite_large τ ω hω.ne']
    field_simp
  have hc : Tendsto (fun ω => ((drudeSigma n e τ m ω).re : ℂ) + ((drudeSigma n e τ m ω).im : ℂ) * I)
      atTop (𝓝 (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto 0).comp hre).add
      (((continuous_ofReal.tendsto 0).comp him).mul_const I)
  simpa [Complex.re_add_im] using hc

/-- **Plasma-frequency form.** `ω · Im σ(ω) → σ₀/τ = n e²/m` as `ω → ∞` (`τ ≠ 0`, `m ≠ 0`),
the free-carrier `ω_p² ε₀` coefficient of the high-frequency response. -/
theorem drude_omega_mul_im_tendsto {n e τ m : ℝ} (hτ : τ ≠ 0) (hm : m ≠ 0) :
    Tendsto (fun ω => ω * (drudeSigma n e τ m ω).im) atTop (𝓝 (n * e ^ 2 / m)) := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  have h := (tendsto_const_nhds (x := drudeSigma0 n e τ m * τ)).div (tendsto_den (τ := τ)) hτ2
  have hval : drudeSigma0 n e τ m * τ / τ ^ 2 = n * e ^ 2 / m := by
    unfold drudeSigma0; field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  simp only [Pi.div_apply]
  rw [drudeSigma_im, mul_div_assoc', rewrite_large τ ω hω.ne']
  field_simp

end Coelestis.MaterialsResponse
