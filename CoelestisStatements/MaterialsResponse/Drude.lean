import Stoodfast.Physics.ODE.FirstOrderLinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# MR-03 · Drude conductivity (statement)

**Theory.** Drude's free-electron model: an electron of charge `−e`, mass `m`, in a field `E(t)`
loses its mean momentum by collisions at rate `1/τ`, so its mean velocity obeys
`m dv/dt = −e E(t) − m v / τ`. The current density of `n` electrons per volume is `j = −n e v`.
* DC: under a constant field the steady (drift) velocity is `v_ss = −eτE/m`, so `j = σ₀ E` with
  `σ₀ = n e² τ / m`; every solution relaxes to `v_ss` as `v(t) = v_ss + (v(0) − v_ss) e^{−t/τ}`.
* AC: for `E(t) = E₀ e^{−iωt}` (complex amplitudes; the physical field is the real part) the
  ansatz `v(t) = v₀ e^{−iωt}` solves the equation iff `v₀ = −eτE₀/(m(1 − iωτ))`, so
  `j₀ = σ(ω) E₀` with `σ(ω) = σ₀ / (1 − iωτ)`.
* Properties: `σ(0) = σ₀`; `Re σ = σ₀/(1 + ω²τ²) > 0` (Lorentzian, positive dissipation);
  `Im σ = σ₀ωτ/(1 + ω²τ²)`; `σ(ω) → 0` and `ω Im σ(ω) → n e²/m = σ₀/τ` as `ω → ∞`
  (the free-carrier plasma-frequency coefficient `ε₀ ω_p²`).

**Setting.** Scalar version: one Cartesian component of an isotropic medium, all quantities in
`ℝ` (or `ℂ` for the AC amplitudes, with the `e^{−iωt}` convention of physics). `e`, `m`, `τ`, `n`,
`E` are real parameters; signs are kept general where the algebra allows (`e` may be any real,
so the same statements cover a carrier of charge `q = −e`), and `m ≠ 0`, `τ ≠ 0` (`τ > 0`,
`m > 0`, `n > 0` only where needed: convergence and positivity of `Re σ`). A solution of the
equation of motion is a function `v : ℝ → ℝ` with `HasDerivAt v (drudeAccel …) t` at every `t`.
Units are left to the user (SI: `σ₀` in S/m).

**Not covered here.** Magnetic fields and the Hall effect (MR-02), quantum (Sommerfeld)
corrections and Fermi statistics, interband transitions, anisotropic or energy-dependent `τ`,
vector (`Fin 3`) fields, and existence of general AC solutions other than the harmonic ansatz.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/Drude.lean` under the same names.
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

/-- **DC steady state.** The acceleration vanishes exactly at the drift velocity
`v = −eτE/m`. -/
theorem drude_steady_state_iff {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (E v : ℝ) :
    drudeAccel e m τ E v = 0 ↔ v = drudeDrift e m τ E := by
  sorry

/-- **DC conductivity.** The current density `j = −n e v_ss` of the drift velocity is
`σ₀ E` with `σ₀ = n e² τ / m`. -/
theorem drude_dc_current {n e m τ : ℝ} (hm : m ≠ 0) (E : ℝ) :
    -(n * e) * drudeDrift e m τ E = drudeSigma0 n e τ m * E := by
  sorry

/-- **Relaxation to the steady state.** Under a constant field every solution of the Drude
equation `v' = (−eE − m v/τ)/m` is `v(t) = v_ss + (v(0) − v_ss) e^{−t/τ}`. -/
theorem drude_relaxation {e m τ E : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (drudeAccel e m τ E (v t)) t) (t : ℝ) :
    v t = drudeDrift e m τ E + (v 0 - drudeDrift e m τ E) * Real.exp (-t / τ) := by
  sorry

/-- **Existence.** The closed form `v_ss + c e^{−t/τ}` solves the Drude equation. -/
theorem drude_relaxation_solves {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (E c t : ℝ) :
    HasDerivAt (fun s => drudeDrift e m τ E + c * Real.exp (-s / τ))
      (drudeAccel e m τ E (drudeDrift e m τ E + c * Real.exp (-t / τ))) t := by
  sorry

/-- **Convergence.** With `τ > 0` every solution tends to the drift velocity as `t → ∞`. -/
theorem drude_tendsto_drift {e m τ E : ℝ} (hm : m ≠ 0) (hτ : 0 < τ) {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (drudeAccel e m τ E (v t)) t) :
    Tendsto v atTop (𝓝 (drudeDrift e m τ E)) := by
  sorry

/-- **AC response.** For the field `E(t) = E₀ e^{−iωt}` the ansatz `v(t) = v₀ e^{−iωt}` solves
the complex Drude equation `m v' = −e E(t) − m v/τ` at every time iff
`v₀ = −eτE₀ / (m (1 − iωτ))`. -/
theorem drude_ac_ansatz_iff {e m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) (ω : ℝ) (E₀ v₀ : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      ((-(e * (E₀ * cexp (-(I * ω * t)))) - m * (v₀ * cexp (-(I * ω * t))) / τ) / m) t) ↔
    v₀ = -(e * τ * E₀) / (m * (1 - I * ω * τ)) := by
  sorry

/-- **AC conductivity.** At the AC solution the current amplitude `j₀ = −n e v₀` equals
`σ(ω) E₀` with `σ(ω) = σ₀ / (1 − iωτ)`. -/
theorem drude_ac_current {n e m τ : ℝ} (hm : m ≠ 0) (ω : ℝ) (E₀ : ℂ) :
    -((n : ℂ) * e) * (-(e * τ * E₀) / (m * (1 - I * ω * τ))) = drudeSigma n e τ m ω * E₀ := by
  sorry

/-- **Static limit.** `σ(0) = σ₀`. -/
theorem drudeSigma_zero (n e τ m : ℝ) : drudeSigma n e τ m 0 = drudeSigma0 n e τ m := by
  sorry

/-- **Real part (Lorentzian).** `Re σ(ω) = σ₀ / (1 + ω²τ²)`. -/
theorem drudeSigma_re (n e τ m ω : ℝ) :
    (drudeSigma n e τ m ω).re = drudeSigma0 n e τ m / (1 + ω ^ 2 * τ ^ 2) := by
  sorry

/-- **Imaginary part.** `Im σ(ω) = σ₀ ωτ / (1 + ω²τ²)`. -/
theorem drudeSigma_im (n e τ m ω : ℝ) :
    (drudeSigma n e τ m ω).im = drudeSigma0 n e τ m * ω * τ / (1 + ω ^ 2 * τ ^ 2) := by
  sorry

/-- **Dissipation is positive.** For `n > 0`, `e ≠ 0`, `τ > 0`, `m > 0`, `Re σ(ω) > 0`. -/
theorem drudeSigma_re_pos {n e τ m : ℝ} (hn : 0 < n) (he : e ≠ 0) (hτ : 0 < τ) (hm : 0 < m)
    (ω : ℝ) : 0 < (drudeSigma n e τ m ω).re := by
  sorry

/-- **High-frequency limit.** For `τ ≠ 0`, `σ(ω) → 0` as `ω → ∞`. -/
theorem drudeSigma_tendsto_zero {n e τ m : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun ω => drudeSigma n e τ m ω) atTop (𝓝 0) := by
  sorry

/-- **Plasma-frequency form.** `ω · Im σ(ω) → σ₀/τ = n e²/m` as `ω → ∞` (`τ ≠ 0`, `m ≠ 0`),
the free-carrier `ω_p² ε₀` coefficient of the high-frequency response. -/
theorem drude_omega_mul_im_tendsto {n e τ m : ℝ} (hτ : τ ≠ 0) (hm : m ≠ 0) :
    Tendsto (fun ω => ω * (drudeSigma n e τ m ω).im) atTop (𝓝 (n * e ^ 2 / m)) := by
  sorry

end Coelestis.MaterialsResponse
