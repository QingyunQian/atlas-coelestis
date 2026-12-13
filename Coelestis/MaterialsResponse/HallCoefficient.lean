import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# MR-02 · Ordinary Hall coefficient in the steady-state Drude model

A single species of electrons with charge `−e` and density `n` drifts in the `xy` plane.
The axes are right-handed, `B` is the signed `z` component of the magnetic field, and
`Eₓ, Eᵧ` are the net electric-field components. The positive mass and relaxation time
and the vanishing net force `−e(E + v × B) − m v / τ` are explicit assumptions.
The transverse circuit is open, so `jᵧ = 0`. With `j = −n e v`, this gives `vᵧ = 0`,
and transverse force balance gives `Eᵧ = vₓ B`. For nonzero `jₓ B` the convention
`R_H = Eᵧ/(jₓ B)` then gives `−1/(n e)`. Multicarrier, anomalous and quantum Hall
responses lie outside this model.
-/

namespace Coelestis.MaterialsResponse

/-- Steady-state Lorentz force with linear Drude drag in the `xy` plane. -/
structure DrudeHallSteadyState (e m τ B Eₓ Eᵧ vₓ vᵧ : ℝ) : Prop where
  mass_pos : 0 < m
  relaxation_pos : 0 < τ
  longitudinal : -(e * (Eₓ + vᵧ * B)) - m * vₓ / τ = 0
  transverse : -(e * (Eᵧ - vₓ * B)) - m * vᵧ / τ = 0

/-- Conventional current density in one component of electron drift. -/
noncomputable def drudeHallCurrent (n e v : ℝ) : ℝ := -(n * e) * v

/-- Open-circuit transverse field in the one-carrier Drude model. -/
theorem drude_hall_field {n e m τ B Eₓ Eᵧ vₓ vᵧ : ℝ}
    (hn : 0 < n) (he : 0 < e) (hSteady : DrudeHallSteadyState e m τ B Eₓ Eᵧ vₓ vᵧ)
    (hOpen : drudeHallCurrent n e vᵧ = 0) :
    Eᵧ = -(drudeHallCurrent n e vₓ * B) / (n * e) := by
  have hne : n * e ≠ 0 := (mul_pos hn he).ne'
  have hVelocity : vᵧ = 0 :=
    (mul_eq_zero.mp hOpen).resolve_left (neg_ne_zero.mpr hne)
  have hTrans := hSteady.transverse
  rw [hVelocity, mul_zero, zero_div, sub_zero, neg_eq_zero] at hTrans
  have hField : Eᵧ = vₓ * B :=
    sub_eq_zero.mp ((mul_eq_zero.mp hTrans).resolve_left he.ne')
  rw [hField, drudeHallCurrent]
  field_simp

/-- The ordinary Hall coefficient `Eᵧ/(jₓ B)` for electrons is `−1/(n e)`. -/
theorem drude_hall_coefficient {n e m τ B Eₓ Eᵧ vₓ vᵧ : ℝ}
    (hn : 0 < n) (he : 0 < e) (hSteady : DrudeHallSteadyState e m τ B Eₓ Eᵧ vₓ vᵧ)
    (hOpen : drudeHallCurrent n e vᵧ = 0)
    (hCurrent : drudeHallCurrent n e vₓ ≠ 0) (hMagnetic : B ≠ 0) :
    Eᵧ / (drudeHallCurrent n e vₓ * B) = -1 / (n * e) := by
  rw [drude_hall_field hn he hSteady hOpen]
  have hne : n * e ≠ 0 := (mul_pos hn he).ne'
  field_simp

end Coelestis.MaterialsResponse
