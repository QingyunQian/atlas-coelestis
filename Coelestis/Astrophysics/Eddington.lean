import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# AC-06 · Eddington luminosity limit

At radius `r` outside a spherically symmetric source of Newtonian mass `M` and steady
luminosity `L`, the radiative energy flux is `L/(4πr²)`. For a coupled electron–proton
pair in fully ionized hydrogen, the model takes the outward force to be the Thomson
cross section `σT` times this flux divided by the speed of light `c`. The inward force
magnitude is `G M mp/r²`, where `G` is the gravitational constant and `mp` the proton
mass. Electron gravity, proton scattering and other forces are neglected.

Use consistent SI values: `r` in m, `M` and `mp` in kg, `L` in W, `σT` in m²,
`c` in m/s, and `G` in m³ kg⁻¹ s⁻². Force magnitudes are in N. The force laws
are model inputs. Factor the net force as a positive coefficient times
`L - L_Edd`, where `L_Edd = 4π G M mp c/σT`. Its zero and positive cases give the
balance and outward-force criteria. These comparisons are local; hydrostatic
structure, outflow dynamics and relativistic corrections are outside the model.
-/

namespace Coelestis.Astrophysics

/-- Outward Thomson radiation force on the electron, transmitted to the pair. -/
noncomputable def thomsonRadiationForce (σT L r c : ℝ) : ℝ :=
  σT * L / (4 * Real.pi * r ^ 2 * c)

/-- Magnitude of the inward Newtonian gravitational force on the proton. -/
noncomputable def protonGravitationalForce (G M mp r : ℝ) : ℝ :=
  G * M * mp / r ^ 2

/-- Classical Thomson Eddington luminosity for ionized hydrogen. -/
noncomputable def eddingtonLuminosity (G M mp c σT : ℝ) : ℝ :=
  4 * Real.pi * G * M * mp * c / σT

private theorem eddington_force_difference {G M mp c σT r L : ℝ}
    (hc : 0 < c) (hσT : 0 < σT) (hr : 0 < r) :
    thomsonRadiationForce σT L r c - protonGravitationalForce G M mp r =
      (σT / (4 * Real.pi * r ^ 2 * c)) * (L - eddingtonLuminosity G M mp c σT) := by
  unfold thomsonRadiationForce protonGravitationalForce eddingtonLuminosity
  field_simp [hc.ne', hσT.ne', hr.ne', Real.pi_pos.ne']

/-- AC-06.1: radiation and gravity balance exactly at the Eddington luminosity. -/
theorem eddington_force_balance_iff {G M mp c σT r L : ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (_hmp : 0 < mp) (hc : 0 < c)
    (hσT : 0 < σT) (hr : 0 < r) (_hL : 0 ≤ L) :
    thomsonRadiationForce σT L r c = protonGravitationalForce G M mp r ↔
      L = eddingtonLuminosity G M mp c σT := by
  have hscale : 0 < σT / (4 * Real.pi * r ^ 2 * c) := by positivity
  rw [← sub_eq_zero, eddington_force_difference hc hσT hr, mul_eq_zero,
    or_iff_right hscale.ne', sub_eq_zero]

/-- AC-06.2: the net force is outward exactly above the Eddington luminosity. -/
theorem eddington_outward_force_iff {G M mp c σT r L : ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (_hmp : 0 < mp) (hc : 0 < c)
    (hσT : 0 < σT) (hr : 0 < r) (_hL : 0 ≤ L) :
    protonGravitationalForce G M mp r < thomsonRadiationForce σT L r c ↔
      eddingtonLuminosity G M mp c σT < L := by
  have hscale : 0 < σT / (4 * Real.pi * r ^ 2 * c) := by positivity
  rw [← sub_pos, eddington_force_difference hc hσT hr, mul_pos_iff_of_pos_left hscale, sub_pos]

end Coelestis.Astrophysics
