import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nernst–Einstein relation σ = n q² D / kT (DD-01)

One species of mobile charge carriers with charge `q ≠ 0` moves in one dimension through a
medium at temperature `T > 0` (Boltzmann constant `k > 0`). Two transport coefficients describe
it: the diffusion coefficient `D` of Fick's law and the absolute (mechanical) mobility `B`, the
drift velocity per unit force, so that in an electric field `E` the drift velocity is
`v = B q E`. The particle flux in a potential `φ(x)` (field `E = −φ'`) is the drift–diffusion
(Nernst–Planck) flux

  `J(x) = −D n'(x) + B n(x) q (−φ'(x))`.

**Einstein relation from zero flux.** In thermal equilibrium the carriers have the Boltzmann
profile `n(x) = n₀ exp(−q φ(x)/kT)`. For a uniform field (linear potential `φ(x) = −E x`,
`E ≠ 0`), this profile carries zero flux everywhere if and only if `D = B k T`
(`zeroFlux_iff_einstein`). Writing the electrical mobility as `u = q B`, this is `u = q D/kT`.

**Nernst–Einstein relation.** For a uniform carrier concentration `n` the electric current
density is `j = q n v = q n B q E`. Under the Einstein relation this equals `σ E` with
`σ = n q² D / (k T)` (`driftCurrent_eq_nernstEinstein`); chaining the two results, zero flux
of the Boltzmann profile in any one non-zero field fixes `σ` for every field
(`driftCurrent_eq_nernstEinstein_of_zeroFlux`). Conversely a measured drift conductivity
`σ = n q² B` gives the diffusion coefficient `D = σ k T / (n q²)` (`diffusivity_of_conductivity`).

Assumptions (all explicit): one carrier species, non-interacting (dilute) carriers so that the
equilibrium profile is Boltzmann, linear response (mobility independent of field), one spatial
dimension (isotropic medium), constant `D` and `B`.

Not covered: the Haven ratio and correlation factor between tracer and charge diffusivities
(the `D` here is the charge or "conductivity" diffusion coefficient), several carrier species
(σ is then a sum), concentration-dependent `D` and activity corrections, non-uniform fields
in the zero-flux step, AC response, and the microscopic justification of the Boltzmann
profile.

Proof sketch: `n' = n · qE/(kT)`, so `J = n q E (B − D/(kT))`, which vanishes iff
`D = B k T` since `n, q, E ≠ 0`; the rest is algebra.

Catalogue id: DD-01 (depends on PS-05, the Einstein relation `D = B k T` for a mechanical
mobility, imported from FormalChem in its harmonic-trap form).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Drift–diffusion (Nernst–Planck) particle flux of carriers of charge `q` with diffusion
coefficient `D` and absolute mobility `B` (drift velocity per unit force), for a concentration
profile `n` in an electric potential `φ`. -/
noncomputable def particleFlux (D B q : ℝ) (n φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv n x + B * n x * (q * -(deriv φ x))

/-- Boltzmann concentration profile `n₀ exp(−q φ(x)/kT)` in the potential `φ`. -/
noncomputable def boltzmannProfile (n₀ q k T : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  n₀ * Real.exp (-(q * φ x) / (k * T))

/-- Electric potential of a uniform field `E`: `φ(x) = −E x`. -/
def uniformFieldPotential (E : ℝ) (x : ℝ) : ℝ := -E * x

/-- Nernst–Einstein conductivity `n q² D / (k T)`. -/
noncomputable def nernstEinsteinConductivity (n q D k T : ℝ) : ℝ :=
  n * q ^ 2 * D / (k * T)

/-- Electric current density `j = q n v` carried by a uniform concentration `n` drifting with
velocity `v = B q E`. -/
def driftCurrent (n q B E : ℝ) : ℝ := q * n * (B * (q * E))

theorem hasDerivAt_boltzmannProfile_uniform (n₀ q k T E x : ℝ) :
    HasDerivAt (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (boltzmannProfile n₀ q k T (uniformFieldPotential E) x * (q * E / (k * T))) x := by
  have hlin : HasDerivAt (fun y : ℝ => -(q * (-E * y)) / (k * T)) (q * E / (k * T)) x := by
    have h := (hasDerivAt_id x).const_mul (q * E / (k * T))
    rw [mul_one] at h
    convert h using 1
    funext y
    simp only [id]
    ring
  have h := (hlin.exp).const_mul n₀
  unfold boltzmannProfile uniformFieldPotential
  convert h using 1
  ring

/-- DD-01.1. The Boltzmann profile in a uniform non-zero field carries zero drift–diffusion
flux everywhere if and only if the Einstein relation `D = B k T` holds. -/
theorem zeroFlux_iff_einstein {n₀ q k T E D B : ℝ} (hk : 0 < k) (hT : 0 < T) (hn₀ : 0 < n₀)
    (hq : q ≠ 0) (hE : E ≠ 0) :
    (∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (uniformFieldPotential E) x = 0) ↔ D = B * k * T := by
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  have hφ : ∀ x, deriv (uniformFieldPotential E) x = -E := by
    intro x
    have : HasDerivAt (uniformFieldPotential E) (-E) x := by
      unfold uniformFieldPotential
      simpa using (hasDerivAt_id x).const_mul (-E)
    exact this.deriv
  have hflux : ∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (uniformFieldPotential E) x =
      boltzmannProfile n₀ q k T (uniformFieldPotential E) x * (q * E) * (B - D / (k * T)) := by
    intro x
    unfold particleFlux
    rw [(hasDerivAt_boltzmannProfile_uniform n₀ q k T E x).deriv, hφ]
    field_simp
    ring
  have hpos : ∀ x, 0 < boltzmannProfile n₀ q k T (uniformFieldPotential E) x := fun x =>
    mul_pos hn₀ (Real.exp_pos _)
  constructor
  · intro h
    have h0 := h 0
    rw [hflux] at h0
    have hne : boltzmannProfile n₀ q k T (uniformFieldPotential E) 0 * (q * E) ≠ 0 :=
      mul_ne_zero (hpos 0).ne' (mul_ne_zero hq hE)
    have := (mul_eq_zero.mp h0).resolve_left hne
    rw [sub_eq_zero, eq_div_iff hkT] at this
    rw [← this]; ring
  · intro hD x
    rw [hflux, hD]
    field_simp
    ring

/-- DD-01.2. Under the Einstein relation `D = B k T`, the drift current density of a uniform
carrier concentration is `σ E` with the Nernst–Einstein conductivity `σ = n q² D / (k T)`. -/
theorem driftCurrent_eq_nernstEinstein {n q k T D B E : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hEinstein : D = B * k * T) :
    driftCurrent n q B E = nernstEinsteinConductivity n q D k T * E := by
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  unfold driftCurrent nernstEinsteinConductivity
  rw [hEinstein]
  field_simp

/-- DD-01.3. If the Boltzmann profile carries zero flux in some uniform non-zero field `E₀`, then
in every field `E` a uniform concentration `n` carries the drift current `σ E` with
`σ = n q² D / (k T)`. -/
theorem driftCurrent_eq_nernstEinstein_of_zeroFlux {n₀ n q k T E₀ D B : ℝ} (hk : 0 < k)
    (hT : 0 < T) (hn₀ : 0 < n₀) (hq : q ≠ 0) (hE₀ : E₀ ≠ 0)
    (hZero : ∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E₀))
      (uniformFieldPotential E₀) x = 0) (E : ℝ) :
    driftCurrent n q B E = nernstEinsteinConductivity n q D k T * E :=
  driftCurrent_eq_nernstEinstein hk hT ((zeroFlux_iff_einstein hk hT hn₀ hq hE₀).mp hZero)

/-- DD-01.4. Inverse direction: if the measured conductivity is the drift conductivity
`σ = n q² B` and the Einstein relation holds, the diffusion coefficient is
`D = σ k T / (n q²)`. -/
theorem diffusivity_of_conductivity {n q k T D B σ : ℝ} (hn : 0 < n) (hq : q ≠ 0)
    (hEinstein : D = B * k * T) (hσ : σ = n * q ^ 2 * B) :
    D = σ * k * T / (n * q ^ 2) := by
  have hnq : n * q ^ 2 ≠ 0 := mul_ne_zero hn.ne' (pow_ne_zero 2 hq)
  rw [hσ, hEinstein]
  field_simp

end Coelestis.DefectsDiffusion
