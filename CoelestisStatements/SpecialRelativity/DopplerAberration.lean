import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Physlib.Relativity.LorentzGroup.Boosts.Apply

/-!
# SR-04 · Relativistic Doppler shift and aberration of light (statement)

**Theory.** A plane light wave of angular frequency `ω` travelling in the direction of the unit
vector `n̂` has the null wave four-vector `k = (ω/c) (1, n̂)`. Seen from a frame moving with velocity
`v = βc` along the `x` axis, the wave four-vector is the boosted `k' = Λ_β k`. Its time component
gives the Doppler-shifted frequency `ω' = γ ω (1 - β cos θ)`, where `cos θ = n̂ₓ` and
`γ = 1/√(1 - β²)`, and its direction gives the aberration formula
`cos θ' = (cos θ - β)/(1 - β cos θ)`. For light along the boost (`θ = 0`) the frequency ratio is
`ω'/ω = √((1 - β)/(1 + β))` (Einstein 1905, §7).

**Setting.** Four-vectors are Physlib's `Lorentz.Vector 3` with the Minkowski product `⟪·, ·⟫ₘ` of
signature `(+, -, -, -)`, as in SR-06 (`CoelestisStatements/SpecialRelativity/EnergyMomentum.lean`).
The boost is Physlib's `LorentzGroup.boost 0 β hβ` along the first spatial axis, with Lorentz factor
`LorentzGroup.γ β = 1/√(1 - β²)`. It acts by `k'⁰ = γ (k⁰ - β k¹)`, `k'¹ = γ (k¹ - β k⁰)`, and
leaves `k²`, `k³` unchanged (Physlib's `boost_time_eq`, `boost_inr_self_eq`, `boost_inr_other_eq`);
so it gives the components in the frame moving with velocity `+βc` along `x`. It is an element of
Physlib's Lorentz group, so it preserves the Minkowski product. The wave four-vector is
`waveVector ω c n` with time component `ω/c` and space components `(ω/c) nᵢ`; the measured
frequency in a frame is `c` times the time component. The propagation angle θ is the angle
between `n̂` and the boost axis, entering through `cos θ = n 0`. In the moving frame,
`cos θ' = k'ₓ / |k⃗'|`.

**Assumptions** (explicit hypotheses, used only where needed): `0 < c`; `|β| < 1`; `0 < ω`;
`‖n̂‖ = 1`. The Doppler formula for `ω'` and the boosted components hold for any `n̂`. The
aberration formula needs `|n̂| = 1` and `ω > 0`, so that `k'` is null and future-directed and
`|k⃗'| = k'⁰`.

**Not covered here.** Boosts in a general direction (only `x`, which is general up to rotation);
the source-frame form `ω = ω₀ √(1 - β²)/(1 - β cos θ_obs)` and the transverse Doppler effect as
separate theorems (both follow from the stated formula by inverting the boost); the inverse
aberration formula; sin θ' and the full transformed direction as a unit vector; media with refractive
index ≠ 1; wave packets and intensity (beaming) transformations; accelerated sources and
gravitational redshift.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/DopplerAberration.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-04.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector LorentzGroup

/-- The wave four-vector `k = (ω/c) (1, n̂)` of a plane light wave of angular frequency `ω`
travelling in direction `n̂`, as a Physlib Lorentz vector: time component `ω / c`, space components
`(ω / c) n̂ᵢ`. Nothing here requires `|n̂| = 1`; theorems that need it assume it. -/
noncomputable def waveVector (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : Lorentz.Vector 3 :=
  fun μ => Sum.elim (fun _ => ω / c) (fun i => ω / c * n i) μ

/-- The time component of the wave four-vector is `ω / c`. -/
theorem waveVector_timeComponent (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (waveVector ω c n).timeComponent = ω / c := by
  sorry

/-- The spatial part of the wave four-vector is `(ω / c) n̂`. -/
theorem waveVector_spatialPart (ω c : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (waveVector ω c n).spatialPart = (ω / c) • n := by
  sorry

/-- For a unit direction `|n̂| = 1` the wave four-vector is null: `⟪k, k⟫ₘ = 0`. -/
theorem waveVector_null {ω c : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ⟪waveVector ω c n, waveVector ω c n⟫ₘ = 0 := by
  sorry

/-- The boosted wave four-vector `k' = Λ_β k` is still null (Physlib's `minkowskiProduct_invariant`,
SR-01.2). -/
theorem boost_waveVector_null {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hβ : |β| < 1)
    (hn : ‖n‖ = 1) :
    ⟪boost (0 : Fin 3) β hβ • waveVector ω c n,
      boost (0 : Fin 3) β hβ • waveVector ω c n⟫ₘ = 0 := by
  sorry

/-- **Relativistic Doppler shift.** The frequency `ω' = c k'⁰` measured in the frame moving with
velocity `βc` along `x` is `ω' = γ ω (1 - β cos θ)` with `cos θ = n̂ₓ`. -/
theorem doppler_frequency {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hc : 0 < c)
    (hβ : |β| < 1) :
    c * (boost (0 : Fin 3) β hβ • waveVector ω c n).timeComponent = γ β * ω * (1 - β * n 0) := by
  sorry

/-- The `x` component of the boosted wave vector: `k'ₓ = γ (ω/c) (cos θ - β)`. -/
theorem boost_waveVector_parallel {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hβ : |β| < 1) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart 0 = γ β * (ω / c) * (n 0 - β) := by
  sorry

/-- The components of the wave vector transverse to the boost are unchanged: `k'ⱼ = (ω/c) n̂ⱼ` for
`j ≠ x`. -/
theorem boost_waveVector_transverse {ω c β : ℝ} (n : EuclideanSpace ℝ (Fin 3)) (hβ : |β| < 1)
    {j : Fin 3} (hj : j ≠ 0) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart j = ω / c * n j := by
  sorry

/-- For `ω > 0` the boosted frequency is positive: light stays future-directed. -/
theorem doppler_frequency_pos {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hω : 0 < ω) (hβ : |β| < 1) (hn : ‖n‖ = 1) :
    0 < c * (boost (0 : Fin 3) β hβ • waveVector ω c n).timeComponent := by
  sorry

/-- **Aberration of light.** With `cos θ' = k'ₓ / |k⃗'|` the direction cosine of the boosted wave
vector, `cos θ' = (cos θ - β) / (1 - β cos θ)`. -/
theorem aberration {ω c β : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hω : 0 < ω)
    (hβ : |β| < 1) (hn : ‖n‖ = 1) :
    (boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart 0 /
        ‖(boost (0 : Fin 3) β hβ • waveVector ω c n).spatialPart‖ =
      (n 0 - β) / (1 - β * n 0) := by
  sorry

/-- **Longitudinal Doppler shift.** For light along the boost direction (`θ = 0`),
`ω'/ω = √((1 - β)/(1 + β))`. -/
theorem doppler_longitudinal {ω c β : ℝ} (hc : 0 < c) (hω : 0 < ω) (hβ : |β| < 1) :
    c * (boost (0 : Fin 3) β hβ • waveVector ω c (EuclideanSpace.single 0 1)).timeComponent / ω =
      √((1 - β) / (1 + β)) := by
  sorry

end Coelestis.SpecialRelativity
