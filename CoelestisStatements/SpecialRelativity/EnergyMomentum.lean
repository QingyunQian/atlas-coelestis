import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Physlib.Relativity.LorentzGroup.Boosts.Basic

/-!
# SR-06 · Energy–momentum relation `E² = p²c² + m²c⁴` and mass–energy equivalence (statement)

**Theory.** A free particle of rest mass `m` moving with velocity `v⃗`, `|v⃗| < c`, has energy
`E = γ m c²` and momentum `p⃗ = γ m v⃗`, with Lorentz factor `γ = 1 / √(1 - v²/c²)`. Its
four-momentum `p = (E/c, p⃗)` lies on the mass shell: the Minkowski square
`⟨p, p⟩ = (E/c)² - |p⃗|²` equals `m²c²`, i.e. `E² = |p⃗|²c² + m²c⁴`. Consequences: the rest energy
is `E = mc²` (at `v⃗ = 0`); `E ≥ mc²` with equality only at rest (for `m > 0`); `p⃗ = (E/c²) v⃗`;
the relation holds in every inertial frame (the Minkowski square is Lorentz invariant); and for a
massless particle (null four-momentum with non-negative energy) `E = |p⃗| c`.

**Setting.** Flat spacetime with three space dimensions. Four-vectors are Physlib's Lorentz vectors
`Lorentz.Vector 3 = (Fin 1 ⊕ Fin 3 → ℝ)` (time component `Sum.inl 0`, space components `Sum.inr i`),
and `⟪p, q⟫ₘ` is Physlib's Minkowski product in the `(+, -, -, -)` signature
(`Lorentz.Vector.minkowskiProduct`, catalogue SR-01): `⟪p, q⟫ₘ = p⁰ q⁰ - p⃗ · q⃗`. Lorentz
transformations are elements `Λ` of Physlib's `LorentzGroup 3` acting by `Λ • p`. The Lorentz factor
is Physlib's `LorentzGroup.γ β = 1 / √(1 - β²)` at `β = |v⃗|/c`. The speed of light `c` is a real
parameter with `0 < c`; velocities are vectors in `EuclideanSpace ℝ (Fin 3)`. The time component of
the four-momentum is `E / c`, so the energy of an arbitrary four-vector `P` is read as `c * P⁰`.

**Not covered here.** Derivation of `E = γ m c²` from a Lagrangian or from Einstein's 1905 radiation
argument (the formulas for `E` and `p⃗` are definitions here); the "relativistic mass" interpretation;
particles with `|v⃗| ≥ c` (tachyons) and the massless limit `m → 0, v → c` (the massless case is
treated directly for null four-vectors); interacting systems and binding energy; curved spacetime;
units with dimensions (all quantities are real numbers in one consistent system of units).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/EnergyMomentum.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-06 (propositions
SR-06.1–SR-06.8).
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

/-- The Lorentz factor `γ = 1 / √(1 - |v⃗|²/c²)` of a velocity `v⃗` (Physlib's `LorentzGroup.γ` at
`β = |v⃗| / c`). -/
noncomputable def lorentzFactor (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LorentzGroup.γ (‖v‖ / c)

/-- Relativistic energy `E = γ m c²` of a particle of rest mass `m` with velocity `v⃗`. -/
noncomputable def energy (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lorentzFactor c v * m * c ^ 2

/-- Relativistic momentum `p⃗ = γ m v⃗` of a particle of rest mass `m` with velocity `v⃗`. -/
noncomputable def momentum (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (lorentzFactor c v * m) • v

/-- The four-momentum `p = (E/c, p⃗)` of a particle of rest mass `m` with velocity `v⃗`, as a Physlib
Lorentz vector: time component `E / c`, space components those of `p⃗ = γ m v⃗`. -/
noncomputable def fourMomentum (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Lorentz.Vector 3 :=
  fun μ => Sum.elim (fun _ => energy m c v / c) (fun i => momentum m c v i) μ

/-- The time component of the four-momentum is `E / c`. -/
theorem fourMomentum_timeComponent (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fourMomentum m c v).timeComponent = energy m c v / c := by
  sorry

/-- The spatial part of the four-momentum is the momentum `p⃗ = γ m v⃗`. -/
theorem fourMomentum_spatialPart (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fourMomentum m c v).spatialPart = momentum m c v := by
  sorry

/-- The Minkowski square of any four-vector is `(P⁰)² - |P⃗|²`. -/
theorem minkowskiProduct_self_eq (P : Lorentz.Vector 3) :
    ⟪P, P⟫ₘ = P.timeComponent ^ 2 - ‖P.spatialPart‖ ^ 2 := by
  sorry

/-- **Mass shell.** For `0 < c` and `|v⃗| < c`, the four-momentum satisfies `⟨p, p⟩ = m²c²`. -/
theorem minkowskiProduct_fourMomentum_self {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hv : ‖v‖ < c) :
    ⟪fourMomentum m c v, fourMomentum m c v⟫ₘ = m ^ 2 * c ^ 2 := by
  sorry

/-- For any four-vector `P` with energy `E = c P⁰` and momentum `P⃗`, `E² = |P⃗|²c² + m²c⁴` holds
exactly when `⟨P, P⟩ = m²c²` (for `0 < c`). -/
theorem energy_sq_iff_minkowskiProduct_self {c : ℝ} (hc : 0 < c) (m : ℝ) (P : Lorentz.Vector 3) :
    (c * P.timeComponent) ^ 2 = ‖P.spatialPart‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 ↔
      ⟪P, P⟫ₘ = m ^ 2 * c ^ 2 := by
  sorry

/-- **Energy–momentum relation.** `E² = |p⃗|²c² + m²c⁴` for `0 < c` and `|v⃗| < c`. -/
theorem energy_sq_eq {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c) :
    energy m c v ^ 2 = ‖momentum m c v‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  sorry

/-- **Rest energy.** At rest, `E = mc²`. -/
theorem energy_zero (m c : ℝ) : energy m c 0 = m * c ^ 2 := by
  sorry

/-- The momentum is `p⃗ = (E / c²) v⃗`. -/
theorem momentum_eq_energy_smul {m c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 3)) :
    momentum m c v = (energy m c v / c ^ 2) • v := by
  sorry

/-- **The energy is at least the rest energy:** `mc² ≤ E` for `m ≥ 0`, `0 < c`, `|v⃗| < c`. -/
theorem mass_mul_sq_le_energy {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hm : 0 ≤ m) (hc : 0 < c)
    (hv : ‖v‖ < c) : m * c ^ 2 ≤ energy m c v := by
  sorry

/-- **Equality case:** for `m > 0`, `E = mc²` exactly when the particle is at rest. -/
theorem energy_eq_iff {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hc : 0 < c)
    (hv : ‖v‖ < c) : energy m c v = m * c ^ 2 ↔ v = 0 := by
  sorry

/-- **Lorentz invariance.** In any frame obtained by a Lorentz transformation `Λ`, the transformed
four-momentum `Λ • p` still satisfies `E'² = |p⃗'|²c² + m²c⁴` with `E' = c (Λ • p)⁰`. -/
theorem lorentz_invariant_mass_shell {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) (Λ : LorentzGroup 3) :
    (c * (Λ • fourMomentum m c v).timeComponent) ^ 2 =
      ‖(Λ • fourMomentum m c v).spatialPart‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  sorry

/-- **Massless particles.** A null four-momentum (`⟨P, P⟩ = 0`) with non-negative time component
satisfies `c P⁰ = |P⃗| c` for any real `c`. For the physical interpretation `E = c P⁰`, take `c > 0`. -/
theorem massless_energy_eq (c : ℝ) (P : Lorentz.Vector 3) (hnull : ⟪P, P⟫ₘ = 0)
    (hfut : 0 ≤ P.timeComponent) : c * P.timeComponent = ‖P.spatialPart‖ * c := by
  sorry

end Coelestis.SpecialRelativity
