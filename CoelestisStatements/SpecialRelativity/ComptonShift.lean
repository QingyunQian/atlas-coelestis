import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import CoelestisStatements.SpecialRelativity.EnergyMomentum

/-!
# SR-10 · Compton wavelength shift from four-momentum conservation (statement)

**Theory.** A photon of energy `E = hc/λ` scatters off an electron of rest mass `m` that is
initially at rest. The outgoing photon has energy `E' = hc/λ'` and leaves at angle `θ` to the
incoming direction; the electron recoils with four-momentum `p'`. Conservation of four-momentum
`k + p = k' + p'`, together with the mass shells `⟨p, p⟩ = ⟨p', p'⟩ = m²c²` and the null photon
four-momenta `⟨k, k⟩ = ⟨k', k'⟩ = 0`, gives the Compton formula
`λ' - λ = (h / (m c)) (1 - cos θ)`, equivalently `E' = E / (1 + (E / (mc²)) (1 - cos θ))`. The shift
vanishes for forward scattering (`θ = 0`) and is largest, `2h/(mc)`, for back-scattering (`θ = π`).

**Setting.** As in SR-06 (`CoelestisStatements/SpecialRelativity/EnergyMomentum.lean`):
four-vectors are Physlib's `Lorentz.Vector 3` with Minkowski product `⟪·, ·⟫ₘ` of signature
`(+, -, -, -)`, `0 < c`. The electron at rest has four-momentum `fourMomentum m c 0 = (mc, 0⃗)` from
SR-06. The photon four-momenta `k`, `k'` are arbitrary Lorentz vectors with `⟪k, k⟫ₘ = 0`,
`⟪k', k'⟫ₘ = 0` and non-negative time components; a photon's energy is `c k⁰`. The recoil electron
`p'` is any four-vector with `⟪p', p'⟫ₘ = m²c²`. The scattering angle is the unoriented angle
`θ = InnerProductGeometry.angle k⃗ k⃗' ∈ [0, π]` between the photon momenta (Mathlib's angle, with
`cos θ = k⃗ · k⃗' / (|k⃗| |k⃗'|)`). Wavelengths enter through `c k⁰ = hc/λ` with Planck's constant
`h > 0` and `λ > 0`.

**Not covered here.** The differential cross-section (Klein–Nishina formula); binding of the
electron (scattering off atoms, Compton profile); the recoil-electron angle and energy as functions
of `θ` (only the photon side is stated); scattering off a moving electron (inverse Compton);
quantization of the photon field (the photon is a null four-momentum with `E = hν`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/ComptonShift.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-10 (propositions
SR-10.1–SR-10.7).
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector InnerProductGeometry

/-- The Compton shift `Δλ(θ) = (h / (m c)) (1 - cos θ)` at scattering angle `θ`. -/
noncomputable def comptonShift (h m c θ : ℝ) : ℝ := h / (m * c) * (1 - Real.cos θ)

/-- **Invariant form of conservation.** If `k + (mc, 0⃗) = k' + p'` with null `k`, `k'` and
`⟪p', p'⟫ₘ = m²c²`, then `⟪k, k'⟫ₘ = m c (k⁰ - k'⁰)`. -/
theorem compton_invariant {m c : ℝ} (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    ⟪k, k'⟫ₘ = m * c * (k.timeComponent - k'.timeComponent) := by
  sorry

/-- **Compton relation in momentum form.** With `θ` the angle between the photon momenta,
`k⁰ k'⁰ (1 - cos θ) = m c (k⁰ - k'⁰)`. -/
theorem compton_scattering_relation {m c : ℝ} (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hk0 : 0 ≤ k.timeComponent)
    (hk'0 : 0 ≤ k'.timeComponent) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    k.timeComponent * k'.timeComponent * (1 - Real.cos (angle k.spatialPart k'.spatialPart)) =
      m * c * (k.timeComponent - k'.timeComponent) := by
  sorry

/-- **Compton formula, energy form.** With photon energies `E = c k⁰`, `E' = c k'⁰`,
`E' = E / (1 + (E / (m c²)) (1 - cos θ))`. -/
theorem compton_energy {m c : ℝ} (hm : 0 < m) (hc : 0 < c) {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hk0 : 0 ≤ k.timeComponent)
    (hk'0 : 0 ≤ k'.timeComponent) (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    c * k'.timeComponent = c * k.timeComponent /
      (1 + c * k.timeComponent / (m * c ^ 2) *
        (1 - Real.cos (angle k.spatialPart k'.spatialPart))) := by
  sorry

/-- **Compton wavelength shift.** If the photon energies are `E = hc/λ` and `E' = hc/λ'`, then
`λ' - λ = (h / (m c)) (1 - cos θ)`. -/
theorem compton_shift {h m c lam lam' : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c)
    (hlam : 0 < lam) (hlam' : 0 < lam') {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hE : c * k.timeComponent = h * c / lam)
    (hE' : c * k'.timeComponent = h * c / lam') (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    lam' - lam = comptonShift h m c (angle k.spatialPart k'.spatialPart) := by
  sorry

/-- No shift in the forward direction: `Δλ(0) = 0`. -/
theorem comptonShift_zero (h m c : ℝ) : comptonShift h m c 0 = 0 := by
  sorry

/-- Back-scattering: `Δλ(π) = 2h / (m c)`. -/
theorem comptonShift_pi (h m c : ℝ) : comptonShift h m c Real.pi = 2 * h / (m * c) := by
  sorry

/-- The shift lies between `0` and `2h / (m c)` (for `h ≥ 0`, `m > 0`, `c > 0`). -/
theorem comptonShift_nonneg_le {h m c : ℝ} (hh : 0 ≤ h) (hm : 0 < m) (hc : 0 < c) (θ : ℝ) :
    0 ≤ comptonShift h m c θ ∧ comptonShift h m c θ ≤ 2 * h / (m * c) := by
  sorry

/-- **Maximal and vanishing shift in a scattering event.** Under the hypotheses of `compton_shift`,
`λ' - λ ≤ 2h/(mc)` with equality exactly for back-scattering (`θ = π`), and `λ' = λ` exactly for
forward scattering (`θ = 0`). -/
theorem compton_shift_max_and_zero {h m c lam lam' : ℝ} (hh : 0 < h) (hm : 0 < m) (hc : 0 < c)
    (hlam : 0 < lam) (hlam' : 0 < lam') {k k' p' : Lorentz.Vector 3}
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hE : c * k.timeComponent = h * c / lam)
    (hE' : c * k'.timeComponent = h * c / lam') (hp' : ⟪p', p'⟫ₘ = m ^ 2 * c ^ 2)
    (hcons : k + fourMomentum m c 0 = k' + p') :
    lam' - lam ≤ 2 * h / (m * c) ∧
      (lam' - lam = 2 * h / (m * c) ↔ angle k.spatialPart k'.spatialPart = Real.pi) ∧
      (lam' = lam ↔ angle k.spatialPart k'.spatialPart = 0) := by
  sorry

end Coelestis.SpecialRelativity
