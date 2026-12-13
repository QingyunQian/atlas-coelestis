import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Physlib.Relativity.LorentzGroup.Boosts.Basic

/-!
# SR-06 · Energy–momentum relation `E² = p²c² + m²c⁴` and mass–energy equivalence (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/EnergyMomentum.lean`, under the
same names. Four-vectors and the Minkowski product are Physlib's (`Lorentz.Vector 3`,
`Lorentz.Vector.minkowskiProduct`, signature `(+, -, -, -)`); the Lorentz factor is Physlib's
`LorentzGroup.γ`.

Proof sketch:
1. `⟪P, P⟫ₘ = (P⁰)² - |P⃗|²` from Physlib's `minkowskiProduct_eq_timeComponent_spatialPart`.
2. `γ² (1 - v²/c²) = 1` for `|v| < c` (Physlib's `LorentzGroup.γ_sq`), so
   `(γ m c)² - γ² m² |v|² = m² c² γ² (1 - v²/c²) = m² c²`.
3. Multiplying by `c²` turns `⟨p, p⟩ = m²c²` into `E² = |p⃗|²c² + m²c⁴`.
4. `γ ≥ 1`, with `γ = 1` iff `v = 0`, gives `E ≥ mc²` and its equality case.
5. Lorentz invariance is Physlib's `minkowskiProduct_invariant` (SR-01.2).

Catalogue id SR-06 (propositions SR-06.1–SR-06.8).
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

/-- `γ² (1 - |v⃗|²/c²) = 1` for `|v⃗| < c`. -/
private lemma lorentzFactor_sq_mul {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) : lorentzFactor c v ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) = 1 := by
  have hβ : |‖v‖ / c| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hc]; exact hv
  have hs : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [← div_pow]; have := sq_lt_one_iff_abs_lt_one _ |>.2 hβ; linarith
  rw [lorentzFactor, LorentzGroup.γ_sq _ hβ, div_pow, one_div, inv_mul_cancel₀ hs.ne']

private lemma lorentzFactor_pos {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) : 0 < lorentzFactor c v := by
  have hβ : ‖v‖ / c < 1 := by rw [div_lt_one hc]; exact hv
  have hs : 0 < 1 - (‖v‖ / c) ^ 2 := by
    have : 0 ≤ ‖v‖ / c := by positivity
    nlinarith
  unfold lorentzFactor LorentzGroup.γ; positivity

/-- The time component of the four-momentum is `E / c`. -/
theorem fourMomentum_timeComponent (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fourMomentum m c v).timeComponent = energy m c v / c := rfl

/-- The spatial part of the four-momentum is the momentum `p⃗ = γ m v⃗`. -/
theorem fourMomentum_spatialPart (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fourMomentum m c v).spatialPart = momentum m c v := rfl

/-- The Minkowski square of any four-vector is `(P⁰)² - |P⃗|²`. -/
theorem minkowskiProduct_self_eq (P : Lorentz.Vector 3) :
    ⟪P, P⟫ₘ = P.timeComponent ^ 2 - ‖P.spatialPart‖ ^ 2 := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, real_inner_self_eq_norm_sq]; ring

/-- **Mass shell.** For `0 < c` and `|v⃗| < c`, the four-momentum satisfies `⟨p, p⟩ = m²c²`. -/
theorem minkowskiProduct_fourMomentum_self {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hv : ‖v‖ < c) :
    ⟪fourMomentum m c v, fourMomentum m c v⟫ₘ = m ^ 2 * c ^ 2 := by
  rw [minkowskiProduct_self_eq, fourMomentum_timeComponent, fourMomentum_spatialPart, momentum,
    norm_smul, energy, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := lorentzFactor_sq_mul hc hv
  have hv2 : c ^ 2 * (‖v‖ ^ 2 / c ^ 2) = ‖v‖ ^ 2 := mul_div_cancel₀ _ (by positivity)
  have he : lorentzFactor c v * m * c ^ 2 / c = lorentzFactor c v * m * c := by
    field_simp
  rw [he]
  linear_combination m ^ 2 * c ^ 2 * h + lorentzFactor c v ^ 2 * m ^ 2 * hv2

/-- For any four-vector `P` with energy `E = c P⁰` and momentum `P⃗`, `E² = |P⃗|²c² + m²c⁴` holds
exactly when `⟨P, P⟩ = m²c²` (for `0 < c`). -/
theorem energy_sq_iff_minkowskiProduct_self {c : ℝ} (hc : 0 < c) (m : ℝ) (P : Lorentz.Vector 3) :
    (c * P.timeComponent) ^ 2 = ‖P.spatialPart‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 ↔
      ⟪P, P⟫ₘ = m ^ 2 * c ^ 2 := by
  rw [minkowskiProduct_self_eq]
  have hc2 : 0 < c ^ 2 := by positivity
  constructor
  · intro h
    have : c ^ 2 * (P.timeComponent ^ 2 - ‖P.spatialPart‖ ^ 2) = c ^ 2 * (m ^ 2 * c ^ 2) := by
      linear_combination h
    exact mul_left_cancel₀ hc2.ne' this
  · intro h; linear_combination c ^ 2 * h

/-- **Energy–momentum relation.** `E² = |p⃗|²c² + m²c⁴` for `0 < c` and `|v⃗| < c`. -/
theorem energy_sq_eq {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c) :
    energy m c v ^ 2 = ‖momentum m c v‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  have h := (energy_sq_iff_minkowskiProduct_self hc m (fourMomentum m c v)).2
    (minkowskiProduct_fourMomentum_self hc hv)
  rwa [fourMomentum_timeComponent, fourMomentum_spatialPart, mul_div_cancel₀ _ hc.ne'] at h

/-- **Rest energy.** At rest, `E = mc²`. -/
theorem energy_zero (m c : ℝ) : energy m c 0 = m * c ^ 2 := by
  simp [energy, lorentzFactor]

/-- The momentum is `p⃗ = (E / c²) v⃗`. -/
theorem momentum_eq_energy_smul {m c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 3)) :
    momentum m c v = (energy m c v / c ^ 2) • v := by
  rw [momentum, energy, mul_div_cancel_right₀ _ (by positivity)]

/-- **The energy is at least the rest energy:** `mc² ≤ E` for `m ≥ 0`, `0 < c`, `|v⃗| < c`. -/
theorem mass_mul_sq_le_energy {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hm : 0 ≤ m) (hc : 0 < c)
    (hv : ‖v‖ < c) : m * c ^ 2 ≤ energy m c v := by
  have h := lorentzFactor_sq_mul hc hv
  have hγ := lorentzFactor_pos hc hv
  have hγ1 : 1 ≤ lorentzFactor c v := by
    have : 0 ≤ ‖v‖ ^ 2 / c ^ 2 := by positivity
    nlinarith
  rw [energy]
  have : 0 ≤ m * c ^ 2 := by positivity
  nlinarith

/-- **Equality case:** for `m > 0`, `E = mc²` exactly when the particle is at rest. -/
theorem energy_eq_iff {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hc : 0 < c)
    (hv : ‖v‖ < c) : energy m c v = m * c ^ 2 ↔ v = 0 := by
  constructor
  · intro hE
    have hmc : 0 < m * c ^ 2 := by positivity
    have hγ : lorentzFactor c v = 1 := by
      rw [energy] at hE
      have : (lorentzFactor c v - 1) * (m * c ^ 2) = 0 := by linear_combination hE
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hmc.ne'
    have h := lorentzFactor_sq_mul hc hv
    rw [hγ] at h
    have : ‖v‖ ^ 2 / c ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact absurd h (by positivity)
  · rintro rfl; exact energy_zero m c

/-- **Lorentz invariance.** In any frame obtained by a Lorentz transformation `Λ`, the transformed
four-momentum `Λ • p` still satisfies `E'² = |p⃗'|²c² + m²c⁴` with `E' = c (Λ • p)⁰`. -/
theorem lorentz_invariant_mass_shell {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) (Λ : LorentzGroup 3) :
    (c * (Λ • fourMomentum m c v).timeComponent) ^ 2 =
      ‖(Λ • fourMomentum m c v).spatialPart‖ ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  rw [energy_sq_iff_minkowskiProduct_self hc, minkowskiProduct_invariant,
    minkowskiProduct_fourMomentum_self hc hv]

/-- **Massless particles.** A null four-momentum (`⟨P, P⟩ = 0`) with non-negative energy has
`E = |P⃗| c`, where `E = c P⁰`. -/
theorem massless_energy_eq (c : ℝ) (P : Lorentz.Vector 3) (hnull : ⟪P, P⟫ₘ = 0)
    (hfut : 0 ≤ P.timeComponent) : c * P.timeComponent = ‖P.spatialPart‖ * c := by
  rw [minkowskiProduct_self_eq, sub_eq_zero] at hnull
  have := (pow_left_inj₀ hfut (norm_nonneg _) two_ne_zero).1 hnull
  rw [this, mul_comm]

end Coelestis.SpecialRelativity
