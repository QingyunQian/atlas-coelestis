import CoelestisStatements.SpecialRelativity.EnergyMomentum

/-!
# SR-13 · Two-body kinematics and threshold energies from four-momentum conservation (statement)

**Theory.** In a collision `a + b → f₁ + … + fₙ` four-momentum is conserved,
`p_a + p_b = Σ p_f`. The Lorentz-invariant square of the total four-momentum,
`s = ⟨p_a + p_b, p_a + p_b⟩`, then fixes the kinematics:

1. *Fixed target.* For `b` at rest, `p_b = (m_b c, 0⃗)`, and `a` on its mass shell with energy
   `E_a = c p_a⁰`, `s = m_a² c² + m_b² c² + 2 E_a m_b`.
2. *Invariant-mass bound.* A sum of on-shell (`⟨p_f, p_f⟩ = m_f² c²`, `m_f ≥ 0`), future-directed
   (`p_f⁰ ≥ 0`) four-momenta has `⟨Σ p_f, Σ p_f⟩ ≥ (Σ m_f)² c²` (reverse triangle inequality for
   future causal vectors). Hence a reaction into final masses with `Σ m_f = M` needs `s ≥ M² c²`.
3. *Fixed-target bound.* For a fixed target (`m_b > 0`), conservation implies
   `E_a ≥ (M² - m_a² - m_b²) c² / (2 m_b)`. This is a necessary bound, not by itself an
   attainability theorem. For a physical future-directed projectile its energy is also at least
   `m_a c²`; when the final mass sum is below the incoming rest-mass sum, the displayed bound
   need not be the actual minimum beam energy.
4. *Two-body final state in the centre-of-momentum frame.* If total four-momentum `(M c, 0⃗)`
   (`M > 0`) is shared by two on-shell particles of masses `m₁`, `m₂`, then particle 1 has energy
   `E₁* = (M² + m₁² - m₂²) c² / (2 M)` and momentum
   `|p⃗*| = c √((M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²)) / (2 M)`. Such a final state, with both particles
   future-directed, exists if and only if `m₁ + m₂ ≤ M`: in the centre-of-momentum frame the
   threshold condition `s ≥ (m₁ + m₂)² c²` is necessary and sufficient. The same formulas describe
   the two-body decay of a particle of mass `M` at rest.

**Setting.** As in SR-06 (`CoelestisStatements/SpecialRelativity/EnergyMomentum.lean`):
four-vectors are Physlib's `Lorentz.Vector 3` with Minkowski product `⟪·, ·⟫ₘ` of signature
`(+, -, -, -)`, and `c` is kept explicit (`0 < c`). A particle of mass `m` is any four-vector `p`
with `⟪p, p⟫ₘ = m² c²` (its mass shell); its energy is `c p⁰`. A particle at rest has
four-momentum `fourMomentum m c 0 = (m c, 0⃗)` from SR-06. "Future-directed" is the explicit
hypothesis `0 ≤ p⁰`; masses are explicit hypotheses `0 ≤ m`. Final states are indexed by an
arbitrary `Finset`, so the invariant-mass bound holds for any number of final particles.

**Assumptions.** Hypotheses are stated separately for each theorem. The fixed-target bound uses
four-momentum conservation, mass shells, non-negative final masses, future-directed final momenta,
`0 < c` and `0 < m_b`; it does not assume a future-directed projectile. The two-body energy and
momentum identities use mass shells and `0 < M`, without imposing positivity or future direction
on the two individual momenta. The two-body existence equivalence adds non-negative masses and
future-directed final momenta.

**Not covered here.** Cross sections and phase-space integrals; the converse of the threshold
statement in an arbitrary frame (existence of a final state for given `s ≥ M² c²` is stated only in
the centre-of-momentum frame, for two final particles; reaching it from another frame needs a
Lorentz boost); three-or-more-body final-state distributions (Dalitz plots); angular relations
between lab and centre-of-momentum frames; the Mandelstam variables `t` and `u`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/TwoBodyKinematics.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-13.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

/-- The Mandelstam invariant `s = ⟨p_a + p_b, p_a + p_b⟩` of two incoming four-momenta. -/
noncomputable def mandelstamS (pa pb : Lorentz.Vector 3) : ℝ := ⟪pa + pb, pa + pb⟫ₘ

/-- The two-body momentum, in mass units, of a final state of masses `m₁`, `m₂` with
centre-of-momentum mass `M`: `√((M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²)) / (2 M)`. The physical momentum
is `c` times this. -/
noncomputable def twoBodyMomentum (M m₁ m₂ : ℝ) : ℝ :=
  √((M ^ 2 - (m₁ + m₂) ^ 2) * (M ^ 2 - (m₁ - m₂) ^ 2)) / (2 * M)

/-- **Fixed-target invariant.** For `b` at rest and `a` on its mass shell,
`s = m_a² c² + m_b² c² + 2 E_a m_b` with `E_a = c p_a⁰`. -/
theorem mandelstamS_fixedTarget {ma mb c : ℝ} (hc : 0 < c) {pa : Lorentz.Vector 3}
    (hpa : ⟪pa, pa⟫ₘ = ma ^ 2 * c ^ 2) :
    mandelstamS pa (fourMomentum mb c 0) =
      ma ^ 2 * c ^ 2 + mb ^ 2 * c ^ 2 + 2 * (c * pa.timeComponent) * mb := by
  sorry

/-- **Invariant-mass bound.** For on-shell, future-directed four-momenta `p i` with masses
`m i ≥ 0`, `(Σ m i)² c² ≤ ⟨Σ p i, Σ p i⟩`. -/
theorem sum_mass_sq_le_minkowskiProduct_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) :
    (∑ i ∈ s, m i) ^ 2 * c ^ 2 ≤ ⟪∑ i ∈ s, p i, ∑ i ∈ s, p i⟫ₘ := by
  sorry

/-- **Threshold condition.** If `p_a + p_b = Σ p_f` with on-shell, future-directed final momenta of
masses `m_f ≥ 0`, then `(Σ m_f)² c² ≤ s`. -/
theorem threshold_of_conservation {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) {pa pb : Lorentz.Vector 3}
    (hcons : pa + pb = ∑ i ∈ s, p i) :
    (∑ i ∈ s, m i) ^ 2 * c ^ 2 ≤ mandelstamS pa pb := by
  sorry

/-- **Necessary fixed-target energy bound.** For a target of mass `m_b > 0` at rest, a projectile on its mass shell
with energy `E_a = c p_a⁰`, and a final state of on-shell, future-directed particles of total mass
`M = Σ m_f`, `(M² - m_a² - m_b²) c² / (2 m_b) ≤ E_a`. -/
theorem threshold_energy_fixedTarget {ι : Type*} (s : Finset ι) {ma mb c M : ℝ} (hc : 0 < c)
    (hmb : 0 < mb) {m : ι → ℝ} {p : ι → Lorentz.Vector 3} (hm : ∀ i ∈ s, 0 ≤ m i)
    (hshell : ∀ i ∈ s, ⟪p i, p i⟫ₘ = m i ^ 2 * c ^ 2)
    (hfut : ∀ i ∈ s, 0 ≤ (p i).timeComponent) (hM : ∑ i ∈ s, m i = M) {pa : Lorentz.Vector 3}
    (hpa : ⟪pa, pa⟫ₘ = ma ^ 2 * c ^ 2) (hcons : pa + fourMomentum mb c 0 = ∑ i ∈ s, p i) :
    (M ^ 2 - ma ^ 2 - mb ^ 2) * c ^ 2 / (2 * mb) ≤ c * pa.timeComponent := by
  sorry

/-- **Two-body energy in the centre-of-momentum frame.** If `(M c, 0⃗) = p₁ + p₂` with
`⟨p_k, p_k⟩ = m_k² c²` and `M > 0`, then `E₁* = c p₁⁰ = (M² + m₁² - m₂²) c² / (2 M)`. -/
theorem twoBody_energy {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) {p₁ p₂ : Lorentz.Vector 3}
    (hp₁ : ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2) (hp₂ : ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2)
    (hcons : fourMomentum M c 0 = p₁ + p₂) :
    c * p₁.timeComponent = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) * c ^ 2 / (2 * M) := by
  sorry

/-- **Two-body momentum in the centre-of-momentum frame.** Under the hypotheses of `twoBody_energy`,
the two momenta are opposite and `|p⃗₁| = c √((M² - (m₁ + m₂)²)(M² - (m₁ - m₂)²)) / (2 M)`. -/
theorem twoBody_momentum {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) {p₁ p₂ : Lorentz.Vector 3}
    (hp₁ : ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2) (hp₂ : ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2)
    (hcons : fourMomentum M c 0 = p₁ + p₂) :
    p₂.spatialPart = -p₁.spatialPart ∧ ‖p₁.spatialPart‖ = c * twoBodyMomentum M m₁ m₂ := by
  sorry

/-- **Two-body threshold in the centre-of-momentum frame.** For `M > 0` and `m₁, m₂ ≥ 0`, total
four-momentum `(M c, 0⃗)` can be shared by two on-shell, future-directed particles of masses `m₁`,
`m₂` if and only if `m₁ + m₂ ≤ M`. -/
theorem exists_twoBody_iff {M m₁ m₂ c : ℝ} (hc : 0 < c) (hM : 0 < M) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) :
    (∃ p₁ p₂ : Lorentz.Vector 3, ⟪p₁, p₁⟫ₘ = m₁ ^ 2 * c ^ 2 ∧ ⟪p₂, p₂⟫ₘ = m₂ ^ 2 * c ^ 2 ∧
        0 ≤ p₁.timeComponent ∧ 0 ≤ p₂.timeComponent ∧ fourMomentum M c 0 = p₁ + p₂) ↔
      m₁ + m₂ ≤ M := by
  sorry

end Coelestis.SpecialRelativity
