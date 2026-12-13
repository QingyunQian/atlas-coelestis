import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# NP-14 · Reaction Q-value and nonrelativistic threshold energy (statement)

**Theory.** A two-body nuclear reaction `a + A → b + B` with the target `A` at rest in the
laboratory. The Q-value is the rest energy released, `Q = (m_a + m_A − m_b − m_B) c²`; energy
conservation (rest energy plus kinetic energy) then says that the products carry the kinetic
energy `T_b + T_B = T_a + Q`. Reactions with `Q < 0` (endothermic) occur only above the threshold
kinetic energy of the projectile
`T_th = −Q (m_b + m_B) / (m_b + m_B − m_a)`,
which, when the masses on both sides are set equal (`m_b + m_B = m_a + m_A`, the usual
approximation `|Q| ≪ mc²`), is the textbook `T_th = −Q (1 + m_a/m_A)`. At threshold both products
move together with the centre-of-mass velocity. Reactions with `Q ≥ 0` (exothermic) have no
threshold: they are kinematically allowed for every projectile energy.

**Setting.** Nonrelativistic kinematics. Momenta lie in an arbitrary real inner-product space `V`
(the line `ℝ` for collinear motion, `EuclideanSpace ℝ (Fin 3)` for ordinary space); the existence
results need `V` nontrivial. A body of mass `m` and momentum `p` has kinetic energy
`T = ‖p‖² / (2m)` (`kineticEnergy`). Masses are positive. The projectile has momentum `p_a`; the
target is at rest, so it contributes neither momentum nor kinetic energy and its mass `m_A` enters
only through `Q`. In the kinematic statements `Q` is a given real constant (the experimental
Q-value), independent of the kinetic masses `m_a, m_b, m_B`. They can be physical rest masses
when the measured Q-value is consistent with all four rest masses, or approximate kinetic masses
when the small mass change `−Q/c²` is neglected in kinetic terms but kept in the energy balance.
An exact equality of the sums of the same four rest masses would force `Q = 0`; the textbook
mass-conservation simplification with nonzero `Q` therefore uses an approximation.
A pair of product momenta `(p_b, p_B)` is a *solution*
(`IsReactionSolution`) if it conserves momentum, `p_b + p_B = p_a`, and energy,
`T_b + T_B = T_a + Q`. The exact threshold needs `m_a < m_b + m_B`, which holds in every physical
reaction (for `m_b + m_B = m_a + m_A` it is `m_A > 0`).

**Results.**
* `qValue_eq_kinetic_gain`: the energy balance with rest energies gives `T_b + T_B = T_a + Q` with
  `Q = (m_a + m_A − m_b − m_B) c²`.
* `kineticEnergy_products_ge`: at fixed total momentum `p_a` the products' kinetic energy is at
  least `‖p_a‖² / (2(m_b + m_B))`.
* `reaction_solution_exists_iff`: for any `Q`, a solution exists iff `T_th ≤ T_a`.
* `endothermic_threshold`: for `Q < 0` the threshold is positive and a solution exists iff
  `T_a ≥ T_th`.
* `thresholdEnergy_of_mass_conservation`: `T_th = −Q (1 + m_a/m_A)` when
  `m_b + m_B = m_a + m_A`.
* `velocity_at_threshold`, `velocity_at_threshold_eq_cm`: at `T_a = T_th` both products have the
  velocity `p_a / (m_b + m_B)`, which equals the initial centre-of-mass velocity `p_a/(m_a + m_A)`
  under mass conservation.
* `exothermic_solution_exists`: for `Q ≥ 0` a solution exists for every `p_a`.

Proof sketch: centre-of-mass decomposition
`T_b + T_B = ‖p_b + p_B‖² / (2M) + (μ/2) ‖p_b/m_b − p_B/m_B‖²` with `M = m_b + m_B`,
`μ = m_b m_B / M`; the relative term is nonnegative and can take any nonnegative value.

**Not covered.** Relativistic kinematics (SR-13; the nonrelativistic threshold is its limit
`|Q| ≪ mc²`); the angular distribution and the two-valued product energies above threshold;
a moving target; three or more products; excitation energies of the products (these only shift
`Q`); cross-sections and Coulomb barriers, which can suppress a kinematically allowed reaction.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/ReactionThreshold.lean` under the same names.
Catalogue id NP-14 (propositions NP-14.1–NP-14.8).
-/

namespace Coelestis.NuclearPhysics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Nonrelativistic kinetic energy `‖p‖² / (2m)` of a body of mass `m` and momentum `p`. -/
noncomputable def kineticEnergy (m : ℝ) (p : V) : ℝ := ‖p‖ ^ 2 / (2 * m)

/-- The Q-value `(m_a + m_A − m_b − m_B) c²` of the reaction `a + A → b + B`. -/
def qValue (ma mA mb mB c : ℝ) : ℝ := (ma + mA - mb - mB) * c ^ 2

/-- The exact nonrelativistic threshold `T_th = −Q (m_b + m_B) / (m_b + m_B − m_a)`. -/
noncomputable def thresholdEnergy (ma mb mB Q : ℝ) : ℝ := -Q * (mb + mB) / (mb + mB - ma)

/-- Product momenta `p_b, p_B` are kinematically allowed for projectile momentum `p_a` (target at
rest) and Q-value `Q`: momentum and nonrelativistic energy are conserved. -/
def IsReactionSolution (ma mb mB Q : ℝ) (pa pb pB : V) : Prop :=
  pb + pB = pa ∧ kineticEnergy mb pb + kineticEnergy mB pB = kineticEnergy ma pa + Q

/-- **Q-value as kinetic-energy gain.** Conservation of total (rest plus kinetic) energy with the
target at rest, `(m_a c² + T_a) + (m_A c² + 0) = (m_b c² + T_b) + (m_B c² + T_B)`, gives
`T_b + T_B = T_a + Q` with `Q = (m_a + m_A − m_b − m_B) c²`. -/
theorem qValue_eq_kinetic_gain {ma mA mb mB c Ta Tb TB : ℝ}
    (hE : (ma * c ^ 2 + Ta) + (mA * c ^ 2 + 0) = (mb * c ^ 2 + Tb) + (mB * c ^ 2 + TB)) :
    Tb + TB = Ta + qValue ma mA mb mB c := by
  sorry

/-- **Minimum kinetic energy of the products.** At fixed total momentum `p_a = p_b + p_B` the
products carry at least the centre-of-mass kinetic energy `‖p_a‖² / (2(m_b + m_B))`. -/
theorem kineticEnergy_products_ge {mb mB : ℝ} (hb : 0 < mb) (hB : 0 < mB) {pa pb pB : V}
    (hp : pb + pB = pa) :
    kineticEnergy (mb + mB) pa ≤ kineticEnergy mb pb + kineticEnergy mB pB := by
  sorry

/-- **Threshold criterion.** For any Q-value, momentum- and energy-conserving product momenta
exist iff the projectile's kinetic energy is at least `T_th = −Q (m_b + m_B)/(m_b + m_B − m_a)`. -/
theorem reaction_solution_exists_iff [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma)
    (hb : 0 < mb) (hB : 0 < mB) (hlt : ma < mb + mB) (pa : V) :
    (∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB) ↔
      thresholdEnergy ma mb mB Q ≤ kineticEnergy ma pa := by
  sorry

/-- **Endothermic reactions.** For `Q < 0` the threshold `T_th` is positive, and the reaction is
kinematically allowed iff `T_a ≥ T_th`. -/
theorem endothermic_threshold [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb)
    (hB : 0 < mB) (hlt : ma < mb + mB) (hQ : Q < 0) (pa : V) :
    0 < thresholdEnergy ma mb mB Q ∧
      ((∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB) ↔
        thresholdEnergy ma mb mB Q ≤ kineticEnergy ma pa) := by
  sorry

/-- **Textbook threshold.** If the masses are taken equal on both sides,
`m_b + m_B = m_a + m_A`, the exact threshold is `T_th = −Q (1 + m_a/m_A)`. -/
theorem thresholdEnergy_of_mass_conservation {ma mA mb mB Q : ℝ} (hA : 0 < mA)
    (hmass : mb + mB = ma + mA) : thresholdEnergy ma mb mB Q = -Q * (1 + ma / mA) := by
  sorry

/-- **Products move together at threshold.** If `T_a = T_th` then both products have the same
velocity `p_b/m_b = p_B/m_B = p_a/(m_b + m_B)`. -/
theorem velocity_at_threshold {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb) (hB : 0 < mB)
    (hlt : ma < mb + mB) {pa pb pB : V} (hsol : IsReactionSolution ma mb mB Q pa pb pB)
    (hth : kineticEnergy ma pa = thresholdEnergy ma mb mB Q) :
    mb⁻¹ • pb = (mb + mB)⁻¹ • pa ∧ mB⁻¹ • pB = (mb + mB)⁻¹ • pa := by
  sorry

/-- **Centre-of-mass velocity at threshold.** With `m_b + m_B = m_a + m_A`, at `T_a = T_th` both
products move with the initial centre-of-mass velocity `p_a/(m_a + m_A)`. -/
theorem velocity_at_threshold_eq_cm {ma mA mb mB Q : ℝ} (ha : 0 < ma) (hA : 0 < mA)
    (hb : 0 < mb) (hB : 0 < mB) (hmass : mb + mB = ma + mA) {pa pb pB : V}
    (hsol : IsReactionSolution ma mb mB Q pa pb pB)
    (hth : kineticEnergy ma pa = thresholdEnergy ma mb mB Q) :
    mb⁻¹ • pb = (ma + mA)⁻¹ • pa ∧ mB⁻¹ • pB = (ma + mA)⁻¹ • pa := by
  sorry

/-- **Exothermic reactions have no threshold.** For `Q ≥ 0` momentum- and energy-conserving
product momenta exist for every projectile momentum, including `p_a = 0`. -/
theorem exothermic_solution_exists [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb)
    (hB : 0 < mB) (hlt : ma < mb + mB) (hQ : 0 ≤ Q) (pa : V) :
    ∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB := by
  sorry

end Coelestis.NuclearPhysics
