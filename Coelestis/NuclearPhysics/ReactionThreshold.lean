import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# NP-14 · Reaction Q-value and nonrelativistic threshold energy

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
Q-value), and the kinetic masses `m_a, m_b, m_B` are the rest masses: this is the standard
nonrelativistic treatment, in which the small mass change `−Q/c²` is ignored in the kinetic terms
but kept in the energy balance. A pair of product momenta `(p_b, p_B)` is a *solution*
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

The statements are those of `CoelestisStatements/NuclearPhysics/ReactionThreshold.lean`, checked by
the comparator. Only Mathlib is used (`norm_add_sq_real`, `norm_sub_sq_real`, `Real.sqrt`).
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

/-- CM decomposition of the kinetic energy of two bodies. -/
private lemma kinetic_cm_split {mb mB : ℝ} (hb : 0 < mb) (hB : 0 < mB) (pb pB : V) :
    kineticEnergy mb pb + kineticEnergy mB pB =
      kineticEnergy (mb + mB) (pb + pB) +
        mb * mB / (mb + mB) / 2 * ‖mb⁻¹ • pb - mB⁻¹ • pB‖ ^ 2 := by
  unfold kineticEnergy
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hb, abs_of_pos hB, RCLike.conj_to_real]
  have hM : 0 < mb + mB := by linarith
  field_simp
  ring

omit [InnerProductSpace ℝ V] in
private lemma kineticEnergy_total {ma M : ℝ} (pa : V) (hM : 0 < M) (ha : 0 < ma) :
    kineticEnergy M pa = ma / M * kineticEnergy ma pa := by
  unfold kineticEnergy; field_simp

private lemma thresholdEnergy_pos {ma mb mB Q : ℝ} (hb : 0 < mb) (hB : 0 < mB) (hlt : ma < mb + mB)
    (hQ : Q < 0) : 0 < thresholdEnergy ma mb mB Q := by
  unfold thresholdEnergy
  have : 0 < mb + mB - ma := by linarith
  have : 0 < -Q := by linarith
  positivity

/-- **Q-value as kinetic-energy gain.** Conservation of total (rest plus kinetic) energy with the
target at rest, `(m_a c² + T_a) + (m_A c² + 0) = (m_b c² + T_b) + (m_B c² + T_B)`, gives
`T_b + T_B = T_a + Q` with `Q = (m_a + m_A − m_b − m_B) c²`. -/
theorem qValue_eq_kinetic_gain {ma mA mb mB c Ta Tb TB : ℝ}
    (hE : (ma * c ^ 2 + Ta) + (mA * c ^ 2 + 0) = (mb * c ^ 2 + Tb) + (mB * c ^ 2 + TB)) :
    Tb + TB = Ta + qValue ma mA mb mB c := by
  unfold qValue
  linarith

/-- **Minimum kinetic energy of the products.** At fixed total momentum `p_a = p_b + p_B` the
products carry at least the centre-of-mass kinetic energy `‖p_a‖² / (2(m_b + m_B))`. -/
theorem kineticEnergy_products_ge {mb mB : ℝ} (hb : 0 < mb) (hB : 0 < mB) {pa pb pB : V}
    (hp : pb + pB = pa) :
    kineticEnergy (mb + mB) pa ≤ kineticEnergy mb pb + kineticEnergy mB pB := by
  rw [kinetic_cm_split hb hB, hp]
  have : 0 ≤ mb * mB / (mb + mB) / 2 * ‖mb⁻¹ • pb - mB⁻¹ • pB‖ ^ 2 := by positivity
  linarith

/-- **Threshold criterion.** For any Q-value, momentum- and energy-conserving product momenta
exist iff the projectile's kinetic energy is at least `T_th = −Q (m_b + m_B)/(m_b + m_B − m_a)`. -/
theorem reaction_solution_exists_iff [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma)
    (hb : 0 < mb) (hB : 0 < mB) (hlt : ma < mb + mB) (pa : V) :
    (∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB) ↔
      thresholdEnergy ma mb mB Q ≤ kineticEnergy ma pa := by
  have hM : 0 < mb + mB := by linarith
  have hD : 0 < mb + mB - ma := by linarith
  have key : thresholdEnergy ma mb mB Q ≤ kineticEnergy ma pa ↔
      kineticEnergy (mb + mB) pa ≤ kineticEnergy ma pa + Q := by
    rw [kineticEnergy_total pa hM ha, thresholdEnergy, div_le_iff₀ hD, div_mul_eq_mul_div,
      div_le_iff₀ hM]
    constructor <;> intro h <;> nlinarith
  rw [key]
  constructor
  · rintro ⟨pb, pB, hp, hE⟩
    rw [← hE]; exact kineticEnergy_products_ge hb hB hp
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set e : V := ‖v‖⁻¹ • v with he
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    clear_value e
    set M := mb + mB with hMdef
    set μ := mb * mB / M with hμ
    have hμpos : 0 < μ := by positivity
    set E := kineticEnergy ma pa + Q - kineticEnergy M pa with hEdef
    have hE0 : 0 ≤ E := by linarith
    set r := Real.sqrt (2 * E / μ) with hr
    refine ⟨(mb / M) • pa + (μ * r) • e, (mB / M) • pa - (μ * r) • e, ?_, ?_⟩
    · rw [add_add_sub_cancel, ← add_smul, ← add_div, div_self hM.ne', one_smul]
    · rw [kinetic_cm_split hb hB, add_add_sub_cancel, ← add_smul, ← add_div, div_self hM.ne',
        one_smul]
      have hrel : mb⁻¹ • ((mb / M) • pa + (μ * r) • e) - mB⁻¹ • ((mB / M) • pa - (μ * r) • e)
          = r • e := by
        have h1 : mb⁻¹ * (mb / M) = mB⁻¹ * (mB / M) := by field_simp
        have h2 : mb⁻¹ * (μ * r) + mB⁻¹ * (μ * r) = r := by
          rw [hμ]; field_simp; ring
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, h1]
        rw [show r • e = (mb⁻¹ * (μ * r)) • e + (mB⁻¹ * (μ * r)) • e by rw [← add_smul, h2]]
        abel
      rw [hrel, norm_smul, he1, mul_one, Real.norm_eq_abs, sq_abs, hr,
        Real.sq_sqrt (by positivity)]
      rw [← hMdef, ← hμ, hEdef]
      field_simp
      ring

/-- **Endothermic reactions.** For `Q < 0` the threshold `T_th` is positive, and the reaction is
kinematically allowed iff `T_a ≥ T_th`. -/
theorem endothermic_threshold [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb)
    (hB : 0 < mB) (hlt : ma < mb + mB) (hQ : Q < 0) (pa : V) :
    0 < thresholdEnergy ma mb mB Q ∧
      ((∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB) ↔
        thresholdEnergy ma mb mB Q ≤ kineticEnergy ma pa) := by
  exact ⟨thresholdEnergy_pos hb hB hlt hQ, reaction_solution_exists_iff ha hb hB hlt pa⟩

/-- **Textbook threshold.** If the masses are taken equal on both sides,
`m_b + m_B = m_a + m_A`, the exact threshold is `T_th = −Q (1 + m_a/m_A)`. -/
theorem thresholdEnergy_of_mass_conservation {ma mA mb mB Q : ℝ} (hA : 0 < mA)
    (hmass : mb + mB = ma + mA) : thresholdEnergy ma mb mB Q = -Q * (1 + ma / mA) := by
  unfold thresholdEnergy
  rw [hmass, add_sub_cancel_left]
  field_simp
  ring

/-- **Products move together at threshold.** If `T_a = T_th` then both products have the same
velocity `p_b/m_b = p_B/m_B = p_a/(m_b + m_B)`. -/
theorem velocity_at_threshold {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb) (hB : 0 < mB)
    (hlt : ma < mb + mB) {pa pb pB : V} (hsol : IsReactionSolution ma mb mB Q pa pb pB)
    (hth : kineticEnergy ma pa = thresholdEnergy ma mb mB Q) :
    mb⁻¹ • pb = (mb + mB)⁻¹ • pa ∧ mB⁻¹ • pB = (mb + mB)⁻¹ • pa := by
  obtain ⟨hp, hE⟩ := hsol
  have hM : 0 < mb + mB := by linarith
  have hD : 0 < mb + mB - ma := by linarith
  have hmin : kineticEnergy (mb + mB) pa = kineticEnergy ma pa + Q := by
    rw [kineticEnergy_total pa hM ha, hth, thresholdEnergy]
    field_simp; ring
  rw [kinetic_cm_split hb hB, hp, hmin] at hE
  have hμ : 0 < mb * mB / (mb + mB) / 2 := by positivity
  have hz : ‖mb⁻¹ • pb - mB⁻¹ • pB‖ ^ 2 = 0 := by
    have := mul_eq_zero.mp (show mb * mB / (mb + mB) / 2 * ‖mb⁻¹ • pb - mB⁻¹ • pB‖ ^ 2 = 0 by
      linarith)
    exact this.resolve_left hμ.ne'
  have hrel : mb⁻¹ • pb = mB⁻¹ • pB := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff
    two_ne_zero |>.mp hz))
  have hpb : pb = mb • (mb⁻¹ • pb) := by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hpB : pB = mB • (mb⁻¹ • pb) := by
    rw [hrel, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have hw : mb⁻¹ • pb = (mb + mB)⁻¹ • pa := by
    rw [← hp]
    conv_rhs => rw [hpb, hpB, ← add_smul, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
  exact ⟨hw, hrel ▸ hw⟩

/-- **Centre-of-mass velocity at threshold.** With `m_b + m_B = m_a + m_A`, at `T_a = T_th` both
products move with the initial centre-of-mass velocity `p_a/(m_a + m_A)`. -/
theorem velocity_at_threshold_eq_cm {ma mA mb mB Q : ℝ} (ha : 0 < ma) (hA : 0 < mA)
    (hb : 0 < mb) (hB : 0 < mB) (hmass : mb + mB = ma + mA) {pa pb pB : V}
    (hsol : IsReactionSolution ma mb mB Q pa pb pB)
    (hth : kineticEnergy ma pa = thresholdEnergy ma mb mB Q) :
    mb⁻¹ • pb = (ma + mA)⁻¹ • pa ∧ mB⁻¹ • pB = (ma + mA)⁻¹ • pa := by
  rw [← hmass]
  exact velocity_at_threshold ha hb hB (by linarith) hsol hth

/-- **Exothermic reactions have no threshold.** For `Q ≥ 0` momentum- and energy-conserving
product momenta exist for every projectile momentum, including `p_a = 0`. -/
theorem exothermic_solution_exists [Nontrivial V] {ma mb mB Q : ℝ} (ha : 0 < ma) (hb : 0 < mb)
    (hB : 0 < mB) (hlt : ma < mb + mB) (hQ : 0 ≤ Q) (pa : V) :
    ∃ pb pB : V, IsReactionSolution ma mb mB Q pa pb pB := by
  rw [reaction_solution_exists_iff ha hb hB hlt]
  have h1 : thresholdEnergy ma mb mB Q ≤ 0 := by
    unfold thresholdEnergy
    have : 0 < mb + mB - ma := by linarith
    apply div_nonpos_of_nonpos_of_nonneg _ this.le
    nlinarith
  have h2 : 0 ≤ kineticEnergy ma pa := by unfold kineticEnergy; positivity
  linarith

end Coelestis.NuclearPhysics
