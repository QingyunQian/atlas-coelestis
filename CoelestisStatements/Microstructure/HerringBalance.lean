import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MK-05 · Herring triple-junction balance, isotropic (Young/Lami) form (statement)

**Theory.** Where three grain boundaries (or interfaces between three phases) meet, the boundary
tensions must balance at the junction. Herring's general equation includes torque terms
`dγᵢ/dθ` from the dependence of the boundary energy on orientation. If those are neglected
(isotropic boundaries), the balance is `γ₁ t₁ + γ₂ t₂ + γ₃ t₃ = 0` for the unit vectors `tᵢ` along
the boundaries, and the triangle of forces gives `γ₁ / sin θ₁ = γ₂ / sin θ₂ = γ₃ / sin θ₃`, where
`θᵢ` is the dihedral angle opposite boundary `i` (the angle between the other two boundaries).
Equal tensions give 120° angles.

**Setting.** A planar cross-section through the junction: the boundary directions are unit vectors
of `EuclideanSpace ℝ (Fin 2)`, the tensions are real numbers `γᵢ > 0`, angles are Mathlib's
unoriented vector angles `InnerProductGeometry.angle` (values in `[0, π]`), with
`θ₁ = ∠(t₂, t₃)`, `θ₂ = ∠(t₃, t₁)`, `θ₃ = ∠(t₁, t₂)`.

Statements: law of cosines `cos θ₁ = (γ₁² − γ₂² − γ₃²)/(2γ₂γ₃)`; `θ₁ + θ₂ + θ₃ = 2π`;
non-degeneracy (`sin θ₁ > 0`) iff the strict triangle inequalities hold; Lami's theorem; existence of
a balanced configuration for every admissible set of tensions; equal tensions give equal opposite
angles, three equal tensions give `2π/3`; when `γ₁ ≥ γ₂ + γ₃` (wetting) no non-degenerate junction
exists, and for `γ₁ > γ₂ + γ₃` none at all.

**Proof sketch.** Squaring `γ₂ t₂ + γ₃ t₃ = −γ₁ t₁` gives the law of cosines; then
`sin² θ₁ · 4γ₂²γ₃² = 2(γ₁²γ₂² + γ₂²γ₃² + γ₃²γ₁²) − γ₁⁴ − γ₂⁴ − γ₃⁴`, a symmetric expression, which
gives Lami's ratios. The angle sum is Mathlib's triangle angle sum applied to the triangle of forces
`γ₁ t₁, γ₂ t₂, γ₃ t₃`. The converse is an explicit construction in an orthonormal basis.

**Not covered.** The torque terms `dγ/dθ` of the full Herring equation (anisotropic boundary
energy); junction lines in three dimensions and quadruple points; boundary curvature, triple-junction
drag and kinetics (grain growth, von Neumann–Mullins, MK-08); the orientation (handedness) of the
configuration, which unoriented angles do not record.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Microstructure/HerringBalance.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id MK-05
(propositions MK-05.1 to MK-05.9).
-/

namespace Coelestis.Microstructure

open InnerProductGeometry Real
open scoped RealInnerProductSpace

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- **Law of cosines for the junction (MK-05.1).** If three unit vectors `t₁, t₂, t₃` in the plane
carry tensions `γ₁, γ₂, γ₃` that balance, `γ₁ t₁ + γ₂ t₂ + γ₃ t₃ = 0`, then the dihedral angle
`θ₁ = ∠(t₂, t₃)` opposite boundary 1 satisfies `cos θ₁ = (γ₁² − γ₂² − γ₃²) / (2 γ₂ γ₃)`. -/
theorem cos_dihedral_eq_of_balance (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    cos (angle t₂ t₃) = (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) := by
  sorry

/-- **The three dihedral angles fill the full turn (MK-05.2).** With positive tensions in balance
(only `t₂` needs to be nonzero; here it is a unit vector), `θ₁ + θ₂ + θ₃ = 2π`, where
`θ₁ = ∠(t₂, t₃)`, `θ₂ = ∠(t₃, t₁)`, `θ₃ = ∠(t₁, t₂)`. This holds also in the degenerate collinear
case. -/
theorem dihedral_angle_sum_eq_two_pi (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃) (hu₂ : ‖t₂‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    angle t₂ t₃ + angle t₃ t₁ + angle t₁ t₂ = 2 * π := by
  sorry

/-- **Non-degeneracy criterion (MK-05.3).** For a balanced junction with positive tensions, the
boundaries 2 and 3 are not collinear (`sin θ₁ > 0`) exactly when the tensions satisfy the three
strict triangle inequalities. -/
theorem sin_dihedral_pos_iff (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    0 < sin (angle t₂ t₃) ↔ γ₁ < γ₂ + γ₃ ∧ γ₂ < γ₃ + γ₁ ∧ γ₃ < γ₁ + γ₂ := by
  sorry

/-- **Herring's balance in Young/Lami form (MK-05.4).** For a balanced junction with positive
tensions that is non-degenerate (`sin θ₁ > 0`), all three dihedral angles have positive sine and
`γ₁ / sin θ₁ = γ₂ / sin θ₂ = γ₃ / sin θ₃` (Lami's theorem). -/
theorem herring_lami (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (hnd : 0 < sin (angle t₂ t₃)) :
    0 < sin (angle t₃ t₁) ∧ 0 < sin (angle t₁ t₂) ∧
      γ₁ / sin (angle t₂ t₃) = γ₂ / sin (angle t₃ t₁) ∧
      γ₂ / sin (angle t₃ t₁) = γ₃ / sin (angle t₁ t₂) := by
  sorry

/-- **Converse: every admissible set of tensions is realised (MK-05.5).** Positive tensions
satisfying the strict triangle inequalities admit three unit vectors in the plane in balance; the
dihedral angle opposite boundary 1 then has `cos θ₁ = (γ₁² − γ₂² − γ₃²) / (2 γ₂ γ₃)` and the
configuration is non-degenerate. -/
theorem exists_balanced_of_triangle (γ₁ γ₂ γ₃ : ℝ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (ht₁ : γ₁ < γ₂ + γ₃) (ht₂ : γ₂ < γ₃ + γ₁) (ht₃ : γ₃ < γ₁ + γ₂) :
    ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧ γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0 ∧
      cos (angle t₂ t₃) = (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) ∧
      0 < sin (angle t₂ t₃) := by
  sorry

/-- **Equal tensions give equal opposite angles (MK-05.6).** If `γ₂ = γ₃` in a balanced junction,
the dihedral angles opposite boundaries 2 and 3 are equal: `θ₂ = θ₃`. -/
theorem equal_tensions_equal_angles (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (heq : γ₂ = γ₃) :
    angle t₃ t₁ = angle t₁ t₂ := by
  sorry

/-- **Isotropic boundaries meet at 120° (MK-05.7).** Three boundaries of equal tension `γ > 0`
in balance meet with all three dihedral angles equal to `2π/3`. -/
theorem isotropic_junction_angles (γ : ℝ) (t₁ t₂ t₃ : E²) (hγ : 0 < γ)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ • t₁ + γ • t₂ + γ • t₃ = 0) :
    angle t₂ t₃ = 2 * π / 3 ∧ angle t₃ t₁ = 2 * π / 3 ∧ angle t₁ t₂ = 2 * π / 3 := by
  sorry

/-- **Wetting limit (MK-05.8).** If `γ₁ ≥ γ₂ + γ₃`, a balanced junction exists only at equality
`γ₁ = γ₂ + γ₃` and only in the degenerate form `θ₁ = 0`: boundaries 2 and 3 run along the same
direction, so boundary 1 is wetted (replaced by the two other interfaces). Hence no non-degenerate
junction exists. -/
theorem wetting_forces_zero_angle (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (hwet : γ₂ + γ₃ ≤ γ₁) :
    γ₁ = γ₂ + γ₃ ∧ angle t₂ t₃ = 0 := by
  sorry

/-- **No junction beyond the wetting limit (MK-05.9).** If `γ₁ > γ₂ + γ₃`, there are no unit
vectors in balance. -/
theorem not_balanced_of_wetting (γ₁ γ₂ γ₃ : ℝ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hwet : γ₂ + γ₃ < γ₁) :
    ¬ ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧ γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0 := by
  sorry

end Coelestis.Microstructure
