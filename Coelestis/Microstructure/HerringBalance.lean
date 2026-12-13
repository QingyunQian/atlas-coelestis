import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MK-05 · Herring triple-junction balance, isotropic (Young/Lami) form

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

Catalogue id MK-05 (propositions MK-05.1 to MK-05.9).
-/

namespace Coelestis.Microstructure

open InnerProductGeometry Real
open scoped RealInnerProductSpace

local notation "E²" => EuclideanSpace ℝ (Fin 2)

private lemma inner_eq_of_balance {γ₁ γ₂ γ₃ : ℝ} {t₁ t₂ t₃ : E²} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    cos (angle t₂ t₃) = (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) := by
  rw [cos_angle, hu₂, hu₃, mul_one, div_one]
  have hsum : γ₂ • t₂ + γ₃ • t₃ = -(γ₁ • t₁) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← add_assoc]; exact hbal
  have hn := congrArg (fun v => ‖v‖ ^ 2) hsum
  simp only [norm_neg, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, hu₁, hu₂, hu₃] at hn
  field_simp
  linear_combination hn

/-- **Law of cosines for the junction (MK-05.1).** If three unit vectors `t₁, t₂, t₃` in the plane
carry tensions `γ₁, γ₂, γ₃` that balance, `γ₁ t₁ + γ₂ t₂ + γ₃ t₃ = 0`, then the dihedral angle
`θ₁ = ∠(t₂, t₃)` opposite boundary 1 satisfies `cos θ₁ = (γ₁² − γ₂² − γ₃²) / (2 γ₂ γ₃)`. -/
theorem cos_dihedral_eq_of_balance (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    cos (angle t₂ t₃) = (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) :=
  inner_eq_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal


private lemma sin_sq_mul_of_balance {γ₁ γ₂ γ₃ : ℝ} {t₁ t₂ t₃ : E²} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    sin (angle t₂ t₃) ^ 2 * (4 * γ₂ ^ 2 * γ₃ ^ 2) =
      2 * (γ₁ ^ 2 * γ₂ ^ 2 + γ₂ ^ 2 * γ₃ ^ 2 + γ₃ ^ 2 * γ₁ ^ 2) - γ₁ ^ 4 - γ₂ ^ 4 - γ₃ ^ 4 := by
  rw [sin_sq, inner_eq_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal]
  field_simp
  ring

private lemma cyc {γ₁ γ₂ γ₃ : ℝ} {t₁ t₂ t₃ : E²} (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    γ₂ • t₂ + γ₃ • t₃ + γ₁ • t₁ = 0 := by
  rw [← hbal]; abel

private lemma tri_of_balance {γ₁ γ₂ γ₃ : ℝ} {t₁ t₂ t₃ : E²} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (h₁ : 0 < γ₁) :
    γ₁ ≤ γ₂ + γ₃ ∧ γ₂ ≤ γ₃ + γ₁ ∧ γ₃ ≤ γ₁ + γ₂ := by
  have hc := inner_eq_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal
  have hc2 := inner_eq_of_balance h₃ h₁ hu₂ hu₃ hu₁ (cyc hbal)
  have hle := cos_le_one (angle t₂ t₃)
  have hge := neg_one_le_cos (angle t₂ t₃)
  rw [hc, div_le_one (by positivity)] at hle
  rw [hc, le_div_iff₀ (by positivity)] at hge
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The three dihedral angles fill the full turn (MK-05.2).** With positive tensions in balance
(only `t₂` needs to be nonzero; here it is a unit vector), `θ₁ + θ₂ + θ₃ = 2π`, where
`θ₁ = ∠(t₂, t₃)`, `θ₂ = ∠(t₃, t₁)`, `θ₃ = ∠(t₁, t₂)`. This holds also in the degenerate collinear
case. -/
theorem dihedral_angle_sum_eq_two_pi (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃) (hu₂ : ‖t₂‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    angle t₂ t₃ + angle t₃ t₁ + angle t₁ t₂ = 2 * π := by
  have hb : γ₂ • t₂ ≠ 0 := smul_ne_zero h₂.ne' (by rintro rfl; simp at hu₂)
  have h := angle_add_angle_sub_add_angle_sub_eq_pi (γ₁ • t₁) (y := -(γ₂ • t₂)) (neg_ne_zero.2 hb)
  have e1 : γ₁ • t₁ - -(γ₂ • t₂) = -(γ₃ • t₃) := by
    rw [sub_neg_eq_add, eq_neg_iff_add_eq_zero]; exact hbal
  have e2 : -(γ₂ • t₂) - γ₁ • t₁ = γ₃ • t₃ := by
    rw [← neg_add', neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add, add_comm (γ₂ • t₂)]; exact hbal
  rw [e1, e2, angle_neg_right, angle_neg_right, angle_neg_left, angle_smul_left_of_pos _ _ h₁,
    angle_smul_right_of_pos _ _ h₂, angle_smul_left_of_pos _ _ h₁, angle_smul_right_of_pos _ _ h₃,
    angle_smul_left_of_pos _ _ h₂, angle_smul_right_of_pos _ _ h₃] at h
  rw [angle_comm t₃ t₁]
  linarith

/-- **Non-degeneracy criterion (MK-05.3).** For a balanced junction with positive tensions, the
boundaries 2 and 3 are not collinear (`sin θ₁ > 0`) exactly when the tensions satisfy the three
strict triangle inequalities. -/
theorem sin_dihedral_pos_iff (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) :
    0 < sin (angle t₂ t₃) ↔ γ₁ < γ₂ + γ₃ ∧ γ₂ < γ₃ + γ₁ ∧ γ₃ < γ₁ + γ₂ := by
  have hs := sin_sq_mul_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal
  have hnn := sin_angle_nonneg t₂ t₃
  obtain ⟨a, b, c⟩ := tri_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal h₁
  have hD : 2 * (γ₁ ^ 2 * γ₂ ^ 2 + γ₂ ^ 2 * γ₃ ^ 2 + γ₃ ^ 2 * γ₁ ^ 2) - γ₁ ^ 4 - γ₂ ^ 4 - γ₃ ^ 4 =
      (γ₁ + γ₂ + γ₃) * ((γ₂ + γ₃ - γ₁) * ((γ₃ + γ₁ - γ₂) * (γ₁ + γ₂ - γ₃))) := by ring
  rw [hD] at hs
  constructor
  · intro hpos
    have hP : 0 < (γ₁ + γ₂ + γ₃) * ((γ₂ + γ₃ - γ₁) * ((γ₃ + γ₁ - γ₂) * (γ₁ + γ₂ - γ₃))) := by
      rw [← hs]; positivity
    have hA := pos_of_mul_pos_right hP (by linarith)
    have hB := pos_of_mul_pos_right hA (by linarith)
    have hC := pos_of_mul_pos_left hA (by linarith)
    have hE := pos_of_mul_pos_left hB (by linarith)
    have hF := pos_of_mul_pos_right hB (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a', b', c'⟩
    have hP : 0 < (γ₁ + γ₂ + γ₃) * ((γ₂ + γ₃ - γ₁) * ((γ₃ + γ₁ - γ₂) * (γ₁ + γ₂ - γ₃))) := by
      have : 0 < γ₂ + γ₃ - γ₁ := by linarith
      have : 0 < γ₃ + γ₁ - γ₂ := by linarith
      have : 0 < γ₁ + γ₂ - γ₃ := by linarith
      positivity
    rw [← hs] at hP
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h] at hP; simp at hP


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
  have hb2 := cyc hbal
  have hb3 := cyc hb2
  have s1 := sin_sq_mul_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal
  have s2 := sin_sq_mul_of_balance h₃ h₁ hu₂ hu₃ hu₁ hb2
  have s3 := sin_sq_mul_of_balance h₁ h₂ hu₃ hu₁ hu₂ hb3
  set D := 2 * (γ₁ ^ 2 * γ₂ ^ 2 + γ₂ ^ 2 * γ₃ ^ 2 + γ₃ ^ 2 * γ₁ ^ 2) - γ₁ ^ 4 - γ₂ ^ 4 - γ₃ ^ 4
    with hDdef
  have e2 : 2 * (γ₂ ^ 2 * γ₃ ^ 2 + γ₃ ^ 2 * γ₁ ^ 2 + γ₁ ^ 2 * γ₂ ^ 2) - γ₂ ^ 4 - γ₃ ^ 4 - γ₁ ^ 4
    = D := by rw [hDdef]; ring
  have e3 : 2 * (γ₃ ^ 2 * γ₁ ^ 2 + γ₁ ^ 2 * γ₂ ^ 2 + γ₂ ^ 2 * γ₃ ^ 2) - γ₃ ^ 4 - γ₁ ^ 4 - γ₂ ^ 4
    = D := by rw [hDdef]; ring
  rw [e2] at s2
  rw [e3] at s3
  set x := sin (angle t₂ t₃)
  set y := sin (angle t₃ t₁)
  set z := sin (angle t₁ t₂)
  have hD : 0 < D := by rw [← s1]; positivity
  have hy0 : 0 ≤ y := sin_angle_nonneg _ _
  have hz0 : 0 ≤ z := sin_angle_nonneg _ _
  have hy : 0 < y := by
    rcases hy0.lt_or_eq with h | h
    · exact h
    · rw [← h] at s2; simp at s2; linarith
  have hz : 0 < z := by
    rcases hz0.lt_or_eq with h | h
    · exact h
    · rw [← h] at s3; simp at s3; linarith
  refine ⟨hy, hz, ?_, ?_⟩
  · rw [div_eq_div_iff hnd.ne' hy.ne']
    have hsq : (γ₁ * y) ^ 2 = (γ₂ * x) ^ 2 := by
      have := s2.trans s1.symm
      have h4 : (0:ℝ) < 4 * γ₃ ^ 2 := by positivity
      apply mul_right_cancel₀ h4.ne'
      linear_combination this
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  · rw [div_eq_div_iff hy.ne' hz.ne']
    have hsq : (γ₂ * z) ^ 2 = (γ₃ * y) ^ 2 := by
      have := s3.trans s2.symm
      have h4 : (0:ℝ) < 4 * γ₁ ^ 2 := by positivity
      apply mul_right_cancel₀ h4.ne'
      linear_combination this
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq


/-- **Converse: every admissible set of tensions is realised (MK-05.5).** Positive tensions
satisfying the strict triangle inequalities admit three unit vectors in the plane in balance; the
dihedral angle opposite boundary 1 then has `cos θ₁ = (γ₁² − γ₂² − γ₃²) / (2 γ₂ γ₃)` and the
configuration is non-degenerate. -/
theorem exists_balanced_of_triangle (γ₁ γ₂ γ₃ : ℝ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (ht₁ : γ₁ < γ₂ + γ₃) (ht₂ : γ₂ < γ₃ + γ₁) (ht₃ : γ₃ < γ₁ + γ₂) :
    ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧ γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0 ∧
      cos (angle t₂ t₃) = (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) ∧
      0 < sin (angle t₂ t₃) := by
  set c := (γ₁ ^ 2 - γ₂ ^ 2 - γ₃ ^ 2) / (2 * γ₂ * γ₃) with hc
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; nlinarith
  have hc2 : -1 ≤ c := by rw [hc, le_div_iff₀ (by positivity)]; nlinarith
  set s := √(1 - c ^ 2) with hs
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂⟩ : ∃ e₁ e₂ : E², ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by simp, by simp,
      by simp [EuclideanSpace.inner_single_left]⟩
  have he₁₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  obtain ⟨t₃, ht₃def⟩ : ∃ t₃ : E², t₃ = c • e₁ + s • e₂ := ⟨_, rfl⟩
  have hu₃ : ‖t₃‖ = 1 := by
    have : ‖t₃‖ ^ 2 = 1 := by
      simp only [ht₃def, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
        he₁₂, he₁, he₂, Real.norm_eq_abs, mul_pow, sq_abs]
      linear_combination hs2
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
  have hin : ⟪e₁, t₃⟫ = c := by
    simp only [ht₃def, inner_add_right, real_inner_smul_right, he₁₁, he₁₂]; ring
  obtain ⟨v, hvdef⟩ : ∃ v : E², v = γ₂ • e₁ + γ₃ • t₃ := ⟨_, rfl⟩
  have hv : ‖v‖ = γ₁ := by
    have : ‖v‖ ^ 2 = γ₁ ^ 2 := by
      simp only [hvdef, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hin, hu₃, he₁, Real.norm_eq_abs, mul_pow, sq_abs, hc]
      field_simp
      ring
    exact (pow_left_inj₀ (norm_nonneg _) h₁.le two_ne_zero).1 this
  have hu₁ : ‖(-γ₁⁻¹) • v‖ = 1 := by
    rw [norm_smul, hv, norm_neg, Real.norm_eq_abs, abs_inv, abs_of_pos h₁, inv_mul_cancel₀ h₁.ne']
  have hbal : γ₁ • ((-γ₁⁻¹) • v) + γ₂ • e₁ + γ₃ • t₃ = 0 := by
    rw [smul_smul, mul_neg, mul_inv_cancel₀ h₁.ne', neg_one_smul, add_assoc, ← hvdef]
    exact neg_add_cancel v
  refine ⟨(-γ₁⁻¹) • v, e₁, t₃, hu₁, he₁, hu₃, hbal,
    cos_dihedral_eq_of_balance γ₁ γ₂ γ₃ _ _ _ h₂ h₃ hu₁ he₁ hu₃ hbal,
    (sin_dihedral_pos_iff γ₁ γ₂ γ₃ _ _ _ h₁ h₂ h₃ hu₁ he₁ hu₃ hbal).2 ⟨ht₁, ht₂, ht₃⟩⟩


private lemma angle_eq_of_cos_eq {x y : E²} {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (h : cos (angle x y) = cos θ) : angle x y = θ :=
  injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩ ⟨h0, hπ⟩ h

/-- **Equal tensions give equal opposite angles (MK-05.6).** If `γ₂ = γ₃` in a balanced junction,
the dihedral angles opposite boundaries 2 and 3 are equal: `θ₂ = θ₃`. -/
theorem equal_tensions_equal_angles (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (heq : γ₂ = γ₃) :
    angle t₃ t₁ = angle t₁ t₂ := by
  have hb2 := cyc hbal
  have c2 := inner_eq_of_balance h₃ h₁ hu₂ hu₃ hu₁ hb2
  have c3 := inner_eq_of_balance h₁ h₂ hu₃ hu₁ hu₂ (cyc hb2)
  apply angle_eq_of_cos_eq (angle_nonneg _ _) (angle_le_pi _ _)
  rw [c2, c3, heq]
  ring

/-- **Isotropic boundaries meet at 120° (MK-05.7).** Three boundaries of equal tension `γ > 0`
in balance meet with all three dihedral angles equal to `2π/3`. -/
theorem isotropic_junction_angles (γ : ℝ) (t₁ t₂ t₃ : E²) (hγ : 0 < γ)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ • t₁ + γ • t₂ + γ • t₃ = 0) :
    angle t₂ t₃ = 2 * π / 3 ∧ angle t₃ t₁ = 2 * π / 3 ∧ angle t₁ t₂ = 2 * π / 3 := by
  have hb2 := cyc hbal
  have c1 := inner_eq_of_balance hγ hγ hu₁ hu₂ hu₃ hbal
  have c2 := inner_eq_of_balance hγ hγ hu₂ hu₃ hu₁ hb2
  have c3 := inner_eq_of_balance hγ hγ hu₃ hu₁ hu₂ (cyc hb2)
  have hcos : cos (2 * π / 3) = (γ ^ 2 - γ ^ 2 - γ ^ 2) / (2 * γ * γ) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    field_simp
    ring
  have h0 : 0 ≤ 2 * π / 3 := by positivity
  have hπ : 2 * π / 3 ≤ π := by linarith [pi_pos]
  exact ⟨angle_eq_of_cos_eq h0 hπ (c1.trans hcos.symm),
    angle_eq_of_cos_eq h0 hπ (c2.trans hcos.symm), angle_eq_of_cos_eq h0 hπ (c3.trans hcos.symm)⟩

/-- **Wetting limit (MK-05.8).** If `γ₁ ≥ γ₂ + γ₃`, a balanced junction exists only at equality
`γ₁ = γ₂ + γ₃` and only in the degenerate form `θ₁ = 0`: boundaries 2 and 3 run along the same
direction, so boundary 1 is wetted (replaced by the two other interfaces). Hence no non-degenerate
junction exists. -/
theorem wetting_forces_zero_angle (γ₁ γ₂ γ₃ : ℝ) (t₁ t₂ t₃ : E²)
    (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hu₁ : ‖t₁‖ = 1) (hu₂ : ‖t₂‖ = 1) (hu₃ : ‖t₃‖ = 1)
    (hbal : γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0) (hwet : γ₂ + γ₃ ≤ γ₁) :
    γ₁ = γ₂ + γ₃ ∧ angle t₂ t₃ = 0 := by
  have heq : γ₁ = γ₂ + γ₃ := le_antisymm (tri_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal h₁).1 hwet
  refine ⟨heq, ?_⟩
  rw [← cos_eq_one_iff_angle_eq_zero, inner_eq_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal, heq]
  field_simp
  ring

/-- **No junction beyond the wetting limit (MK-05.9).** If `γ₁ > γ₂ + γ₃`, there are no unit
vectors in balance. -/
theorem not_balanced_of_wetting (γ₁ γ₂ γ₃ : ℝ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (h₃ : 0 < γ₃)
    (hwet : γ₂ + γ₃ < γ₁) :
    ¬ ∃ t₁ t₂ t₃ : E², ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖t₃‖ = 1 ∧ γ₁ • t₁ + γ₂ • t₂ + γ₃ • t₃ = 0 := by
  rintro ⟨t₁, t₂, t₃, hu₁, hu₂, hu₃, hbal⟩
  have := (tri_of_balance h₂ h₃ hu₁ hu₂ hu₃ hbal h₁).1
  linarith

end Coelestis.Microstructure
