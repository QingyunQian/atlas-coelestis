import Coelestis.Bonding.Hybridization

/-!
# Tests for CB-04 · Orthonormal spⁿ hybrids and the interhybrid angle relation

1. **The hypotheses can hold together** (the statements are not vacuous): the four tetrahedral
   directions are unit vectors whose sp³ hybrids are orthonormal, so the hypotheses of
   `s_character_sum`, `equivalent_hybrids_bound` (with `n = 3`, `k = 4`) and
   `four_equivalent_hybrids_sp3` are all met by one explicit example.
2. **Known answers.**
   * The tetrahedral angle is `arccos(−1/3)`, which lies strictly between 90° and 120°.
   * The four tetrahedral hybrids have s-character `1/4` each, summing to `1`.
   * Two sp² hybrids along `(1, 0, 0)` and `(−1/2, √3/2, 0)` are orthogonal (trigonal, 120°).
   * Two sp hybrids along `u` and `−u` are orthogonal (linear, 180°).
   * The overlap formula on `p_x`-type directions: `h(1/2, x̂)` is normalized.
-/

namespace Coelestis.Bonding.Test

open Coelestis.Bonding InnerProductGeometry Real

/-- Unit vector along `x`. -/
noncomputable def xHat : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

/-- Unit vector at 120° from `x` in the `xy` plane. -/
noncomputable def trigonalDir : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 2, √3 / 2, 0]

lemma norm_xHat : ‖xHat‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]; simp [xHat, Fin.sum_univ_three]

lemma norm_trigonalDir : ‖trigonalDir‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]
  simp [trigonalDir, Fin.sum_univ_three]
  rw [div_pow (√3), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Test 1a: a normalized hybrid exists (hypotheses of `hybrid_inner_self`). -/
example : inner ℝ (hybrid (1 / 2) xHat) (hybrid (1 / 2) xHat) = 1 :=
  hybrid_inner_self _ _ (by norm_num) norm_xHat

/-- Test 1b: four unit directions whose sp³ hybrids are orthonormal. -/
lemma tetrahedral_witness : (∀ i, ‖tetrahedralDirection i‖ = 1) ∧
    Orthonormal ℝ fun i => spHybrid 3 (tetrahedralDirection i) := by
  refine ⟨tetrahedralHybrid_eq_spHybrid.2.1, ?_⟩
  have h : (fun i => spHybrid 3 (tetrahedralDirection i)) = tetrahedralHybrid := by
    funext i; exact (tetrahedralHybrid_eq_spHybrid.1 i).symm
  rw [h]; exact tetrahedralHybrid_orthonormal

/-- Test 2a: the tetrahedral angle is `arccos(−1/3)`. -/
example : angle (tetrahedralDirection 0) (tetrahedralDirection 1) = Real.arccos (-1 / 3) := by
  have hc := tetrahedralHybrid_eq_spHybrid.2.2 0 1 (by decide)
  rw [← hc, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]

/-- Test 2b: `90° < arccos(−1/3) < 120°`. -/
example : π / 2 < Real.arccos (-1 / 3) ∧ Real.arccos (-1 / 3) < 2 * π / 3 := by
  constructor
  · rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  · have h : Real.arccos (-1 / 2) = 2 * π / 3 := by
      rw [show (-1 / 2 : ℝ) = Real.cos (2 * π / 3) by
        rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring]
      exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    rw [← h]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

/-- Test 2c: the s-characters of the tetrahedral hybrids are `1/4` and add up to `1`. -/
example : ∑ _i : Fin 4, (1 / √(1 + 3 : ℝ)) ^ 2 = 1 ∧ (1 / √(1 + 3 : ℝ)) ^ 2 = 1 / 4 := by
  have h : (1 / √(1 + 3 : ℝ)) ^ 2 = 1 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, h⟩
  rw [h]; simp

/-- Test 2d: trigonal sp² hybrids at 120° are orthogonal. -/
example : inner ℝ (spHybrid 2 xHat) (spHybrid 2 trigonalDir) = 0 := by
  rw [sp2_orthogonal_iff _ _ norm_xHat norm_trigonalDir, ← Real.arccos_cos (angle_nonneg _ _)
    (angle_le_pi _ _), cos_angle, norm_xHat, norm_trigonalDir, PiLp.inner_apply]
  simp [xHat, trigonalDir, Fin.sum_univ_three]
  rw [show 2 * π / 3 = π - π / 3 by ring, ← Real.arccos_cos (x := π - π / 3)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- Test 2e: linear sp hybrids along `u` and `−u` are orthogonal. -/
example : inner ℝ (spHybrid 1 xHat) (spHybrid 1 (-xHat)) = 0 := by
  rw [sp_orthogonal_iff _ _ norm_xHat (by rw [norm_neg, norm_xHat])]
  exact angle_self_neg_of_ne_zero (by
    intro h; have := norm_xHat; rw [h, norm_zero] at this; norm_num at this)

/-- Test 2f: the tetrahedral example meets the hypotheses of `equivalent_hybrids_bound` and of
`four_equivalent_hybrids_sp3`, and the latter returns the sp³ s-character `1/4`. -/
example : (1 / √(1 + 3 : ℝ)) ^ 2 = 1 / 4 ∧ Fintype.card (Fin 4) ≤ 4 :=
  ⟨(four_equivalent_hybrids_sp3 _ _ tetrahedral_witness.1 tetrahedral_witness.2).1,
    (equivalent_hybrids_bound 3 (by norm_num) _ tetrahedral_witness.1 tetrahedral_witness.2).1⟩

end Coelestis.Bonding.Test
