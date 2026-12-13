import Coelestis.NuclearPhysics.SchmidtLines

/-!
# Tests for NP-08 · Schmidt lines

1. **The hypotheses can hold together**: for `l = 2` (a `d` orbital) the hypothesis `1 ≤ l`
   holds and the stretched `j = l − ½` state is a nonzero vector with `J_z = 3/2`.
2. **Known answer, Clebsch–Gordan weights**: for `l = 1` the stretched `p₁/₂` state has squared
   weights `1/3` on `|1, 0⟩|↑⟩` and `2/3` on `|1, 1⟩|↓⟩`, computed directly from the definitions.
3. **Known answer, Schmidt values** from the free-nucleon inputs `g_s = 5.586`, `g_l = 1`
   (proton) and `g_s = −3.826`, `g_l = 0` (neutron), as exact rationals:
   * proton `d₅/₂`: `2 + 2.793 = 4793/1000`; proton `d₃/₂`: `(3/5)(3 − 2.793) = 621/5000`;
   * neutron `d₅/₂`: `−1913/1000`; neutron `d₃/₂`: `(3/5)(1.913) = 5739/5000`.
   They are checked against the Landé formula directly and against the coupled-state expectation
   values. These are model values, not measured moments.
4. **Known answer, direct expectation value**: for `l = 1`, `⟨μ_z⟩` in the stretched `p₁/₂` state
   is `(1/3)(g_s/2) + (2/3)(g_l − g_s/2) = (2/3) g_l − g_s/6`, computed from the definitions.
-/

namespace Coelestis.NuclearPhysics.Test

open QM.AngularMomentum

/-- Test 1: for `l = 2` the hypotheses hold and the stretched `d₃/₂` state is nonzero with
`J_z = 3/2`. -/
example : 1 ≤ (2 : ℕ) ∧ hw (K := ℝ) (2 * 2) 1 1 ≠ 0 ∧
    pairJz (2 * 2) 1 (hw (K := ℝ) (2 * 2) 1 1) = (3 / 2 : ℝ) • hw (K := ℝ) (2 * 2) 1 1 := by
  obtain ⟨hne, -, hz, -⟩ := stretched_lower (l := 2) (by norm_num)
  refine ⟨by norm_num, hne, ?_⟩
  rw [hz]; norm_num

/-- Test 2: squared Clebsch–Gordan weights `1/3` and `2/3` of the stretched `p₁/₂` state,
computed from the definitions. -/
example : cgWeight 2 (hw 2 1 1) (1, 0) = 1 / 3 ∧ cgWeight 2 (hw 2 1 1) (0, 1) = 2 / 3 := by
  simp [cgWeight, pairIp, Fintype.sum_prod_type, Fin.sum_univ_succ, hw, cgc, spinN,
    Finset.prod_range_succ]
  norm_num

/-- Test 3a: proton `d₅/₂` from the Landé formula, `μ = 4793/1000`. -/
example : landeG 1 5.586 2 (5 / 2) * (5 / 2) = 4793 / 1000 := by
  norm_num [landeG]

/-- Test 3b: proton `d₃/₂` from the Landé formula, `μ = 621/5000`. -/
example : landeG 1 5.586 2 (3 / 2) * (3 / 2) = 621 / 5000 := by
  norm_num [landeG]

/-- Test 3c: neutron `d₅/₂` from the Landé formula, `μ = −1913/1000`. -/
example : landeG 0 (-3.826) 2 (5 / 2) * (5 / 2) = -1913 / 1000 := by
  norm_num [landeG]

/-- Test 3d: neutron `d₃/₂` from the Landé formula, `μ = 5739/5000`. -/
example : landeG 0 (-3.826) 2 (3 / 2) * (3 / 2) = 5739 / 5000 := by
  norm_num [landeG]

/-- Test 3e: the same four values as coupled-state expectation values in `d` (`l = 2`). -/
example :
    expectation (2 * 2) (muZ 1 5.586 (2 * 2)) (hw (2 * 2) 1 0) = 4793 / 1000 ∧
      expectation (2 * 2) (muZ 1 5.586 (2 * 2)) (hw (2 * 2) 1 1) = 621 / 5000 ∧
      expectation (2 * 2) (muZ 0 (-3.826) (2 * 2)) (hw (2 * 2) 1 0) = -1913 / 1000 ∧
      expectation (2 * 2) (muZ 0 (-3.826) (2 * 2)) (hw (2 * 2) 1 1) = 5739 / 5000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expectation_upper]; norm_num [schmidtUpper]
  · rw [expectation_lower _ _ (by norm_num)]; norm_num [schmidtLower]
  · rw [expectation_upper]; norm_num [schmidtUpper]
  · rw [expectation_lower _ _ (by norm_num)]; norm_num [schmidtLower]

/-- Test 4: `⟨μ_z⟩` in the stretched `p₁/₂` state computed from the definitions,
`(2/3) g_l − g_s/6`. -/
example (gl gs : ℝ) : expectation 2 (muZ gl gs 2) (hw 2 1 1) = 2 / 3 * gl - gs / 6 := by
  simp [expectation, muZ, pairIp, Fintype.sum_prod_type, Fin.sum_univ_succ, hw, cgc, spinN,
    Finset.prod_range_succ, onFst_apply, onSnd_apply, spinSz_apply]
  norm_num
  ring

end Coelestis.NuclearPhysics.Test
