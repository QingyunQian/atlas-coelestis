import Coelestis.Relativistic.SpinOrbit

/-!
# Tests for RQ-06 · Spin–orbit coupling and fine-structure splitting

1. **The hypotheses can hold together**: for a p orbital (`l = 1`, `n = 2`) the hypothesis
   `1 ≤ n` holds, and both multiplets contain a nonzero vector (the highest weights `k = 0`), so
   `fineStructure_splitting` is not vacuous.
2. **Known answer, levels**: with `ξ = 1` and `l = 1` the levels are `ξ l/2 = 1/2` and
   `−ξ(l + 1)/2 = −1`, with gap `3/2 = ξ(2l + 1)/2`.
3. **Known answer, operator**: computed directly from the ladder matrices, without `spin_orbit`,
   the stretched state `|m_l = 1⟩|↑⟩` satisfies `L·S = 1/2`, and `2|m_l = 1⟩|↓⟩ − |m_l = 0⟩|↑⟩`
   (the `j = ½, m = ½` state in lean_dft's unnormalised basis) satisfies `L·S = −1`.
-/

namespace Coelestis.Relativistic.Test

open QM.AngularMomentum

/-- Test 1: for `n = 2` the hypothesis holds and both multiplets contain a nonzero vector. -/
example : 1 ≤ 2 ∧ coupledVec (K := ℚ) 2 0 0 ≠ 0 ∧ coupledVec (K := ℚ) 2 1 0 ≠ 0 := by
  obtain ⟨h0, -, h1, -⟩ := fineStructure_multiplicity (K := ℚ) (n := 2) (by norm_num)
  exact ⟨by norm_num, h0.ne_zero (0 : Fin 4), h1.ne_zero (0 : Fin 2)⟩

/-- Test 1, applied: the theorem gives the two eigenvalue equations for these vectors. -/
example :
    spinOrbitHamiltonian (1 : ℚ) 2 (coupledVec 2 0 0) =
        upperLevel (1 : ℚ) 2 • coupledVec 2 0 0 ∧
      spinOrbitHamiltonian (1 : ℚ) 2 (coupledVec 2 1 0) =
        lowerLevel (1 : ℚ) 2 • coupledVec 2 1 0 := by
  obtain ⟨hv, hw, -⟩ := fineStructure_splitting (K := ℚ) (n := 2) (by norm_num) 1
    (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨hv, hw⟩

/-- Test 2: the levels of a p orbital with `ξ = 1`. -/
example : upperLevel (1 : ℚ) 2 = 1 / 2 ∧ lowerLevel (1 : ℚ) 2 = -1 ∧
    upperLevel (1 : ℚ) 2 - lowerLevel 1 2 = 3 / 2 := by
  norm_num [upperLevel, lowerLevel]

/-- The basis vector `e_{(i, s)}` of `V_1 ⊗ V_{1/2}`; `i = 0` is `m_l = 1`, `s = 0` is `↑`. -/
def e (i : Fin 3) (s : Fin 2) : Fin 3 × Fin 2 → ℚ := Pi.single (i, s) 1

/-- Test 3: the stretched state `|1, ↑⟩` has `L·S = 1/2 = l/2`. -/
example : spinOrbitLS (K := ℚ) 2 (e 0 0) = (1 / 2 : ℚ) • e 0 0 := by
  funext q
  obtain ⟨i, s⟩ := q
  fin_cases i <;> fin_cases s <;>
    norm_num [spinOrbitLS, spinOrbit, onFst_apply, onSnd_apply, spinSp, spinSm, spinSz, e,
      Pi.single_apply, Prod.ext_iff]

/-- Test 3: the state `2|1, ↓⟩ − |0, ↑⟩` has `L·S = −1 = −(l + 1)/2`. -/
example : spinOrbitLS (K := ℚ) 2 ((2 : ℚ) • e 0 1 - e 1 0) =
    (-1 : ℚ) • ((2 : ℚ) • e 0 1 - e 1 0) := by
  funext q
  obtain ⟨i, s⟩ := q
  fin_cases i <;> fin_cases s <;>
    norm_num [spinOrbitLS, spinOrbit, onFst_apply, onSnd_apply, spinSp, spinSm, spinSz, e,
      Pi.single_apply, Prod.ext_iff]

end Coelestis.Relativistic.Test
