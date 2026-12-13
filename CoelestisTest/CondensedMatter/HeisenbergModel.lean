import Coelestis.CondensedMatter.HeisenbergModel

/-!
# Tests for CD-01 · Heisenberg exchange model

1. **The hypotheses can hold together**: the two-site dimer with the single edge `(0, 1)` has no
   self-loop, and `J = 1 ≥ 0`.
2. **Known answer**: on the dimer, `H |↑↑⟩ = −(1/4) |↑↑⟩`, the triplet energy `−J/4`.
3. **Known answer**: `S_tot^z |↑↑⟩ = 1 · |↑↑⟩` for two sites.
4. **Known answer**: on the dimer, `S_tot⁻ |↑↑⟩` has amplitude `1` on `|↓↑⟩` and on `|↑↓⟩`, so the
   lowered state is nonzero (the `S^z = 0` triplet member), with the same energy `−1/4`.
5. **Known answer**: `S_0 · S_1 |↑↓⟩` has amplitude `−1/4` on `|↑↓⟩` and `1/2` on `|↓↑⟩`,
   matching `(2P − 1)/4`.
-/

namespace Coelestis.CondensedMatter.Test

open Coelestis.CondensedMatter

/-- The dimer edge set `{(0, 1)}`. -/
def dimer : Finset (Fin 2 × Fin 2) := {(0, 1)}

theorem dimer_noLoop : ∀ e ∈ dimer, e.1 ≠ e.2 := by decide

/-- Test 1: the hypotheses of `heisenberg_expect_ge` hold together. -/
example : (∀ e ∈ dimer, e.1 ≠ e.2) ∧ (0 : ℝ) ≤ 1 := ⟨dimer_noLoop, zero_le_one⟩

/-- Test 2: the polarized dimer has energy `−1/4`. -/
example : heisenberg 1 dimer polarized = ((-(1 / 4) : ℝ) : ℂ) • polarized := by
  rw [heisenberg_polarized 1 dimer dimer_noLoop]
  norm_num [dimer]

/-- Test 3: `S_tot^z |↑↑⟩ = |↑↑⟩`. -/
example : totalSpin 2 (polarized (N := 2)) = (1 : ℂ) • polarized := by
  rw [totalSpin_z_polarized]; norm_num

/-- Test 4a: `S_tot⁻ |↑↑⟩` has amplitude `1` on `|↓↑⟩`. -/
example : (totalLowering (polarized (N := 2))) ![1, 0] = 1 := by
  simp [totalLowering, totalSpin, spinOp, siteOp, spinHalf, polarized, Fin.sum_univ_two,
    Pi.single_apply, funext_iff, Fin.forall_fin_two, Function.update]
  ring_nf; simp [Complex.I_sq]; norm_num

/-- Test 4b: the lowered dimer state has the polarized energy `−1/4`. -/
example : heisenberg 1 dimer (totalLowering (polarized (N := 2))) =
    ((-(1 / 4) : ℝ) : ℂ) • totalLowering (polarized (N := 2)) := by
  have h := heisenberg_lowering_pow_polarized 1 dimer dimer_noLoop 1
  rw [pow_one] at h
  rw [h]; norm_num [dimer]

/-- Test 5: `S_0 · S_1 |↑↓⟩ = (1/2)|↓↑⟩ − (1/4)|↑↓⟩`, read off two amplitudes. -/
example : heisenbergSpinDot (0 : Fin 2) 1 (Pi.single ![0, 1] 1) ![0, 1] = -(1 / 4) ∧
    heisenbergSpinDot (0 : Fin 2) 1 (Pi.single ![0, 1] 1) ![1, 0] = 1 / 2 := by
  rw [spinDot_eq_swap (by decide)]
  simp [swapOp, funext_iff, Fin.forall_fin_two]
  norm_num

end Coelestis.CondensedMatter.Test
