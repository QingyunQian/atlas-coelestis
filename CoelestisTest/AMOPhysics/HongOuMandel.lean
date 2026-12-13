import Coelestis.AMOPhysics.HongOuMandel

/-!
# Tests for AM-15 · Hong–Ou–Mandel effect

1. **The hypotheses can hold together** (AM-15.2 is not vacuous): the 50:50 splitter
   `(1/√2) [[1, 1], [1, −1]]` is unitary and balanced, so `hongOuMandel_balanced` applies to it and
   reproduces `hongOuMandel_5050`.
2. **Known answers.** With no optical element (`U = 1`) the state `|1,1⟩` stays put (amplitude 1);
   for the mode swap `[[0, 1], [1, 0]]` (full reflection) the coincidence amplitude is also 1, so
   AM-15.2's balance hypothesis is what makes the effect happen; for a lossy diagonal
   (0.6 / 0.8) element the permanent is `0.48 ≠ 0`, and an unbalanced rotation has a
   nonzero coincidence amplitude; the 50:50 splitter sends
   `|2,0⟩` to `|2,0⟩` with amplitude `1/2`.
-/

namespace Coelestis.AMOPhysics.Test

open Matrix Coelestis.AMOPhysics

private theorem sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The 50:50 splitter is unitary. -/
theorem beamSplitter5050_unitary : beamSplitter5050 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j <;>
    simp [beamSplitter5050, Matrix.mul_apply, Fin.sum_univ_two, hconj] <;>
    field_simp <;> linear_combination -sqrt2_sq

/-- Every entry of the 50:50 splitter has `|Uᵢⱼ|² = 1/2`. -/
theorem beamSplitter5050_balanced (i j : Fin 2) :
    Complex.normSq (beamSplitter5050 i j) = 1 / 2 := by
  have h : Complex.normSq ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), one_div]
  fin_cases i <;> fin_cases j <;> simp [beamSplitter5050, h]

/-- Witness: the hypotheses of AM-15.2 hold together. -/
example : twoPhotonMatrix beamSplitter5050 1 1 = 0 :=
  hongOuMandel_balanced _ beamSplitter5050_unitary beamSplitter5050_balanced

/-- No element: `|1,1⟩ → |1,1⟩` with amplitude 1. -/
example : twoPhotonMatrix 1 1 1 = 1 := by
  rw [twoPhotonMatrix_coincidence]; simp

/-- Mode swap: the coincidence amplitude is 1, not 0. -/
example : twoPhotonMatrix !![0, 1; 1, 0] 1 1 = 1 := by
  rw [twoPhotonMatrix_coincidence]; simp

/-- Lossy diagonal element: the permanent `0.6 · 0.8 = 0.48`. -/
example : twoPhotonMatrix !![(3 / 5 : ℂ), 0; 0, 4 / 5] 1 1 = 12 / 25 := by
  rw [twoPhotonMatrix_coincidence]; norm_num

/-- A lossless unbalanced real rotation has nonzero coincidence amplitude. -/
example : twoPhotonMatrix !![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5] 1 1 = -7 / 25 := by
  rw [twoPhotonMatrix_coincidence]; norm_num

/-- The 50:50 splitter sends `|2,0⟩` back to `|2,0⟩` with amplitude `1/2`. -/
example : twoPhotonMatrix beamSplitter5050 0 0 = 1 / 2 := by
  simp only [twoPhotonMatrix, twoPhotonBasis, beamSplitter5050, dotProduct, mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, Pi.star_apply]
  simp [Prod.ext_iff]
  field_simp
  linear_combination -sqrt2_sq

end Coelestis.AMOPhysics.Test
