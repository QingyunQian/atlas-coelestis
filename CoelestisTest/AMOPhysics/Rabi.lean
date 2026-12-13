import AxQM.Concrete.DetunedRabiAbsorption

/-!
# Checks for the imported detuned Rabi formula (AM-09)

A detuned pulse with half-detuning 3, coupling 4 and time π/10 reaches the expected
transition probability 16/25. On resonance, a π pulse is checked directly against the
opposite-level entry of the matrix exponential.
-/

set_option autoImplicit false

open AxQM.Concrete Matrix NormedSpace
open scoped Matrix.Norms.Operator

example : 1 - Complex.normSq ((exp (-(Complex.I * (↑(Real.pi / 10) : ℂ)) •
    detunedBlock 3 4)) 0 0) = 16 / 25 := by
  have hfrequency : (5 : ℝ) = Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) := by
    symm
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [detunedBlock_absorptionProb 3 4 (Real.pi / 10) 5 hfrequency (by norm_num)]
  rw [show 5 * (Real.pi / 10) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

example : Complex.normSq ((exp (-(Complex.I * (↑(Real.pi / 2) : ℂ)) •
    detunedBlock 0 1)) 1 0) = 1 := by
  have hsquare : detunedBlock 0 1 * detunedBlock 0 1 = 1 := by
    rw [detunedBlock_mul_self]
    norm_num
  rw [show -(Complex.I * (↑(Real.pi / 2) : ℂ)) = (↑(-(Real.pi / 2)) : ℂ) * Complex.I by
    push_cast
    ring]
  have hexp := exp_smul_mul_I_of_mul_self_eq_one hsquare (-(Real.pi / 2))
  erw [hexp]
  simp [detunedBlock, Complex.normSq_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
