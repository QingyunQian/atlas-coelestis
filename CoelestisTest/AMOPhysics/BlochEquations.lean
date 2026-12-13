import Coelestis.AMOPhysics.BlochEquations

/-!
# Tests for AM-10 · Bloch equations

1. **The hypotheses can hold together**: the equilibrium `M(t) = (0, 0, M₀)` solves the Bloch
   equations in any field `B₀ ẑ`, for any `γ`, `T₁`, `T₂`; then `bloch_tendsto` applies with
   `T₁ = T₂ = 1`.
2. **The free-precession hypothesis can hold with motion**: `M(t) = (cos t, −sin t, 0)` solves
   `M' = M × ẑ` (`γ = 1`), and its length stays `1`.
3. **Known answer**: `blochRHS` with `γ = T₁ = T₂ = M₀ = 1`, `B = ẑ`, `M = x̂` is `(−1, −1, 1)`.
4. **Known answer**: `blochSolution` at `t = 0` is the initial vector, and with `γ B₀ = 0` and
   `T₁ = T₂ = 1` at `t = 1` it is `(e⁻¹ m_x, e⁻¹ m_y, M₀ + (m_z − M₀) e⁻¹)`.
-/

namespace Coelestis.AMOPhysics.Test

open Matrix Filter Topology

/-- Test 1: the equilibrium magnetization solves the Bloch equations. -/
theorem equilibrium_solves (γ T₁ T₂ M₀ B₀ : ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (![0, 0, M₀] : Fin 3 → ℝ))
      (blochRHS γ T₁ T₂ M₀ ![0, 0, B₀] ![0, 0, M₀]) t := by
  convert hasDerivAt_const t (![0, 0, M₀] : Fin 3 → ℝ) using 1
  funext i
  fin_cases i <;> simp [blochRHS, cross_apply]

example (M₀ B₀ : ℝ) :
    Tendsto (fun _ : ℝ => (![0, 0, M₀] : Fin 3 → ℝ)) atTop (𝓝 ![0, 0, M₀]) :=
  bloch_tendsto 1 1 1 M₀ B₀ one_pos one_pos _ (equilibrium_solves 1 1 1 M₀ B₀)

/-- Test 2: clockwise precession about `ẑ` solves the free-precession hypothesis. -/
theorem rotation_precesses (t : ℝ) :
    HasDerivAt (fun s : ℝ => (![Real.cos s, -Real.sin s, 0] : Fin 3 → ℝ))
      ((1 : ℝ) • ((![Real.cos t, -Real.sin t, 0] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1])) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).congr_deriv (by simp [cross_apply])
  · exact (Real.hasDerivAt_sin t).neg.congr_deriv (by simp [cross_apply])
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [cross_apply])

example (t : ℝ) :
    (![Real.cos t, -Real.sin t, 0] : Fin 3 → ℝ) ⬝ᵥ ![Real.cos t, -Real.sin t, 0] = 1 := by
  rw [precession_dot_self_const 1 (fun _ => ![0, 0, 1])
    (fun s => ![Real.cos s, -Real.sin s, 0]) rotation_precesses t]
  simp [dotProduct, Fin.sum_univ_three]

/-- Test 3: a known value of the Bloch right-hand side. -/
example : blochRHS 1 1 1 1 ![0, 0, 1] ![1, 0, 0] = ![-1, -1, 1] := by
  funext i
  fin_cases i <;> norm_num [blochRHS, cross_apply]

/-- Test 4: the explicit solution starts at the initial vector. -/
example (γ T₁ T₂ M₀ B₀ : ℝ) : blochSolution γ T₁ T₂ M₀ B₀ ![3, 4, 5] 0 = ![3, 4, 5] := by
  funext i
  fin_cases i <;> simp [blochSolution]

/-- Without precession, one unit of time with `T₁ = T₂ = 1` multiplies the deviations by `e⁻¹`. -/
example : blochSolution 1 1 1 2 0 ![3, 4, 5] 1 =
    ![Real.exp (-1) * 3, Real.exp (-1) * 4, 2 + 3 * Real.exp (-1)] := by
  funext i
  fin_cases i <;> norm_num [blochSolution]

end Coelestis.AMOPhysics.Test
