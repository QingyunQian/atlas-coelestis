import Coelestis.Organic.CurtinHammett

/-!
# Tests for OR-04 · Curtin–Hammett principle

1. **The hypotheses can hold together**: with `K = 2`, `k_A = 1`, `k_B = 3`, the pre-equilibrium
   trajectory `A t = e^{−7t/3}`, `B t = 2 e^{−7t/3}` (decay constant
   `c = (k_A + k_B K)/(1 + K) = 7/3`) and the products `P_A t = (3/7)(1 − e^{−7t/3})`,
   `P_B t = (18/7)(1 − e^{−7t/3})` satisfy every hypothesis of `curtinHammett_ratio`.
2. **Known answer**: for that trajectory the theorem gives `P_B(1)/P_A(1) = K k_B / k_A = 6`,
   which agrees with the direct quotient `(18/7)/(3/7) = 6`.
3. **Known answer**: equal conformer free energies give `K = 1`; a zero barrier with
   `k_B T / h = 1` gives Eyring rate `1`.
4. **Known answer**: equal transition-state free energies give product ratio `1`, whatever the
   conformer free energies.
-/

namespace Coelestis.Organic.Test

open Real

/-- Conformer `A` along the pre-equilibrium trajectory. -/
noncomputable def A₀ (t : ℝ) : ℝ := exp (-(7 / 3) * t)
/-- Conformer `B = 2 A`. -/
noncomputable def B₀ (t : ℝ) : ℝ := 2 * exp (-(7 / 3) * t)
/-- Product of `A`. -/
noncomputable def PA₀ (t : ℝ) : ℝ := 3 / 7 * (1 - exp (-(7 / 3) * t))
/-- Product of `B`. -/
noncomputable def PB₀ (t : ℝ) : ℝ := 18 / 7 * (1 - exp (-(7 / 3) * t))

theorem hasDerivAt_decay (x : ℝ) :
    HasDerivAt (fun s => exp (-(7 / 3) * s)) (exp (-(7 / 3) * x) * (-(7 / 3))) x := by
  simpa using ((hasDerivAt_id x).const_mul (-(7 / 3) : ℝ)).exp

theorem pre : ∀ t, B₀ t = 2 * A₀ t := fun _ => rfl

theorem mass : ∀ t, HasDerivAt (fun s => A₀ s + B₀ s) (-(1 * A₀ t + 3 * B₀ t)) t := by
  intro t
  have h : HasDerivAt (fun s => A₀ s + B₀ s) _ t :=
    (hasDerivAt_decay t).add ((hasDerivAt_decay t).const_mul 2)
  convert h using 1
  simp only [A₀, B₀]; ring

theorem init : 0 < A₀ 0 + B₀ 0 := by norm_num [A₀, B₀]

theorem prodA : ∀ t, HasDerivAt PA₀ (1 * A₀ t) t := by
  intro t
  have h : HasDerivAt PA₀ _ t := ((hasDerivAt_decay t).const_sub 1).const_mul (3 / 7 : ℝ)
  convert h using 1
  simp only [A₀]; ring

theorem prodB : ∀ t, HasDerivAt PB₀ (3 * B₀ t) t := by
  intro t
  have h : HasDerivAt PB₀ _ t := ((hasDerivAt_decay t).const_sub 1).const_mul (18 / 7 : ℝ)
  convert h using 1
  simp only [B₀]; ring

/-- Test 1: the hypotheses of `curtinHammett_ratio` hold together. -/
example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (∀ t, B₀ t = 2 * A₀ t) ∧
    (∀ t, HasDerivAt (fun s => A₀ s + B₀ s) (-(1 * A₀ t + 3 * B₀ t)) t) ∧
    0 < A₀ 0 + B₀ 0 ∧ (∀ t, HasDerivAt PA₀ (1 * A₀ t) t) ∧
    (∀ t, HasDerivAt PB₀ (3 * B₀ t) t) ∧ PA₀ 0 = 0 ∧ PB₀ 0 = 0 :=
  ⟨by norm_num, by norm_num, pre, mass, init, prodA, prodB, by simp [PA₀], by simp [PB₀]⟩

/-- Test 2: the theorem gives product ratio `K k_B / k_A = 6` at `t = 1`. -/
example : PB₀ 1 / PA₀ 1 = 6 := by
  rw [curtinHammett_ratio (K := 2) (kA := 1) (kB := 3) (by norm_num) (by norm_num) pre mass init
    prodA prodB (by simp [PA₀]) (by simp [PB₀]) one_pos]
  norm_num

/-- Test 2: the direct quotient agrees. -/
example : PB₀ 1 / PA₀ 1 = 6 := by
  have hne : 3 / 7 * (1 - exp (-(7 / 3) * 1 : ℝ)) ≠ 0 := by
    have : exp (-(7 / 3) * 1 : ℝ) < 1 := by simp
    have : 0 < 1 - exp (-(7 / 3) * 1 : ℝ) := by linarith
    positivity
  simp only [PA₀, PB₀]
  rw [show (18 / 7 : ℝ) * (1 - exp (-(7 / 3) * 1)) = 6 * (3 / 7 * (1 - exp (-(7 / 3) * 1))) by
    ring, mul_div_assoc, div_self hne, mul_one]

/-- Test 3: equal conformer free energies give `K = 1`. -/
example (R T G : ℝ) : conformerEquilibriumConstant R T G G = 1 := by
  simp [conformerEquilibriumConstant]

/-- Test 3: zero barrier with unit prefactor gives Eyring rate `1`. -/
example (R : ℝ) : eyringRate 1 1 R 1 0 = 1 := by
  simp [eyringRate]

/-- Test 4: equal transition-state free energies give ratio `1`, for any conformer energies. -/
example (GA GB GTS : ℝ) :
    conformerEquilibriumConstant 8.314 298 GA GB * eyringRate 1.380649e-23 6.62607015e-34 8.314 298
        (GTS - GB) / eyringRate 1.380649e-23 6.62607015e-34 8.314 298 (GTS - GA) = 1 := by
  rw [curtinHammett_freeEnergy _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  simp

end Coelestis.Organic.Test
