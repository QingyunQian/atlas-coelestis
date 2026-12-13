import Coelestis.Microstructure.VonNeumannMullins

/-!
# Tests for MK-08 · von Neumann–Mullins law

1. **The hypotheses can hold together** (the statements are not vacuous): algebraic data for six
   straight sides and 120° junctions (`a = (1, 0)`, `b = (−1/2, √3/2)`, `c = (−1/2, −√3/2)` at
   every vertex, zero curvature and velocity) satisfy the hypotheses of `von_neumann_mullins`,
   giving `dA/dt = 0`. These repeated tangent vectors are local junction data; this witness does not
   construct a globally closed hexagonal boundary.
2. **Known answers**: a three-sided grain bounded by circular arcs of unit curvature and length
   `π/3` meeting at 120° shrinks at `dA/dt = −π M γ`; a five-sided grain shrinks at `π M γ / 3`, a
   seven-sided one grows at `π M γ / 3`.
-/

namespace Coelestis.Microstructure.Test.VNM

open InnerProductGeometry Real

local notation "E²" => EuclideanSpace ℝ (Fin 2)

noncomputable def a : E² := !₂[1, 0]
noncomputable def b : E² := !₂[-1 / 2, √3 / 2]
noncomputable def c : E² := !₂[-1 / 2, -(√3 / 2)]

theorem norm_a : ‖a‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [a, Fin.sum_univ_two]

theorem norm_b : ‖b‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [b, Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num

theorem norm_c : ‖c‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [c, Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num

theorem balance (γ : ℝ) : γ • a + γ • b + γ • c = 0 := by
  ext i; fin_cases i <;> simp [a, b, c]; ring

theorem angle_ab : angle a b = 2 * π / 3 :=
  (isotropic_junction_angles 1 a b c one_pos norm_a norm_b norm_c (balance 1)).2.2

/-- Test 1: the regular hexagonal grain satisfies all hypotheses; its area is stationary. -/
example (M γ : ℝ) (hγ : 0 < γ) :
    (0 : ℝ) = π * M * γ / 3 * ((6 : ℕ) - 6) :=
  von_neumann_mullins 6 M γ 0 hγ (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ => π / 3)
    (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c)
    (fun _ => balance γ) (fun _ => by rw [angle_ab]; ring)
    (by simp; ring) (fun _ _ _ => by simp) (by simp)

/-- Test 2a: a three-sided grain whose sides are circular arcs of unit curvature and length `π/3`
(total side curvature `π = 2π − 3 · π/3`) shrinks at `dA/dt = −π M γ`. -/
example (M γ : ℝ) (hγ : 0 < γ) : -(π * M * γ) = π * M * γ / 3 * ((3 : ℕ) - 6) :=
  von_neumann_mullins 3 M γ (-(π * M * γ)) hγ (fun _ => π / 3) (fun _ _ => 1)
    (fun _ _ => M * γ) (fun _ => π / 3)
    (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c)
    (fun _ => balance γ) (fun _ => by rw [angle_ab]; ring)
    (by simp; ring) (fun _ _ _ => by ring) (by simp; ring)

/-- Test 2b: five-sided grains shrink, seven-sided grains grow, at rate `π M γ / 3`. -/
example (M γ : ℝ) : π * M * γ / 3 * ((5 : ℕ) - 6) = -(π * M * γ / 3) ∧
    π * M * γ / 3 * ((7 : ℕ) - 6) = π * M * γ / 3 := by
  constructor <;> push_cast <;> ring

example : π * 1 * 1 / 3 * ((5 : ℕ) - 6) < 0 :=
  ((von_neumann_mullins_sign 5 1 1 one_pos one_pos).1).2 (by norm_num)

end Coelestis.Microstructure.Test.VNM
