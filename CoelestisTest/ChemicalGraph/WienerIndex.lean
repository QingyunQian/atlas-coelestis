import Coelestis.ChemicalGraph.WienerIndex

/-!
# Tests for CG-09 · Wiener index

1. **The hypotheses can hold together** (the statements are not vacuous): the n-propane skeleton
   `P_3` and the complete graph `K_3` are connected.
2. **Known answers** (Wiener 1947 path numbers): n-butane `W(P_4) = 10`, n-pentane `W(P_5) = 20`,
   triangle `W(K_3) = 3`; one distance in the path graph `d(0, 3) = 3` in `P_4`.
3. **The equality case is sharp**: `P_3` is connected but not complete, and indeed
   `2 W(P_3) = 8 > 6 = 3 · 2`.
-/

namespace Coelestis.ChemicalGraph.Test

open SimpleGraph

/-- Test 1: the connectedness hypothesis holds for the propane skeleton and for `K_3`. -/
example : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)

example : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top

/-- Test 2a: n-butane. -/
example : wienerIndex (pathGraph 4) = 10 := by
  have := wienerIndex_pathGraph 4
  omega

/-- Test 2b: n-pentane. -/
example : wienerIndex (pathGraph 5) = 20 := by
  have := wienerIndex_pathGraph 5
  omega

/-- Test 2c: the triangle `K_3`. -/
example : wienerIndex (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have := wienerIndex_top (V := Fin 3)
  simp at this
  omega

/-- Test 2d: end-to-end distance in the butane skeleton. -/
example : (pathGraph 4).dist 0 3 = 3 := by
  rw [pathGraph_dist]
  rfl

/-- Test 3: the lower bound is strict for the connected, non-complete `P_3`. -/
example : Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) < 2 * wienerIndex (pathGraph 3) := by
  have := wienerIndex_pathGraph 3
  simp
  omega

example : pathGraph 3 ≠ ⊤ := by
  intro hTop
  have h := (two_mul_wienerIndex_eq_iff (pathGraph 3) (connected_pathGraph.mpr (by decide))).mpr hTop
  have := wienerIndex_pathGraph 3
  simp at h
  omega

end Coelestis.ChemicalGraph.Test
