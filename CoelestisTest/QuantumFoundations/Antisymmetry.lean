import Coelestis.QuantumFoundations.Antisymmetry
import Mathlib.Analysis.Complex.Basic

/-!
# QM-13 · Independent examples for finite-basis antisymmetry

The two-particle examples use the original signed average via its upstream determinant
formula. Two distinct basis orbitals produce a nonzero amplitude with opposite signs
on the two orderings. The same nonzero orbital in both slots gives zero. For the
vacuum the empty product is fixed, even with no available orbitals.
-/

namespace CoelestisTest.QuantumFoundations

open QM.ManyBody
open scoped BigOperators

private def orderedProduct (x : Fin 2 → Fin 2) : ℂ :=
  ∏ k, if x k = k then 1 else 0

example : anti orderedProduct (fun k => k) = (1 : ℂ) / 2 := by
  unfold orderedProduct
  rw [anti_prod (fun k x => if x = k then (1 : ℂ) else 0), Matrix.det_fin_two]
  norm_num [Nat.factorial]

example : anti orderedProduct (Equiv.swap (0 : Fin 2) 1) = -(1 : ℂ) / 2 := by
  unfold orderedProduct
  rw [anti_prod (fun k x => if x = k then (1 : ℂ) else 0), Matrix.det_fin_two]
  norm_num [Nat.factorial, Equiv.swap_apply_left, Equiv.swap_apply_right]

example : ∃ (φ : Fin 2 → Fin 2 → ℂ) (i j : Fin 2),
    i ≠ j ∧ φ i = φ j ∧ φ i 0 = 1 ∧
      anti (fun x : Fin 2 → Fin 2 => ∏ k, φ k (x k)) = 0 := by
  refine ⟨fun _ _ => 1, 0, 1, by decide, rfl, rfl, ?_⟩
  funext x
  rw [anti_prod (fun _ _ => (1 : ℂ)), Matrix.det_fin_two]
  simp

example : anti (fun _x : Fin 0 → Fin 0 => ∏ _k : Fin 0, (1 : ℂ)) = 1 := by
  funext x
  rw [anti_prod (fun _ _ => (1 : ℂ)), Matrix.det_isEmpty]
  simp

/-- The local antisymmetrizer theorem is exercised on the same repeated-orbital example. -/
example :
    (anti : ((Fin 2 → Fin 2) → ℂ) →ₗ[ℂ] ((Fin 2 → Fin 2) → ℂ))
      (fun _x : Fin 2 → Fin 2 => ∏ _k : Fin 2, (1 : ℂ)) = 0 := by
  exact Coelestis.QuantumFoundations.antisymmetrize_product_eq_zero
    (M := 2) (N := 2) (i := 0) (j := 1) (fun _ _ => (1 : ℂ)) (by decide) rfl

/-- The local range-dimension theorem gives the two-orbital, one-particle answer. -/
example : Module.finrank ℂ (LinearMap.range
    (anti : ((Fin 1 → Fin 2) → ℂ) →ₗ[ℂ] ((Fin 1 → Fin 2) → ℂ))) = 2 := by
  simpa using Coelestis.QuantumFoundations.finrank_antisymmetrizer_range 2 1

end CoelestisTest.QuantumFoundations
