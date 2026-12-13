import Coelestis.Bonding.CoulsonFischer

/-!
# Tests for CB-03 · Full valence bond and full CI coincide in the same basis

1. **The hypotheses can hold together**: the orbital space `Fin 2 → ℝ` with its standard basis
   `a = (1, 0)`, `b = (0, 1)` and the independent parameter value `S = 1/2` satisfy `|S| < 1` and the basis
   hypothesis of the dimension theorems.
2. **Known answer**: for `S = -1/2` the normalization `√(2(1 + S)) = 1`, so `σ_g = a + b = (1, 1)`;
   for `S = 1/2` likewise `σ_u = a − b = (1, −1)`.
3. **Known answer**: at `S = 1/2` the bonding normalization is `c = (√3)⁻¹`, so `c² = 1/3`.
4. **Known answer**: the covalent structure is symmetric, and the full space has dimension 3 and the
   g-symmetric space dimension 2 for this concrete basis.
5. The covalent and ionic structures lie in the MO spans at `S = 1/2`.
-/

namespace Coelestis.Bonding.Test

open TensorProduct Module

/-- The standard basis of the two-orbital space `ℝ²`. -/
noncomputable abbrev e₂ : Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)

/-- Test 1: the hypotheses hold together for `S = 1/2` and the standard basis. -/
example : |(1 / 2 : ℝ)| < 1 ∧ LinearIndependent ℝ e₂ := by
  refine ⟨?_, e₂.linearIndependent⟩
  rw [abs_of_pos (by norm_num)]; norm_num

/-- Test 2a: at `S = -1/2` the bonding MO is `(1, 1)`. -/
example : sigmaG (-1 / 2) (e₂ 0) (e₂ 1) = ![1, 1] := by
  have h : √(2 * (1 + (-1 / 2 : ℝ))) = 1 := by norm_num
  rw [sigmaG, h]
  ext i; fin_cases i <;> simp

/-- Test 2b: at `S = 1/2` the antibonding MO is `(1, -1)`. -/
example : sigmaU (1 / 2) (e₂ 0) (e₂ 1) = ![1, -1] := by
  have h : √(2 * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
  rw [sigmaU, h]
  ext i; fin_cases i <;> simp

/-- Test 3: at `S = 1/2` the normalization squared is `1/3`. -/
example : (√(2 * (1 + (1 / 2 : ℝ))))⁻¹ * (√(2 * (1 + (1 / 2 : ℝ))))⁻¹ = 1 / 3 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Test 4a: the covalent structure is a symmetric tensor. -/
example : covalent (e₂ 0) (e₂ 1) ∈ symmetricTensors (Fin 2 → ℝ) := by
  rw [← fullVBSpace_eq_symmetricTensors e₂]
  exact Submodule.subset_span (by simp)

/-- Test 4b: the full singlet space of the concrete basis has dimension 3. -/
example : finrank ℝ (fullVBSpace (e₂ 0) (e₂ 1)) = 3 := finrank_fullVBSpace e₂

/-- Test 4c: the g-symmetric space of the concrete basis has dimension 2. -/
example : finrank ℝ (geradeVBSpace (e₂ 0) (e₂ 1)) = 2 := finrank_geradeVBSpace e₂

/-- Test 5a: the covalent structure lies in the full CI space at `S = 1/2`. -/
example : covalent (e₂ 0) (e₂ 1) ∈ fullCISpace (1 / 2) (e₂ 0) (e₂ 1) := by
  rw [← fullVB_eq_fullCI (1 / 2) _ _ (by rw [abs_of_pos (by norm_num)]; norm_num)]
  exact Submodule.subset_span (by simp)

/-- Test 5b: the ionic structure lies in the span of `σ_g²` and `σ_u²` at `S = 1/2`. -/
example : ionic (e₂ 0) (e₂ 1) ∈ geradeCISpace (1 / 2) (e₂ 0) (e₂ 1) := by
  rw [← geradeVB_eq_geradeCI (1 / 2) _ _ (by rw [abs_of_pos (by norm_num)]; norm_num)]
  exact Submodule.subset_span (by simp)

end Coelestis.Bonding.Test
