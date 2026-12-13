import Coelestis.Elasticity.CubicSymmetry

/-! EA-02 checks with a nonzero, independently constructed tensor that has cubic symmetry
but is anisotropic, and with an isotropic tensor with nonzero shear. -/

namespace CoelestisTest.Elasticity.CubicSymmetry

open Coelestis.Elasticity OMAI.PhyslibBridge.Elasticity

private def axial : Stiffness := fun a b c d => if a = b ∧ a = c ∧ a = d then 3 else 0

private theorem axial_minor (a b c d : Fin 3) :
    axial a b c d = axial b a c d ∧ axial a b c d = axial a b d c := by
  simp only [axial]
  have hFirst : (a = b ∧ a = c ∧ a = d) ↔ (b = a ∧ b = c ∧ b = d) := by
    constructor
    · rintro ⟨rfl, h, h'⟩
      exact ⟨rfl, h, h'⟩
    · rintro ⟨rfl, h, h'⟩
      exact ⟨rfl, h, h'⟩
  have hSecond : (a = b ∧ a = c ∧ a = d) ↔ (a = b ∧ a = d ∧ a = c) := by
    constructor <;> rintro ⟨hab, hleft, hright⟩ <;> exact ⟨hab, hright, hleft⟩
  exact ⟨if_congr hFirst rfl rfl, if_congr hSecond rfl rfl⟩

private theorem axial_cubicInvariant : CubicInvariant axial := by
  intro p s hs a b c d
  simp only [axial, p.injective.eq_iff]
  split
  · next hall =>
    obtain ⟨rfl, rfl, rfl⟩ := hall
    calc
      _ = (s a ^ 2)^2 * 3 := by ring
      _ = 3 := by rw [hs]; norm_num
  · simp

example : axial = cubic 3 0 0 := by
  simpa [axial] using (cubicInvariant_iff axial axial_minor).mp axial_cubicInvariant

example : ¬ OrthogonallyInvariant axial := by
  have heq : axial = cubic 3 0 0 := by
    simpa [axial] using (cubicInvariant_iff axial axial_minor).mp axial_cubicInvariant
  rw [heq, orthogonallyInvariant_cubic_iff]
  norm_num

example : OrthogonallyInvariant (cubic 7 1 3) := by
  exact (orthogonallyInvariant_cubic_iff 7 1 3).mpr (by norm_num)

example : cubic 7 1 3 1 2 1 2 = 3 := by norm_num [cubic, kron]

end CoelestisTest.Elasticity.CubicSymmetry
