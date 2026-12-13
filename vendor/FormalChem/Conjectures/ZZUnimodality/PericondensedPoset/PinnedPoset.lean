import Conjectures.ZZUnimodality.PericondensedPoset.Examples
import Conjectures.ZZUnimodality.PericondensedPoset.Pinned

open Finset Polynomial
namespace ZZPericondensedPoset
noncomputable section
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]

private def unionAntichains : Antichain P × Antichain Q ≃ Antichain (P ⊕ Q) where
  toFun ab := ⟨ab.1.val.disjSum ab.2.val, by
    intro x hx y hy hne h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hne (congrArg Sum.inl (ab.1.property.eq (inl_mem_disjSum.mp hx)
          (inl_mem_disjSum.mp hy) (Sum.inl_le_inl_iff.mp h)))
      | inr b => exact Sum.not_inl_le_inr h
    | inr a =>
      cases y with
      | inl b => exact Sum.not_inr_le_inl h
      | inr b => exact hne (congrArg Sum.inr (ab.2.property.eq (inr_mem_disjSum.mp hx)
          (inr_mem_disjSum.mp hy) (Sum.inr_le_inr_iff.mp h)))⟩
  invFun s := (⟨s.val.toLeft, fun _ ha _ hb hn h => hn (Sum.inl.inj
    (s.property.eq (mem_toLeft.mp ha) (mem_toLeft.mp hb) (Sum.inl_le_inl_iff.mpr h)))⟩,
    ⟨s.val.toRight, fun _ ha _ hb hn h => hn (Sum.inr.inj
    (s.property.eq (mem_toRight.mp ha) (mem_toRight.mp hb) (Sum.inr_le_inr_iff.mpr h)))⟩)
  left_inv _ := Prod.ext (Subtype.ext toLeft_disjSum) (Subtype.ext toRight_disjSum)
  right_inv _ := Subtype.ext toLeft_disjSum_toRight

theorem antichainPoly_disjoint_sum : antichainPoly (P ⊕ Q) = antichainPoly P * antichainPoly Q := by
  classical
  rw [antichainPoly,← unionAntichains.sum_comp (fun a : Antichain (P ⊕ Q) => (X : ℕ[X]) ^ a.val.card)]
  simp [unionAntichains, pow_add, antichainPoly, Fintype.sum_prod_type, sum_mul, mul_sum]
  exact sum_comm

abbrev pinnedPoset (n : ℕ) := (Spine 2 0 (fun _ => 0) ⊕ Spine 2 0 (fun _ => 0)) ⊕
  Spine 0 n (fun _ => 0)

theorem pinnedPoset_antichainPoly (n : ℕ) : antichainPoly (pinnedPoset n) = pinnedPoly ℕ n := by
  have h : antichainPoly (Spine 2 0 fun _ => 0) = 1+2*X := by
    rw [Spine.antichainPoly_spine]; simp [Spine.freeLeaves, nsmul_eq_mul]
  have ht : antichainPoly (Spine 0 n fun _ => 0) = (1+X)^n := by
    rw [Spine.antichainPoly_spine]; simp
  change antichainPoly (_ ⊕ _) = _
  rw [antichainPoly_disjoint_sum,antichainPoly_disjoint_sum, h,ht,pinnedPoly,pow_two]

theorem pinnedPoset_cubePoly (n : ℕ) : cubePoly (pinnedPoset n) = pinnedZZ ℕ n := by
  rw [cubePoly_eq_antichainPoly_shift,pinnedPoset_antichainPoly,pinned_shift]

end
end ZZPericondensedPoset
