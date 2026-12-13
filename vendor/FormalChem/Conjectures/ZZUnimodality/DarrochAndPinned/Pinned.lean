import Conjectures.ZZUnimodality.DarrochAndPinned.Translation
import Conjectures.ZZUnimodality.DarrochAndPinned.Templates

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality ZZPericondensedPoset Finset Polynomial
noncomputable section

private theorem column_profile (n : ℕ) (U : Finset Vertex) (hu : U ⊆ seam (n+1)) :
    tilePoly (pool (column n)) ((verts (column n) \ {keep n}) \ U) =
      if U = {give (n+1)} then 2+X else 0 := by
  have lift (k r : ℕ) (hr : r ∈ [0,1]) (D : Finset Vertex) (hd : D ⊆ seam (r+1)) :
      tilePoly (pool (column (2*k+r))) ((verts (column (2*k+r)) \ {keep (2*k+r)}) \
        D.map (vertexShift k)) =
        if D.map (vertexShift k) = {give (2*k+r+1)} then 2+X else 0 := by
    rw [column_shift,shift_verts,keep_shift,Nat.add_assoc,give_shift,
      ← map_singleton,← Finset.map_sdiff,← Finset.map_sdiff,translated_poly,column_profile_small hr D hd]
    rw [← Finset.map_singleton (vertexShift k) (give (r+1))]
    simp only [Finset.map_inj]
  let k := n/2
  let r := n%2
  have he : n = 2*k+r := by dsimp [k,r]; omega
  have small : r ∈ [0,1] := by simp [r]; omega
  have sub : U ⊆ (seam (r+1)).map (vertexShift k) := by
    convert hu using 1
    conv_rhs => rw [he,Nat.add_assoc,seam_shift]
  obtain ⟨D,hd,rfl⟩ := subset_map_iff.mp sub
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  exact lift k r small D hd

private theorem cap_profile (n : ℕ) :
    tilePoly (pool (cap n)) (verts (cap n) \ {keep n}) = 3+2*X := by
  let k := n/2
  let r := n%2
  have he : n = 2*k+r := by dsimp [k,r]; omega
  conv_lhs => rw [he,cap_shift,shift_verts,keep_shift,← map_singleton,← Finset.map_sdiff,translated_poly]
  exact cap_profile_small (by simp [r]; omega)

private theorem prefix_profile (n : ℕ) (U : Finset Vertex) (hu : U ⊆ seam n) :
    tilePoly (pool (prefixCells n)) (verts (prefixCells n) \ U) =
      if U = {give n} then (3+2*X)*(2+X)^n else 0 := by
  induction n generalizing U with
  | zero => simpa [prefix_zero] using left_profile U hu
  | succ n ih =>
    rw [prefix_step]
    have sub : verts (column n) ⊆ verts (cap n) :=
      biUnion_subset_biUnion_of_subset_left _ (subset_insert ..)
    have c : verts (prefixCells n) ∩ verts (column n) ⊆ seam n := fun z hz =>
      prefix_cap_overlap n (mem_inter.mpr ⟨(mem_inter.mp hz).1,sub (mem_inter.mp hz).2⟩)
    rw [join_cells (seam_distinct n) c (seam_in_prefix n) (seam_in_column n)
      ((next_seam_disjoint n).mono_right hu) ih,column_profile n U hu]
    split <;> simp [pow_succ,mul_assoc]

theorem pinnedSystem_zzPoly (n : ℕ) :
    zzPoly (pinnedSystem n) = (3+2*X)^2*(2+X)^n := by
  rw [zz_tile,pinned_cells]
  have sub : verts (column n) ⊆ verts (cap n) :=
    biUnion_subset_biUnion_of_subset_left _ (subset_insert ..)
  have h := join_cells (seam_distinct n) (prefix_cap_overlap n) (seam_in_prefix n)
    ((seam_in_column n).trans sub) (U := ∅) (disjoint_empty_right _) (prefix_profile n)
  simp only [sdiff_empty,cap_profile] at h
  rw [h]; ring

end
end ZZDarrochAndPinned
