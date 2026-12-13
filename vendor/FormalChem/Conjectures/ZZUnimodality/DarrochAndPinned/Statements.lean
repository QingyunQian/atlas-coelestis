import Conjectures.ZZUnimodality.DarrochAndPinned

namespace ZZDarrochAndPinned.Statements
open ZZCatacondensedUnimod ZZPericondensedPoset ZZUnimodality Polynomial Filter
open scoped Topology
noncomputable section

theorem darrochModeBound_holds : ZZCatacondensedUnimod.DarrochModeBound :=
  ZZDarrochAndPinned.darrochModeBound_holds

theorem general_catacondensed_zzPoly_unimodal_two_hypotheses
    (certificate : BlockEnclosureCertificateHolds) (lvz : LVZGeneralTheorem56)
    {H : Finset Cell} (tree : IsCatacondensedTree H) : IsWeaklyUnimodal (zzPoly H) :=
  ZZDarrochAndPinned.general_catacondensed_zzPoly_unimodal_two_hypotheses certificate lvz tree

theorem pinnedSystem_zzPoly (n : ℕ) :
    zzPoly (pinnedSystem n) = (3+2*X)^2*(2+X)^n := ZZDarrochAndPinned.pinnedSystem_zzPoly n

theorem pinnedSystem_first_principles (n : ℕ) :
    IsBenzenoid (pinnedSystem n) ∧ ¬ IsCatacondensedTree (pinnedSystem n) ∧
    (pinnedSystem n).card = 2*n+6 ∧
    (∃ v : Vertex, ∃ a ∈ pinnedSystem n, ∃ b ∈ pinnedSystem n, ∃ c ∈ pinnedSystem n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ v ∈ faceVerts a ∧ v ∈ faceVerts b ∧ v ∈ faceVerts c) ∧
    zzPoly (pinnedSystem n) = (3+2*X)^2*(2+X)^n ∧
    (∀ k, (zzPoly (pinnedSystem n)).coeff k * (zzPoly (pinnedSystem n)).coeff (k+2) ≤
      (zzPoly (pinnedSystem n)).coeff (k+1)^2) ∧
    ZZPericondensedPoset.WeaklyUnimodal (zzPoly (pinnedSystem n)) :=
  ZZDarrochAndPinned.pinnedSystem_first_principles n

theorem pinnedSystem_cubePoly (n : ℕ) : zzPoly (pinnedSystem n) = cubePoly (pinnedPoset n) :=
  ZZDarrochAndPinned.pinnedSystem_cubePoly n

theorem pinnedSystem_reverse_shift (R : Type*) [CommRing R] (n : ℕ) :
    ((zzPoly (pinnedSystem n)).map (Nat.castRingHom R)).comp (X-1) = (1+2*X)^2*(1+X)^n :=
  ZZDarrochAndPinned.pinnedSystem_reverse_shift R n

theorem pinnedSystem_roots {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℂ)).IsRoot z ↔ z = -(3/2) ∨ z = -2) ∧
    ((((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℂ)).comp (X-1)).IsRoot z ↔
      z = -(1/2) ∨ z = -1) :=
  ZZDarrochAndPinned.pinnedSystem_roots hn z

private def ratio (n : ℕ) : ℝ :=
  let P := ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℝ)).comp (X-1)
  varianceAtOne P / meanAtOne P

theorem pinnedSystem_variance_ratio (n : ℕ) :
    ratio n = (9*n+16)/(18*n+48) ∧ ratio n = 1/2-8/(18*n+48) :=
  ZZDarrochAndPinned.pinnedSystem_variance_ratio n

theorem pinnedSystem_ratio_tendsto : Tendsto ratio atTop (𝓝 (1/2)) :=
  ZZDarrochAndPinned.pinnedSystem_ratio_tendsto

theorem pinnedSystem_ratio_500 :
    (pinnedSystem 247).card = 500 ∧ ratio 247 = 2239/4494 :=
  ZZDarrochAndPinned.pinnedSystem_ratio_500

end
end ZZDarrochAndPinned.Statements
