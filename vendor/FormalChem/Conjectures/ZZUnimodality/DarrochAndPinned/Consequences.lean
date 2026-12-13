import Conjectures.ZZUnimodality.DarrochAndPinned.Pinned
import Conjectures.ZZUnimodality.PericondensedPoset.LogConcavity
import Conjectures.ZZUnimodality.PericondensedPoset.PinnedPoset

namespace ZZDarrochAndPinned
open ZZUnimodality ZZPericondensedPoset Polynomial Filter
open scoped Topology
noncomputable section

theorem pinnedSystem_first_principles (n : ℕ) :
    IsBenzenoid (pinnedSystem n) ∧ ¬ IsCatacondensedTree (pinnedSystem n) ∧
    (pinnedSystem n).card = 2*n+6 ∧
    (∃ v : Vertex, ∃ a ∈ pinnedSystem n, ∃ b ∈ pinnedSystem n, ∃ c ∈ pinnedSystem n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ v ∈ faceVerts a ∧ v ∈ faceVerts b ∧ v ∈ faceVerts c) ∧
    zzPoly (pinnedSystem n) = (3+2*X)^2*(2+X)^n ∧
    (∀ k, (zzPoly (pinnedSystem n)).coeff k * (zzPoly (pinnedSystem n)).coeff (k+2) ≤
      (zzPoly (pinnedSystem n)).coeff (k+1)^2) ∧ WeaklyUnimodal (zzPoly (pinnedSystem n)) := by
  refine ⟨pinnedSystem_benzenoid n,pinnedSystem_not_catacondensed n,pinnedSystem_card n,
    pinnedSystem_internal_vertex n,pinnedSystem_zzPoly n,?_⟩
  rw [pinnedSystem_zzPoly]
  exact pinnedZZ_logConcave_unimodal n

theorem pinnedSystem_cubePoly (n : ℕ) : zzPoly (pinnedSystem n) = cubePoly (pinnedPoset n) := by
  rw [pinnedPoset_cubePoly,pinnedSystem_zzPoly]; rfl

private theorem mapped (R : Type*) [CommSemiring R] (n : ℕ) :
    (zzPoly (pinnedSystem n)).map (Nat.castRingHom R) = pinnedZZ R n := by
  rw [pinnedSystem_zzPoly]
  simp [pinnedZZ]

theorem pinnedSystem_reverse_shift (R : Type*) [CommRing R] (n : ℕ) :
    ((zzPoly (pinnedSystem n)).map (Nat.castRingHom R)).comp (X-1) = (1+2*X)^2*(1+X)^n := by
  rw [mapped,← pinned_shift,comp_assoc]
  simp [pinnedPoly]

theorem pinnedSystem_roots {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℂ)).IsRoot z ↔ z = -(3/2) ∨ z = -2) ∧
    ((((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℂ)).comp (X-1)).IsRoot z ↔
      z = -(1/2) ∨ z = -1) := by
  rw [pinnedSystem_reverse_shift,mapped]
  exact (pinned_roots (by omega : n ≠ 0) z).symm

/-- The ratio is evaluated on the inverse shift of the geometric Clar polynomial. -/
def geometricRatio (n : ℕ) : ℝ :=
  let P := ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℝ)).comp (X-1)
  varianceAtOne P / meanAtOne P

private theorem ratio_eq (n : ℕ) : geometricRatio n = pinnedRatio n := by
  simp only [geometricRatio,pinnedSystem_reverse_shift,pinnedRatio,pinnedPoly]

theorem pinnedSystem_variance_ratio (n : ℕ) :
    geometricRatio n = (9*n+16)/(18*n+48) ∧ geometricRatio n = 1/2-8/(18*n+48) := by
  rw [ratio_eq]; exact pinned_ratio_eq n

theorem pinnedSystem_ratio_tendsto : Tendsto geometricRatio atTop (𝓝 (1/2)) := by
  simpa only [funext ratio_eq] using pinned_ratio_tendsto

theorem pinnedSystem_ratio_500 :
    (pinnedSystem 247).card = 500 ∧ geometricRatio 247 = 2239/4494 := by
  rw [pinnedSystem_card,ratio_eq]
  exact ⟨rfl,pinned_ratio_247⟩

end
end ZZDarrochAndPinned
