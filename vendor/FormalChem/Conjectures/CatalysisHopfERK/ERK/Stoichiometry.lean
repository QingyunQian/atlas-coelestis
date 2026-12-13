import Conjectures.CatalysisHopfERK.ERK.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

def conservationMap : State →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun := totals
  map_add' x y := by
    ext <;> simp [totals, totalSubstrate, totalKinase, totalPhosphatase] <;> ring
  map_smul' a x := by
    ext <;> simp [totals, totalSubstrate, totalKinase, totalPhosphatase] <;> ring

/-- Columns lift coordinates x4,...,x12 to displacements at fixed totals. -/
def liftColumn (j : Fin 9) : Fin 12 → ℤ :=
  ![-1, if j = 3 ∨ j = 4 ∨ j = 7 then -1 else 0,
    if j = 0 ∨ j = 1 ∨ j = 2 then -1 else 0,
    if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0,
    if j = 3 then 1 else 0, if j = 4 then 1 else 0, if j = 5 then 1 else 0,
    if j = 6 then 1 else 0, if j = 7 then 1 else 0, if j = 8 then 1 else 0]

def liftCoords := ReactionNetwork.columnMap (fun j i => (liftColumn j i : ℝ))

def tailCoords : State →ₗ[ℝ] (Fin 9 → ℝ) :=
  LinearMap.pi (fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) ⟨i.val + 3, by omega⟩)

theorem liftCoords_apply (v : Fin 9 → ℝ) : liftCoords v =
    ![-(v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8), -(v 3+v 4+v 7), -(v 0+v 1+v 2),
      v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] := by
  funext i
  change (∑ j, v j • (fun t => (liftColumn j t : ℝ))) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  fin_cases i <;> norm_num [liftColumn] <;> ring

theorem tail_lift (v : Fin 9 → ℝ) : tailCoords (liftCoords v) = v := by
  rw [liftCoords_apply]
  funext i
  fin_cases i <;> rfl

theorem lift_tail {v : State} (hv : v ∈ LinearMap.ker conservationMap) :
    liftCoords (tailCoords v) = v := by
  change (totalSubstrate v, totalKinase v, totalPhosphatase v) = (0,0,0) at hv
  simp only [Prod.mk.injEq, totalSubstrate, totalKinase, totalPhosphatase] at hv
  rw [liftCoords_apply]
  funext i
  fin_cases i <;> first | rfl | (dsimp [tailCoords]; linarith only [hv.1,hv.2.1,hv.2.2])

private def intColumn (r : Fin 18) (i : Fin 12) : ℤ :=
  (complexVec (erkFullNet.target r) i : ℤ) - complexVec (erkFullNet.source r) i

private theorem full_column (r : Fin 18) (i : Fin 12) :
    erkFullNet.rxnVec r i = (intColumn r i : ℝ) := by
  simp [ReactionNetwork.rxnVec, intColumn, erkFullNet]

private theorem column_sums : ∀ r, let v := intColumn r
    v 0 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 = 0 ∧
    v 1 + v 6 + v 7 + v 10 = 0 ∧ v 2 + v 3 + v 4 + v 5 = 0 := by decide

private theorem full_le_kernel : erkFullNet.stoichSubspace ≤ LinearMap.ker conservationMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  change (totalSubstrate _,totalKinase _,totalPhosphatase _) = (0,0,0)
  simp only [Prod.mk.injEq, totalSubstrate, totalKinase, totalPhosphatase, full_column]
  exact_mod_cast column_sums r

private theorem kon_le_full : erkKonZeroNet.stoichSubspace ≤ erkFullNet.stoichSubspace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact Submodule.subset_span ⟨survivingChannel r,rfl⟩

private def pivots : Fin 9 → Fin 17 := ![0,2,3,4,5,7,9,11,14]

/-- The inverse of the last nine rows of the nine selected reaction columns. -/
private def inverseEntry : Fin 9 → Fin 9 → ℤ :=
  ![![1,1,1,1,1,1,1,1,1], ![1,1,1,1,1,1,1,0,1], ![1,1,0,0,1,0,1,0,1],
    ![0,0,1,0,0,1,0,0,0], ![1,1,0,0,1,0,1,0,0], ![0,1,0,0,1,0,1,0,0],
    ![0,0,0,0,-1,0,-1,0,0], ![0,0,0,0,-1,0,0,0,0], ![0,0,1,0,0,0,0,0,0]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem integer_lift : ∀ (j : Fin 9) (i : Fin 12),
    ∑ p, inverseEntry p j * intColumn (survivingChannel (pivots p)) i = liftColumn j i := by
  decide

private theorem lift_mem (v : Fin 9 → ℝ) : liftCoords v ∈ erkKonZeroNet.stoichSubspace := by
  change (∑ j, v j • (fun i => (liftColumn j i : ℝ))) ∈ _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  have heq : (∑ p, (inverseEntry p j : ℝ) • erkKonZeroNet.rxnVec (pivots p)) =
      (fun i => (liftColumn j i : ℝ)) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ p, (inverseEntry p j : ℝ) * erkFullNet.rxnVec (survivingChannel (pivots p)) i) = _
    simp only [full_column]
    exact_mod_cast integer_lift j i
  rw [← heq]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem erkKonZero_stoich : erkKonZeroNet.stoichSubspace = LinearMap.ker conservationMap := by
  apply le_antisymm (kon_le_full.trans full_le_kernel)
  intro v hv
  rw [← lift_tail hv]
  exact lift_mem _

theorem erkFull_stoich : erkFullNet.stoichSubspace = LinearMap.ker conservationMap :=
  le_antisymm full_le_kernel (erkKonZero_stoich ▸ kon_le_full)

theorem erkFull_compat (x x₀ : State) :
    x - x₀ ∈ erkFullNet.stoichSubspace ↔ totals x = totals x₀ := by
  rw [erkFull_stoich, LinearMap.mem_ker, map_sub, sub_eq_zero]
  rfl

theorem erkKonZero_compat (x x₀ : State) :
    x - x₀ ∈ erkKonZeroNet.stoichSubspace ↔ totals x = totals x₀ := by
  rw [erkKonZero_stoich, ← erkFull_stoich, erkFull_compat]

theorem erkFull_posCompatClass (x₀ x : State) :
    erkFullNet.PosCompatClass x₀ x ↔ IsPos x ∧ totals x = totals x₀ :=
  and_congr_right fun _ => erkFull_compat x x₀

theorem erkKonZero_posCompatClass (x₀ x : State) :
    erkKonZeroNet.PosCompatClass x₀ x ↔ IsPos x ∧ totals x = totals x₀ :=
  and_congr_right fun _ => erkKonZero_compat x x₀

end
end CatalysisHopfERK.ERK
