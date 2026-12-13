import Conjectures.CatalysisHopfERK.ERK.JacobianEntries

namespace CatalysisHopfERK.ERK
open Matrix ChemPaperLib.Kinetics
noncomputable section

abbrev Frame := Fin 3 ⊕ Fin 9
def naturalIndex : Frame ≃ Fin 12 := finSumFinEquiv
def reorder : Equiv.Perm (Fin 12) := Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 1
def fixedIndex := naturalIndex.trans reorder
def fixedColumn (j : Frame) : State := Pi.single (fixedIndex j) 1

def measure (i : Fin 3) : State →ₗ[ℝ] ℝ :=
  ![(LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp conservationMap,
    (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ ℝ (ℝ × ℝ)).comp conservationMap),
    (LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.snd ℝ ℝ (ℝ × ℝ)).comp conservationMap)] i

def mixed (D : State →ₗ[ℝ] State) : State →ₗ[ℝ] (Frame → ℝ) :=
  LinearMap.pi (Sum.elim measure (fun j => (LinearMap.proj j).comp (tailCoords.comp D)))

def chart := mixed (LinearMap.id (R := ℝ) (M := State))
def raw : State →ₗ[ℝ] (Frame → ℝ) := LinearMap.pi (fun j => LinearMap.proj (fixedIndex j))
def standardColumn : Frame → State :=
  Sum.elim (fun i => Pi.single (naturalIndex (.inl i)) 1) (fun j i => (liftColumn j i : ℝ))

def frameMatrix (f : State →ₗ[ℝ] (Frame → ℝ)) (b : Frame → State) :
    Matrix Frame Frame ℝ := fun i j => f (b j) i

private theorem frame_product (f g : State →ₗ[ℝ] (Frame → ℝ)) (b t : Frame → State)
    (h : ∀ v, ReactionNetwork.columnMap b (g v) = v) :
    frameMatrix f t = frameMatrix f b * frameMatrix g t := by
  ext i j
  change f (t j) i = ∑ l, f (b l) i * g (t j) l
  conv_lhs => rw [← h (t j)]
  change f (∑ l, g (t j) l • b l) i = _
  simp [Finset.sum_apply,mul_comm]

private theorem raw_inverse (v : State) : ReactionNetwork.columnMap fixedColumn (raw v) = v := by
  funext i
  change (∑ j : Frame, v (fixedIndex j) • Pi.single (fixedIndex j) (1:ℝ)) i = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [fixedIndex.sum_comp (fun j => v j * (if i=j then 1 else 0))]
  simp

private theorem chart_inverse (v : State) : ReactionNetwork.columnMap standardColumn (chart v) = v := by
  change (∑ j : Frame, chart v j • standardColumn j) = _
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin 3, measure i v • Pi.single (naturalIndex (.inl i)) 1) + liftCoords (tailCoords v) = _
  rw [liftCoords_apply]
  funext i
  fin_cases i <;> norm_num [Fin.sum_univ_succ,Pi.single_apply,naturalIndex,finSumFinEquiv,
    measure,conservationMap,totals,totalSubstrate,totalKinase,totalPhosphatase,tailCoords]

private theorem change_det : (frameMatrix chart fixedColumn).det = 1 := by
  let natCol : Frame → State := fun j => Pi.single (naturalIndex j) 1
  let P := Equiv.permCongr naturalIndex.symm reorder
  have permuted : frameMatrix chart fixedColumn = (frameMatrix chart natCol).submatrix id P := by
    ext i j
    have he : naturalIndex (P j) = fixedIndex j := by simp [P, fixedIndex]
    change chart (Pi.single (fixedIndex j) 1) i = chart (Pi.single (naturalIndex (P j)) 1) i
    rw [he]
  have signP : Equiv.Perm.sign P = 1 := by
    simp [P,reorder,Equiv.Perm.sign_swap (by decide : (0:Fin 12) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0:Fin 12) ≠ 2),Equiv.Perm.sign_swap (by decide : (0:Fin 12) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (0:Fin 12) ≠ 4)]
  let H : Matrix (Fin 3) (Fin 9) ℝ := fun i j => measure i (natCol (.inr j))
  have triang : frameMatrix chart natCol = fromBlocks 1 H 0 1 := by
    ext (i|i) (j|j)
    · fin_cases i <;> fin_cases j <;> norm_num [frameMatrix,chart,mixed,measure,conservationMap,totals,
        totalSubstrate,totalKinase,totalPhosphatase,natCol,naturalIndex,finSumFinEquiv,Pi.single_apply,one_apply]
    · rfl
    · change Pi.single (M:=fun _ => ℝ) (naturalIndex (.inl j)) (1:ℝ) ⟨i.val+3,by omega⟩ = 0
      rw [Pi.single_eq_of_ne]
      intro h
      have := congrArg Fin.val h
      change i.val+3 = j.val at this
      omega
    · change Pi.single (M:=fun _ => ℝ) (naturalIndex (.inr j)) (1:ℝ) ⟨i.val+3,by omega⟩ = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
      rw [Matrix.one_apply]
      simp [Pi.single_apply,naturalIndex,finSumFinEquiv,Fin.ext_iff,Nat.add_comm]
  rw [permuted,det_permute',signP,triang,det_fromBlocks_zero₂₁]
  simp

theorem frame_determinants (D : State →ₗ[ℝ] State) (t : Frame → State) :
    (frameMatrix (mixed D) t).det =
      (LinearMap.toMatrix' (tailCoords.comp (D.comp liftCoords))).det * (frameMatrix raw t).det := by
  let J := LinearMap.toMatrix' (tailCoords.comp (D.comp liftCoords))
  let C : Matrix (Fin 9) (Fin 3) ℝ := fun i j => tailCoords (D (standardColumn (.inl j))) i
  have triang : frameMatrix (mixed D) standardColumn = fromBlocks 1 0 C J := by
    ext (i|i) (j|j)
    · fin_cases i <;> fin_cases j <;> norm_num [frameMatrix,standardColumn,mixed,measure,conservationMap,totals,
        totalSubstrate,totalKinase,totalPhosphatase,naturalIndex,finSumFinEquiv,Pi.single_apply,one_apply]
    · fin_cases i <;> fin_cases j <;> norm_num [frameMatrix,standardColumn,mixed,measure,conservationMap,totals,
        totalSubstrate,totalKinase,totalPhosphatase,liftColumn]
    · rfl
    · change _ = tailCoords (D (liftCoords (Pi.single j 1))) i
      rw [liftCoords,ReactionNetwork.columnMap_single]
      rfl
  rw [frame_product (mixed D) chart standardColumn t chart_inverse,det_mul,
    frame_product chart raw fixedColumn t raw_inverse,det_mul,change_det,one_mul,
    triang,det_fromBlocks_zero₁₂,det_one,one_mul]

end
end CatalysisHopfERK.ERK
