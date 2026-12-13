import Conjectures.CatalysisHopfERK.ERK.Tangents
import Conjectures.CatalysisHopfERK.ERK.KineticMinor
import Conjectures.CatalysisHopfERK.ERK.StabilitySign

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

-- Keep the nine-dimensional determinant unexpanded during elaboration.
attribute [local irreducible] Matrix.det in
theorem determinant_slope {R : Type} [Fintype R] [DecidableEq R] (N : Network R) (k : Rates R)
    (k' : Rates (Fin 18)) (hode : ∀ x, N.massActionVF k x = paperODE k' x) (hk : Admissible k')
    {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ (reducedJacMat N k ((effective k').curve s c u)).det =
      -C*deriv ((effective k').kinaseCurve s c) u := by
  let a := effective k'
  let x := a.curve s c u
  let z := a.freeP s c u
  let y := a.boundP s c u
  let z' := deriv (a.freeP s c) u
  let y' := deriv (a.boundP s c) u
  let slope := deriv (a.kinaseCurve s c) u
  let t := tangentCols a s c u
  let b : Frame → State := Sum.elim t (fun j => fixedColumn (.inr j))
  let D := (erkFDeriv N k x).toLinearMap
  have h := curve_tangents N k k' hode hk hs hc hu
  let rawFree : Matrix (Fin 3) (Fin 3) ℝ := !![z+u*z',u,0; z',1,0; y',0,1]
  let rawDep : Matrix (Fin 9) (Fin 3) ℝ := fun i j => raw (t j) (.inr i)
  have rawMat : frameMatrix raw b = fromBlocks rawFree 0 rawDep 1 := by
    ext (i|i) (j|j)
    · have hh := congrFun (h.free j) i
      fin_cases i <;> fin_cases j <;> exact hh
    · change Pi.single (M:=fun _ => ℝ) (fixedIndex (.inr j)) 1 (fixedIndex (.inl i)) = 0
      simp
    · rfl
    · change Pi.single (M:=fun _ => ℝ) (fixedIndex (.inr j)) 1 (fixedIndex (.inr i)) = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
      rw [Matrix.one_apply]
      simp [Pi.single_apply]
  let tm : Matrix (Fin 3) (Fin 3) ℝ := !![0,-(a.H u*y)/z^2,a.A u+a.B u+a.H u/z;
    slope,measure 1 (t 1),measure 1 (t 2);0,1,a.B u]
  let fixTotals : Matrix (Fin 3) (Fin 9) ℝ := fun i j => measure i (fixedColumn (.inr j))
  have mixedMat : frameMatrix (mixed D) b = fromBlocks tm fixTotals 0 (kineticMinor k' x) := by
    ext (i|i) (j|j)
    · fin_cases i
      · fin_cases j <;> exact h.substrate _
      · fin_cases j
        · exact h.kinase
        · rfl
        · rfl
      · fin_cases j <;> exact h.phosphatase _
    · rfl
    · change tailCoords (erkFDeriv N k x (t j)) i = 0
      rw [h.vanish j,map_zero]; rfl
    · exact kineticMinor_entry N k k' hode x i j
  have hdet := frame_determinants D b
  rw [mixedMat,rawMat,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,mul_one] at hdet
  have hraw : rawFree.det = z := by
    rw [det_fin_three]
    change (z+u*z')*1*1-(z+u*z')*0*0-u*z'*1+u*0*y'+0*z'*0-0*1*y' = z
    ring
  have htot : tm.det = slope*((a.H u*y)/z^2*a.B u+(a.A u+a.B u+a.H u/z)) := by
    rw [det_fin_three]
    change 0*_*(a.B u)-0*_*1-(-(a.H u*y)/z^2)*slope*(a.B u)+(-(a.H u*y)/z^2)*_*0+
      (a.A u+a.B u+a.H u/z)*slope*1-(a.A u+a.B u+a.H u/z)*_*0 = _
    ring
  rw [hraw,htot] at hdet
  obtain ⟨hz,hy,_⟩ := a.curve_spec (effective_valid hk) hs hc hu
  obtain ⟨hA,hB,hH⟩ := a.positive_factors (effective_valid hk) hu
  change 0 < z at hz
  change 0 < y at hy
  have hx : IsPos x := a.lift_pos (effective_valid hk) hu hz hy
  let minor := (kineticMinor k' x).det
  have hm : minor < 0 := kineticMinor_neg hk hx
  let factor := (a.H u*y)/z^2*a.B u+(a.A u+a.B u+a.H u/z)
  have hp : 0 < factor := by dsimp only [factor]; positivity
  refine ⟨(-minor)*factor/z,div_pos (mul_pos (neg_pos.mpr hm) hp) hz,?_⟩
  change (reducedJacMat N k x).det = -((-minor)*factor/z)*slope
  change slope*factor*minor = (reducedJacMat N k x).det*z at hdet
  field_simp [hz.ne']
  linarith

end
end CatalysisHopfERK.ERK
