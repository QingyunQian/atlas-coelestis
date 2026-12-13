import Conjectures.CatalysisHopfERK.ERK.Jacobian
import Conjectures.CatalysisHopfERK.ERK.ODE
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

private theorem quadratic_expansion (k : Rates (Fin 18)) (x v : State) (i : Fin 12) (t : ℝ) :
    paperODE k (x+t • v) i = paperODE k x i +
      t*((paperODE k (x+v) i-paperODE k (x-v) i)/2) +
      t^2*((paperODE k (x+v) i+paperODE k (x-v) i)/2-paperODE k x i) := by
  fin_cases i <;> dsimp [paperODE] <;> ring

theorem ambient_entry {R : Type} [Fintype R] [DecidableEq R] (N : Network R) (k : Rates R)
    (k' : Rates (Fin 18)) (hode : ∀ y, N.massActionVF k y = paperODE k' y)
    (x v : State) (m : Fin 12) :
    erkFDeriv N k x v m = (paperODE k' (x+v) m-paperODE k' (x-v) m)/2 := by
  let f := fun t : ℝ => paperODE k' (x+t • v) m
  have hpath : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [id_eq,one_smul] using HasDerivAt.const_add x ((hasDerivAt_id (0:ℝ)).smul_const v)
  have h1 : HasDerivAt f (erkFDeriv N k x v m) 0 := by
    have hf := (hasFDerivAt_apply m (N.massActionVF k x)).comp x (hasFDerivAt_erk N k x)
    have ht := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hf hpath (by simp)
    simpa [f,hode,Function.comp_def] using ht
  have h2 : HasDerivAt f ((paperODE k' (x+v) m - paperODE k' (x-v) m)/2) 0 := by
    simp_rw [f,quadratic_expansion]
    let b := (paperODE k' (x+v) m-paperODE k' (x-v) m)/2
    let c := (paperODE k' (x+v) m+paperODE k' (x-v) m)/2-paperODE k' x m
    simpa [b,c,Pi.add_def] using! (((hasDerivAt_const (0:ℝ) (paperODE k' x m)).add ((hasDerivAt_id (0:ℝ)).mul_const b)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const c))
  exact h1.unique h2

theorem reduced_entry {R : Type} [Fintype R] [DecidableEq R] (N : Network R) (k : Rates R)
    (k' : Rates (Fin 18)) (hode : ∀ y, N.massActionVF k y = paperODE k' y)
    (x : State) (i j : Fin 9) :
    reducedJacMat N k x i j =
      (paperODE k' (x+liftCoords (Pi.single j 1)) ⟨i.val+3,by omega⟩ -
       paperODE k' (x-liftCoords (Pi.single j 1)) ⟨i.val+3,by omega⟩)/2 :=
  ambient_entry N k k' hode x _ _

end
end CatalysisHopfERK.ERK
