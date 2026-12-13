import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net4MinimalRank2
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Lyapunov

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

def translated4 (u : CV 2) (i : Fin 2) : ℂ :=
  complexVF net4 net4Rates ![1+u 0,1+u 1,29/2+u 0-u 1] i.castSucc

private def jet4Q (u : CV 2) : CV 2 :=
  ![(u 0)^2 + 152*(u 0)*(u 1)/21 + 181*(u 1)^2/21, (u 0)^2 + 94*(u 0)*(u 1)/21 + 152*(u 1)^2/21]

private def jet4T (u : CV 2) : CV 2 :=
  ![5*(u 0)^2*(u 1) + 391*(u 0)*(u 1)^2/21 + 10*(u 1)^3, 5*(u 0)^2*(u 1) + 362*(u 0)*(u 1)^2/21 + 10*(u 1)^3]

private def jet4A : Matrix (Fin 2) (Fin 2) ℂ := !![131/203, 449/203; -130/203, -131/203]

private theorem jet4_valid : CubicJet translated4 jet4A jet4Q jet4T := by
  intro u i
  let A := u 0
  let B := u 1
  refine ⟨C (10*A^2*B^2 + 20*A*B^3 + 5*B^4) +
    C (10*A^2*B^3 + 10*A*B^4 + B^5)*X +
    C (5*A^2*B^4 + 2*A*B^5)*X^2 + C (A^2*B^5)*X^3, ?_⟩
  intro z
  fin_cases i <;> norm_num [A,B,translated4,complexVF,net4,net4Rates,
    ReactionNetwork.rxnVec,Fin.prod_univ_succ,Fin.sum_univ_succ,jet4A,jet4Q,jet4T,
    mulVec,dotProduct] <;> ring

private def jet4q : CV 2 := ![⟨1,0⟩, ⟨-131/449,203/449⟩]
private def jet4row : CV 2 := ![⟨1/2,-131/406⟩, ⟨0,-449/406⟩]
private def jet4h11 : CV 2 := ![⟨-30496/3143,0⟩, ⟨12830/3143,0⟩]
private def jet4h20 : CV 2 := ![⟨16834436/4233621,28642772/12700863⟩, ⟨-16058710/12700863,25841488/12700863⟩]

local macro "contract" : tactic => `(tactic| norm_num [pow_succ,Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
    jet4q,jet4row,jet4h11,jet4h20,jet4A,jet4Q,jet4T,polarTwo,polarThree,Pi.star_apply,
    mulVec,vecMul,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_two,Matrix.one_apply])

private theorem jet4_term0 : polarTwo jet4Q jet4q (star jet4q) =
    ![⟨8698/3143,0⟩, ⟨11250/3143,0⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet4_term1 : polarTwo jet4Q jet4q jet4q =
    ![⟨-18119110/4233621,402636/201601⟩, ⟨-9901322/4233621,46052/201601⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet4_term2 : polarThree jet4T jet4q jet4q (star jet4q) =
    ![⟨13971374/4233621,1542974/604803⟩, ⟨8595238/4233621,1983658/604803⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet4_term3 : polarTwo jet4Q jet4q jet4h11 =
    ![⟨299340364/29635347,262972/4233621⟩, ⟨-169004764/29635347,29977184/4233621⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet4_term4 : polarTwo jet4Q (star jet4q) jet4h20 =
    ![⟨1778114164/88906041,288965788/266718123⟩, ⟨602210612/29635347,615375752/266718123⟩] := by
  funext i
  fin_cases i <;> contract

theorem net4_lyapunov : FirstLyapunovAtOne translated4 (-448865/132006) ∧ (-448865/132006 : ℝ) < 0 := by
  refine ⟨⟨jet4A,jet4Q,jet4T,jet4q,jet4row,jet4h11,jet4h20,jet4_valid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by norm_num⟩
  · contract
  · funext i; fin_cases i <;> contract
  · funext i; fin_cases i <;> contract
  · contract
  · contract
  · contract
  · rw [jet4_term0]; funext i; fin_cases i <;> contract
  · rw [jet4_term1]; funext i; fin_cases i <;> contract
  · rw [jet4_term2,jet4_term3,jet4_term4]
    contract

theorem translated4_real (u : Fin 2 → ℝ) (i : Fin 2) :
    translated4 (fun j => (u j : ℂ)) i =
      (net4.massActionVF net4Rates (net4State + ![u 0,u 1,u 0-u 1]) i.castSucc : ℂ) := by
  rw [← complexVF_real]
  unfold translated4
  congr 1
  funext j
  fin_cases j <;> norm_num [net4State]; ring

end
end CatalysisHopfERK.FeliuKaihnsa
