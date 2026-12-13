import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net5Simultaneous
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Lyapunov

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

def translated5 (u : CV 3) (i : Fin 3) : ℂ :=
  complexVF net5 net5Rates ![1+u 0,1+u 1,3/5+u 2] i

private def jet5Q (u : CV 3) : CV 3 :=
  ![-(u 0)*(u 1) + (u 1)^2, -7*(u 0)*(u 1), 3*(u 0)*(u 1)]

private def jet5T (u : CV 3) : CV 3 :=
  ![(u 0)*(u 1)^2, -2*(u 0)*(u 1)^2, 0]

private def jet5A : Matrix (Fin 3) (Fin 3) ℂ := !![-2, -1, 10/3; -5, -3, 5; 3, 3, -5]

private theorem jet5_valid : CubicJet translated5 jet5A jet5Q jet5T := by
  intro u i
  refine ⟨0,?_⟩
  intro z
  fin_cases i <;> norm_num [translated5,complexVF,net5,net5Rates,
    ReactionNetwork.rxnVec,Fin.prod_univ_succ,Fin.sum_univ_succ,jet5A,jet5Q,jet5T,
    mulVec,dotProduct] <;> ring

private def jet5q : CV 3 := ![⟨1,0⟩, ⟨-6/13,17/13⟩, ⟨6/13,9/13⟩]
private def jet5row : CV 3 := ![⟨81/202,1/101⟩, ⟨-15/202,-49/202⟩, ⟨85/606,-80/303⟩]
private def jet5h11 : CV 3 := ![⟨-24/13,0⟩, ⟨38/13,0⟩, ⟨6/5,0⟩]
private def jet5h20 : CV 3 := ![⟨17/507,1631/507⟩, ⟨-2792/507,-2056/507⟩, ⟨-497/169,379/169⟩]

local macro "contract" : tactic => `(tactic| norm_num [pow_succ,Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
    jet5q,jet5row,jet5h11,jet5h20,jet5A,jet5Q,jet5T,polarTwo,polarThree,Pi.star_apply,
    mulVec,vecMul,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.one_apply])

private theorem jet5_term0 : polarTwo jet5Q jet5q (star jet5q) =
    ![⟨62/13,0⟩, ⟨84/13,0⟩, ⟨-36/13,0⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet5_term1 : polarTwo jet5Q jet5q jet5q =
    ![⟨-350/169,-850/169⟩, ⟨84/13,-238/13⟩, ⟨-36/13,102/13⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet5_term2 : polarThree jet5T jet5q jet5q (star jet5q) =
    ![⟨794/169,-408/169⟩, ⟨-1588/169,816/169⟩, ⟨0,0⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet5_term3 : polarTwo jet5Q jet5q jet5h11 =
    ![⟨-1094/169,1700/169⟩, ⟨-4466/169,2856/169⟩, ⟨1914/169,-1224/169⟩] := by
  funext i
  fin_cases i <;> contract

private theorem jet5_term4 : polarTwo jet5Q (star jet5q) jet5h20 =
    ![⟨-711/169,12031/507⟩, ⟨4669/507,19817/507⟩, ⟨-667/169,-2831/169⟩] := by
  funext i
  fin_cases i <;> contract

theorem net5_lyapunov : FirstLyapunovAtOne translated5 (-6985/34138) ∧ (-6985/34138 : ℝ) < 0 := by
  refine ⟨⟨jet5A,jet5Q,jet5T,jet5q,jet5row,jet5h11,jet5h20,jet5_valid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by norm_num⟩
  · contract
  · funext i; fin_cases i <;> contract
  · funext i; fin_cases i <;> contract
  · contract
  · contract
  · contract
  · rw [jet5_term0]; funext i; fin_cases i <;> contract
  · rw [jet5_term1]; funext i; fin_cases i <;> contract
  · rw [jet5_term2,jet5_term3,jet5_term4]
    contract

theorem translated5_real (u : Fin 3 → ℝ) (i : Fin 3) :
    translated5 (fun j => (u j : ℂ)) i = (net5.massActionVF net5Rates (net5State + u) i : ℂ) := by
  rw [← complexVF_real]
  unfold translated5
  congr 1
  funext j
  fin_cases j <;> norm_num [net5State]

end
end CatalysisHopfERK.FeliuKaihnsa
