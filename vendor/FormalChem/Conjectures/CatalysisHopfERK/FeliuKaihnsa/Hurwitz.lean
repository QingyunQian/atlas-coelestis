import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net5Simultaneous
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.NetLVReverseBimolecular

namespace CatalysisHopfERK.FeliuKaihnsa
open ChemPaperLib.Kinetics Polynomial
noncomputable section

def deltaTwo (p : ℝ[X]) := p.coeff 2 * p.coeff 1 - p.coeff 0

theorem deltaTwo_cubic (a b c : ℝ) :
    deltaTwo (X^3+C a*X^2+C b*X+C c) = a*b-c := by
  simp [deltaTwo, coeff_X_pow, coeff_X, coeff_C, coeff_mul_X, coeff_C_mul]

theorem net5Deleted_hurwitz {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ}
    (hk : PosRates k) (he : net5'.IsPosEquilibrium k x) :
    let v := flux net5' k x (surviving 1)
    let h := fun j => (x j)⁻¹
    let D := deltaTwo (massActionJac net5' k x).charpoly
    D = h 0*h 1*v^3*(3*h 1+h 2) ∧ 0 < D := by
  dsimp only
  rw [net5Deleted_charpoly he,deltaTwo_cubic]
  constructor
  · ring
  · exact CatalysisHopfCertificates.rank_three_deleted _ _ _
      (div_pos (flux_pos _ hk he.1 _) (he.1 0)) (div_pos (flux_pos _ hk he.1 _) (he.1 1))
      (div_pos (flux_pos _ hk he.1 _) (he.1 2))

theorem netLVFull_hurwitz {k : Rates (Fin 5)} {x : Fin 3 → ℝ}
    (hk : PosRates k) (he : netLV.IsPosEquilibrium k x) :
    let v := flux netLV k x 0
    let t := flux netLV k x 4
    let h := fun j => (x j)⁻¹
    let D := deltaTwo (massActionJac netLV k x).charpoly
    D = h 0*(h 1)^2*t*v^2 ∧ 0 < D := by
  dsimp only
  rw [netLVFull_charpoly hk he,deltaTwo_cubic]
  have hv := flux_pos netLV hk he.1 0
  constructor
  · field_simp [hv.ne',(he.1 0).ne',(he.1 1).ne',(he.1 2).ne']
    ring
  · exact CatalysisHopfCertificates.lv_full _ _ _ _ (div_pos hv (he.1 0)) (div_pos hv (he.1 1))
      (div_pos (flux_pos _ hk he.1 _) hv)

theorem netLVDeleted_hurwitz {k : Rates {j : Fin 5 // j ≠ Fin.last 4}} {x : Fin 3 → ℝ}
    (he : netLV'.IsPosEquilibrium k x) : deltaTwo (massActionJac netLV' k x).charpoly = 0 := by
  rw [netLVDeleted_charpoly he]
  generalize (flux netLV' k x (surviving 0) / x 2) = a
  generalize (flux netLV' k x (surviving 0) / x 0 * (flux netLV' k x (surviving 0) / x 1)) = b
  rw [show (X+C a)*(X^2+C b) = X^3+C a*X^2+C b*X+C (a*b) by rw [map_mul]; ring,
    deltaTwo_cubic,sub_self]

end
end CatalysisHopfERK.FeliuKaihnsa
