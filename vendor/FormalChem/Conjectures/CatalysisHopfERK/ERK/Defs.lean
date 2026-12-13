import ChemPaperLib.Kinetics.MassAction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace CatalysisHopfERK.ERK

open ChemPaperLib.Kinetics Matrix
open scoped BigOperators
noncomputable section

abbrev State := Fin 12 → ℝ
abbrev ComplexLabel := Fin 14

def species (i : Fin 12) : Fin 12 → ℕ := Pi.single i 1

/-- Species follow Table 1. The complexes, in order, are
S00+E, S00E, S01E, S11+E, S01+E, S11+F, S11F, S10F,
S00+F, S10+F, S10E, S10+E, S01F, S01+F. -/
def complexVec : ComplexLabel → Fin 12 → ℕ :=
  ![species 0 + species 1, species 10, species 6, species 11 + species 1,
    species 8 + species 1, species 11 + species 2, species 3, species 4,
    species 0 + species 2, species 9 + species 2, species 7, species 9 + species 1,
    species 5, species 8 + species 2]

/-- Channels are k1,k2,k3,kcat,kon,koff,l1,l2,l3,lcat,lon,loff,m1,m2,m3,n1,n2,n3. -/
def erkFullNet : ReactionNetwork (Fin 12) ComplexLabel (Fin 18) where
  complexVec := complexVec
  source := ![0,1,1,2,4,2,5,6,6,7,9,7,10,11,10,13,12,12]
  target := ![1,0,2,3,2,4,6,5,7,8,7,9,11,10,3,12,13,8]

def survivingChannel : Fin 17 → Fin 18 :=
  ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

def erkKonZeroNet : ReactionNetwork (Fin 12) ComplexLabel (Fin 17) where
  complexVec := complexVec
  source r := erkFullNet.source (survivingChannel r)
  target r := erkFullNet.target (survivingChannel r)

def extendRates (k : Rates (Fin 17)) : Rates (Fin 18) :=
  ![k 0,k 1,k 2,k 3,0,k 4,k 5,k 6,k 7,k 8,k 9,k 10,k 11,k 12,k 13,k 14,k 15,k 16]

def totalSubstrate (x : State) := x 0 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11
def totalKinase (x : State) := x 1 + x 6 + x 7 + x 10
def totalPhosphatase (x : State) := x 2 + x 3 + x 4 + x 5
def totals (x : State) := (totalSubstrate x, totalKinase x, totalPhosphatase x)

def paperODE (k : Rates (Fin 18)) (x : State) : State :=
  ![-k 0*x 0*x 1+k 1*x 10+k 9*x 4+k 17*x 5,
    -k 0*x 0*x 1-k 4*x 1*x 8-k 13*x 1*x 9+k 1*x 10+(k 3+k 5)*x 6+(k 12+k 14)*x 7,
    -k 6*x 2*x 11-k 10*x 2*x 9-k 15*x 2*x 8+k 7*x 3+(k 9+k 11)*x 4+(k 16+k 17)*x 5,
    k 6*x 2*x 11-(k 7+k 8)*x 3, k 10*x 2*x 9+k 8*x 3-(k 9+k 11)*x 4,
    k 15*x 2*x 8-(k 16+k 17)*x 5, k 4*x 1*x 8+k 2*x 10-(k 3+k 5)*x 6,
    k 13*x 1*x 9-(k 12+k 14)*x 7, -k 4*x 1*x 8-k 15*x 2*x 8+k 5*x 6+k 16*x 5,
    -k 10*x 2*x 9-k 13*x 1*x 9+k 11*x 4+k 12*x 7, k 0*x 0*x 1-(k 1+k 2)*x 10,
    -k 6*x 2*x 11+k 3*x 6+k 7*x 3+k 14*x 7]

end
end CatalysisHopfERK.ERK
