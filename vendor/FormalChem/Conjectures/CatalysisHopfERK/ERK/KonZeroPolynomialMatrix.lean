import Conjectures.CatalysisHopfERK.ERK.JacobianEntries
import Conjectures.CatalysisHopfERK.ERK.IntervalMatrix
import Conjectures.CatalysisHopfERK.ERK.WitnessKonZero

namespace CatalysisHopfERK.ERK.KonZeroWitness
open ChemPaperLib.Kinetics Matrix
noncomputable section

def scale (u : ℝ) := 200*u*num u*den u

def jacCoeffs : MatrixCoeffs :=
  ![![![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,-11352600,-11352600,0,0,-11352600,0],
      ![0,0,0,0,0,0,0,0,0]],
    ![![-21104600,-4081000,-4081000,0,0,0,0,0,937904],
      ![636000,-53530000,-14840000,0,0,0,85264000,0,0],
      ![-7568400,-7568400,-86496000,0,0,86969280,0,0,0],
      ![0,0,0,-4642800,0,0,0,77380000,0],
      ![0,0,0,-7494200,-163801800,0,0,-7494200,0],
      ![7568400,7568400,9116000,3095200,0,-86969280,0,0,0],
      ![14840000,45792000,14840000,7494200,9041800,0,-85264000,7494200,0],
      ![0,0,0,183600,183600,0,0,-78744000,0],
      ![5628600,4081000,4081000,1547600,154760000,0,0,0,-937904]],
    ![![-12401400,-8096000,-8096000,0,0,0,0,0,102784],
      ![11574000,-2125000,7660000,0,0,0,9344000,0,0],
      ![122400,122400,-19839000,0,0,9530880,0,0,0],
      ![0,0,0,-1174200,0,0,0,19570000,0],
      ![0,0,0,3868300,-35663100,0,43058320,3868300,0],
      ![-122400,-122400,269000,782800,0,-9530880,0,0,0],
      ![-7660000,168000,-7660000,-3868300,-3476900,0,-52402320,-3868300,0],
      ![-434846400,-434846400,-434846400,-426347250,-426347250,-434846400,-434846400,-446308650,-434846400],
      ![8487400,8096000,8096000,391400,39140000,0,0,0,-102784]],
    ![![13025650,7268250,7268250,0,0,0,0,0,2816],
      ![2046000,20365000,7280000,0,0,0,256000,0,0],
      ![5666100,5666100,32359500,0,0,261120,0,0,0],
      ![0,0,0,1570200,0,0,0,-26170000,0],
      ![0,0,0,3676400,56539800,0,4718720,3676400,0],
      ![-5666100,-5666100,-6189500,-1046800,0,-261120,0,0,0],
      ![-7280000,-17748000,-7280000,-3676400,-4199800,0,-4974720,-3676400,0],
      ![-47654400,-47654400,-47654400,-47700300,-47700300,-47654400,-47654400,-21006900,-47654400],
      ![-7791650,-7268250,-7268250,-523400,-52340000,0,0,0,-2816]],
    ![![4313100,3987500,3987500,0,0,0,0,0,0],
      ![-3996000,-2960000,-3700000,0,0,0,0,0,0],
      ![-30600,-30600,1479000,0,0,0,0,0,0],
      ![0,0,0,88800,0,0,0,-1480000,0],
      ![0,0,0,-1868500,1121100,0,129280,-1868500,0],
      ![30600,30600,1000,-59200,0,0,0,0,0],
      ![3700000,3108000,3700000,1868500,1838900,0,-129280,1868500,0],
      ![-1305600,-1305600,-1305600,-2720850,-2720850,-1305600,-1305600,-1211250,-1305600],
      ![-4017100,-3987500,-3987500,-29600,-2960000,0,0,0,0]],
    ![![-2543750,-2543750,-2543750,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![-943500,-943500,-943500,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![943500,943500,943500,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![2543750,2543750,2543750,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0]]]

private def jacobian (x : State) : Mat9 ℝ :=
  !![-11*x 11/10 - 11,-11*x 11/10,-11*x 11/10,0,0,0,0,0,11*x 2/10;
    10 - 100*x 9,-100*x 9 - 25,-100*x 9,0,0,0,100*x 2,0,0;
    -102*x 8,-102*x 8,-102*x 8 - 51,0,0,102*x 2,0,0,0;
    0,0,0,-3,0,0,0,50,0;
    0,0,0,-101*x 9/2,-101*x 9/2 - 101,0,101*x 1/2,-101*x 9/2,0;
    102*x 8,102*x 8,102*x 8 + 1,2,0,-102*x 2,0,0,0;
    100*x 9,100*x 9 + 20,100*x 9,101*x 9/2,101*x 9/2 + 1,0,-101*x 1/2 - 100*x 2,101*x 9/2,0;
    -510*x 1,-510*x 1,-510*x 1,-510*x 0 - 510*x 1,-510*x 0 - 510*x 1,-510*x 1,-510*x 1,-510*x 0 - 510*x 1 - 51,-510*x 1;
    11*x 11/10 + 1,11*x 11/10,11*x 11/10,1,100,0,0,0,-11*x 2/10]

private theorem entry0 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 0 j = jacobian x 0 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry1 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 1 j = jacobian x 1 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry2 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 2 j = jacobian x 2 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry3 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 3 j = jacobian x 3 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry4 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 4 j = jacobian x 4 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry5 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 5 j = jacobian x 5 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry6 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 6 j = jacobian x 6 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry7 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 7 j = jacobian x 7 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem entry8 (x : State) (j : Fin 9) :
    reducedJacMat erkKonZeroNet rates x 8 j = jacobian x 8 j := by
  rw [reduced_entry _ _ _ (erkKonZero_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,extendRates,liftColumn,jacobian] <;> ring

private theorem scaledState0 {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) :
    scale u * state u 0 = 2775*u^4 + 90*u^3 - 16665*u^2 - 360*u + 22260 := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState1 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 1 = 2560*u^4 + 93440*u^3 + 852640*u^2 := by
  dsimp [state,scale]
  field_simp
  unfold num
  ring

private theorem scaledState2 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 2 = 2560*u^3 + 93440*u^2 + 852640*u := by
  dsimp [state,scale]
  field_simp
  unfold num
  ring

private theorem scaledState3 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 3 = -20000*u^4 - 345000*u^3 + 376200*u^2 + 204400*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState4 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 4 = -8000*u^4 - 150800*u^3 - 65200*u^2 + 408800*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState5 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 5 = -1600*u^4 - 30160*u^3 - 13040*u^2 + 81760*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState6 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 6 = -40000*u^4 - 754000*u^3 - 326000*u^2 + 2044000*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState7 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 7 = -1600*u^4 - 26960*u^3 + 40880*u^2 := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState8 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 8 = 9250*u^5 + 300*u^4 - 55550*u^3 - 1200*u^2 + 74200*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState9 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 9 = 37000*u^4 - 72800*u^3 - 76600*u^2 + 148400*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState10 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 10 = -2400*u^4 - 45240*u^3 - 19560*u^2 + 122640*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState11 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 11 = 2312500*u^5 - 3625000*u^4 - 6607500*u^3 + 7360000*u^2 + 3710000*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem jacRow0 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 0 j = matrixEval jacCoeffs u 0 j := by
  rw [entry0,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-11*state u 11/10 - 11) = u^0*((0:ℤ):ℝ)+(u^1*((-21104600:ℤ):ℝ)+(u^2*((-12401400:ℤ):ℝ)+(u^3*((13025650:ℤ):ℝ)+(u^4*((4313100:ℤ):ℝ)+(u^5*((-2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-11/10)*scaledState11 hn
  · change scale u*(-11*state u 11/10) = u^0*((0:ℤ):ℝ)+(u^1*((-4081000:ℤ):ℝ)+(u^2*((-8096000:ℤ):ℝ)+(u^3*((7268250:ℤ):ℝ)+(u^4*((3987500:ℤ):ℝ)+(u^5*((-2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-11/10)*scaledState11 hn
  · change scale u*(-11*state u 11/10) = u^0*((0:ℤ):ℝ)+(u^1*((-4081000:ℤ):ℝ)+(u^2*((-8096000:ℤ):ℝ)+(u^3*((7268250:ℤ):ℝ)+(u^4*((3987500:ℤ):ℝ)+(u^5*((-2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-11/10)*scaledState11 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(11*state u 2/10) = u^0*((0:ℤ):ℝ)+(u^1*((937904:ℤ):ℝ)+(u^2*((102784:ℤ):ℝ)+(u^3*((2816:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (11/10)*scaledState2 hd

private theorem jacRow1 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 1 j = matrixEval jacCoeffs u 1 j := by
  rw [entry1,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(10 - 100*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((636000:ℤ):ℝ)+(u^2*((11574000:ℤ):ℝ)+(u^3*((2046000:ℤ):ℝ)+(u^4*((-3996000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState9 hn
  · change scale u*(-100*state u 9 - 25) = u^0*((0:ℤ):ℝ)+(u^1*((-53530000:ℤ):ℝ)+(u^2*((-2125000:ℤ):ℝ)+(u^3*((20365000:ℤ):ℝ)+(u^4*((-2960000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState9 hn
  · change scale u*(-100*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((-14840000:ℤ):ℝ)+(u^2*((7660000:ℤ):ℝ)+(u^3*((7280000:ℤ):ℝ)+(u^4*((-3700000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(100*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((85264000:ℤ):ℝ)+(u^2*((9344000:ℤ):ℝ)+(u^3*((256000:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow2 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 2 j = matrixEval jacCoeffs u 2 j := by
  rw [entry2,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-102*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-7568400:ℤ):ℝ)+(u^2*((122400:ℤ):ℝ)+(u^3*((5666100:ℤ):ℝ)+(u^4*((-30600:ℤ):ℝ)+(u^5*((-943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-102)*scaledState8 hn
  · change scale u*(-102*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-7568400:ℤ):ℝ)+(u^2*((122400:ℤ):ℝ)+(u^3*((5666100:ℤ):ℝ)+(u^4*((-30600:ℤ):ℝ)+(u^5*((-943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-102)*scaledState8 hn
  · change scale u*(-102*state u 8 - 51) = u^0*((0:ℤ):ℝ)+(u^1*((-86496000:ℤ):ℝ)+(u^2*((-19839000:ℤ):ℝ)+(u^3*((32359500:ℤ):ℝ)+(u^4*((1479000:ℤ):ℝ)+(u^5*((-943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-102)*scaledState8 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(102*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((86969280:ℤ):ℝ)+(u^2*((9530880:ℤ):ℝ)+(u^3*((261120:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (102)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow3 {u : ℝ} (_hu : u ≠ 0) (_hn : num u ≠ 0) (_hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 3 j = matrixEval jacCoeffs u 3 j := by
  rw [entry3,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-3) = u^0*((0:ℤ):ℝ)+(u^1*((-4642800:ℤ):ℝ)+(u^2*((-1174200:ℤ):ℝ)+(u^3*((1570200:ℤ):ℝ)+(u^4*((88800:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(50) = u^0*((0:ℤ):ℝ)+(u^1*((77380000:ℤ):ℝ)+(u^2*((19570000:ℤ):ℝ)+(u^3*((-26170000:ℤ):ℝ)+(u^4*((-1480000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow4 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 4 j = matrixEval jacCoeffs u 4 j := by
  rw [entry4,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-101*state u 9/2) = u^0*((0:ℤ):ℝ)+(u^1*((-7494200:ℤ):ℝ)+(u^2*((3868300:ℤ):ℝ)+(u^3*((3676400:ℤ):ℝ)+(u^4*((-1868500:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-101/2)*scaledState9 hn
  · change scale u*(-101*state u 9/2 - 101) = u^0*((0:ℤ):ℝ)+(u^1*((-163801800:ℤ):ℝ)+(u^2*((-35663100:ℤ):ℝ)+(u^3*((56539800:ℤ):ℝ)+(u^4*((1121100:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-101/2)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(101*state u 1/2) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((43058320:ℤ):ℝ)+(u^3*((4718720:ℤ):ℝ)+(u^4*((129280:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (101/2)*scaledState1 hd
  · change scale u*(-101*state u 9/2) = u^0*((0:ℤ):ℝ)+(u^1*((-7494200:ℤ):ℝ)+(u^2*((3868300:ℤ):ℝ)+(u^3*((3676400:ℤ):ℝ)+(u^4*((-1868500:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-101/2)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow5 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 5 j = matrixEval jacCoeffs u 5 j := by
  rw [entry5,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(102*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((7568400:ℤ):ℝ)+(u^2*((-122400:ℤ):ℝ)+(u^3*((-5666100:ℤ):ℝ)+(u^4*((30600:ℤ):ℝ)+(u^5*((943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (102)*scaledState8 hn
  · change scale u*(102*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((7568400:ℤ):ℝ)+(u^2*((-122400:ℤ):ℝ)+(u^3*((-5666100:ℤ):ℝ)+(u^4*((30600:ℤ):ℝ)+(u^5*((943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (102)*scaledState8 hn
  · change scale u*(102*state u 8 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((9116000:ℤ):ℝ)+(u^2*((269000:ℤ):ℝ)+(u^3*((-6189500:ℤ):ℝ)+(u^4*((1000:ℤ):ℝ)+(u^5*((943500:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (102)*scaledState8 hn
  · change scale u*(2) = u^0*((0:ℤ):ℝ)+(u^1*((3095200:ℤ):ℝ)+(u^2*((782800:ℤ):ℝ)+(u^3*((-1046800:ℤ):ℝ)+(u^4*((-59200:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-102*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((-86969280:ℤ):ℝ)+(u^2*((-9530880:ℤ):ℝ)+(u^3*((-261120:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-102)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow6 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 6 j = matrixEval jacCoeffs u 6 j := by
  rw [entry6,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(100*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((14840000:ℤ):ℝ)+(u^2*((-7660000:ℤ):ℝ)+(u^3*((-7280000:ℤ):ℝ)+(u^4*((3700000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState9 hn
  · change scale u*(100*state u 9 + 20) = u^0*((0:ℤ):ℝ)+(u^1*((45792000:ℤ):ℝ)+(u^2*((168000:ℤ):ℝ)+(u^3*((-17748000:ℤ):ℝ)+(u^4*((3108000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState9 hn
  · change scale u*(100*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((14840000:ℤ):ℝ)+(u^2*((-7660000:ℤ):ℝ)+(u^3*((-7280000:ℤ):ℝ)+(u^4*((3700000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState9 hn
  · change scale u*(101*state u 9/2) = u^0*((0:ℤ):ℝ)+(u^1*((7494200:ℤ):ℝ)+(u^2*((-3868300:ℤ):ℝ)+(u^3*((-3676400:ℤ):ℝ)+(u^4*((1868500:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (101/2)*scaledState9 hn
  · change scale u*(101*state u 9/2 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((9041800:ℤ):ℝ)+(u^2*((-3476900:ℤ):ℝ)+(u^3*((-4199800:ℤ):ℝ)+(u^4*((1838900:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (101/2)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-101*state u 1/2 - 100*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((-85264000:ℤ):ℝ)+(u^2*((-52402320:ℤ):ℝ)+(u^3*((-4974720:ℤ):ℝ)+(u^4*((-129280:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-101/2)*scaledState1 hd + (-100)*scaledState2 hd
  · change scale u*(101*state u 9/2) = u^0*((0:ℤ):ℝ)+(u^1*((7494200:ℤ):ℝ)+(u^2*((-3868300:ℤ):ℝ)+(u^3*((-3676400:ℤ):ℝ)+(u^4*((1868500:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (101/2)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow7 {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 7 j = matrixEval jacCoeffs u 7 j := by
  rw [entry7,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd
  · change scale u*(-510*state u 0 - 510*state u 1) = u^0*((-11352600:ℤ):ℝ)+(u^1*((183600:ℤ):ℝ)+(u^2*((-426347250:ℤ):ℝ)+(u^3*((-47700300:ℤ):ℝ)+(u^4*((-2720850:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState0 hu hn + (-510)*scaledState1 hd
  · change scale u*(-510*state u 0 - 510*state u 1) = u^0*((-11352600:ℤ):ℝ)+(u^1*((183600:ℤ):ℝ)+(u^2*((-426347250:ℤ):ℝ)+(u^3*((-47700300:ℤ):ℝ)+(u^4*((-2720850:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState0 hu hn + (-510)*scaledState1 hd
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd
  · change scale u*(-510*state u 0 - 510*state u 1 - 51) = u^0*((-11352600:ℤ):ℝ)+(u^1*((-78744000:ℤ):ℝ)+(u^2*((-446308650:ℤ):ℝ)+(u^3*((-21006900:ℤ):ℝ)+(u^4*((-1211250:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState0 hu hn + (-510)*scaledState1 hd
  · change scale u*(-510*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-434846400:ℤ):ℝ)+(u^3*((-47654400:ℤ):ℝ)+(u^4*((-1305600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-510)*scaledState1 hd

private theorem jacRow8 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkKonZeroNet rates (state u) 8 j = matrixEval jacCoeffs u 8 j := by
  rw [entry8,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(11*state u 11/10 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((5628600:ℤ):ℝ)+(u^2*((8487400:ℤ):ℝ)+(u^3*((-7791650:ℤ):ℝ)+(u^4*((-4017100:ℤ):ℝ)+(u^5*((2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (11/10)*scaledState11 hn
  · change scale u*(11*state u 11/10) = u^0*((0:ℤ):ℝ)+(u^1*((4081000:ℤ):ℝ)+(u^2*((8096000:ℤ):ℝ)+(u^3*((-7268250:ℤ):ℝ)+(u^4*((-3987500:ℤ):ℝ)+(u^5*((2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (11/10)*scaledState11 hn
  · change scale u*(11*state u 11/10) = u^0*((0:ℤ):ℝ)+(u^1*((4081000:ℤ):ℝ)+(u^2*((8096000:ℤ):ℝ)+(u^3*((-7268250:ℤ):ℝ)+(u^4*((-3987500:ℤ):ℝ)+(u^5*((2543750:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (11/10)*scaledState11 hn
  · change scale u*(1) = u^0*((0:ℤ):ℝ)+(u^1*((1547600:ℤ):ℝ)+(u^2*((391400:ℤ):ℝ)+(u^3*((-523400:ℤ):ℝ)+(u^4*((-29600:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(100) = u^0*((0:ℤ):ℝ)+(u^1*((154760000:ℤ):ℝ)+(u^2*((39140000:ℤ):ℝ)+(u^3*((-52340000:ℤ):ℝ)+(u^4*((-2960000:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-11*state u 2/10) = u^0*((0:ℤ):ℝ)+(u^1*((-937904:ℤ):ℝ)+(u^2*((-102784:ℤ):ℝ)+(u^3*((-2816:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-11/10)*scaledState2 hd

theorem scaled_jacobian {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) :
    scale u • reducedJacMat erkKonZeroNet rates (state u) = matrixEval jacCoeffs u := by
  ext i j
  fin_cases i
  · exact jacRow0 hu hn hd j
  · exact jacRow1 hu hn hd j
  · exact jacRow2 hu hn hd j
  · exact jacRow3 hu hn hd j
  · exact jacRow4 hu hn hd j
  · exact jacRow5 hu hn hd j
  · exact jacRow6 hu hn hd j
  · exact jacRow7 hu hn hd j
  · exact jacRow8 hu hn hd j

end
end CatalysisHopfERK.ERK.KonZeroWitness
