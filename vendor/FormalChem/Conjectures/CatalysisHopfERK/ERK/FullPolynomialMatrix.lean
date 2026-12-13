import Conjectures.CatalysisHopfERK.ERK.JacobianEntries
import Conjectures.CatalysisHopfERK.ERK.IntervalMatrix
import Conjectures.CatalysisHopfERK.ERK.WitnessFull

namespace CatalysisHopfERK.ERK.FullWitness
open ChemPaperLib.Kinetics Matrix
noncomputable section

def scale (u : ℝ) := 400*u*num u*den u

def jacCoeffs : MatrixCoeffs :=
  ![![![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,-10816372800,-10816372800,0,0,-10816372800,0],
      ![0,0,0,0,0,0,0,0,0]],
    ![![-2830262400,-53812800,-53812800,0,0,0,0,0,2623882320],
      ![903909600,-26860586400,-484315200,0,0,0,8855602830,0,0],
      ![-5408186400,-5408186400,-284441371200,0,0,263700173160,0,0,0],
      ![0,0,0,-281723824800,-2690640000,0,0,-1302415200,0],
      ![0,0,0,-3300518400,-67158859200,0,0,-3300518400,0],
      ![5408186400,5408186400,6796411200,280335600000,2690640000,-263700173160,0,2690640000,0],
      ![484315200,25472361600,484315200,3300518400,4688743200,0,-8855602830,3300518400,0],
      ![0,0,0,-141357564000,-141357564000,0,0,-144134013600,0],
      ![1442037600,53812800,53812800,1388224800,62470116000,0,0,0,-2623882320]],
    ![![-37758050400,-7187580000,-7187580000,0,0,0,0,0,22778798880],
      ![11943607200,-293761096800,-3341628000,0,0,0,76878446220,0,0],
      ![-70665328800,-70665328800,-3142997604000,0,0,2289269287440,0,0,0],
      ![0,0,0,-3107489155200,-35156880000,131194116000,0,-19871644800,0],
      ![0,0,0,-22772576000,-725893395200,0,60349293360,-22772576000,0],
      ![70665328800,70665328800,85950564000,3092203920000,35156880000,-2420463403440,0,35156880000,0],
      ![3341628000,278475861600,3341628000,22772576000,38057811200,0,-137227739580,22772576000,0],
      ![-524776464000,-524776464000,-524776464000,-959984457600,-959984457600,-524776464000,-524776464000,-990554928000,-524776464000],
      ![22472815200,7187580000,7187580000,15285235200,687835584000,0,0,0,-22778798880]],
    ![![-122154909600,-47070073600,-47070073600,0,0,0,0,0,42876739280],
      ![37184635600,-713663724400,-357782400,0,0,0,144708995070,0,0],
      ![-217428212400,-217428212400,-7763454230400,0,0,4309112297640,0,0,0],
      ![0,0,0,-7654199258000,-108173240000,1138939944000,0,-70630822000,0],
      ![0,0,0,-2438220800,-1729389448800,0,523912374240,-2438220800,0],
      ![217428212400,217428212400,254970630400,7616656840000,108173240000,-5448052241640,0,108173240000,0],
      ![357782400,676121306400,357782400,2438220800,39980638800,0,-668621369310,2438220800,0],
      ![-4555759776000,-4555759776000,-4555759776000,-4377727996400,-4377727996400,-4555759776000,-4555759776000,-4452812832400,-4555759776000],
      ![84612491600,47070073600,47070073600,37542418000,1689408810000,0,0,0,-42876739280]],
    ![![27042836400,-4961052400,-4961052400,0,0,0,0,0,-28478470400],
      ![-15332312000,304706576000,669632400,0,0,0,-96114837600,0,0],
      ![89556756000,89556756000,3305947580400,0,0,-2862086275200,0,0,0],
      ![0,0,0,3260946424400,44555600000,2143836964000,0,28553655600,0],
      ![0,0,0,4563420800,740652863200,0,986165003440,4563420800,0],
      ![-89556756000,-89556756000,-105558700400,-3244944480000,-44555600000,718249311200,0,-44555600000,0],
      ![-669632400,-288704631600,-669632400,-4563420800,-20565365200,0,-890050165840,-4563420800,0],
      ![-8575347856000,-8575347856000,-8575347856000,-8564900540000,-8564900540000,-8575347856000,-8575347856000,-8532896651200,-8575347856000],
      ![-11040892000,4961052400,4961052400,-16001944400,-720087498000,0,0,0,28478470400]],
    ![![11115716000,9423748000,9423748000,0,0,0,0,0,4101248000],
      ![-852356000,16067324000,-6372000,0,0,0,13841712000,0,0],
      ![5000880000,5000880000,175043664000,0,0,412175424000,0,0,0],
      ![0,0,0,172530784000,2488000000,-1423923520000,0,1642016000,0],
      ![0,0,0,-43424000,38871840000,0,-655004819200,-43424000,0],
      ![-5000880000,-5000880000,-5846864000,-171684800000,-2488000000,1011748096000,0,-2488000000,0],
      ![6372000,-15221340000,6372000,43424000,-802560000,0,641163107200,43424000,0],
      ![5695694080000,5695694080000,5695694080000,5689286960000,5689286960000,5695694080000,5695694080000,5690978928000,5695694080000],
      ![-10269732000,-9423748000,-9423748000,-845984000,-38069280000,0,0,0,-4101248000]],
    ![![-1237680000,-92080000,-92080000,0,0,0,0,0,0],
      ![551200000,-10904800000,-21600000,0,0,0,0,0,0],
      ![-3216000000,-3216000000,-118348800000,0,0,0,0,0,0],
      ![0,0,0,-116732800000,-1600000000,205062400000,0,-1027200000,0],
      ![0,0,0,-147200000,-26496000000,0,94328704000,-147200000,0],
      ![3216000000,3216000000,3788800000,116160000000,1600000000,-205062400000,0,1600000000,0],
      ![21600000,10332000000,21600000,147200000,720000000,0,-94328704000,147200000,0],
      ![-820249600000,-820249600000,-820249600000,-820265600000,-820265600000,-820249600000,-820249600000,-821411200000,-820249600000],
      ![664880000,92080000,92080000,572800000,25776000000,0,0,0,0]],
    ![![-304000000,-304000000,-304000000,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0],
      ![304000000,304000000,304000000,0,0,0,0,0,0]]]

private def jacobian (x : State) : Mat9 ℝ :=
  !![-2*x 11 - 2,-2*x 11,-2*x 11,0,0,0,0,0,2*x 2;
    1 - 27*x 9/4,-27*x 9/4 - 19,-27*x 9/4,0,0,0,27*x 2/4,0,0;
    -201*x 8,-201*x 8,-201*x 8 - 201,0,0,201*x 2,0,0,0;
    0,0,0,-100*x 8 - 201,-100*x 8,100*x 1,0,1 - 100*x 8,0;
    0,0,0,-46*x 9,-46*x 9 - 46,0,46*x 1,-46*x 9,0;
    201*x 8,201*x 8,201*x 8 + 1,100*x 8 + 200,100*x 8,-100*x 1 - 201*x 2,0,100*x 8,0;
    27*x 9/4,27*x 9/4 + 18,27*x 9/4,46*x 9,46*x 9 + 1,0,-46*x 1 - 27*x 2/4,46*x 9,0;
    -400*x 1,-400*x 1,-400*x 1,-400*x 0 - 400*x 1,-400*x 0 - 400*x 1,-400*x 1,-400*x 1,-400*x 0 - 400*x 1 - 2,-400*x 1;
    2*x 11 + 1,2*x 11,2*x 11,1,45,0,0,0,-2*x 2]

private theorem entry0 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 0 j = jacobian x 0 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry1 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 1 j = jacobian x 1 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry2 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 2 j = jacobian x 2 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry3 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 3 j = jacobian x 3 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry4 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 4 j = jacobian x 4 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry5 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 5 j = jacobian x 5 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry6 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 6 j = jacobian x 6 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry7 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 7 j = jacobian x 7 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem entry8 (x : State) (j : Fin 9) :
    reducedJacMat erkFullNet rates x 8 j = jacobian x 8 j := by
  rw [reduced_entry _ _ _ (erkFull_massActionVF rates)]
  simp only [liftCoords,ReactionNetwork.columnMap_single]
  fin_cases j <;> norm_num [paperODE,rates,liftColumn,jacobian] <;> ring

private theorem scaledState0 {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) :
    scale u * state u 0 = 40000*u^6 + 16017800*u^5 - 26118290*u^4 - 445079449*u^3 + 1088019984*u^2 + 353393910*u + 27040932 := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState1 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 1 = 2050624000*u^6 - 14239235200*u^5 + 21438369640*u^4 + 11389399440*u^3 + 1311941160*u^2 := by
  dsimp [state,scale]
  field_simp
  unfold num
  ring

private theorem scaledState2 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 2 = 2050624000*u^5 - 14239235200*u^4 + 21438369640*u^3 + 11389399440*u^2 + 1311941160*u := by
  dsimp [state,scale]
  field_simp
  unfold num
  ring

private theorem scaledState3 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 3 = 544160000*u^6 - 2810060000*u^5 - 1272471800*u^4 + 14710759580*u^3 + 3337080300*u^2 + 25427880*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState4 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 4 = 28640000*u^6 - 143828000*u^5 - 88021400*u^4 + 764899580*u^3 + 285734700*u^2 + 25427880*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState5 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 5 = 57280000*u^5 - 402216000*u^4 + 628389200*u^3 + 273020760*u^2 + 25427880*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState6 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 6 = 28640000*u^6 - 143828000*u^5 - 88021400*u^4 + 764899580*u^3 + 285734700*u^2 + 25427880*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState7 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 7 = 11456000*u^6 - 59249600*u^5 - 26321120*u^4 + 309908000*u^3 + 67807680*u^2 := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState8 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 8 = 16000000*u^6 - 24880000*u^5 - 445556000*u^4 + 1081732400*u^3 + 351568800*u^2 + 26906400*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState9 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 9 = 3200000*u^6 + 944000*u^5 - 99204800*u^4 + 53004800*u^3 + 495056000*u^2 + 71750400*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem scaledState10 {u : ℝ} (hd : den u ≠ 0) :
    scale u * state u 10 = 28640000*u^6 + 11312172000*u^5 - 80531221400*u^4 + 126442739580*u^3 + 54889886700*u^2 + 5111003880*u := by
  dsimp [state,scale]
  field_simp
  unfold num diff
  ring

private theorem scaledState11 {u : ℝ} (hn : num u ≠ 0) :
    scale u * state u 11 = 152000000*u^7 + 46040000*u^6 - 4711874000*u^5 + 2480526200*u^4 + 23535036800*u^3 + 3593790000*u^2 + 26906400*u := by
  dsimp [state,scale]
  field_simp
  unfold den diff
  ring

private theorem jacRow0 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 0 j = matrixEval jacCoeffs u 0 j := by
  rw [entry0,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-2*state u 11 - 2) = u^0*((0:ℤ):ℝ)+(u^1*((-2830262400:ℤ):ℝ)+(u^2*((-37758050400:ℤ):ℝ)+(u^3*((-122154909600:ℤ):ℝ)+(u^4*((27042836400:ℤ):ℝ)+(u^5*((11115716000:ℤ):ℝ)+(u^6*((-1237680000:ℤ):ℝ)+(u^7*((-304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-2)*scaledState11 hn
  · change scale u*(-2*state u 11) = u^0*((0:ℤ):ℝ)+(u^1*((-53812800:ℤ):ℝ)+(u^2*((-7187580000:ℤ):ℝ)+(u^3*((-47070073600:ℤ):ℝ)+(u^4*((-4961052400:ℤ):ℝ)+(u^5*((9423748000:ℤ):ℝ)+(u^6*((-92080000:ℤ):ℝ)+(u^7*((-304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-2)*scaledState11 hn
  · change scale u*(-2*state u 11) = u^0*((0:ℤ):ℝ)+(u^1*((-53812800:ℤ):ℝ)+(u^2*((-7187580000:ℤ):ℝ)+(u^3*((-47070073600:ℤ):ℝ)+(u^4*((-4961052400:ℤ):ℝ)+(u^5*((9423748000:ℤ):ℝ)+(u^6*((-92080000:ℤ):ℝ)+(u^7*((-304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-2)*scaledState11 hn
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
  · change scale u*(2*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((2623882320:ℤ):ℝ)+(u^2*((22778798880:ℤ):ℝ)+(u^3*((42876739280:ℤ):ℝ)+(u^4*((-28478470400:ℤ):ℝ)+(u^5*((4101248000:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (2)*scaledState2 hd

private theorem jacRow1 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 1 j = matrixEval jacCoeffs u 1 j := by
  rw [entry1,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(1 - 27*state u 9/4) = u^0*((0:ℤ):ℝ)+(u^1*((903909600:ℤ):ℝ)+(u^2*((11943607200:ℤ):ℝ)+(u^3*((37184635600:ℤ):ℝ)+(u^4*((-15332312000:ℤ):ℝ)+(u^5*((-852356000:ℤ):ℝ)+(u^6*((551200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-27/4)*scaledState9 hn
  · change scale u*(-27*state u 9/4 - 19) = u^0*((0:ℤ):ℝ)+(u^1*((-26860586400:ℤ):ℝ)+(u^2*((-293761096800:ℤ):ℝ)+(u^3*((-713663724400:ℤ):ℝ)+(u^4*((304706576000:ℤ):ℝ)+(u^5*((16067324000:ℤ):ℝ)+(u^6*((-10904800000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-27/4)*scaledState9 hn
  · change scale u*(-27*state u 9/4) = u^0*((0:ℤ):ℝ)+(u^1*((-484315200:ℤ):ℝ)+(u^2*((-3341628000:ℤ):ℝ)+(u^3*((-357782400:ℤ):ℝ)+(u^4*((669632400:ℤ):ℝ)+(u^5*((-6372000:ℤ):ℝ)+(u^6*((-21600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-27/4)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(27*state u 2/4) = u^0*((0:ℤ):ℝ)+(u^1*((8855602830:ℤ):ℝ)+(u^2*((76878446220:ℤ):ℝ)+(u^3*((144708995070:ℤ):ℝ)+(u^4*((-96114837600:ℤ):ℝ)+(u^5*((13841712000:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (27/4)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow2 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 2 j = matrixEval jacCoeffs u 2 j := by
  rw [entry2,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-201*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-5408186400:ℤ):ℝ)+(u^2*((-70665328800:ℤ):ℝ)+(u^3*((-217428212400:ℤ):ℝ)+(u^4*((89556756000:ℤ):ℝ)+(u^5*((5000880000:ℤ):ℝ)+(u^6*((-3216000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-201)*scaledState8 hn
  · change scale u*(-201*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-5408186400:ℤ):ℝ)+(u^2*((-70665328800:ℤ):ℝ)+(u^3*((-217428212400:ℤ):ℝ)+(u^4*((89556756000:ℤ):ℝ)+(u^5*((5000880000:ℤ):ℝ)+(u^6*((-3216000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-201)*scaledState8 hn
  · change scale u*(-201*state u 8 - 201) = u^0*((0:ℤ):ℝ)+(u^1*((-284441371200:ℤ):ℝ)+(u^2*((-3142997604000:ℤ):ℝ)+(u^3*((-7763454230400:ℤ):ℝ)+(u^4*((3305947580400:ℤ):ℝ)+(u^5*((175043664000:ℤ):ℝ)+(u^6*((-118348800000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-201)*scaledState8 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(201*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((263700173160:ℤ):ℝ)+(u^2*((2289269287440:ℤ):ℝ)+(u^3*((4309112297640:ℤ):ℝ)+(u^4*((-2862086275200:ℤ):ℝ)+(u^5*((412175424000:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (201)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow3 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 3 j = matrixEval jacCoeffs u 3 j := by
  rw [entry3,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-100*state u 8 - 201) = u^0*((0:ℤ):ℝ)+(u^1*((-281723824800:ℤ):ℝ)+(u^2*((-3107489155200:ℤ):ℝ)+(u^3*((-7654199258000:ℤ):ℝ)+(u^4*((3260946424400:ℤ):ℝ)+(u^5*((172530784000:ℤ):ℝ)+(u^6*((-116732800000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState8 hn
  · change scale u*(-100*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-2690640000:ℤ):ℝ)+(u^2*((-35156880000:ℤ):ℝ)+(u^3*((-108173240000:ℤ):ℝ)+(u^4*((44555600000:ℤ):ℝ)+(u^5*((2488000000:ℤ):ℝ)+(u^6*((-1600000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState8 hn
  · change scale u*(100*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((131194116000:ℤ):ℝ)+(u^3*((1138939944000:ℤ):ℝ)+(u^4*((2143836964000:ℤ):ℝ)+(u^5*((-1423923520000:ℤ):ℝ)+(u^6*((205062400000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState1 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(1 - 100*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((-1302415200:ℤ):ℝ)+(u^2*((-19871644800:ℤ):ℝ)+(u^3*((-70630822000:ℤ):ℝ)+(u^4*((28553655600:ℤ):ℝ)+(u^5*((1642016000:ℤ):ℝ)+(u^6*((-1027200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState8 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow4 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 4 j = matrixEval jacCoeffs u 4 j := by
  rw [entry4,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-46*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((-3300518400:ℤ):ℝ)+(u^2*((-22772576000:ℤ):ℝ)+(u^3*((-2438220800:ℤ):ℝ)+(u^4*((4563420800:ℤ):ℝ)+(u^5*((-43424000:ℤ):ℝ)+(u^6*((-147200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-46)*scaledState9 hn
  · change scale u*(-46*state u 9 - 46) = u^0*((0:ℤ):ℝ)+(u^1*((-67158859200:ℤ):ℝ)+(u^2*((-725893395200:ℤ):ℝ)+(u^3*((-1729389448800:ℤ):ℝ)+(u^4*((740652863200:ℤ):ℝ)+(u^5*((38871840000:ℤ):ℝ)+(u^6*((-26496000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-46)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(46*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((60349293360:ℤ):ℝ)+(u^3*((523912374240:ℤ):ℝ)+(u^4*((986165003440:ℤ):ℝ)+(u^5*((-655004819200:ℤ):ℝ)+(u^6*((94328704000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (46)*scaledState1 hd
  · change scale u*(-46*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((-3300518400:ℤ):ℝ)+(u^2*((-22772576000:ℤ):ℝ)+(u^3*((-2438220800:ℤ):ℝ)+(u^4*((4563420800:ℤ):ℝ)+(u^5*((-43424000:ℤ):ℝ)+(u^6*((-147200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-46)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow5 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 5 j = matrixEval jacCoeffs u 5 j := by
  rw [entry5,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(201*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((5408186400:ℤ):ℝ)+(u^2*((70665328800:ℤ):ℝ)+(u^3*((217428212400:ℤ):ℝ)+(u^4*((-89556756000:ℤ):ℝ)+(u^5*((-5000880000:ℤ):ℝ)+(u^6*((3216000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (201)*scaledState8 hn
  · change scale u*(201*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((5408186400:ℤ):ℝ)+(u^2*((70665328800:ℤ):ℝ)+(u^3*((217428212400:ℤ):ℝ)+(u^4*((-89556756000:ℤ):ℝ)+(u^5*((-5000880000:ℤ):ℝ)+(u^6*((3216000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (201)*scaledState8 hn
  · change scale u*(201*state u 8 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((6796411200:ℤ):ℝ)+(u^2*((85950564000:ℤ):ℝ)+(u^3*((254970630400:ℤ):ℝ)+(u^4*((-105558700400:ℤ):ℝ)+(u^5*((-5846864000:ℤ):ℝ)+(u^6*((3788800000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (201)*scaledState8 hn
  · change scale u*(100*state u 8 + 200) = u^0*((0:ℤ):ℝ)+(u^1*((280335600000:ℤ):ℝ)+(u^2*((3092203920000:ℤ):ℝ)+(u^3*((7616656840000:ℤ):ℝ)+(u^4*((-3244944480000:ℤ):ℝ)+(u^5*((-171684800000:ℤ):ℝ)+(u^6*((116160000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState8 hn
  · change scale u*(100*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((2690640000:ℤ):ℝ)+(u^2*((35156880000:ℤ):ℝ)+(u^3*((108173240000:ℤ):ℝ)+(u^4*((-44555600000:ℤ):ℝ)+(u^5*((-2488000000:ℤ):ℝ)+(u^6*((1600000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState8 hn
  · change scale u*(-100*state u 1 - 201*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((-263700173160:ℤ):ℝ)+(u^2*((-2420463403440:ℤ):ℝ)+(u^3*((-5448052241640:ℤ):ℝ)+(u^4*((718249311200:ℤ):ℝ)+(u^5*((1011748096000:ℤ):ℝ)+(u^6*((-205062400000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-100)*scaledState1 hd + (-201)*scaledState2 hd
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(100*state u 8) = u^0*((0:ℤ):ℝ)+(u^1*((2690640000:ℤ):ℝ)+(u^2*((35156880000:ℤ):ℝ)+(u^3*((108173240000:ℤ):ℝ)+(u^4*((-44555600000:ℤ):ℝ)+(u^5*((-2488000000:ℤ):ℝ)+(u^6*((1600000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (100)*scaledState8 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow6 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 6 j = matrixEval jacCoeffs u 6 j := by
  rw [entry6,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(27*state u 9/4) = u^0*((0:ℤ):ℝ)+(u^1*((484315200:ℤ):ℝ)+(u^2*((3341628000:ℤ):ℝ)+(u^3*((357782400:ℤ):ℝ)+(u^4*((-669632400:ℤ):ℝ)+(u^5*((6372000:ℤ):ℝ)+(u^6*((21600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (27/4)*scaledState9 hn
  · change scale u*(27*state u 9/4 + 18) = u^0*((0:ℤ):ℝ)+(u^1*((25472361600:ℤ):ℝ)+(u^2*((278475861600:ℤ):ℝ)+(u^3*((676121306400:ℤ):ℝ)+(u^4*((-288704631600:ℤ):ℝ)+(u^5*((-15221340000:ℤ):ℝ)+(u^6*((10332000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (27/4)*scaledState9 hn
  · change scale u*(27*state u 9/4) = u^0*((0:ℤ):ℝ)+(u^1*((484315200:ℤ):ℝ)+(u^2*((3341628000:ℤ):ℝ)+(u^3*((357782400:ℤ):ℝ)+(u^4*((-669632400:ℤ):ℝ)+(u^5*((6372000:ℤ):ℝ)+(u^6*((21600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (27/4)*scaledState9 hn
  · change scale u*(46*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((3300518400:ℤ):ℝ)+(u^2*((22772576000:ℤ):ℝ)+(u^3*((2438220800:ℤ):ℝ)+(u^4*((-4563420800:ℤ):ℝ)+(u^5*((43424000:ℤ):ℝ)+(u^6*((147200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (46)*scaledState9 hn
  · change scale u*(46*state u 9 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((4688743200:ℤ):ℝ)+(u^2*((38057811200:ℤ):ℝ)+(u^3*((39980638800:ℤ):ℝ)+(u^4*((-20565365200:ℤ):ℝ)+(u^5*((-802560000:ℤ):ℝ)+(u^6*((720000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (46)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-46*state u 1 - 27*state u 2/4) = u^0*((0:ℤ):ℝ)+(u^1*((-8855602830:ℤ):ℝ)+(u^2*((-137227739580:ℤ):ℝ)+(u^3*((-668621369310:ℤ):ℝ)+(u^4*((-890050165840:ℤ):ℝ)+(u^5*((641163107200:ℤ):ℝ)+(u^6*((-94328704000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-46)*scaledState1 hd + (-27/4)*scaledState2 hd
  · change scale u*(46*state u 9) = u^0*((0:ℤ):ℝ)+(u^1*((3300518400:ℤ):ℝ)+(u^2*((22772576000:ℤ):ℝ)+(u^3*((2438220800:ℤ):ℝ)+(u^4*((-4563420800:ℤ):ℝ)+(u^5*((43424000:ℤ):ℝ)+(u^6*((147200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (46)*scaledState9 hn
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring

private theorem jacRow7 {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 7 j = matrixEval jacCoeffs u 7 j := by
  rw [entry7,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd
  · change scale u*(-400*state u 0 - 400*state u 1) = u^0*((-10816372800:ℤ):ℝ)+(u^1*((-141357564000:ℤ):ℝ)+(u^2*((-959984457600:ℤ):ℝ)+(u^3*((-4377727996400:ℤ):ℝ)+(u^4*((-8564900540000:ℤ):ℝ)+(u^5*((5689286960000:ℤ):ℝ)+(u^6*((-820265600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState0 hu hn + (-400)*scaledState1 hd
  · change scale u*(-400*state u 0 - 400*state u 1) = u^0*((-10816372800:ℤ):ℝ)+(u^1*((-141357564000:ℤ):ℝ)+(u^2*((-959984457600:ℤ):ℝ)+(u^3*((-4377727996400:ℤ):ℝ)+(u^4*((-8564900540000:ℤ):ℝ)+(u^5*((5689286960000:ℤ):ℝ)+(u^6*((-820265600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState0 hu hn + (-400)*scaledState1 hd
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd
  · change scale u*(-400*state u 0 - 400*state u 1 - 2) = u^0*((-10816372800:ℤ):ℝ)+(u^1*((-144134013600:ℤ):ℝ)+(u^2*((-990554928000:ℤ):ℝ)+(u^3*((-4452812832400:ℤ):ℝ)+(u^4*((-8532896651200:ℤ):ℝ)+(u^5*((5690978928000:ℤ):ℝ)+(u^6*((-821411200000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState0 hu hn + (-400)*scaledState1 hd
  · change scale u*(-400*state u 1) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((-524776464000:ℤ):ℝ)+(u^3*((-4555759776000:ℤ):ℝ)+(u^4*((-8575347856000:ℤ):ℝ)+(u^5*((5695694080000:ℤ):ℝ)+(u^6*((-820249600000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-400)*scaledState1 hd

private theorem jacRow8 {u : ℝ} (_hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) (j : Fin 9) :
    scale u * reducedJacMat erkFullNet rates (state u) 8 j = matrixEval jacCoeffs u 8 j := by
  rw [entry8,matrixEval_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases j
  · change scale u*(2*state u 11 + 1) = u^0*((0:ℤ):ℝ)+(u^1*((1442037600:ℤ):ℝ)+(u^2*((22472815200:ℤ):ℝ)+(u^3*((84612491600:ℤ):ℝ)+(u^4*((-11040892000:ℤ):ℝ)+(u^5*((-10269732000:ℤ):ℝ)+(u^6*((664880000:ℤ):ℝ)+(u^7*((304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (2)*scaledState11 hn
  · change scale u*(2*state u 11) = u^0*((0:ℤ):ℝ)+(u^1*((53812800:ℤ):ℝ)+(u^2*((7187580000:ℤ):ℝ)+(u^3*((47070073600:ℤ):ℝ)+(u^4*((4961052400:ℤ):ℝ)+(u^5*((-9423748000:ℤ):ℝ)+(u^6*((92080000:ℤ):ℝ)+(u^7*((304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (2)*scaledState11 hn
  · change scale u*(2*state u 11) = u^0*((0:ℤ):ℝ)+(u^1*((53812800:ℤ):ℝ)+(u^2*((7187580000:ℤ):ℝ)+(u^3*((47070073600:ℤ):ℝ)+(u^4*((4961052400:ℤ):ℝ)+(u^5*((-9423748000:ℤ):ℝ)+(u^6*((92080000:ℤ):ℝ)+(u^7*((304000000:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (2)*scaledState11 hn
  · change scale u*(1) = u^0*((0:ℤ):ℝ)+(u^1*((1388224800:ℤ):ℝ)+(u^2*((15285235200:ℤ):ℝ)+(u^3*((37542418000:ℤ):ℝ)+(u^4*((-16001944400:ℤ):ℝ)+(u^5*((-845984000:ℤ):ℝ)+(u^6*((572800000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(45) = u^0*((0:ℤ):ℝ)+(u^1*((62470116000:ℤ):ℝ)+(u^2*((687835584000:ℤ):ℝ)+(u^3*((1689408810000:ℤ):ℝ)+(u^4*((-720087498000:ℤ):ℝ)+(u^5*((-38069280000:ℤ):ℝ)+(u^6*((25776000000:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    dsimp only [scale,num,den]
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(0) = u^0*((0:ℤ):ℝ)+(u^1*((0:ℤ):ℝ)+(u^2*((0:ℤ):ℝ)+(u^3*((0:ℤ):ℝ)+(u^4*((0:ℤ):ℝ)+(u^5*((0:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    push_cast; ring
  · change scale u*(-2*state u 2) = u^0*((0:ℤ):ℝ)+(u^1*((-2623882320:ℤ):ℝ)+(u^2*((-22778798880:ℤ):ℝ)+(u^3*((-42876739280:ℤ):ℝ)+(u^4*((28478470400:ℤ):ℝ)+(u^5*((-4101248000:ℤ):ℝ)+(u^6*((0:ℤ):ℝ)+(u^7*((0:ℤ):ℝ)+(0))))))))
    linear_combination (norm := (dsimp only [scale,num,den]; push_cast; ring1)) (-2)*scaledState2 hd

theorem scaled_jacobian {u : ℝ} (hu : u ≠ 0) (hn : num u ≠ 0) (hd : den u ≠ 0) :
    scale u • reducedJacMat erkFullNet rates (state u) = matrixEval jacCoeffs u := by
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
end CatalysisHopfERK.ERK.FullWitness
