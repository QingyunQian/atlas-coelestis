import Conjectures.Mohar.D4.IntervalBounds

open Polynomial
open scoped BigOperators

namespace MoharD4

-- The closed rational goals below are checked by Lean. This file is generated
-- by generate_bounds.py, which is not part of the proof's trusted base.
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

local macro "cert_num" : tactic => `(tactic|
  norm_num [q, pForm, qForm, Quartic.eval, Quartic.shift, Quartic.width, combinedShift,
    weight, Fin.sum_univ_succ])

local macro "log_certificate" a:term : tactic => `(tactic|
  apply log_le_numeric $a <;>
    norm_num [pForm, Quartic.eval, Quartic.shift, Quartic.width, expLower,
      Finset.sum_range_succ, Nat.factorial])

private def GoodInterval (l u : ℝ) : Prop :=
  ∀ x ∈ Set.Icc l u, (∀ i, (pR i).eval x ≠ 0) → 0 ≤ net x

private theorem leaf0 : GoodInterval (-4) (-2.8660254) := by
  intro x hx hn
  apply interval_crude (-3.4330127) 0.5669873 (-15.836145)
    ![2.5649494, 0.6931472, 3.7135721, 2.7080503, 5.1416637]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.17387393803
    · log_certificate 1.04427378369
    · log_certificate 1.26124364736
    · log_certificate 1.18441992944
    · log_certificate 1.37899362629
  · cert_num

private theorem leaf1 : GoodInterval (-2.8660254) (-2.2990381) := by
  intro x hx hn
  apply interval_crude (-2.58253175) 0.28349365 (-15.836145)
    ![1.6513669, (-0.143841), 2.3604456, 1.8050256, 3.3340914]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.10872469485
    · log_certificate 0.99105022728
    · log_certificate 1.15896556155
    · log_certificate 1.11942381271
    · log_certificate 1.23168199684
  · cert_num

private theorem leaf2 : GoodInterval (-2.2990381) (-2.01554445) := by
  intro x hx hn
  apply interval_tangent (-2.157291275) 0.141746825 (-15.836145)
    ![0.5031396, (-1.8496559), 0.7281967, 0.593988, 1.0621887]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.03194588121
    · log_certificate 0.89082837229
    · log_certificate 1.04656387072
    · log_certificate 1.0378219622
    · log_certificate 1.0686399805
  · cert_num

private theorem leaf3 : GoodInterval (-2.01554445) (-1.98010774375) := by
  intro x hx hn
  apply interval_crude (-1.997826096875) 0.017718353125 (-15.836145)
    ![0.0605488, (-3.9174247), 0.0902781, 0.075074, 0.1347752]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.0037914695
    · log_certificate 0.78283052889
    · log_certificate 1.00565832946
    · log_certificate 1.00470315025
    · log_certificate 1.00845902707
  · cert_num

private theorem leaf4 : GoodInterval (-1.98010774375) (-1.9446710375) := by
  intro x hx hn
  apply interval_crude (-1.962389390625) 0.017718353125 (-15.836145)
    ![(-0.0824834), (-2.8944587), (-0.1248638), (-0.1043228), (-0.1887064)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.9948580528
    · log_certificate 0.8345157447
    · log_certificate 0.99222638455
    · log_certificate 0.99350103521
    · log_certificate 0.98827512835
  · cert_num

private theorem leaf5 : GoodInterval (-1.9446710375) (-1.90923433125) := by
  intro x hx hn
  apply interval_tangent (-1.926952684375) 0.017718353125 (-15.836145)
    ![(-0.3380682), (-2.6166478), (-0.5310183), (-0.4461319), (-0.8311897)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.97909239645
    · log_certificate 0.84913211904
    · log_certificate 0.9673560567
    · log_certificate 0.97250190584
    · log_certificate 0.94937694563
  · cert_num

private theorem leaf6 : GoodInterval (-1.90923433125) (-1.891515978125) := by
  intro x hx hn
  apply interval_tangent (-1.9003751546875) 0.0088591765625 (-15.836145)
    ![(-0.4919617), (-2.3063436), (-0.7965369), (-0.6698196), (-1.293837)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96972029353
    · log_certificate 0.86576092642
    · log_certificate 0.95143533444
    · log_certificate 0.95900045945
    · log_certificate 0.92231836893
  · cert_num

private theorem leaf7 : GoodInterval (-1.891515978125) (-1.8826568015625) := by
  intro x hx hn
  apply interval_tangent (-1.88708638984375) 0.00442958828125 (-15.836145)
    ![(-0.5778649), (-2.1811322), (-0.9549635), (-0.8025571), (-1.5999132)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96452786518
    · log_certificate 0.87256270219
    · log_certificate 0.94206103006
    · log_certificate 0.95107741235
    · log_certificate 0.90484232679
  · cert_num

private theorem leaf8 : GoodInterval (-1.8826568015625) (-1.873797625) := by
  intro x hx hn
  apply interval_tangent (-1.87822721328125) 0.00442958828125 (-15.836145)
    ![(-0.6391563), (-2.1055983), (-1.0738203), (-0.9014891), (-1.8532048)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96084010411
    · log_certificate 0.87669169473
    · log_certificate 0.93508881139
    · log_certificate 0.94521480659
    · log_certificate 0.8906308029
  · cert_num

private theorem leaf9 : GoodInterval (-1.873797625) (-1.86936803671875) := by
  intro x hx hn
  apply interval_tangent (-1.871582830859375) 0.002214794140625 (-15.836145)
    ![(-0.6875184), (-2.0524711), (-1.1717182), (-0.9824168), (-2.0841478)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95794022363
    · log_certificate 0.87960754396
    · log_certificate 0.92938482751
    · log_certificate 0.94044599826
    · log_certificate 0.87786782515
  · cert_num

private theorem leaf10 : GoodInterval (-1.86936803671875) (-1.8682606396484375) := by
  intro x hx hn
  apply interval_tangent (-1.86881433818359375) 0.00055369853515625 (-15.836145)
    ![(-0.7083277), (-2.0311416), (-1.215112), (-1.0180982), (-2.1951836)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95669515437
    · log_certificate 0.88078092522
    · log_certificate 0.92686764628
    · log_certificate 0.93835105821
    · log_certificate 0.8717967431
  · cert_num

private theorem leaf11 : GoodInterval (-1.8682606396484375) (-1.867153242578125) := by
  intro x hx hn
  apply interval_tangent (-1.86770694111328125) 0.00055369853515625 (-15.836145)
    ![(-0.7167654), (-2.0227356), (-1.2329431), (-1.0327229), (-2.2426914)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95619076821
    · log_certificate 0.88124378707
    · log_certificate 0.92583527979
    · log_certificate 0.93749375616
    · log_certificate 0.86921201076
  · cert_num

private theorem leaf12 : GoodInterval (-1.867153242578125) (-1.8660458455078125) := by
  intro x hx hn
  apply interval_tangent (-1.86659954404296875) 0.00055369853515625 (-15.836145)
    ![(-0.7252699), (-2.0143997), (-1.2510584), (-1.0475578), (-2.2922067)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95568265798
    · log_certificate 0.8817030292
    · log_certificate 0.92478763649
    · log_certificate 0.93662493237
    · log_certificate 0.86652621294
  · cert_num

private theorem leaf13 : GoodInterval (-1.8660458455078125) (-1.8649384484375) := by
  intro x hx hn
  apply interval_tangent (-1.86549214697265625) 0.00055369853515625 (-15.836145)
    ![(-0.7338422), (-2.0061326), (-1.2694677), (-1.0626089), (-2.3439211)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95517077022
    · log_certificate 0.88215871736
    · log_certificate 0.92372420507
    · log_certificate 0.93574426943
    · log_certificate 0.86372999158
  · cert_num

private theorem leaf14 : GoodInterval (-1.8649384484375) (-1.862723654296875) := by
  intro x hx hn
  apply interval_tangent (-1.8638310513671875) 0.0011073970703125 (-15.836145)
    ![(-0.7468303), (-1.9938588), (-1.2976559), (-1.0856055), (-2.4261071)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95439571899
    · log_certificate 0.88283569196
    · log_certificate 0.92209825509
    · log_certificate 0.93440030195
    · log_certificate 0.85930470974
  · cert_num

private theorem leaf15 : GoodInterval (-1.862723654296875) (-1.86050886015625) := by
  intro x hx hn
  apply interval_tangent (-1.8616162572265625) 0.0011073970703125 (-15.836145)
    ![(-0.7643959), (-1.9777247), (-1.3363704), (-1.1170878), (-2.545757)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.9533485106
    · log_certificate 0.88372637592
    · log_certificate 0.91986979143
    · log_certificate 0.93256354268
    · log_certificate 0.85290269442
  · cert_num

private theorem leaf16 : GoodInterval (-1.86050886015625) (-1.856079271875) := by
  intro x hx hn
  apply interval_tangent (-1.858294066015625) 0.002214794140625 (-15.836145)
    ![(-0.7912963), (-1.9540012), (-1.3970652), (-1.1661925), (-2.7530084)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95174701623
    · log_certificate 0.88503766549
    · log_certificate 0.91638694451
    · log_certificate 0.9297058518
    · log_certificate 0.84192610906
  · cert_num

private theorem leaf17 : GoodInterval (-1.856079271875) (-1.8472200953125) := by
  intro x hx hn
  apply interval_tangent (-1.85164968359375) 0.00442958828125 (-15.836145)
    ![(-0.8472159), (-1.9081787), (-1.5293691), (-1.2720509), (-3.3423646)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.94842649016
    · log_certificate 0.88757596338
    · log_certificate 0.90884058997
    · log_certificate 0.92357508184
    · log_certificate 0.81147817442
  · cert_num

private theorem leaf18 : GoodInterval (-1.8472200953125) (-1.84279050703125) := by
  intro x hx hn
  apply interval_crude (-1.845005301171875) 0.002214794140625 (-15.836145)
    ![(-0.886193), (-1.850176), (-1.6272815), (-1.3492214), (-4.0659239)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.94611886993
    · log_certificate 0.89079941527
    · log_certificate 0.90329589999
    · log_certificate 0.91913126015
    · log_certificate 0.77559853465
  · cert_num

private theorem leaf19 : GoodInterval (-1.84279050703125) (-1.83836091875) := by
  intro x hx hn
  apply interval_crude (-1.840575712890625) 0.002214794140625 (-15.836145)
    ![(-0.926652), (-1.8223893), (-1.7348211), (-1.4326844), (-4.0338749)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.94372945329
    · log_certificate 0.89234778289
    · log_certificate 0.89724500251
    · log_certificate 0.914349153
    · log_certificate 0.77715366404
  · cert_num

private theorem leaf20 : GoodInterval (-1.83836091875) (-1.820642565625) := by
  intro x hx hn
  apply interval_tangent (-1.8295017421875) 0.0088591765625 (-15.836145)
    ![(-1.0582097), (-1.7690302), (-2.1421478), (-1.7339904), (-2.995011)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.93600158769
    · log_certificate 0.89532868035
    · log_certificate 0.87469131519
    · log_certificate 0.89729158756
    · log_certificate 0.82928766004
  · cert_num

private theorem leaf21 : GoodInterval (-1.820642565625) (-1.8117833890625) := by
  intro x hx hn
  apply interval_tangent (-1.81621297734375) 0.00442958828125 (-15.836145)
    ![(-1.2085513), (-1.6939776), (-2.8141057), (-2.1641931), (-2.3580196)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.9272477805
    · log_certificate 0.89953834253
    · log_certificate 0.83871727629
    · log_certificate 0.87348696804
    · log_certificate 0.86296924571
  · cert_num

private theorem leaf22 : GoodInterval (-1.8117833890625) (-1.8029242125) := by
  intro x hx hn
  apply interval_tangent (-1.80735380078125) 0.00442958828125 (-15.836145)
    ![(-1.3222768), (-1.6468999), (-3.7926411), (-2.6052919), (-2.106943)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.92068041571
    · log_certificate 0.90218900248
    · log_certificate 0.78895967423
    · log_certificate 0.84973499917
    · log_certificate 0.87661801737
  · cert_num

private theorem leaf23 : GoodInterval (-1.8029242125) (-1.7940650359375) := by
  intro x hx hn
  apply interval_crude (-1.79849462421875) 0.00442958828125 (-15.836145)
    ![(-1.3841537), (-1.5801948), (-3.4274458), (-2.9288229), (-1.8410873)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.91712673859
    · log_certificate 0.90595814189
    · log_certificate 0.80717453094
    · log_certificate 0.83272532646
    · log_certificate 0.89130557206
  · cert_num

private theorem leaf24 : GoodInterval (-1.7940650359375) (-1.78963544765625) := by
  intro x hx hn
  apply interval_crude (-1.791850241796875) 0.002214794140625 (-15.836145)
    ![(-1.5201944), (-1.5589132), (-2.9902805), (-4.3634491), (-1.7756763)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.90936188565
    · log_certificate 0.90716395857
    · log_certificate 0.82953288037
    · log_certificate 0.7613092954
    · log_certificate 0.89495685484
  · cert_num

private theorem leaf25 : GoodInterval (-1.78963544765625) (-1.785205859375) := by
  intro x hx hn
  apply interval_crude (-1.787420653515625) 0.002214794140625 (-15.836145)
    ![(-1.5955594), (-1.5380751), (-2.6877347), (-3.581138), (-1.7149689)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.9050885792
    · log_certificate 0.9083462016
    · log_certificate 0.84536785179
    · log_certificate 0.79945812432
    · log_certificate 0.8983589614
  · cert_num

private theorem leaf26 : GoodInterval (-1.785205859375) (-1.78077627109375) := by
  intro x hx hn
  apply interval_tangent (-1.782991065234375) 0.002214794140625 (-15.836145)
    ![(-1.7200503), (-1.5278167), (-2.5664361), (-3.2714384), (-1.6876834)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.89807369912
    · log_certificate 0.9089287745
    · log_certificate 0.85180107771
    · log_certificate 0.81508335068
    · log_certificate 0.89989227928
  · cert_num

private theorem leaf27 : GoodInterval (-1.78077627109375) (-1.7763466828125) := by
  intro x hx hn
  apply interval_tangent (-1.778561476953125) 0.002214794140625 (-15.836145)
    ![(-1.812283), (-1.5076102), (-2.3611226), (-2.8445987), (-1.6358955)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.89291160684
    · log_certificate 0.91007739148
    · log_certificate 0.86280189984
    · log_certificate 0.83712036061
    · log_certificate 0.90280971895
  · cert_num

private theorem leaf28 : GoodInterval (-1.7763466828125) (-1.774131888671875) := by
  intro x hx hn
  apply interval_tangent (-1.7752392857421875) 0.0011073970703125 (-15.836145)
    ![(-1.8873378), (-1.4927189), (-2.2318311), (-2.613383), (-1.6003979)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88873283428
    · log_certificate 0.91092480048
    · log_certificate 0.86980220499
    · log_certificate 0.84930540212
    · log_certificate 0.90481491613
  · cert_num

private theorem leaf29 : GoodInterval (-1.774131888671875) (-1.7730244916015625) := by
  intro x hx hn
  apply interval_tangent (-1.77357819013671875) 0.00055369853515625 (-15.836145)
    ![(-1.9270322), (-1.4853556), (-2.1732722), (-2.515256), (-1.5836318)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88653070974
    · log_certificate 0.91134411024
    · log_certificate 0.87299145392
    · log_certificate 0.85453014421
    · log_certificate 0.90576355166
  · cert_num

private theorem leaf30 : GoodInterval (-1.7730244916015625) (-1.77247079306640625) := by
  intro x hx hn
  apply interval_tangent (-1.772747642333984375) 0.000276849267578125 (-15.836145)
    ![(-1.9474719), (-1.4816941), (-2.1453069), (-2.4696064), (-1.5754817)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88539890647
    · log_certificate 0.91155268951
    · log_certificate 0.8745186299
    · log_certificate 0.8569716855
    · log_certificate 0.90622504816
  · cert_num

private theorem leaf31 : GoodInterval (-1.77247079306640625) (-1.77191709453125) := by
  intro x hx hn
  apply interval_tangent (-1.772193943798828125) 0.000276849267578125 (-15.836145)
    ![(-1.9613287), (-1.4792606), (-2.1271163), (-2.4403002), (-1.5701324)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88463243869
    · log_certificate 0.91169134152
    · log_certificate 0.87551344647
    · log_certificate 0.85854278538
    · log_certificate 0.90652807817
  · cert_num

private theorem leaf32 : GoodInterval (-1.77191709453125) (-1.77136339599609375) := by
  intro x hx hn
  apply interval_tangent (-1.771640245263671875) 0.000276849267578125 (-15.836145)
    ![(-1.9753759), (-1.476833), (-2.1092726), (-2.4118354), (-1.5648493)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88385611648
    · log_certificate 0.91182967838
    · log_certificate 0.87649039108
    · log_certificate 0.86007153538
    · log_certificate 0.9068274575
  · cert_num

private theorem leaf33 : GoodInterval (-1.77136339599609375) (-1.7708096974609375) := by
  intro x hx hn
  apply interval_tangent (-1.771086546728515625) 0.000276849267578125 (-15.836145)
    ![(-1.9896187), (-1.4744112), (-2.0917631), (-2.384165), (-1.5596313)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88306967994
    · log_certificate 0.91196770565
    · log_certificate 0.87745009789
    · log_certificate 0.86156023
    · log_certificate 0.90712324483
  · cert_num

private theorem leaf34 : GoodInterval (-1.7708096974609375) (-1.769702300390625) := by
  intro x hx hn
  apply interval_tangent (-1.77025599892578125) 0.00055369853515625 (-15.836145)
    ![(-2.011362), (-1.4707896), (-2.0660997), (-2.3440562), (-1.5519245)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88187044192
    · log_certificate 0.9121741529
    · log_certificate 0.87885862425
    · log_certificate 0.86372269849
    · log_certificate 0.90756028867
  · cert_num

private theorem leaf35 : GoodInterval (-1.769702300390625) (-1.76748750625) := by
  intro x hx hn
  apply interval_tangent (-1.7685949033203125) 0.0011073970703125 (-15.836145)
    ![(-2.0562882), (-1.4635854), (-2.0168022), (-2.2684043), (-1.5369333)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.87939772212
    · log_certificate 0.9125849632
    · log_certificate 0.88157064592
    · log_certificate 0.86781625999
    · log_certificate 0.90841102577
  · cert_num

private theorem leaf36 : GoodInterval (-1.76748750625) (-1.76305791796875) := by
  intro x hx hn
  apply interval_tangent (-1.765272712109375) 0.002214794140625 (-15.836145)
    ![(-2.1525478), (-1.4493309), (-1.9254373), (-2.1325087), (-1.5085628)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.87412295057
    · log_certificate 0.91339835312
    · log_certificate 0.88661908464
    · log_certificate 0.87521842626
    · log_certificate 0.91002320936
  · cert_num

private theorem leaf37 : GoodInterval (-1.76305791796875) (-1.7586283296875) := by
  intro x hx hn
  apply interval_tangent (-1.760843123828125) 0.002214794140625 (-15.836145)
    ![(-2.2969161), (-1.4306355), (-1.8162159), (-1.9762471), (-1.4738461)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.86627119931
    · log_certificate 0.91446624862
    · log_certificate 0.89269215056
    · log_certificate 0.88380799182
    · log_certificate 0.91199991578
  · cert_num

private theorem leaf38 : GoodInterval (-1.7586283296875) (-1.749769153125) := by
  intro x hx hn
  apply interval_tangent (-1.75419874140625) 0.00442958828125 (-15.836145)
    ![(-2.5611845), (-1.4032319), (-1.6736184), (-1.7802972), (-1.4277858)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.852080706
    · log_certificate 0.91603381985
    · log_certificate 0.90068368864
    · log_certificate 0.89469842302
    · log_certificate 0.91462913528
  · cert_num

private theorem leaf39 : GoodInterval (-1.749769153125) (-1.7409099765625) := by
  intro x hx hn
  apply interval_crude (-1.74533956484375) 0.00442958828125 (-15.836145)
    ![(-2.7855995), (-1.3505796), (-1.441975), (-1.4768244), (-1.3523754)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.84021289838
    · log_certificate 0.9190532407
    · log_certificate 0.91381837885
    · log_certificate 0.91183016849
    · log_certificate 0.91895009425
  · cert_num

private theorem leaf40 : GoodInterval (-1.7409099765625) (-1.7320508) := by
  intro x hx hn
  apply interval_crude (-1.73648038828125) 0.00442958828125 (-15.836145)
    ![(-3.4812948), (-1.3169578), (-1.3163414), (-1.3168113), (-1.3151884)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.80446250089
    · log_certificate 0.92098653528
    · log_certificate 0.92102201697
    · log_certificate 0.9209949681
    · log_certificate 0.92108839051
  · cert_num

private theorem leaf41 : GoodInterval (-1.7320508) (-0.2990381) := by
  intro x hx hn
  apply interval_crude (-1.01554445) 0.71650635 0
    ![1.3705051, 0.531194, 1.133026, 1.7295828, 2.2781862]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.08943211901
    · log_certificate 1.03375688236
    · log_certificate 1.0733816925
    · log_certificate 1.114157958
    · log_certificate 1.15302236404
  · cert_num

private theorem leaf42 : GoodInterval (-0.2990381) 0.41746825 := by
  intro x hx hn
  apply interval_crude 0.059215075 0.358253175 0
    ![1.1528691, 0.8827209, 0.6841828, 1.7047262, 2.1195054]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.07471371958
    · log_certificate 1.05672030128
    · log_certificate 1.04368886707
    · log_certificate 1.11242841564
    · log_certificate 1.14164372447
  · cert_num

private theorem leaf43 : GoodInterval 0.41746825 0.5965948375 := by
  intro x hx hn
  apply interval_crude 0.50703154375 0.08956329375 0
    ![1.0444248, 0.954201, 0.5109082, 1.659985, 1.7301773]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.06745418802
    · log_certificate 1.06145176689
    · log_certificate 1.03244705129
    · log_certificate 1.10932204948
    · log_certificate 1.11419935671
  · cert_num

private theorem leaf44 : GoodInterval 0.5965948375 0.775721425 := by
  intro x hx hn
  apply interval_tangent 0.68615813125 0.08956329375 0
    ![0.927898, 0.988112, 0.4564441, 1.6516053, 1.3112014]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05970824004
    · log_certificate 1.06370383328
    · log_certificate 1.02893856991
    · log_certificate 1.10874121497
    · log_certificate 1.08540163336
  · cert_num

private theorem leaf45 : GoodInterval 0.775721425 0.86528471875 := by
  intro x hx hn
  apply interval_tangent 0.820503071875 0.044781646875 0
    ![0.8444831, 1.0369153, 0.3474104, 1.638468, 0.9529611]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05419790036
    · log_certificate 1.06695330262
    · log_certificate 1.02195059589
    · log_certificate 1.10783122199
    · log_certificate 1.0613695142
  · cert_num

private theorem leaf46 : GoodInterval 0.86528471875 0.910066365625 := by
  intro x hx hn
  apply interval_tangent 0.8876755421875 0.0223908234375 0
    ![0.7939117, 1.0604519, 0.2530312, 1.6291833, 0.6958489]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05087114411
    · log_certificate 1.06852398592
    · log_certificate 1.01594016021
    · log_certificate 1.10718854094
    · log_certificate 1.04445013073
  · cert_num

private theorem leaf47 : GoodInterval 0.910066365625 0.9324571890625 := by
  intro x hx hn
  apply interval_tangent 0.92126177734375 0.01119541171875 0
    ![0.7660615, 1.0720157, 0.1921927, 1.6238414, 0.5345792]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04904354944
    · log_certificate 1.06929652742
    · log_certificate 1.01208447808
    · log_certificate 1.10681894699
    · log_certificate 1.03397562261
  · cert_num

private theorem leaf48 : GoodInterval 0.9324571890625 0.94365260078125 := by
  intro x hx hn
  apply interval_tangent 0.938054894921875 0.005597705859375 0
    ![0.7514411, 1.0777478, 0.1576226, 1.6209925, 0.4424847]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0480853975
    · log_certificate 1.06967967821
    · log_certificate 1.0099000974
    · log_certificate 1.1066218885
    · log_certificate 1.02804125109
  · cert_num

private theorem leaf49 : GoodInterval 0.94365260078125 0.949250306640625 := by
  intro x hx hn
  apply interval_tangent 0.9464514537109375 0.0027988529296875 0
    ![0.7439495, 1.0806016, 0.1391787, 1.6195232, 0.392941]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04759477259
    · log_certificate 1.06987048597
    · log_certificate 1.0087366121
    · log_certificate 1.1065202707
    · log_certificate 1.02486286408
  · cert_num

private theorem leaf50 : GoodInterval 0.949250306640625 0.9548480125 := by
  intro x hx hn
  apply interval_tangent 0.9520491595703125 0.0027988529296875 0
    ![0.7388863, 1.0824996, 0.1264262, 1.6185268, 0.3584587]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04726331367
    · log_certificate 1.06999740688
    · log_certificate 1.00793293782
    · log_certificate 1.10645136429
    · log_certificate 1.02265651563
  · cert_num

private theorem leaf51 : GoodInterval 0.9548480125 0.960445718359375 := by
  intro x hx hn
  apply interval_tangent 0.9576468654296875 0.0027988529296875 0
    ![0.7337672, 1.084394, 0.1132932, 1.6175171, 0.3227192]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04692830191
    · log_certificate 1.07012410207
    · log_certificate 1.00710595331
    · log_certificate 1.1063815425
    · log_certificate 1.02037473797
  · cert_num

private theorem leaf52 : GoodInterval 0.960445718359375 0.96604342421875 := by
  intro x hx hn
  apply interval_tangent 0.9632445712890625 0.0027988529296875 0
    ![0.7285915, 1.0862849, 0.0997658, 1.6164939, 0.2856316]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04658969501
    · log_certificate 1.07025057815
    · log_certificate 1.00625484284
    · log_certificate 1.10631079166
    · log_certificate 1.01801227396
  · cert_num

private theorem leaf53 : GoodInterval 0.96604342421875 0.9772388359375 := by
  intro x hx hn
  apply interval_tangent 0.971641130078125 0.005597705859375 0
    ![0.7207203, 1.0891144, 0.0787026, 1.6149338, 0.2272466]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04607495183
    · log_certificate 1.07043986201
    · log_certificate 1.00493103021
    · log_certificate 1.1062029247
    · log_certificate 1.01430425307
  · cert_num

private theorem leaf54 : GoodInterval 0.9772388359375 0.999629659375 := by
  intro x hx hn
  apply interval_tangent 0.98843424765625 0.01119541171875 0
    ![0.7045805, 1.0947496, 0.0335932, 1.6117217, 0.0990175]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04502026884
    · log_certificate 1.07081693733
    · log_certificate 1.00210178065
    · log_certificate 1.10598086984
    · log_certificate 1.00620778266
  · cert_num

private theorem leaf55 : GoodInterval 0.999629659375 1.04441130625 := by
  intro x hx hn
  apply interval_tangent 1.0220204828125 0.0223908234375 0
    ![0.6706327, 1.1059257, (-0.070435), 1.6049267, (-0.2208229)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0428053607
    · log_certificate 1.07156517095
    · log_certificate 0.99560748792
    · log_certificate 1.10551127332
    · log_certificate 0.98629337186
  · cert_num

private theorem leaf56 : GoodInterval 1.04441130625 1.089192953125 := by
  intro x hx hn
  apply interval_tangent 1.0668021296875 0.0223908234375 0
    ![0.6216154, 1.1206354, (-0.2466099), 1.5950825, (-0.9163078)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0396155304
    · log_certificate 1.07255077408
    · log_certificate 0.98470505544
    · log_certificate 1.10483130289
    · log_certificate 0.94433978345
  · cert_num

private theorem leaf57 : GoodInterval 1.089192953125 1.1339746 := by
  intro x hx hn
  apply interval_crude 1.1115837765625 0.0223908234375 0
    ![0.5958989, 1.1423021, (-0.350641), 1.5900216, (-1.6081148)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.03794591798
    · log_certificate 1.07400417267
    · log_certificate 0.97832332785
    · log_certificate 1.1044818931
    · log_certificate 0.90437862347
  · cert_num

private theorem leaf58 : GoodInterval 1.1339746 1.22353789375 := by
  intro x hx hn
  apply interval_tangent 1.178756246875 0.044781646875 0
    ![0.4765657, 1.1564901, (-1.1080442), 1.5663822, (-0.5362504)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.03023337706
    · log_certificate 1.07495696825
    · log_certificate 0.9330907999
    · log_certificate 1.10285126742
    · log_certificate 0.96703977694
  · cert_num

private theorem leaf59 : GoodInterval 1.22353789375 1.3131011875 := by
  intro x hx hn
  apply interval_crude 1.268319540625 0.044781646875 0
    ![0.4100983, 1.1978847, (-1.0157602), 1.5540317, 0.5312693]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.02596244601
    · log_certificate 1.07774165728
    · log_certificate 0.93848818478
    · log_certificate 1.10200029811
    · log_certificate 1.03376174749
  · cert_num

private theorem leaf60 : GoodInterval 1.3131011875 1.492227775 := by
  intro x hx hn
  apply interval_tangent 1.40266448125 0.08956329375 0
    ![0.0320144, 1.2245588, (-0.0813883), 1.489572, 0.8486719]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.00200290313
    · log_certificate 1.0795398926
    · log_certificate 0.99492614694
    · log_certificate 1.09756956618
    · log_certificate 1.0544739255
  · cert_num

private theorem leaf61 : GoodInterval 1.492227775 1.6713543625 := by
  intro x hx hn
  apply interval_crude 1.58179106875 0.08956329375 0
    ![(-0.2366095), 1.3005607, 1.1376793, 1.4543098, 1.3303822]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 0.98532071309
    · log_certificate 1.08468003377
    · log_certificate 1.07369391084
    · log_certificate 1.09515330988
    · log_certificate 1.08670359308
  · cert_num

private theorem leaf62 : GoodInterval 1.6713543625 1.85048095 := by
  intro x hx hn
  apply interval_crude 1.76091765625 0.08956329375 0
    ![(-0.8573622), 1.3481981, 1.6213433, 1.3594298, 1.3565929]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 0.94782524209
    · log_certificate 1.08791430467
    · log_certificate 1.10664615145
    · log_certificate 1.08867826823
    · log_certificate 1.08848525588
  · cert_num

private theorem leaf63 : GoodInterval 1.85048095 2.0296075375 := by
  intro x hx hn
  apply interval_tangent 1.94004424375 0.08956329375 0
    ![(-0.2694863), 1.371192, 1.8222187, 1.1557084, 1.2109575]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.98329815478
    · log_certificate 1.0894788907
    · log_certificate 1.12062735709
    · log_certificate 1.07490445117
    · log_certificate 1.07862258593
  · cert_num

private theorem leaf64 : GoodInterval 2.0296075375 2.208734125 := by
  intro x hx hn
  apply interval_tangent 2.11917083125 0.08956329375 0
    ![0.39937, 1.4156519, 2.1712794, 0.9663319, 0.6399747]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.02527474953
    · log_certificate 1.09251048342
    · log_certificate 1.14534392432
    · log_certificate 1.06225684488
    · log_certificate 1.04080912841
  · cert_num

private theorem leaf65 : GoodInterval 2.208734125 2.253515771875 := by
  intro x hx hn
  apply interval_crude 2.2311249484375 0.0223908234375 0
    ![0.7315663, 1.4477459, 2.3992949, 0.8463962, (-0.3511472)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.04678430029
    · log_certificate 1.09470412223
    · log_certificate 1.16178304326
    · log_certificate 1.05432395702
    · log_certificate 0.97829237664
  · cert_num

private theorem leaf66 : GoodInterval 2.253515771875 2.29829741875 := by
  intro x hx hn
  apply interval_crude 2.2759065953125 0.0223908234375 0
    ![0.8251272, 1.458219, 2.4702647, 0.7775735, (-0.0943028)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.05292336213
    · log_certificate 1.09542091591
    · log_certificate 1.1669477084
    · log_certificate 1.04979860787
    · log_certificate 0.9941234101
  · cert_num

private theorem leaf67 : GoodInterval 2.29829741875 2.343079065625 := by
  intro x hx hn
  apply interval_tangent 2.3206882421875 0.0223908234375 0
    ![0.8694482, 1.4634148, 2.5049137, 0.6601561, 0.3150809]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05584406905
    · log_certificate 1.09577669792
    · log_certificate 1.16947754487
    · log_certificate 1.04212276829
    · log_certificate 1.01988773371
  · cert_num

private theorem leaf68 : GoodInterval 2.343079065625 2.3878607125 := by
  intro x hx hn
  apply interval_tangent 2.3654698890625 0.0223908234375 0
    ![0.9537591, 1.4737259, 2.5726406, 0.5709921, 0.863261]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06142245132
    · log_certificate 1.09648309196
    · log_certificate 1.17443835488
    · log_certificate 1.03633143046
    · log_certificate 1.05543585308
  · cert_num

private theorem leaf69 : GoodInterval 2.3878607125 2.4102515359375 := by
  intro x hx hn
  apply interval_tangent 2.39905612421875 0.01119541171875 0
    ![1.0135882, 1.4813901, 2.6221331, 0.4968804, 1.1611365]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06539887813
    · log_certificate 1.09700844688
    · log_certificate 1.17807684756
    · log_certificate 1.03154226293
    · log_certificate 1.07526918109
  · cert_num

private theorem leaf70 : GoodInterval 2.4102515359375 2.432642359375 := by
  intro x hx hn
  apply interval_tangent 2.42144694765625 0.01119541171875 0
    ![1.0520116, 1.4864671, 2.6545395, 0.4434297, 1.3291003]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06796046813
    · log_certificate 1.09735659661
    · log_certificate 1.18046534242
    · log_certificate 1.02810197157
    · log_certificate 1.08661653123
  · cert_num

private theorem leaf71 : GoodInterval 2.432642359375 2.44383777109375 := by
  intro x hx hn
  apply interval_tangent 2.438240065234375 0.005597705859375 0
    ![1.0801138, 1.490258, 2.6785464, 0.4009386, 1.4433529]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06983786879
    · log_certificate 1.09761662548
    · log_certificate 1.18223787896
    · log_certificate 1.02537526983
    · log_certificate 1.09440359879
  · cert_num

private theorem leaf72 : GoodInterval 2.44383777109375 2.449435476953125 := by
  intro x hx hn
  apply interval_tangent 2.4466366240234375 0.0027988529296875 0
    ![1.0939451, 1.492148, 2.6904564, 0.3788514, 1.497331]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07076309667
    · log_certificate 1.0977462891
    · log_certificate 1.18311823489
    · log_certificate 1.02396076709
    · log_certificate 1.09810194789
  · cert_num

private theorem leaf73 : GoodInterval 2.449435476953125 2.4550331828125 := by
  intro x hx hn
  apply interval_tangent 2.4522343298828125 0.0027988529296875 0
    ![1.1030867, 1.4934061, 2.6983622, 0.3637964, 1.5322687]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07137505197
    · log_certificate 1.09783260966
    · log_certificate 1.18370297285
    · log_certificate 1.02299773715
    · log_certificate 1.10050239003
  · cert_num

private theorem leaf74 : GoodInterval 2.4550331828125 2.460630888671875 := by
  intro x hx hn
  apply interval_tangent 2.4578320357421875 0.0027988529296875 0
    ![1.1121662, 1.4946626, 2.706241, 0.348467, 1.5664206]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07198319637
    · log_certificate 1.09791882721
    · log_certificate 1.18428600133
    · log_certificate 1.02201808518
    · log_certificate 1.10285391426
  · cert_num

private theorem leaf75 : GoodInterval 2.460630888671875 2.46622859453125 := by
  intro x hx hn
  apply interval_tangent 2.4634297416015625 0.0027988529296875 0
    ![1.1211844, 1.4959175, 2.714093, 0.3328541, 1.5998274]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07258757661
    · log_certificate 1.09800494173
    · log_certificate 1.18486733231
    · log_certificate 1.02102127997
    · log_certificate 1.1051589961
  · cert_num

private theorem leaf76 : GoodInterval 2.46622859453125 2.47742400625 := by
  intro x hx hn
  apply interval_tangent 2.471826300390625 0.005597705859375 0
    ![1.1345987, 1.4977969, 2.7258212, 0.3088816, 1.6486219]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07348720439
    · log_certificate 1.09813392371
    · log_certificate 1.18573617327
    · log_certificate 1.01949264837
    · log_certificate 1.10853449558
  · cert_num

private theorem leaf77 : GoodInterval 2.47742400625 2.522205653125 := by
  intro x hx hn
  apply interval_tangent 2.4998148296875 0.0223908234375 0
    ![1.1783701, 1.5040363, 2.7644919, 0.2237359, 1.8011599]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07642797748
    · log_certificate 1.09856223827
    · log_certificate 1.18860546729
    · log_certificate 1.01408172011
    · log_certificate 1.11915338559
  · cert_num

private theorem leaf78 : GoodInterval 2.522205653125 2.5669873 := by
  intro x hx hn
  apply interval_tangent 2.5445964765625 0.0223908234375 0
    ![1.2455862, 1.513939, 2.8250607, 0.0673084, 2.0190051]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0809595701
    · log_certificate 1.09924236949
    · log_certificate 1.19311352005
    · log_certificate 1.00421563589
    · log_certificate 1.13449522774
  · cert_num

private theorem leaf79 : GoodInterval 2.5669873 2.7461138875 := by
  intro x hx hn
  apply interval_tangent 2.65655059375 0.08956329375 0
    ![1.4005082, 1.538275, 2.9700109, (-0.5120104), 2.4685077]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.09147693192
    · log_certificate 1.1009155893
    · log_certificate 1.20397150683
    · log_certificate 0.96850595255
    · log_certificate 1.16681956999
  · cert_num

private theorem leaf80 : GoodInterval 2.7461138875 2.83567718125 := by
  intro x hx hn
  apply interval_crude 2.790895534375 0.044781646875 0
    ![1.6176174, 1.5760212, 3.1851774, (-1.5655014), 3.0241575]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.10638847815
    · log_certificate 1.10351586655
    · log_certificate 1.22027175921
    · log_certificate 0.90679049936
    · log_certificate 1.2080528441
  · cert_num

private theorem leaf81 : GoodInterval 2.83567718125 2.925240475 := by
  intro x hx hn
  apply interval_crude 2.880458828125 0.044781646875 0
    ![1.7150642, 1.5943732, 3.2860831, (-0.459196), 3.2563783]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.11314741571
    · log_certificate 1.10478232542
    · log_certificate 1.22799185088
    · log_certificate 0.97170817605
    · log_certificate 1.22571413762
  · cert_num

private theorem leaf82 : GoodInterval 2.925240475 3.28349365 := by
  intro x hx hn
  apply interval_tangent 3.1043670625 0.1791265875 0
    ![1.8926744, 1.6300965, 3.4764731, 0.4270491, 3.6621931]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.12557289945
    · log_certificate 1.10725173553
    · log_certificate 1.24269147101
    · log_certificate 1.02704995223
    · log_certificate 1.25720005341
  · cert_num

private theorem leaf83 : GoodInterval 3.28349365 3.641746825 := by
  intro x hx hn
  apply interval_tangent 3.4626202375 0.1791265875 0
    ![2.1960839, 1.6979286, 3.8194781, 1.2604813, 4.322181]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.14712090659
    · log_certificate 1.11195590081
    · log_certificate 1.26961966698
    · log_certificate 1.08196635121
    · log_certificate 1.31014302591
  · cert_num

private theorem leaf84 : GoodInterval 3.641746825 4 := by
  intro x hx hn
  apply interval_crude 3.8208734125 0.1791265875 0
    ![2.5649494, 1.7917595, 4.2626799, 1.9459102, 5.0937503]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.17387393803
    · log_certificate 1.11849604812
    · log_certificate 1.30527988978
    · log_certificate 1.12932418506
    · log_certificate 1.37487028657
  · cert_num

theorem continuous_bounds (x : ℝ) (hx : |x| ≤ 4) (hn : ∀ i, (pR i).eval x ≠ 0) :
    0 ≤ net x := by
  exact join_intervals (join_intervals leaf0 (join_intervals leaf1 (join_intervals leaf2 (join_intervals (join_intervals (join_intervals leaf3 leaf4) (join_intervals leaf5 (join_intervals leaf6 (join_intervals leaf7 leaf8)))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf9 (join_intervals (join_intervals leaf10 leaf11) (join_intervals leaf12 leaf13))) (join_intervals (join_intervals leaf14 leaf15) leaf16)) (join_intervals leaf17 (join_intervals leaf18 leaf19))) (join_intervals leaf20 (join_intervals leaf21 leaf22))) (join_intervals (join_intervals (join_intervals leaf23 (join_intervals leaf24 leaf25)) (join_intervals (join_intervals leaf26 leaf27) (join_intervals (join_intervals leaf28 (join_intervals leaf29 (join_intervals leaf30 leaf31))) (join_intervals (join_intervals (join_intervals leaf32 leaf33) leaf34) leaf35)))) (join_intervals (join_intervals (join_intervals leaf36 leaf37) leaf38) (join_intervals leaf39 leaf40)))))))) (join_intervals (join_intervals leaf41 (join_intervals leaf42 (join_intervals (join_intervals leaf43 leaf44) (join_intervals (join_intervals leaf45 (join_intervals leaf46 (join_intervals leaf47 (join_intervals leaf48 (join_intervals leaf49 leaf50))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf51 leaf52) leaf53) leaf54) leaf55) (join_intervals leaf56 leaf57)))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals leaf58 leaf59) leaf60) (join_intervals leaf61 leaf62)) (join_intervals (join_intervals leaf63 leaf64) (join_intervals (join_intervals (join_intervals leaf65 leaf66) (join_intervals leaf67 leaf68)) (join_intervals (join_intervals (join_intervals leaf69 leaf70) (join_intervals (join_intervals leaf71 (join_intervals leaf72 leaf73)) (join_intervals (join_intervals leaf74 leaf75) leaf76))) (join_intervals leaf77 leaf78))))) (join_intervals (join_intervals (join_intervals leaf79 (join_intervals leaf80 leaf81)) leaf82) (join_intervals leaf83 leaf84)))) x (abs_le.mp hx) hn

private theorem packet0_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.73205081) (-1.73205080))
    (hz : (pR 0).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    14.1346423 ≤ net x := by
  refine le_trans ?_ (interval_packet 0 (-1.732050805) 0.000000005 0
    ![0, (-1.3169578), (-1.3169577), (-1.3169577), (-1.3169578)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · log_certificate 0.92098653528
    · log_certificate 0.92098654104
    · log_certificate 0.92098654104
    · log_certificate 0.92098653528

private theorem packet0_1 {x : ℝ} (hx : x ∈ Set.Icc 1.73205080 1.73205081)
    (hz : (pR 0).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0576155 ≤ net x := by
  refine le_trans ?_ (interval_packet 0 1.732050805 0.000000005 0
    ![0, 1.3169579, 1.316958, 1.316958, 1.3169579]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · log_certificate 1.08579221078
    · log_certificate 1.08579221756
    · log_certificate 1.08579221756
    · log_certificate 1.08579221078

private theorem packet1_0 {x : ℝ} (hx : x ∈ Set.Icc (-2) (-2))
    (hz : (pR 1).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    0.000136 ≤ net x := by
  refine le_trans ?_ (interval_packet 1 (-2) 0 (-15.836145)
    ![0, 0, 0, 0, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1
    · exact (hk rfl).elim
    · log_certificate 1
    · log_certificate 1
    · log_certificate 1

private theorem packet2_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.80193774) (-1.80193773))
    (hz : (pR 2).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.2323165) ≤ net x := by
  refine le_trans ?_ (interval_packet 2 (-1.801937735) 0.000000005 (-15.836145)
    ![(-1.3984494), (-1.6191738), 0, (-3.0176229), (-1.987312)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.91630766901
    · log_certificate 0.90375374425
    · exact (hk rfl).elim
    · log_certificate 0.8281165022
    · log_certificate 0.88319700017

private theorem packet2_1 {x : ℝ} (hx : x ∈ Set.Icc (-0.44504187) (-0.44504186))
    (hz : (pR 2).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    4.1373 ≤ net x := by
  refine le_trans ?_ (interval_packet 2 (-0.445041865) 0.000000005 0
    ![1.0303113, 0.4414487, 0, 1.4717599, 1.8398982]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.06651300852
    · log_certificate 1.02797468757
    · exact (hk rfl).elim
    · log_certificate 1.09634836987
    · log_certificate 1.12186629967

private theorem packet2_2 {x : ℝ} (hx : x ∈ Set.Icc 1.24697960 1.24697961)
    (hz : (pR 2).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.008564 ≤ net x := by
  refine le_trans ?_ (interval_packet 2 1.246979605 0.000000005 0
    ![0.3681384, 1.1777253, 0, 1.5458636, 0.1474141]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.02327539084
    · log_certificate 1.07638459831
    · exact (hk rfl).elim
    · log_certificate 1.10143786364
    · log_certificate 1.00925595509

private theorem packet3_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.79128785) (-1.79128784))
    (hz : (pR 3).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.0855601) ≤ net x := by
  refine le_trans ?_ (interval_packet 3 (-1.791287845) 0.000000005 (-15.836145)
    ![(-1.5667991), (-1.5667992), (-3.1335977), 0, (-1.8008925)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.90671695597
    · log_certificate 0.9067169503
    · log_certificate 0.82213566383
    · exact (hk rfl).elim
    · log_certificate 0.89354750252

private theorem packet3_1 {x : ℝ} (hx : x ∈ Set.Icc 2.79128784 2.79128785)
    (hz : (pR 3).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0858314 ≤ net x := by
  refine le_trans ?_ (interval_packet 3 2.791287845 0.000000005 0
    ![1.5667993, 1.5667993, 3.1335985, 0, 2.8995051]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.10288001775
    · log_certificate 1.10288001775
    · log_certificate 1.21634432583
    · exact (hk rfl).elim
    · log_certificate 1.1986777433

private theorem packet4_0 {x : ℝ} (hx : x ∈ Set.Icc (-1.84291577) (-1.84291576))
    (hz : (pR 4).eval x = 0) (hoff : q x + (-15.836145) ≤ phi x) :
    (-0.1682981) ≤ net x := by
  refine le_trans ?_ (interval_packet 4 (-1.842915765) 0.000000005 (-15.836145)
    ![(-0.9254865), (-1.850973), (-1.7316294), (-1.4302282), 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.94379820059
    · log_certificate 0.89075504343
    · log_certificate 0.89742400392
    · log_certificate 0.9144895278
    · exact (hk rfl).elim

private theorem packet4_1 {x : ℝ} (hx : x ∈ Set.Icc (-1.51861040) (-1.51861039))
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    12.294821 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 (-1.518610395) 0.000000005 0
    ![(-0.3655391), (-0.7310783), (-0.1729101), 0.1614487, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 0.97741280441
    · log_certificate 0.95533578425
    · log_certificate 0.9892513033
    · log_certificate 1.01014162495
    · exact (hk rfl).elim

private theorem packet4_2 {x : ℝ} (hx : x ∈ Set.Icc 1.11174865 1.11174866)
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0301206 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 1.111748655 0.000000005 0
    ![0.5675925, 1.1351849, (-0.4887257), 1.5842768, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.03611125933
    · log_certificate 1.073526535
    · log_certificate 0.96991643929
    · log_certificate 1.10408540007
    · exact (hk rfl).elim

private theorem packet4_3 {x : ℝ} (hx : x ∈ Set.Icc 2.24977751 2.24977752)
    (hz : (pR 4).eval x = 0) (hoff : q x + 0 ≤ phi x) :
    0.0711005 ≤ net x := by
  refine le_trans ?_ (interval_packet 4 2.249777515 0.000000005 0
    ![0.7234334, 1.4468667, 2.3932656, 0.7831153, 0]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num)) hoff hz ?_ ?_ (by rfl))
  · cert_num
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | cert_num
  · intro k hk
    fin_cases k
    · log_certificate 1.04625234849
    · log_certificate 1.09464396989
    · log_certificate 1.16134532958
    · log_certificate 1.05016228172
    · exact (hk rfl).elim

private theorem packet_root (i : Fin 5) {x : ℝ} (h : x ∈ (pR i).roots) :
    (pR i).eval x = 0 :=
  (mem_roots (auxPoly_monic i).ne_zero).mp h

theorem packet_bounds (i : Fin 5) : 0 ≤ ((pR i).roots.map net).sum := by
  fin_cases i
  · change 0 ≤ ((pR 0).roots.map net).sum
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    have hlow : (1.73205080 : ℝ) ≤ Real.sqrt 3 := by nlinarith
    have hup : Real.sqrt 3 ≤ (1.73205081 : ℝ) := by nlinarith
    rw [roots_0]
    have ha := packet0_0 (x := -Real.sqrt 3) ⟨by linarith, by linarith⟩
      (packet_root 0 (by rw [roots_0]; simp))
      (by simpa using phi_lower_right (x := -Real.sqrt 3) le_rfl)
    have hb := packet0_1 ⟨hlow, hup⟩
      (packet_root 0 (by rw [roots_0]; simp))
      (by simpa using phi_lower_right (x := Real.sqrt 3) (by linarith))
    simp
    linarith
  · change 0 ≤ ((pR 1).roots.map net).sum
    rw [roots_1]
    have h := packet1_0 (x := -2) ⟨le_rfl, le_rfl⟩
      (packet_root 1 (by rw [roots_1]; simp))
      (by simpa [tailPenalty] using phi_lower_left (-2))
    simp
    linarith
  · change 0 ≤ ((pR 2).roots.map net).sum
    obtain ⟨x0, x1, x2, h0, h1, h2, he⟩ := roots_2
    rw [he]
    have hb0 := packet2_0 h0 (packet_root 2 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet2_1 h1 (packet_root 2 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    have hb2 := packet2_2 h2 (packet_root 2 (x := x2) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x2) (split_bound.le.trans (by linarith [h2.1])))
    simp
    linarith
  · change 0 ≤ ((pR 3).roots.map net).sum
    obtain ⟨x0, x1, h0, h1, he⟩ := roots_3
    rw [he]
    have hb0 := packet3_0 h0 (packet_root 3 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet3_1 h1 (packet_root 3 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    simp
    linarith
  · change 0 ≤ ((pR 4).roots.map net).sum
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, he⟩ := roots_4
    rw [he]
    have hb0 := packet4_0 h0 (packet_root 4 (x := x0) (by rw [he]; simp))
      (by simpa [tailPenalty] using phi_lower_left x0)
    have hb1 := packet4_1 h1 (packet_root 4 (x := x1) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x1) (split_bound.le.trans (by linarith [h1.1])))
    have hb2 := packet4_2 h2 (packet_root 4 (x := x2) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x2) (split_bound.le.trans (by linarith [h2.1])))
    have hb3 := packet4_3 h3 (packet_root 4 (x := x3) (by rw [he]; simp))
      (by simpa using phi_lower_right (x := x3) (split_bound.le.trans (by linarith [h3.1])))
    simp
    linarith

end MoharD4
