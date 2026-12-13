import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x145LLLLRRL_ok : x145.left.left.left.left.right.right.left.ok sub120Knots samples sector145.left 12288 2048 = true := by decide +kernel
theorem x129LRLR_ok : x129.left.right.left.right.ok sub120Knots samples sector129.left 81920 16384 = true := by decide +kernel
theorem y129LLLLRLR_ok : y129.left.left.left.left.right.left.right.ok sub120Knots samples sector129.right 10240 2048 = true := by decide +kernel
theorem y145LLLLRLL_ok : y145.left.left.left.left.right.left.left.ok sub120Knots samples sector145.right 8192 2048 = true := by decide +kernel
theorem y161LLLRR_ok : y161.left.left.left.right.right.ok sub120Knots samples sector161.right 24576 8192 = true := by decide +kernel
theorem y129LLLRR_ok : y129.left.left.left.right.right.ok sub120Knots samples sector129.right 24576 8192 = true := by decide +kernel
theorem y145LLRRR_ok : y145.left.left.right.right.right.ok sub120Knots samples sector145.right 57344 8192 = true := by decide +kernel
theorem y65LLLL_ok : y65.left.left.left.left.ok sub120Knots samples sector65.right 0 16384 = true := by decide +kernel
theorem x113LRLRL_ok : x113.left.right.left.right.left.ok sub120Knots samples sector113.left 81920 8192 = true := by decide +kernel
theorem x145LRLR_ok : x145.left.right.left.right.ok sub120Knots samples sector145.left 81920 16384 = true := by decide +kernel
theorem x97LRLRR_ok : x97.left.right.left.right.right.ok sub120Knots samples sector97.left 90112 8192 = true := by decide +kernel
theorem x97LLRRR_ok : x97.left.left.right.right.right.ok sub120Knots samples sector97.left 57344 8192 = true := by decide +kernel
theorem y33_ok : y33.ok sub120Knots samples sector33.right 0 262144 = true := by decide +kernel
theorem x161LLRRLR_ok : x161.left.left.right.right.left.right.ok sub120Knots samples sector161.left 53248 4096 = true := by decide +kernel
theorem sector81_ok : sector81.ok ends = true := by decide +kernel
theorem sector17_ok : sector17.ok ends = true := by decide +kernel
theorem x81LRLRL_ok : x81.left.right.left.right.left.ok sub120Knots samples sector81.left 81920 8192 = true := by decide +kernel
theorem x49LRLR_ok : x49.left.right.left.right.ok sub120Knots samples sector49.left 81920 16384 = true := by decide +kernel
theorem x113LLLL_ok : x113.left.left.left.left.ok sub120Knots samples sector113.left 0 16384 = true := by decide +kernel
theorem tiles129AAABBA_ok : tiles129AAABBA.ok sector129 16384 8192 4096 x129.left.left.left.right.left.left y129.left.left.left.left.right.left = true := by decide +kernel
theorem tiles161AAAACC_ok : tiles161AAAACC.ok sector161 12288 12288 4096 x161.left.left.left.left.right.right y161.left.left.left.left.right.right = true := by decide +kernel
theorem tiles65AAB_ok : tiles65AAB.ok sector65 32768 0 32768 x65.left.left.right y65.left.left.left = true := by decide +kernel
theorem tiles65ABC_ok : tiles65ABC.ok sector65 98304 0 32768 x65.left.right.right y65.left.left.left = true := by decide +kernel
theorem tiles145AACA_ok : tiles145AACA.ok sector145 32768 32768 16384 x145.left.left.right.left y145.left.left.right.left = true := by decide +kernel
theorem tiles129AAC_ok : tiles129AAC.ok sector129 32768 32768 32768 x129.left.left.right y129.left.left.right = true := by decide +kernel
theorem tiles81ABD_ok : tiles81ABD.ok sector81 98304 32768 32768 x81.left.right.right y81.left.left.right = true := by decide +kernel
theorem tiles161AACCB_ok : tiles161AACCB.ok sector161 57344 49152 8192 x161.left.left.right.right.right y161.left.left.right.right.left = true := by decide +kernel
theorem y161LLRLR_head : rootCheck sector161.right 40960 8192 y161.left.left.right.left.right = true := by decide +kernel
theorem y161LLLLLLL_head : rootCheck sector161.right 0 2048 y161.left.left.left.left.left.left.left = true := by decide +kernel
theorem y145LLLRL_head : rootCheck sector145.right 16384 8192 y145.left.left.left.right.left = true := by decide +kernel
theorem y129LLL_head : rootCheck sector129.right 0 32768 y129.left.left.left = true := by decide +kernel
theorem x161LLR_head : rootCheck sector161.left 32768 32768 x161.left.left.right = true := by decide +kernel
theorem x161LLLLRR_head : rootCheck sector161.left 12288 4096 x161.left.left.left.left.right.right = true := by decide +kernel
theorem y113_head : rootCheck sector113.right 0 262144 y113 = true := by decide +kernel
theorem y113LLRL_head : rootCheck sector113.right 32768 16384 y113.left.left.right.left = true := by decide +kernel
theorem x145LRLL_head : rootCheck sector145.left 65536 16384 x145.left.right.left.left = true := by decide +kernel
theorem x145LLLLR_head : rootCheck sector145.left 8192 8192 x145.left.left.left.left.right = true := by decide +kernel
theorem x129LR_head : rootCheck sector129.left 65536 65536 x129.left.right = true := by decide +kernel
theorem x129LLLRLL_head : rootCheck sector129.left 16384 4096 x129.left.left.left.right.left.left = true := by decide +kernel
theorem y65_head : rootCheck sector65.right 0 262144 y65 = true := by decide +kernel
theorem y65LLL_head : rootCheck sector65.right 0 32768 y65.left.left.left = true := by decide +kernel
theorem x113LLRL_head : rootCheck sector113.left 32768 16384 x113.left.left.right.left = true := by decide +kernel
theorem tiles17B_ok : tiles17B.ok sector17 131072 0 131072 x17.right y17.left = true := by decide +kernel
theorem x97LLRL_head : rootCheck sector97.left 32768 16384 x97.left.left.right.left = true := by decide +kernel
theorem y49L_head : rootCheck sector49.right 0 131072 y49.left = true := by decide +kernel
theorem tiles113ABA_ok : tiles113ABA.ok sector113 65536 0 32768 x113.left.right.left y113.left.left.left = true := by decide +kernel
theorem x65LR_head : rootCheck sector65.left 65536 65536 x65.left.right = true := by decide +kernel
theorem x65LLR_head : rootCheck sector65.left 32768 32768 x65.left.left.right = true := by decide +kernel
theorem tiles129ABD_ok : tiles129ABD.ok sector129 98304 32768 32768 x129.left.right.right y129.left.left.right = true := by decide +kernel
theorem tiles65AAA_ok : tiles65AAA.ok sector65 0 0 32768 x65.left.left.left y65.left.left.left = true := by decide +kernel
theorem tiles161B_ok : tiles161B.ok sector161 131072 0 131072 x161.right y161.left = true := by decide +kernel
theorem tiles97ABAA_ok : tiles97ABAA.ok sector97 65536 0 16384 x97.left.right.left.left y97.left.left.left.left = true := by decide +kernel
theorem tiles81ABCBA_ok : tiles81ABCBA.ok sector81 98304 16384 8192 x81.left.right.right.left.left y81.left.left.left.right.left = true := by decide +kernel
theorem tiles65ABB_ok : tiles65ABB.ok sector65 65536 32768 32768 x65.left.right.left y65.left.left.right = true := by decide +kernel
theorem tiles145ABC_ok : tiles145ABC.ok sector145 98304 0 32768 x145.left.right.right y145.left.left.left = true := by decide +kernel
theorem tiles145AAACC_ok : tiles145AAACC.ok sector145 24576 24576 8192 x145.left.left.left.right.right y145.left.left.left.right.right = true := by decide +kernel
theorem tiles129AABA_ok : tiles129AABA.ok sector129 32768 0 16384 x129.left.left.right.left y129.left.left.left.left = true := by decide +kernel
theorem tiles113ABBAD_ok : tiles113ABBAD.ok sector113 73728 40960 8192 x113.left.right.left.left.right y113.left.left.right.left.right = true := by decide +kernel
theorem tiles113AAABBB_ok : tiles113AAABBB.ok sector113 16384 12288 4096 x113.left.left.left.right.left.left y113.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
