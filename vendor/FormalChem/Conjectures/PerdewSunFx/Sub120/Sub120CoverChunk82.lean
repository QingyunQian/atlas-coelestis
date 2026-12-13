import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x144LLLLRRL_ok : x144.left.left.left.left.right.right.left.ok sub120Knots samples sector144.left 12288 2048 = true := by decide +kernel
theorem y96LLR_ok : y96.left.left.right.ok sub120Knots samples sector96.right 32768 32768 = true := by decide +kernel
theorem y80LLLL_ok : y80.left.left.left.left.ok sub120Knots samples sector80.right 0 16384 = true := by decide +kernel
theorem y128LLRLL_ok : y128.left.left.right.left.left.ok sub120Knots samples sector128.right 32768 8192 = true := by decide +kernel
theorem x112LLLRR_ok : x112.left.left.left.right.right.ok sub120Knots samples sector112.left 24576 8192 = true := by decide +kernel
theorem x160LLRRR_ok : x160.left.left.right.right.right.ok sub120Knots samples sector160.left 57344 8192 = true := by decide +kernel
theorem y80LLLRR_ok : y80.left.left.left.right.right.ok sub120Knots samples sector80.right 24576 8192 = true := by decide +kernel
theorem x160LRLLLR_ok : x160.left.right.left.left.left.right.ok sub120Knots samples sector160.left 69632 4096 = true := by decide +kernel
theorem x80LLL_ok : x80.left.left.left.ok sub120Knots samples sector80.left 0 32768 = true := by decide +kernel
theorem x96LRLRL_ok : x96.left.right.left.right.left.ok sub120Knots samples sector96.left 81920 8192 = true := by decide +kernel
theorem x96LRLRR_ok : x96.left.right.left.right.right.ok sub120Knots samples sector96.left 90112 8192 = true := by decide +kernel
theorem y144LLLLRLRR_ok : y144.left.left.left.left.right.left.right.right.ok sub120Knots samples sector144.right 11264 1024 = true := by decide +kernel
theorem x160LLLLLLLR_ok : x160.left.left.left.left.left.left.left.right.ok sub120Knots samples sector160.left 1024 1024 = true := by decide +kernel
theorem sector128_ok : sector128.ok ends = true := by decide +kernel
theorem y112LLLLL_ok : y112.left.left.left.left.left.ok sub120Knots samples sector112.right 0 8192 = true := by decide +kernel
theorem x96LRRLR_ok : x96.left.right.right.left.right.ok sub120Knots samples sector96.left 106496 8192 = true := by decide +kernel
theorem x96LRRR_ok : x96.left.right.right.right.ok sub120Knots samples sector96.left 114688 16384 = true := by decide +kernel
theorem x16L_ok : x16.left.ok sub120Knots samples sector16.left 0 131072 = true := by decide +kernel
theorem x112LRRR_ok : x112.left.right.right.right.ok sub120Knots samples sector112.left 114688 16384 = true := by decide +kernel
theorem tiles96AAABD_ok : tiles96AAABD.ok sector96 24576 8192 8192 x96.left.left.left.right.right y96.left.left.left.left.right = true := by decide +kernel
theorem tiles128AABBD_ok : tiles128AABBD.ok sector128 40960 24576 8192 x128.left.left.right.left.right y128.left.left.left.right.right = true := by decide +kernel
theorem tiles96AABD_ok : tiles96AABD.ok sector96 49152 16384 16384 x96.left.left.right.right y96.left.left.left.right = true := by decide +kernel
theorem tiles144ABBBC_ok : tiles144ABBBC.ok sector144 73728 49152 8192 x144.left.right.left.left.right y144.left.left.right.right.left = true := by decide +kernel
theorem tiles96ABB_ok : tiles96ABB.ok sector96 65536 32768 32768 x96.left.right.left y96.left.left.right = true := by decide +kernel
theorem tiles16A_ok : tiles16A.ok sector16 0 0 131072 x16.left y16.left = true := by decide +kernel
theorem y160LLL_head : rootCheck sector160.right 0 32768 y160.left.left.left = true := by decide +kernel
theorem y160LLLLLL_head : rootCheck sector160.right 0 4096 y160.left.left.left.left.left.left = true := by decide +kernel
theorem y144LLLLR_head : rootCheck sector144.right 8192 8192 y144.left.left.left.left.right = true := by decide +kernel
theorem y128LLLL_head : rootCheck sector128.right 0 16384 y128.left.left.left.left = true := by decide +kernel
theorem x160LLR_head : rootCheck sector160.left 32768 32768 x160.left.left.right = true := by decide +kernel
theorem x160LLLLRRL_head : rootCheck sector160.left 12288 2048 x160.left.left.left.left.right.right.left = true := by decide +kernel
theorem y112LLL_head : rootCheck sector112.right 0 32768 y112.left.left.left = true := by decide +kernel
theorem x144LRLL_head : rootCheck sector144.left 65536 16384 x144.left.right.left.left = true := by decide +kernel
theorem x144LLLLR_head : rootCheck sector144.left 8192 8192 x144.left.left.left.left.right = true := by decide +kernel
theorem tiles128AABD_ok : tiles128AABD.ok sector128 49152 16384 16384 x128.left.left.right.right y128.left.left.left.right = true := by decide +kernel
theorem x128LLR_head : rootCheck sector128.left 32768 32768 x128.left.left.right = true := by decide +kernel
theorem tiles160AACAC_ok : tiles160AACAC.ok sector160 40960 40960 8192 x160.left.left.right.left.right y160.left.left.right.left.right = true := by decide +kernel
theorem x112LRLR_head : rootCheck sector112.left 81920 16384 x112.left.right.left.right = true := by decide +kernel
theorem x112LLL_head : rootCheck sector112.left 0 32768 x112.left.left.left = true := by decide +kernel
theorem x96L_head : rootCheck sector96.left 0 131072 x96.left = true := by decide +kernel
theorem x96LRLL_head : rootCheck sector96.left 65536 16384 x96.left.right.left.left = true := by decide +kernel
theorem tiles64ABAA_ok : tiles64ABAA.ok sector64 65536 0 16384 x64.left.right.left.left y64.left.left.left.left = true := by decide +kernel
theorem x80LRL_head : rootCheck sector80.left 65536 32768 x80.left.right.left = true := by decide +kernel
theorem x64_head : rootCheck sector64.left 0 262144 x64 = true := by decide +kernel
theorem tiles96ABDC_ok : tiles96ABDC.ok sector96 114688 32768 16384 x96.left.right.right.right y96.left.left.right.left = true := by decide +kernel
theorem tiles0_ok : tiles0.ok sector0 0 0 262144 x0 y0 = true := by decide +kernel
theorem x0_ok : x0.ok sub120Knots samples sector0.left 0 262144 = true := by decide +kernel
theorem tiles144AAAACBDB_ok : tiles144AAAACBDB.ok sector144 14336 11264 1024 x144.left.left.left.left.right.right.right.left y144.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles80ABCC_ok : tiles80ABCC.ok sector80 114688 0 16384 x80.left.right.right.right y80.left.left.left.left = true := by decide +kernel
theorem tiles64ABD_ok : tiles64ABD.ok sector64 98304 32768 32768 x64.left.right.right y64.left.left.right = true := by decide +kernel
theorem tiles16C_ok : tiles16C.ok sector16 131072 131072 131072 x16.right y16.right = true := by decide +kernel
theorem tiles144AABBC_ok : tiles144AABBC.ok sector144 40960 16384 8192 x144.left.left.right.left.right y144.left.left.left.right.left = true := by decide +kernel
theorem tiles128AABBB_ok : tiles128AABBB.ok sector128 32768 24576 8192 x128.left.left.right.left.left y128.left.left.left.right.right = true := by decide +kernel
theorem tiles112ABBAD_ok : tiles112ABBAD.ok sector112 73728 40960 8192 x112.left.right.left.left.right y112.left.left.right.left.right = true := by decide +kernel
theorem y96R_ok : y96.right.ok sub120Knots samples sector96.right 131072 131072 = true := by decide +kernel
theorem y128R_ok : y128.right.ok sub120Knots samples sector128.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
