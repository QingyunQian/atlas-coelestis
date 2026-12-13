import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x160LLLLRRLL_ok : x160.left.left.left.left.right.right.left.left.ok sub120Knots samples sector160.left 12288 1024 = true := by decide +kernel
theorem y144LLLLRLL_ok : y144.left.left.left.left.right.left.left.ok sub120Knots samples sector144.right 8192 2048 = true := by decide +kernel
theorem y128LLLLRLR_ok : y128.left.left.left.left.right.left.right.ok sub120Knots samples sector128.right 10240 2048 = true := by decide +kernel
theorem x160LLLLLLLL_ok : x160.left.left.left.left.left.left.left.left.ok sub120Knots samples sector160.left 0 1024 = true := by decide +kernel
theorem y128LLLRR_ok : y128.left.left.left.right.right.ok sub120Knots samples sector128.right 24576 8192 = true := by decide +kernel
theorem y112LLLRL_ok : y112.left.left.left.right.left.ok sub120Knots samples sector112.right 16384 8192 = true := by decide +kernel
theorem y144LLRRR_ok : y144.left.left.right.right.right.ok sub120Knots samples sector144.right 57344 8192 = true := by decide +kernel
theorem x160LRLLLL_ok : x160.left.right.left.left.left.left.ok sub120Knots samples sector160.left 65536 4096 = true := by decide +kernel
theorem x112LRLRR_ok : x112.left.right.left.right.right.ok sub120Knots samples sector112.left 90112 8192 = true := by decide +kernel
theorem y80LLLRL_ok : y80.left.left.left.right.left.ok sub120Knots samples sector80.right 16384 8192 = true := by decide +kernel
theorem y48LLLL_ok : y48.left.left.left.left.ok sub120Knots samples sector48.right 0 16384 = true := by decide +kernel
theorem x48LL_ok : x48.left.left.ok sub120Knots samples sector48.left 0 65536 = true := by decide +kernel
theorem x80LLRR_ok : x80.left.left.right.right.ok sub120Knots samples sector80.left 49152 16384 = true := by decide +kernel
theorem sector96_ok : sector96.ok ends = true := by decide +kernel
theorem x64LRRR_ok : x64.left.right.right.right.ok sub120Knots samples sector64.left 114688 16384 = true := by decide +kernel
theorem x96LLRRL_ok : x96.left.left.right.right.left.ok sub120Knots samples sector96.left 49152 8192 = true := by decide +kernel
theorem x32LRR_ok : x32.left.right.right.ok sub120Knots samples sector32.left 98304 32768 = true := by decide +kernel
theorem x32R_ok : x32.right.ok sub120Knots samples sector32.left 131072 131072 = true := by decide +kernel
theorem y160R_ok : y160.right.ok sub120Knots samples sector160.right 131072 131072 = true := by decide +kernel
theorem tiles144ABBBAC_ok : tiles144ABBBAC.ok sector144 69632 49152 4096 x144.left.right.left.left.left.right y144.left.left.right.right.left.left = true := by decide +kernel
theorem tiles128ABBD_ok : tiles128ABBD.ok sector128 81920 49152 16384 x128.left.right.left.right y128.left.left.right.right = true := by decide +kernel
theorem tiles96ABDA_ok : tiles96ABDA.ok sector96 98304 32768 16384 x96.left.right.right.left y96.left.left.right.left = true := by decide +kernel
theorem tiles144AAAACBB_ok : tiles144AAAACBB.ok sector144 12288 10240 2048 x144.left.left.left.left.right.right.left y144.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles80ABCBD_ok : tiles80ABCBD.ok sector80 106496 24576 8192 x80.left.right.right.left.right y80.left.left.left.right.right = true := by decide +kernel
theorem tiles144ABBD_ok : tiles144ABBD.ok sector144 81920 49152 16384 x144.left.right.left.right y144.left.left.right.right = true := by decide +kernel
theorem y160LLLR_head : rootCheck sector160.right 16384 16384 y160.left.left.left.right = true := by decide +kernel
theorem y160LLLLLLL_head : rootCheck sector160.right 0 2048 y160.left.left.left.left.left.left.left = true := by decide +kernel
theorem y144LLLLRL_head : rootCheck sector144.right 8192 4096 y144.left.left.left.left.right.left = true := by decide +kernel
theorem y128LLLLR_head : rootCheck sector128.right 8192 8192 y128.left.left.left.left.right = true := by decide +kernel
theorem x160LLRL_head : rootCheck sector160.left 32768 16384 x160.left.left.right.left = true := by decide +kernel
theorem x160LLLLRLR_head : rootCheck sector160.left 10240 2048 x160.left.left.left.left.right.left.right = true := by decide +kernel
theorem y112LLLL_head : rootCheck sector112.right 0 16384 y112.left.left.left.left = true := by decide +kernel
theorem x144LL_head : rootCheck sector144.left 0 65536 x144.left.left = true := by decide +kernel
theorem x144LLLLRRR_head : rootCheck sector144.left 14336 2048 x144.left.left.left.left.right.right.right = true := by decide +kernel
theorem y96L_head : rootCheck sector96.right 0 131072 y96.left = true := by decide +kernel
theorem y96LLLLR_head : rootCheck sector96.right 8192 8192 y96.left.left.left.left.right = true := by decide +kernel
theorem y80L_head : rootCheck sector80.right 0 131072 y80.left = true := by decide +kernel
theorem y80LLLR_head : rootCheck sector80.right 16384 16384 y80.left.left.left.right = true := by decide +kernel
theorem x112LLLRL_head : rootCheck sector112.left 16384 8192 x112.left.left.left.right.left = true := by decide +kernel
theorem x96LRR_head : rootCheck sector96.left 98304 32768 x96.left.right.right = true := by decide +kernel
theorem x96LLR_head : rootCheck sector96.left 32768 32768 x96.left.left.right = true := by decide +kernel
theorem tiles112AABDA_ok : tiles112AABDA.ok sector112 49152 16384 8192 x112.left.left.right.right.left y112.left.left.left.right.left = true := by decide +kernel
theorem x80LL_head : rootCheck sector80.left 0 65536 x80.left.left = true := by decide +kernel
theorem x64LR_head : rootCheck sector64.left 65536 65536 x64.left.right = true := by decide +kernel
theorem tiles144B_ok : tiles144B.ok sector144 131072 0 131072 x144.right y144.left = true := by decide +kernel
theorem tiles96AAAA_ok : tiles96AAAA.ok sector96 0 0 16384 x96.left.left.left.left y96.left.left.left.left = true := by decide +kernel
theorem x32_head : rootCheck sector32.left 0 262144 x32 = true := by decide +kernel
theorem tiles96ABDD_ok : tiles96ABDD.ok sector96 114688 49152 16384 x96.left.right.right.right y96.left.left.right.right = true := by decide +kernel
theorem tiles96ABAA_ok : tiles96ABAA.ok sector96 65536 0 16384 x96.left.right.left.left y96.left.left.left.left = true := by decide +kernel
theorem tiles80ABCBA_ok : tiles80ABCBA.ok sector80 98304 16384 8192 x80.left.right.right.left.left y80.left.left.left.right.left = true := by decide +kernel
theorem tiles64ABAC_ok : tiles64ABAC.ok sector64 81920 0 16384 x64.left.right.left.right y64.left.left.left.left = true := by decide +kernel
theorem tiles144ABC_ok : tiles144ABC.ok sector144 98304 0 32768 x144.left.right.right y144.left.left.left = true := by decide +kernel
theorem tiles144AAACC_ok : tiles144AAACC.ok sector144 24576 24576 8192 x144.left.left.left.right.right y144.left.left.left.right.right = true := by decide +kernel
theorem tiles128AAABC_ok : tiles128AAABC.ok sector128 24576 0 8192 x128.left.left.left.right.right y128.left.left.left.left.left = true := by decide +kernel
theorem tiles112AAC_ok : tiles112AAC.ok sector112 32768 32768 32768 x112.left.left.right y112.left.left.right = true := by decide +kernel
theorem y80LR_ok : y80.left.right.ok sub120Knots samples sector80.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
