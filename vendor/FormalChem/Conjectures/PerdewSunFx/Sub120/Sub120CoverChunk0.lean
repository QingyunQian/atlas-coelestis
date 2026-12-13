import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y160LLRRR_ok : y160.left.left.right.right.right.ok sub120Knots samples sector160.right 57344 8192 = true := by decide +kernel
theorem x144LLLRR_ok : x144.left.left.left.right.right.ok sub120Knots samples sector144.left 24576 8192 = true := by decide +kernel
theorem x160LLRLR_ok : x160.left.left.right.left.right.ok sub120Knots samples sector160.left 40960 8192 = true := by decide +kernel
theorem x144LRLLLR_ok : x144.left.right.left.left.left.right.ok sub120Knots samples sector144.left 69632 4096 = true := by decide +kernel
theorem x144LLLLL_ok : x144.left.left.left.left.left.ok sub120Knots samples sector144.left 0 8192 = true := by decide +kernel
theorem x144LRLLR_ok : x144.left.right.left.left.right.ok sub120Knots samples sector144.left 73728 8192 = true := by decide +kernel
theorem y112LLRLR_ok : y112.left.left.right.left.right.ok sub120Knots samples sector112.right 40960 8192 = true := by decide +kernel
theorem x160LLLRRR_ok : x160.left.left.left.right.right.right.ok sub120Knots samples sector160.left 28672 4096 = true := by decide +kernel
theorem x112LRLRL_ok : x112.left.right.left.right.left.ok sub120Knots samples sector112.left 81920 8192 = true := by decide +kernel
theorem y144LLLLRR_ok : y144.left.left.left.left.right.right.ok sub120Knots samples sector144.right 12288 4096 = true := by decide +kernel
theorem x80R_ok : x80.right.ok sub120Knots samples sector80.left 131072 131072 = true := by decide +kernel
theorem x80LRRLR_ok : x80.left.right.right.left.right.ok sub120Knots samples sector80.left 106496 8192 = true := by decide +kernel
theorem x80LRRLL_ok : x80.left.right.right.left.left.ok sub120Knots samples sector80.left 98304 8192 = true := by decide +kernel
theorem x128R_ok : x128.right.ok sub120Knots samples sector128.left 131072 131072 = true := by decide +kernel
theorem sector112_ok : sector112.ok ends = true := by decide +kernel
theorem y160LLLLLR_ok : y160.left.left.left.left.left.right.ok sub120Knots samples sector160.right 4096 4096 = true := by decide +kernel
theorem x96LLLRL_ok : x96.left.left.left.right.left.ok sub120Knots samples sector96.left 16384 8192 = true := by decide +kernel
theorem y16_ok : y16.ok sub120Knots samples sector16.right 0 262144 = true := by decide +kernel
theorem x160R_ok : x160.right.ok sub120Knots samples sector160.left 131072 131072 = true := by decide +kernel
theorem y64LLR_ok : y64.left.left.right.ok sub120Knots samples sector64.right 32768 32768 = true := by decide +kernel
theorem tiles128AAAC_ok : tiles128AAAC.ok sector128 16384 16384 16384 x128.left.left.left.right y128.left.left.left.right = true := by decide +kernel
theorem tiles160AAACC_ok : tiles160AAACC.ok sector160 24576 24576 8192 x160.left.left.left.right.right y160.left.left.left.right.right = true := by decide +kernel
theorem tiles48ABA_ok : tiles48ABA.ok sector48 65536 0 32768 x48.left.right.left y48.left.left.left = true := by decide +kernel
theorem tiles128AAABBD_ok : tiles128AAABBD.ok sector128 20480 12288 4096 x128.left.left.left.right.left.right y128.left.left.left.left.right.right = true := by decide +kernel
theorem tiles128AAABD_ok : tiles128AAABD.ok sector128 24576 8192 8192 x128.left.left.left.right.right y128.left.left.left.left.right = true := by decide +kernel
theorem y160LLR_head : rootCheck sector160.right 32768 32768 y160.left.left.right = true := by decide +kernel
theorem y160LLLLR_head : rootCheck sector160.right 8192 8192 y160.left.left.left.left.right = true := by decide +kernel
theorem y144LLRR_head : rootCheck sector144.right 49152 16384 y144.left.left.right.right = true := by decide +kernel
theorem y128LL_head : rootCheck sector128.right 0 65536 y128.left.left = true := by decide +kernel
theorem x160LR_head : rootCheck sector160.left 65536 65536 x160.left.right = true := by decide +kernel
theorem x160LLLRR_head : rootCheck sector160.left 24576 8192 x160.left.left.left.right.right = true := by decide +kernel
theorem y112_head : rootCheck sector112.right 0 262144 y112 = true := by decide +kernel
theorem y112LLLLRL_head : rootCheck sector112.right 8192 4096 y112.left.left.left.left.right.left = true := by decide +kernel
theorem x144LLRLR_head : rootCheck sector144.left 40960 8192 x144.left.left.right.left.right = true := by decide +kernel
theorem tiles80B_ok : tiles80B.ok sector80 131072 0 131072 x80.right y80.left = true := by decide +kernel
theorem x128LR_head : rootCheck sector128.left 65536 65536 x128.left.right = true := by decide +kernel
theorem x128LLL_head : rootCheck sector128.left 0 32768 x128.left.left.left = true := by decide +kernel
theorem x112_head : rootCheck sector112.left 0 262144 x112 = true := by decide +kernel
theorem x112LRLL_head : rootCheck sector112.left 65536 16384 x112.left.right.left.left = true := by decide +kernel
theorem y64LL_head : rootCheck sector64.right 0 65536 y64.left.left = true := by decide +kernel
theorem x96LLLRR_head : rootCheck sector96.left 24576 8192 x96.left.left.left.right.right = true := by decide +kernel
theorem tiles144ABBBAA_ok : tiles144ABBBAA.ok sector144 65536 49152 4096 x144.left.right.left.left.left.left y144.left.left.right.right.left.left = true := by decide +kernel
theorem x80LLRL_head : rootCheck sector80.left 32768 16384 x80.left.left.right.left = true := by decide +kernel
theorem x64LRL_head : rootCheck sector64.left 65536 32768 x64.left.right.left = true := by decide +kernel
theorem tiles144AAAAB_ok : tiles144AAAAB.ok sector144 8192 0 8192 x144.left.left.left.left.right y144.left.left.left.left.left = true := by decide +kernel
theorem tiles144AACBB_ok : tiles144AACBB.ok sector144 49152 40960 8192 x144.left.left.right.right.left y144.left.left.right.left.right = true := by decide +kernel
theorem x32LR_head : rootCheck sector32.left 65536 65536 x32.left.right = true := by decide +kernel
theorem tiles96ABC_ok : tiles96ABC.ok sector96 98304 0 32768 x96.left.right.right y96.left.left.left = true := by decide +kernel
theorem tiles96AABC_ok : tiles96AABC.ok sector96 49152 0 16384 x96.left.left.right.right y96.left.left.left.left = true := by decide +kernel
theorem tiles80ABAA_ok : tiles80ABAA.ok sector80 65536 0 16384 x80.left.right.left.left y80.left.left.left.left = true := by decide +kernel
theorem tiles48ABB_ok : tiles48ABB.ok sector48 65536 32768 32768 x48.left.right.left y48.left.left.right = true := by decide +kernel
theorem tiles144ABA_ok : tiles144ABA.ok sector144 65536 0 32768 x144.left.right.left y144.left.left.left = true := by decide +kernel
theorem tiles128ABC_ok : tiles128ABC.ok sector128 98304 0 32768 x128.left.right.right y128.left.left.left = true := by decide +kernel
theorem tiles112AC_ok : tiles112AC.ok sector112 65536 65536 65536 x112.left.right y112.left.right = true := by decide +kernel
theorem tiles112AABBB_ok : tiles112AABBB.ok sector112 32768 24576 8192 x112.left.left.right.left.left y112.left.left.left.right.right = true := by decide +kernel
theorem y48LR_ok : y48.left.right.ok sub120Knots samples sector48.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
