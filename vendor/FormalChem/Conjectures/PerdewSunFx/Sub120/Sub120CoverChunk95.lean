import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y128LLRLR_ok : y128.left.left.right.left.right.ok sub120Knots samples sector128.right 40960 8192 = true := by decide +kernel
theorem y144LLRLL_ok : y144.left.left.right.left.left.ok sub120Knots samples sector144.right 32768 8192 = true := by decide +kernel
theorem x128LRLR_ok : x128.left.right.left.right.ok sub120Knots samples sector128.left 81920 16384 = true := by decide +kernel
theorem y160LLLLRLL_ok : y160.left.left.left.left.right.left.left.ok sub120Knots samples sector160.right 8192 2048 = true := by decide +kernel
theorem y160LLRRL_ok : y160.left.left.right.right.left.ok sub120Knots samples sector160.right 49152 8192 = true := by decide +kernel
theorem y144LR_ok : y144.left.right.ok sub120Knots samples sector144.right 65536 65536 = true := by decide +kernel
theorem x160LLRLLR_ok : x160.left.left.right.left.left.right.ok sub120Knots samples sector160.left 36864 4096 = true := by decide +kernel
theorem x128LLLRR_ok : x128.left.left.left.right.right.ok sub120Knots samples sector128.left 24576 8192 = true := by decide +kernel
theorem x112LLRRL_ok : x112.left.left.right.right.left.ok sub120Knots samples sector112.left 49152 8192 = true := by decide +kernel
theorem y96LLLRL_ok : y96.left.left.left.right.left.ok sub120Knots samples sector96.right 16384 8192 = true := by decide +kernel
theorem x96LRLLR_ok : x96.left.right.left.left.right.ok sub120Knots samples sector96.left 73728 8192 = true := by decide +kernel
theorem x128LRR_ok : x128.left.right.right.ok sub120Knots samples sector128.left 98304 32768 = true := by decide +kernel
theorem x96LLLRRR_ok : x96.left.left.left.right.right.right.ok sub120Knots samples sector96.left 28672 4096 = true := by decide +kernel
theorem sector144_ok : sector144.ok ends = true := by decide +kernel
theorem y112LLRR_ok : y112.left.left.right.right.ok sub120Knots samples sector112.right 49152 16384 = true := by decide +kernel
theorem x144R_ok : x144.right.ok sub120Knots samples sector144.left 131072 131072 = true := by decide +kernel
theorem x48LRRR_ok : x48.left.right.right.right.ok sub120Knots samples sector48.left 114688 16384 = true := by decide +kernel
theorem tiles128AAABBA_ok : tiles128AAABBA.ok sector128 16384 8192 4096 x128.left.left.left.right.left.left y128.left.left.left.left.right.left = true := by decide +kernel
theorem x16R_ok : x16.right.ok sub120Knots samples sector16.left 131072 131072 = true := by decide +kernel
theorem x32LL_ok : x32.left.left.ok sub120Knots samples sector32.left 0 65536 = true := by decide +kernel
theorem tiles48ABC_ok : tiles48ABC.ok sector48 98304 0 32768 x48.left.right.right y48.left.left.left = true := by decide +kernel
theorem tiles144AAAACBDD_ok : tiles144AAAACBDD.ok sector144 15360 11264 1024 x144.left.left.left.left.right.right.right.right y144.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles160AACB_ok : tiles160AACB.ok sector160 49152 32768 16384 x160.left.left.right.right y160.left.left.right.left = true := by decide +kernel
theorem tiles112AABDD_ok : tiles112AABDD.ok sector112 57344 24576 8192 x112.left.left.right.right.right y112.left.left.left.right.right = true := by decide +kernel
theorem tiles144AABBD_ok : tiles144AABBD.ok sector144 40960 24576 8192 x144.left.left.right.left.right y144.left.left.left.right.right = true := by decide +kernel
theorem y160_head : rootCheck sector160.right 0 262144 y160 = true := by decide +kernel
theorem y160LLLRR_head : rootCheck sector160.right 24576 8192 y160.left.left.left.right.right = true := by decide +kernel
theorem y144L_head : rootCheck sector144.right 0 131072 y144.left = true := by decide +kernel
theorem tiles64B_ok : tiles64B.ok sector64 131072 0 131072 x64.right y64.left = true := by decide +kernel
theorem x160LLRR_head : rootCheck sector160.left 49152 16384 x160.left.left.right.right = true := by decide +kernel
theorem x160LLLLRL_head : rootCheck sector160.left 8192 4096 x160.left.left.left.left.right.left = true := by decide +kernel
theorem y112LLLR_head : rootCheck sector112.right 16384 16384 y112.left.left.left.right = true := by decide +kernel
theorem x144LRLLL_head : rootCheck sector144.left 65536 8192 x144.left.right.left.left.left = true := by decide +kernel
theorem x144LLLLRR_head : rootCheck sector144.left 12288 4096 x144.left.left.left.left.right.right = true := by decide +kernel
theorem y96_head : rootCheck sector96.right 0 262144 y96 = true := by decide +kernel
theorem y96LLLL_head : rootCheck sector96.right 0 16384 y96.left.left.left.left = true := by decide +kernel
theorem y80_head : rootCheck sector80.right 0 262144 y80 = true := by decide +kernel
theorem y80LLL_head : rootCheck sector80.right 0 32768 y80.left.left.left = true := by decide +kernel
theorem x112LLLR_head : rootCheck sector112.left 16384 16384 x112.left.left.left.right = true := by decide +kernel
theorem x96LR_head : rootCheck sector96.left 65536 65536 x96.left.right = true := by decide +kernel
theorem x96LL_head : rootCheck sector96.left 0 65536 x96.left.left = true := by decide +kernel
theorem tiles112B_ok : tiles112B.ok sector112 131072 0 131072 x112.right y112.left = true := by decide +kernel
theorem x80LRLR_head : rootCheck sector80.left 81920 16384 x80.left.right.left.right = true := by decide +kernel
theorem x64L_head : rootCheck sector64.left 0 131072 x64.left = true := by decide +kernel
theorem tiles80AABC_ok : tiles80AABC.ok sector80 49152 0 16384 x80.left.left.right.right y80.left.left.left.left = true := by decide +kernel
theorem tiles128AC_ok : tiles128AC.ok sector128 65536 65536 65536 x128.left.right y128.left.right = true := by decide +kernel
theorem y0_ok : y0.ok sub120Knots samples sector0.right 0 262144 = true := by decide +kernel
theorem tiles128ABBC_ok : tiles128ABBC.ok sector128 81920 32768 16384 x128.left.right.left.right y128.left.left.right.left = true := by decide +kernel
theorem tiles80ABCBC_ok : tiles80ABCBC.ok sector80 106496 16384 8192 x80.left.right.right.left.right y80.left.left.left.right.left = true := by decide +kernel
theorem tiles64ABB_ok : tiles64ABB.ok sector64 65536 32768 32768 x64.left.right.left y64.left.left.right = true := by decide +kernel
theorem tiles144ABD_ok : tiles144ABD.ok sector144 98304 32768 32768 x144.left.right.right y144.left.left.right = true := by decide +kernel
theorem tiles144AABA_ok : tiles144AABA.ok sector144 32768 0 16384 x144.left.left.right.left y144.left.left.left.left = true := by decide +kernel
theorem tiles128AABA_ok : tiles128AABA.ok sector128 32768 0 16384 x128.left.left.right.left y128.left.left.left.left = true := by decide +kernel
theorem tiles112ABBAB_ok : tiles112ABBAB.ok sector112 65536 40960 8192 x112.left.right.left.left.left y112.left.left.right.left.right = true := by decide +kernel
theorem y80R_ok : y80.right.ok sub120Knots samples sector80.right 131072 131072 = true := by decide +kernel
theorem y112R_ok : y112.right.ok sub120Knots samples sector112.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
