import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y160LLLLRLRL_ok : y160.left.left.left.left.right.left.right.left.ok sub120Knots samples sector160.right 10240 1024 = true := by decide +kernel
theorem x160LLRRL_ok : x160.left.left.right.right.left.ok sub120Knots samples sector160.left 49152 8192 = true := by decide +kernel
theorem y160LLLRRR_ok : y160.left.left.left.right.right.right.ok sub120Knots samples sector160.right 28672 4096 = true := by decide +kernel
theorem x160LLLRRL_ok : x160.left.left.left.right.right.left.ok sub120Knots samples sector160.left 24576 4096 = true := by decide +kernel
theorem x128LLLL_ok : x128.left.left.left.left.ok sub120Knots samples sector128.left 0 16384 = true := by decide +kernel
theorem x144LLRLRR_ok : x144.left.left.right.left.right.right.ok sub120Knots samples sector144.left 45056 4096 = true := by decide +kernel
theorem x144LLLRLL_ok : x144.left.left.left.right.left.left.ok sub120Knots samples sector144.left 16384 4096 = true := by decide +kernel
theorem x128LLRRL_ok : x128.left.left.right.right.left.ok sub120Knots samples sector128.left 49152 8192 = true := by decide +kernel
theorem y128LLLLL_ok : y128.left.left.left.left.left.ok sub120Knots samples sector128.right 0 8192 = true := by decide +kernel
theorem x96LRLLL_ok : x96.left.right.left.left.left.ok sub120Knots samples sector96.left 65536 8192 = true := by decide +kernel
theorem x96LLRRR_ok : x96.left.left.right.right.right.ok sub120Knots samples sector96.left 57344 8192 = true := by decide +kernel
theorem x160LLLLRLRL_ok : x160.left.left.left.left.right.left.right.left.ok sub120Knots samples sector160.left 10240 1024 = true := by decide +kernel
theorem x48R_ok : x48.right.ok sub120Knots samples sector48.left 131072 131072 = true := by decide +kernel
theorem sector64_ok : sector64.ok ends = true := by decide +kernel
theorem x64LRLR_ok : x64.left.right.left.right.ok sub120Knots samples sector64.left 81920 16384 = true := by decide +kernel
theorem tiles144AAAACBDA_ok : tiles144AAAACBDA.ok sector144 14336 10240 1024 x144.left.left.left.left.right.right.right.left y144.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem x80LLRLR_ok : x80.left.left.right.left.right.ok sub120Knots samples sector80.left 40960 8192 = true := by decide +kernel
theorem x112LLLL_ok : x112.left.left.left.left.ok sub120Knots samples sector112.left 0 16384 = true := by decide +kernel
theorem tiles160AAAAA_ok : tiles160AAAAA.ok sector160 0 0 8192 x160.left.left.left.left.left y160.left.left.left.left.left = true := by decide +kernel
theorem x96LLLL_ok : x96.left.left.left.left.ok sub120Knots samples sector96.left 0 16384 = true := by decide +kernel
theorem tiles128AAC_ok : tiles128AAC.ok sector128 32768 32768 32768 x128.left.left.right y128.left.left.right = true := by decide +kernel
theorem tiles160AACAA_ok : tiles160AACAA.ok sector160 32768 32768 8192 x160.left.left.right.left.left y160.left.left.right.left.left = true := by decide +kernel
theorem tiles112ABBAC_ok : tiles112ABBAC.ok sector112 73728 32768 8192 x112.left.right.left.left.right y112.left.left.right.left.left = true := by decide +kernel
theorem tiles80ABCBB_ok : tiles80ABCBB.ok sector80 98304 24576 8192 x80.left.right.right.left.left y80.left.left.left.right.right = true := by decide +kernel
theorem tiles80ABAB_ok : tiles80ABAB.ok sector80 65536 16384 16384 x80.left.right.left.left y80.left.left.left.right = true := by decide +kernel
theorem y160L_head : rootCheck sector160.right 0 131072 y160.left = true := by decide +kernel
theorem y160LLLRL_head : rootCheck sector160.right 16384 8192 y160.left.left.left.right.left = true := by decide +kernel
theorem y144LL_head : rootCheck sector144.right 0 65536 y144.left.left = true := by decide +kernel
theorem y128_head : rootCheck sector128.right 0 262144 y128 = true := by decide +kernel
theorem x160_head : rootCheck sector160.left 0 262144 x160 = true := by decide +kernel
theorem x160LLL_head : rootCheck sector160.left 0 32768 x160.left.left.left = true := by decide +kernel
theorem x160LLLLLL_head : rootCheck sector160.left 0 4096 x160.left.left.left.left.left.left = true := by decide +kernel
theorem x144LLR_head : rootCheck sector144.left 32768 32768 x144.left.left.right = true := by decide +kernel
theorem tiles96ABABB_ok : tiles96ABABB.ok sector96 65536 24576 8192 x96.left.right.left.left.left y96.left.left.left.right.right = true := by decide +kernel
theorem y96LL_head : rootCheck sector96.right 0 65536 y96.left.left = true := by decide +kernel
theorem tiles144ABBBD_ok : tiles144ABBBD.ok sector144 73728 57344 8192 x144.left.right.left.left.right y144.left.left.right.right.right = true := by decide +kernel
theorem y80LL_head : rootCheck sector80.right 0 65536 y80.left.left = true := by decide +kernel
theorem tiles80ABD_ok : tiles80ABD.ok sector80 98304 32768 32768 x80.left.right.right y80.left.left.right = true := by decide +kernel
theorem x112LLLRLR_head : rootCheck sector112.left 20480 4096 x112.left.left.left.right.left.right = true := by decide +kernel
theorem x96LRRL_head : rootCheck sector96.left 98304 16384 x96.left.right.right.left = true := by decide +kernel
theorem x96LLRR_head : rootCheck sector96.left 49152 16384 x96.left.left.right.right = true := by decide +kernel
theorem y48_head : rootCheck sector48.right 0 262144 y48 = true := by decide +kernel
theorem x80L_head : rootCheck sector80.left 0 131072 x80.left = true := by decide +kernel
theorem tiles144AABBA_ok : tiles144AABBA.ok sector144 32768 16384 8192 x144.left.left.right.left.left y144.left.left.left.right.left = true := by decide +kernel
theorem x48_head : rootCheck sector48.left 0 262144 x48 = true := by decide +kernel
theorem x48LRR_head : rootCheck sector48.left 98304 32768 x48.left.right.right = true := by decide +kernel
theorem x16_head : rootCheck sector16.left 0 262144 x16 = true := by decide +kernel
theorem tiles128AABBC_ok : tiles128AABBC.ok sector128 40960 16384 8192 x128.left.left.right.left.right y128.left.left.left.right.left = true := by decide +kernel
theorem tiles80ABCA_ok : tiles80ABCA.ok sector80 98304 0 16384 x80.left.right.right.left y80.left.left.left.left = true := by decide +kernel
theorem tiles48C_ok : tiles48C.ok sector48 131072 131072 131072 x48.right y48.right = true := by decide +kernel
theorem tiles144ABBC_ok : tiles144ABBC.ok sector144 81920 32768 16384 x144.left.right.left.right y144.left.left.right.left = true := by decide +kernel
theorem tiles144AAAACC_ok : tiles144AAAACC.ok sector144 12288 12288 4096 x144.left.left.left.left.right.right y144.left.left.left.left.right.right = true := by decide +kernel
theorem tiles128AAABBB_ok : tiles128AAABBB.ok sector128 16384 12288 4096 x128.left.left.left.right.left.left y128.left.left.left.left.right.right = true := by decide +kernel
theorem tiles112AABDC_ok : tiles112AABDC.ok sector112 57344 16384 8192 x112.left.left.right.right.right y112.left.left.left.right.left = true := by decide +kernel
theorem y64R_ok : y64.right.ok sub120Knots samples sector64.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
