import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y160LLLLRLRR_ok : y160.left.left.left.left.right.left.right.right.ok sub120Knots samples sector160.right 11264 1024 = true := by decide +kernel
theorem x160LLLLRRLR_ok : x160.left.left.left.left.right.right.left.right.ok sub120Knots samples sector160.left 13312 1024 = true := by decide +kernel
theorem y128LLRR_ok : y128.left.left.right.right.ok sub120Knots samples sector128.right 49152 16384 = true := by decide +kernel
theorem y160LLLLLLLL_ok : y160.left.left.left.left.left.left.left.left.ok sub120Knots samples sector160.right 0 1024 = true := by decide +kernel
theorem y96LLLRR_ok : y96.left.left.left.right.right.ok sub120Knots samples sector96.right 24576 8192 = true := by decide +kernel
theorem y112LLRLL_ok : y112.left.left.right.left.left.ok sub120Knots samples sector112.right 32768 8192 = true := by decide +kernel
theorem x144LLRLL_ok : x144.left.left.right.left.left.ok sub120Knots samples sector144.left 32768 8192 = true := by decide +kernel
theorem x80LLRLL_ok : x80.left.left.right.left.left.ok sub120Knots samples sector80.left 32768 8192 = true := by decide +kernel
theorem x112LLRLL_ok : x112.left.left.right.left.left.ok sub120Knots samples sector112.left 32768 8192 = true := by decide +kernel
theorem y64LLLR_ok : y64.left.left.left.right.ok sub120Knots samples sector64.right 16384 16384 = true := by decide +kernel
theorem x96R_ok : x96.right.ok sub120Knots samples sector96.left 131072 131072 = true := by decide +kernel
theorem x80LRLRL_ok : x80.left.right.left.right.left.ok sub120Knots samples sector80.left 81920 8192 = true := by decide +kernel
theorem y112LLLLRR_ok : y112.left.left.left.left.right.right.ok sub120Knots samples sector112.right 12288 4096 = true := by decide +kernel
theorem sector80_ok : sector80.ok ends = true := by decide +kernel
theorem x64LRRL_ok : x64.left.right.right.left.ok sub120Knots samples sector64.left 98304 16384 = true := by decide +kernel
theorem x96LLLRRLR_ok : x96.left.left.left.right.right.left.right.ok sub120Knots samples sector96.left 26624 2048 = true := by decide +kernel
theorem tiles160AAAACA_ok : tiles160AAAACA.ok sector160 8192 8192 4096 x160.left.left.left.left.right.left y160.left.left.left.left.right.left = true := by decide +kernel
theorem x48LRLL_ok : x48.left.right.left.left.ok sub120Knots samples sector48.left 65536 16384 = true := by decide +kernel
theorem tiles160AAACAB_ok : tiles160AAACAB.ok sector160 20480 16384 4096 x160.left.left.left.right.left.right y160.left.left.left.right.left.left = true := by decide +kernel
theorem tiles144AAACA_ok : tiles144AAACA.ok sector144 16384 16384 8192 x144.left.left.left.right.left y144.left.left.left.right.left = true := by decide +kernel
theorem tiles144AACBD_ok : tiles144AACBD.ok sector144 57344 40960 8192 x144.left.left.right.right.right y144.left.left.right.left.right = true := by decide +kernel
theorem y96LR_ok : y96.left.right.ok sub120Knots samples sector96.right 65536 65536 = true := by decide +kernel
theorem tiles160AAACB_ok : tiles160AAACB.ok sector160 24576 16384 8192 x160.left.left.left.right.right y160.left.left.left.right.left = true := by decide +kernel
theorem tiles112AAABBA_ok : tiles112AAABBA.ok sector112 16384 8192 4096 x112.left.left.left.right.left.left y112.left.left.left.left.right.left = true := by decide +kernel
theorem tiles112AABBC_ok : tiles112AABBC.ok sector112 40960 16384 8192 x112.left.left.right.left.right y112.left.left.left.right.left = true := by decide +kernel
theorem y160LLRR_head : rootCheck sector160.right 49152 16384 y160.left.left.right.right = true := by decide +kernel
theorem y160LLLLRL_head : rootCheck sector160.right 8192 4096 y160.left.left.left.left.right.left = true := by decide +kernel
theorem y144LLL_head : rootCheck sector144.right 0 32768 y144.left.left.left = true := by decide +kernel
theorem y128LLRL_head : rootCheck sector128.right 32768 16384 y128.left.left.right.left = true := by decide +kernel
theorem x160LRLL_head : rootCheck sector160.left 65536 16384 x160.left.right.left.left = true := by decide +kernel
theorem x160LLLL_head : rootCheck sector160.left 0 16384 x160.left.left.left.left = true := by decide +kernel
theorem y112LL_head : rootCheck sector112.right 0 65536 y112.left.left = true := by decide +kernel
theorem x144L_head : rootCheck sector144.left 0 131072 x144.left = true := by decide +kernel
theorem x144LLLR_head : rootCheck sector144.left 16384 16384 x144.left.left.left.right = true := by decide +kernel
theorem tiles32B_ok : tiles32B.ok sector32 131072 0 131072 x32.right y32.left = true := by decide +kernel
theorem x128LRLL_head : rootCheck sector128.left 65536 16384 x128.left.right.left.left = true := by decide +kernel
theorem x128LLLRL_head : rootCheck sector128.left 16384 8192 x128.left.left.left.right.left = true := by decide +kernel
theorem x112LR_head : rootCheck sector112.left 65536 65536 x112.left.right = true := by decide +kernel
theorem x112LLR_head : rootCheck sector112.left 32768 32768 x112.left.left.right = true := by decide +kernel
theorem tiles96B_ok : tiles96B.ok sector96 131072 0 131072 x96.right y96.left = true := by decide +kernel
theorem tiles96AAABB_ok : tiles96AAABB.ok sector96 16384 8192 8192 x96.left.left.left.right.left y96.left.left.left.left.right = true := by decide +kernel
theorem x80_head : rootCheck sector80.left 0 262144 x80 = true := by decide +kernel
theorem x80LRR_head : rootCheck sector80.left 98304 32768 x80.left.right.right = true := by decide +kernel
theorem tiles128ABBAA_ok : tiles128ABBAA.ok sector128 65536 32768 8192 x128.left.right.left.left.left y128.left.left.right.left.left = true := by decide +kernel
theorem x48LR_head : rootCheck sector48.left 65536 65536 x48.left.right = true := by decide +kernel
theorem tiles128ABD_ok : tiles128ABD.ok sector128 98304 32768 32768 x128.left.right.right y128.left.left.right = true := by decide +kernel
theorem tiles160AAAAB_ok : tiles160AAAAB.ok sector160 8192 0 8192 x160.left.left.left.left.right y160.left.left.left.left.left = true := by decide +kernel
theorem tiles144C_ok : tiles144C.ok sector144 131072 131072 131072 x144.right y144.right = true := by decide +kernel
theorem tiles96AAABC_ok : tiles96AAABC.ok sector96 24576 0 8192 x96.left.left.left.right.right y96.left.left.left.left.left = true := by decide +kernel
theorem tiles80AABB_ok : tiles80AABB.ok sector80 32768 16384 16384 x80.left.left.right.left y80.left.left.left.right = true := by decide +kernel
theorem tiles32AC_ok : tiles32AC.ok sector32 65536 65536 65536 x32.left.right y32.left.right = true := by decide +kernel
theorem tiles144AACBC_ok : tiles144AACBC.ok sector144 57344 32768 8192 x144.left.left.right.right.right y144.left.left.right.left.left = true := by decide +kernel
theorem tiles128ABBAC_ok : tiles128ABBAC.ok sector128 73728 32768 8192 x128.left.right.left.left.right y128.left.left.right.left.left = true := by decide +kernel
theorem tiles112ABBD_ok : tiles112ABBD.ok sector112 81920 49152 16384 x112.left.right.left.right y112.left.left.right.right = true := by decide +kernel
theorem tiles112AAABC_ok : tiles112AAABC.ok sector112 24576 0 8192 x112.left.left.left.right.right y112.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
