import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y160LLRLR_ok : y160.left.left.right.left.right.ok sub120Knots samples sector160.right 40960 8192 = true := by decide +kernel
theorem x144LLLLRRRL_ok : x144.left.left.left.left.right.right.right.left.ok sub120Knots samples sector144.left 14336 1024 = true := by decide +kernel
theorem x160LLRLLL_ok : x160.left.left.right.left.left.left.ok sub120Knots samples sector160.left 32768 4096 = true := by decide +kernel
theorem x128LLLRLLL_ok : x128.left.left.left.right.left.left.left.ok sub120Knots samples sector128.left 16384 2048 = true := by decide +kernel
theorem x144LRLR_ok : x144.left.right.left.right.ok sub120Knots samples sector144.left 81920 16384 = true := by decide +kernel
theorem y128LLLRL_ok : y128.left.left.left.right.left.ok sub120Knots samples sector128.right 16384 8192 = true := by decide +kernel
theorem x144LLLLRRRR_ok : x144.left.left.left.left.right.right.right.right.ok sub120Knots samples sector144.left 15360 1024 = true := by decide +kernel
theorem x128LLRLR_ok : x128.left.left.right.left.right.ok sub120Knots samples sector128.left 40960 8192 = true := by decide +kernel
theorem x112LRLLL_ok : x112.left.right.left.left.left.ok sub120Knots samples sector112.left 65536 8192 = true := by decide +kernel
theorem x112LLLRLL_ok : x112.left.left.left.right.left.left.ok sub120Knots samples sector112.left 16384 4096 = true := by decide +kernel
theorem x144LLRLRL_ok : x144.left.left.right.left.right.left.ok sub120Knots samples sector144.left 40960 4096 = true := by decide +kernel
theorem x80LRLRR_ok : x80.left.right.left.right.right.ok sub120Knots samples sector80.left 90112 8192 = true := by decide +kernel
theorem x160LLLLLLR_ok : x160.left.left.left.left.left.left.right.ok sub120Knots samples sector160.left 2048 2048 = true := by decide +kernel
theorem sector160_ok : sector160.ok ends = true := by decide +kernel
theorem x128LRLLLL_ok : x128.left.right.left.left.left.left.ok sub120Knots samples sector128.left 65536 4096 = true := by decide +kernel
theorem x144LRLLLL_ok : x144.left.right.left.left.left.left.ok sub120Knots samples sector144.left 65536 4096 = true := by decide +kernel
theorem x32LRL_ok : x32.left.right.left.ok sub120Knots samples sector32.left 65536 32768 = true := by decide +kernel
theorem x160LRR_ok : x160.left.right.right.ok sub120Knots samples sector160.left 98304 32768 = true := by decide +kernel
theorem tiles160AAAACC_ok : tiles160AAAACC.ok sector160 12288 12288 4096 x160.left.left.left.left.right.right y160.left.left.left.left.right.right = true := by decide +kernel
theorem tiles160AB_ok : tiles160AB.ok sector160 65536 0 65536 x160.left.right y160.left.left = true := by decide +kernel
theorem tiles160AAACAA_ok : tiles160AAACAA.ok sector160 16384 16384 4096 x160.left.left.left.right.left.left y160.left.left.left.right.left.left = true := by decide +kernel
theorem tiles112ABD_ok : tiles112ABD.ok sector112 98304 32768 32768 x112.left.right.right y112.left.left.right = true := by decide +kernel
theorem tiles160AC_ok : tiles160AC.ok sector160 65536 65536 65536 x160.left.right y160.left.right = true := by decide +kernel
theorem tiles160AAAB_ok : tiles160AAAB.ok sector160 16384 0 16384 x160.left.left.left.right y160.left.left.left.left = true := by decide +kernel
theorem tiles48AA_ok : tiles48AA.ok sector48 0 0 65536 x48.left.left y48.left.left = true := by decide +kernel
theorem tiles96ABAD_ok : tiles96ABAD.ok sector96 81920 16384 16384 x96.left.right.left.right y96.left.left.left.right = true := by decide +kernel
theorem y160LLLLRR_head : rootCheck sector160.right 12288 4096 y160.left.left.left.left.right.right = true := by decide +kernel
theorem y144LLRL_head : rootCheck sector144.right 32768 16384 y144.left.left.right.left = true := by decide +kernel
theorem y128LLR_head : rootCheck sector128.right 32768 32768 y128.left.left.right = true := by decide +kernel
theorem x160LRL_head : rootCheck sector160.left 65536 32768 x160.left.right.left = true := by decide +kernel
theorem x160LLLRL_head : rootCheck sector160.left 16384 8192 x160.left.left.left.right.left = true := by decide +kernel
theorem y112L_head : rootCheck sector112.right 0 131072 y112.left = true := by decide +kernel
theorem x144_head : rootCheck sector144.left 0 262144 x144 = true := by decide +kernel
theorem x144LLL_head : rootCheck sector144.left 0 32768 x144.left.left.left = true := by decide +kernel
theorem tiles64ABAD_ok : tiles64ABAD.ok sector64 81920 16384 16384 x64.left.right.left.right y64.left.left.left.right = true := by decide +kernel
theorem x128LRL_head : rootCheck sector128.left 65536 32768 x128.left.right.left = true := by decide +kernel
theorem x128LLLR_head : rootCheck sector128.left 16384 16384 x128.left.left.left.right = true := by decide +kernel
theorem x112L_head : rootCheck sector112.left 0 131072 x112.left = true := by decide +kernel
theorem x112LL_head : rootCheck sector112.left 0 65536 x112.left.left = true := by decide +kernel
theorem y64LLL_head : rootCheck sector64.right 0 32768 y64.left.left.left = true := by decide +kernel
theorem x96LLLRRL_head : rootCheck sector96.left 24576 4096 x96.left.left.left.right.right.left = true := by decide +kernel
theorem tiles112ABBCB_ok : tiles112ABBCB.ok sector112 81920 40960 8192 x112.left.right.left.right.left y112.left.left.right.left.right = true := by decide +kernel
theorem tiles96AABB_ok : tiles96AABB.ok sector96 32768 16384 16384 x96.left.left.right.left y96.left.left.left.right = true := by decide +kernel
theorem x64LL_head : rootCheck sector64.left 0 65536 x64.left.left = true := by decide +kernel
theorem tiles80AABD_ok : tiles80AABD.ok sector80 49152 16384 16384 x80.left.left.right.right y80.left.left.left.right = true := by decide +kernel
theorem tiles160AACCC_ok : tiles160AACCC.ok sector160 57344 57344 8192 x160.left.left.right.right.right y160.left.left.right.right.right = true := by decide +kernel
theorem tiles160B_ok : tiles160B.ok sector160 131072 0 131072 x160.right y160.left = true := by decide +kernel
theorem tiles80ABCD_ok : tiles80ABCD.ok sector80 114688 16384 16384 x80.left.right.right.right y80.left.left.left.right = true := by decide +kernel
theorem tiles96AAAC_ok : tiles96AAAC.ok sector96 16384 16384 16384 x96.left.left.left.right y96.left.left.left.right = true := by decide +kernel
theorem tiles80AAC_ok : tiles80AAC.ok sector80 32768 32768 32768 x80.left.left.right y80.left.left.right = true := by decide +kernel
theorem tiles32C_ok : tiles32C.ok sector32 131072 131072 131072 x32.right y32.right = true := by decide +kernel
theorem tiles144AACC_ok : tiles144AACC.ok sector144 49152 49152 16384 x144.left.left.right.right y144.left.left.right.right = true := by decide +kernel
theorem tiles128ABBB_ok : tiles128ABBB.ok sector128 65536 49152 16384 x128.left.right.left.left y128.left.left.right.right = true := by decide +kernel
theorem tiles112ABC_ok : tiles112ABC.ok sector112 98304 0 32768 x112.left.right.right y112.left.left.left = true := by decide +kernel
theorem tiles112AAAC_ok : tiles112AAAC.ok sector112 16384 16384 16384 x112.left.left.left.right y112.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
