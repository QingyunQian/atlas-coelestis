import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y144LLLLRLRL_ok : y144.left.left.left.left.right.left.right.left.ok sub120Knots samples sector144.right 10240 1024 = true := by decide +kernel
theorem y160LLLRLL_ok : y160.left.left.left.right.left.left.ok sub120Knots samples sector160.right 16384 4096 = true := by decide +kernel
theorem x160LLLLRLRR_ok : x160.left.left.left.left.right.left.right.right.ok sub120Knots samples sector160.left 11264 1024 = true := by decide +kernel
theorem y112LLLLRLL_ok : y112.left.left.left.left.right.left.left.ok sub120Knots samples sector112.right 8192 2048 = true := by decide +kernel
theorem x112LLLRLRL_ok : x112.left.left.left.right.left.right.left.ok sub120Knots samples sector112.left 20480 2048 = true := by decide +kernel
theorem y112LLLRR_ok : y112.left.left.left.right.right.ok sub120Knots samples sector112.right 24576 8192 = true := by decide +kernel
theorem y64LLLL_ok : y64.left.left.left.left.ok sub120Knots samples sector64.right 0 16384 = true := by decide +kernel
theorem x80LRLL_ok : x80.left.right.left.left.ok sub120Knots samples sector80.left 65536 16384 = true := by decide +kernel
theorem x112LRLLR_ok : x112.left.right.left.left.right.ok sub120Knots samples sector112.left 73728 8192 = true := by decide +kernel
theorem x64LLRL_ok : x64.left.left.right.left.ok sub120Knots samples sector64.left 32768 16384 = true := by decide +kernel
theorem x96LLLRRLL_ok : x96.left.left.left.right.right.left.left.ok sub120Knots samples sector96.left 24576 2048 = true := by decide +kernel
theorem x112R_ok : x112.right.ok sub120Knots samples sector112.left 131072 131072 = true := by decide +kernel
theorem y160LLLLLLR_ok : y160.left.left.left.left.left.left.right.ok sub120Knots samples sector160.right 2048 2048 = true := by decide +kernel
theorem x128LLLRLR_ok : x128.left.left.left.right.left.right.ok sub120Knots samples sector128.left 20480 4096 = true := by decide +kernel
theorem sector0_ok : sector0.ok ends = true := by decide +kernel
theorem x160LRLR_ok : x160.left.right.left.right.ok sub120Knots samples sector160.left 81920 16384 = true := by decide +kernel
theorem x160LLLLLR_ok : x160.left.left.left.left.left.right.ok sub120Knots samples sector160.left 4096 4096 = true := by decide +kernel
theorem y112LR_ok : y112.left.right.ok sub120Knots samples sector112.right 65536 65536 = true := by decide +kernel
theorem x144LLLLRL_ok : x144.left.left.left.left.right.left.ok sub120Knots samples sector144.left 8192 4096 = true := by decide +kernel
theorem tiles64AA_ok : tiles64AA.ok sector64 0 0 65536 x64.left.left y64.left.left = true := by decide +kernel
theorem tiles80ABAD_ok : tiles80ABAD.ok sector80 81920 16384 16384 x80.left.right.left.right y80.left.left.left.right = true := by decide +kernel
theorem tiles144AACBA_ok : tiles144AACBA.ok sector144 49152 32768 8192 x144.left.left.right.right.left y144.left.left.right.left.left = true := by decide +kernel
theorem tiles128ABBAD_ok : tiles128ABBAD.ok sector128 73728 40960 8192 x128.left.right.left.left.right y128.left.left.right.left.right = true := by decide +kernel
theorem tiles144AAAACBDC_ok : tiles144AAAACBDC.ok sector144 15360 10240 1024 x144.left.left.left.left.right.right.right.right y144.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles160AAB_ok : tiles160AAB.ok sector160 32768 0 32768 x160.left.left.right y160.left.left.left = true := by decide +kernel
theorem y160LL_head : rootCheck sector160.right 0 65536 y160.left.left = true := by decide +kernel
theorem y160LLLL_head : rootCheck sector160.right 0 16384 y160.left.left.left.left = true := by decide +kernel
theorem y144LLR_head : rootCheck sector144.right 32768 32768 y144.left.left.right = true := by decide +kernel
theorem y128L_head : rootCheck sector128.right 0 131072 y128.left = true := by decide +kernel
theorem x160L_head : rootCheck sector160.left 0 131072 x160.left = true := by decide +kernel
theorem x160LLLR_head : rootCheck sector160.left 16384 16384 x160.left.left.left.right = true := by decide +kernel
theorem x160LLLLLLL_head : rootCheck sector160.left 0 2048 x160.left.left.left.left.left.left.left = true := by decide +kernel
theorem x144LLRL_head : rootCheck sector144.left 32768 16384 x144.left.left.right.left = true := by decide +kernel
theorem tiles112ABBCA_ok : tiles112ABBCA.ok sector112 81920 32768 8192 x112.left.right.left.right.left y112.left.left.right.left.left = true := by decide +kernel
theorem y96LLLR_head : rootCheck sector96.right 16384 16384 y96.left.left.left.right = true := by decide +kernel
theorem x128L_head : rootCheck sector128.left 0 131072 x128.left = true := by decide +kernel
theorem x128LLRL_head : rootCheck sector128.left 32768 16384 x128.left.left.right.left = true := by decide +kernel
theorem tiles112AABDB_ok : tiles112AABDB.ok sector112 49152 24576 8192 x112.left.left.right.right.left y112.left.left.left.right.right = true := by decide +kernel
theorem y64_head : rootCheck sector64.right 0 262144 y64 = true := by decide +kernel
theorem y64L_head : rootCheck sector64.right 0 131072 y64.left = true := by decide +kernel
theorem x96LLLR_head : rootCheck sector96.left 16384 16384 x96.left.left.left.right = true := by decide +kernel
theorem y48LLL_head : rootCheck sector48.right 0 32768 y48.left.left.left = true := by decide +kernel
theorem x80LLR_head : rootCheck sector80.left 32768 32768 x80.left.left.right = true := by decide +kernel
theorem x64LRR_head : rootCheck sector64.left 98304 32768 x64.left.right.right = true := by decide +kernel
theorem tiles144AAAACA_ok : tiles144AAAACA.ok sector144 8192 8192 4096 x144.left.left.left.left.right.left y144.left.left.left.left.right.left = true := by decide +kernel
theorem tiles64ABAB_ok : tiles64ABAB.ok sector64 65536 16384 16384 x64.left.right.left.left y64.left.left.left.right = true := by decide +kernel
theorem x32L_head : rootCheck sector32.left 0 131072 x32.left = true := by decide +kernel
theorem tiles96ABDB_ok : tiles96ABDB.ok sector96 98304 49152 16384 x96.left.right.right.left y96.left.left.right.right = true := by decide +kernel
theorem tiles96AAC_ok : tiles96AAC.ok sector96 32768 32768 32768 x96.left.left.right y96.left.left.right = true := by decide +kernel
theorem tiles80ABAC_ok : tiles80ABAC.ok sector80 81920 0 16384 x80.left.right.left.right y80.left.left.left.left = true := by decide +kernel
theorem tiles48ABD_ok : tiles48ABD.ok sector48 98304 32768 32768 x48.left.right.right y48.left.left.right = true := by decide +kernel
theorem tiles144ABBBAB_ok : tiles144ABBBAB.ok sector144 65536 53248 4096 x144.left.right.left.left.left.left y144.left.left.right.right.left.right = true := by decide +kernel
theorem tiles128C_ok : tiles128C.ok sector128 131072 131072 131072 x128.right y128.right = true := by decide +kernel
theorem tiles112C_ok : tiles112C.ok sector112 131072 131072 131072 x112.right y112.right = true := by decide +kernel
theorem tiles112AABBD_ok : tiles112AABBD.ok sector112 40960 24576 8192 x112.left.left.right.left.right y112.left.left.left.right.right = true := by decide +kernel
theorem y48R_ok : y48.right.ok sub120Knots samples sector48.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
