import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x155LLLLRRLR_ok : x155.left.left.left.left.right.right.left.right.ok sub120Knots samples sector155.left 13312 1024 = true := by decide +kernel
theorem y107LLRLR_ok : y107.left.left.right.left.right.ok sub120Knots samples sector107.right 40960 8192 = true := by decide +kernel
theorem y91LLLLRL_ok : y91.left.left.left.left.right.left.ok sub120Knots samples sector91.right 8192 4096 = true := by decide +kernel
theorem x123LRLLLR_ok : x123.left.right.left.left.left.right.ok sub120Knots samples sector123.left 69632 4096 = true := by decide +kernel
theorem y123LLLRR_ok : y123.left.left.left.right.right.ok sub120Knots samples sector123.right 24576 8192 = true := by decide +kernel
theorem y107LLRLL_ok : y107.left.left.right.left.left.ok sub120Knots samples sector107.right 32768 8192 = true := by decide +kernel
theorem x139LLLRR_ok : x139.left.left.left.right.right.ok sub120Knots samples sector139.left 24576 8192 = true := by decide +kernel
theorem x107LLRLR_ok : x107.left.left.right.left.right.ok sub120Knots samples sector107.left 40960 8192 = true := by decide +kernel
theorem x107LRLRL_ok : x107.left.right.left.right.left.ok sub120Knots samples sector107.left 81920 8192 = true := by decide +kernel
theorem x107LLRRL_ok : x107.left.left.right.right.left.ok sub120Knots samples sector107.left 49152 8192 = true := by decide +kernel
theorem y155LLLRLR_ok : y155.left.left.left.right.left.right.ok sub120Knots samples sector155.right 20480 4096 = true := by decide +kernel
theorem x75LRLRL_ok : x75.left.right.left.right.left.ok sub120Knots samples sector75.left 81920 8192 = true := by decide +kernel
theorem y91LLLLRR_ok : y91.left.left.left.left.right.right.ok sub120Knots samples sector91.right 12288 4096 = true := by decide +kernel
theorem x75LLRR_ok : x75.left.left.right.right.ok sub120Knots samples sector75.left 49152 16384 = true := by decide +kernel
theorem y155LLRRLR_ok : y155.left.left.right.right.left.right.ok sub120Knots samples sector155.right 53248 4096 = true := by decide +kernel
theorem x59LRRR_ok : x59.left.right.right.right.ok sub120Knots samples sector59.left 114688 16384 = true := by decide +kernel
theorem x59LLRR_ok : x59.left.left.right.right.ok sub120Knots samples sector59.left 49152 16384 = true := by decide +kernel
theorem x155LRR_ok : x155.left.right.right.ok sub120Knots samples sector155.left 98304 32768 = true := by decide +kernel
theorem tiles139AAAACBDA_ok : tiles139AAAACBDA.ok sector139 14336 10240 1024 x139.left.left.left.left.right.right.right.left y139.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles139AAAACBC_ok : tiles139AAAACBC.ok sector139 14336 8192 2048 x139.left.left.left.left.right.right.right y139.left.left.left.left.right.left.left = true := by decide +kernel
theorem y155R_ok : y155.right.ok sub120Knots samples sector155.right 131072 131072 = true := by decide +kernel
theorem tiles155AAAACA_ok : tiles155AAAACA.ok sector155 8192 8192 4096 x155.left.left.left.left.right.left y155.left.left.left.left.right.left = true := by decide +kernel
theorem tiles123ABBAA_ok : tiles123ABBAA.ok sector123 65536 32768 8192 x123.left.right.left.left.left y123.left.left.right.left.left = true := by decide +kernel
theorem tiles139AABBA_ok : tiles139AABBA.ok sector139 32768 16384 8192 x139.left.left.right.left.left y139.left.left.left.right.left = true := by decide +kernel
theorem tiles59ABA_ok : tiles59ABA.ok sector59 65536 0 32768 x59.left.right.left y59.left.left.left = true := by decide +kernel
theorem y59LLR_ok : y59.left.left.right.ok sub120Knots samples sector59.right 32768 32768 = true := by decide +kernel
theorem tiles107AABDA_ok : tiles107AABDA.ok sector107 49152 16384 8192 x107.left.left.right.right.left y107.left.left.left.right.left = true := by decide +kernel
theorem y155LLRR_head : rootCheck sector155.right 49152 16384 y155.left.left.right.right = true := by decide +kernel
theorem y155LLLLRLR_head : rootCheck sector155.right 10240 2048 y155.left.left.left.left.right.left.right = true := by decide +kernel
theorem y139LLLL_head : rootCheck sector139.right 0 16384 y139.left.left.left.left = true := by decide +kernel
theorem y123LLRL_head : rootCheck sector123.right 32768 16384 y123.left.left.right.left = true := by decide +kernel
theorem x155LRL_head : rootCheck sector155.left 65536 32768 x155.left.right.left = true := by decide +kernel
theorem x155LLLRL_head : rootCheck sector155.left 16384 8192 x155.left.left.left.right.left = true := by decide +kernel
theorem y107LLR_head : rootCheck sector107.right 32768 32768 y107.left.left.right = true := by decide +kernel
theorem y107LLLLR_head : rootCheck sector107.right 8192 8192 y107.left.left.left.left.right = true := by decide +kernel
theorem x139LLR_head : rootCheck sector139.left 32768 32768 x139.left.left.right = true := by decide +kernel
theorem x139LLLLRRR_head : rootCheck sector139.left 14336 2048 x139.left.left.left.left.right.right.right = true := by decide +kernel
theorem tiles139AAAAA_ok : tiles139AAAAA.ok sector139 0 0 8192 x139.left.left.left.left.left y139.left.left.left.left.left = true := by decide +kernel
theorem x123LLL_head : rootCheck sector123.left 0 32768 x123.left.left.left = true := by decide +kernel
theorem y75LLLR_head : rootCheck sector75.right 16384 16384 y75.left.left.left.right = true := by decide +kernel
theorem x107LR_head : rootCheck sector107.left 65536 65536 x107.left.right = true := by decide +kernel
theorem x107LLRR_head : rootCheck sector107.left 49152 16384 x107.left.left.right.right = true := by decide +kernel
theorem y59L_head : rootCheck sector59.right 0 131072 y59.left = true := by decide +kernel
theorem x91LL_head : rootCheck sector91.left 0 65536 x91.left.left = true := by decide +kernel
theorem tiles139AACBC_ok : tiles139AACBC.ok sector139 57344 32768 8192 x139.left.left.right.right.right y139.left.left.right.left.left = true := by decide +kernel
theorem x75LRL_head : rootCheck sector75.left 65536 32768 x75.left.right.left = true := by decide +kernel
theorem tiles91AAABA_ok : tiles91AAABA.ok sector91 16384 0 8192 x91.left.left.left.right.left y91.left.left.left.left.left = true := by decide +kernel
theorem x59LL_head : rootCheck sector59.left 0 65536 x59.left.left = true := by decide +kernel
theorem tiles155AACAA_ok : tiles155AACAA.ok sector155 32768 32768 8192 x155.left.left.right.left.left y155.left.left.right.left.left = true := by decide +kernel
theorem tiles155AACBA_ok : tiles155AACBA.ok sector155 49152 32768 8192 x155.left.left.right.right.left y155.left.left.right.left.left = true := by decide +kernel
theorem tiles107AABDB_ok : tiles107AABDB.ok sector107 49152 24576 8192 x107.left.left.right.right.left y107.left.left.left.right.right = true := by decide +kernel
theorem tiles91ABAA_ok : tiles91ABAA.ok sector91 65536 0 16384 x91.left.right.left.left y91.left.left.left.left = true := by decide +kernel
theorem tiles75ABCA_ok : tiles75ABCA.ok sector75 98304 0 16384 x75.left.right.right.left y75.left.left.left.left = true := by decide +kernel
theorem tiles43C_ok : tiles43C.ok sector43 131072 131072 131072 x43.right y43.right = true := by decide +kernel
theorem tiles155ABBA_ok : tiles155ABBA.ok sector155 65536 32768 16384 x155.left.right.left.left y155.left.left.right.left = true := by decide +kernel
theorem tiles139ABBC_ok : tiles139ABBC.ok sector139 81920 32768 16384 x139.left.right.left.right y139.left.left.right.left = true := by decide +kernel
theorem tiles139AAAACC_ok : tiles139AAAACC.ok sector139 12288 12288 4096 x139.left.left.left.left.right.right y139.left.left.left.left.right.right = true := by decide +kernel
theorem tiles123AABA_ok : tiles123AABA.ok sector123 32768 0 16384 x123.left.left.right.left y123.left.left.left.left = true := by decide +kernel
theorem tiles107ABBB_ok : tiles107ABBB.ok sector107 65536 49152 16384 x107.left.right.left.left y107.left.left.right.right = true := by decide +kernel
theorem y75LR_ok : y75.left.right.ok sub120Knots samples sector75.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
