import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y155LLLLLL_ok : y155.left.left.left.left.left.left.ok sub120Knots samples sector155.right 0 4096 = true := by decide +kernel
theorem y91LLR_ok : y91.left.left.right.ok sub120Knots samples sector91.right 32768 32768 = true := by decide +kernel
theorem x107LLLRRL_ok : x107.left.left.left.right.right.left.ok sub120Knots samples sector107.left 24576 4096 = true := by decide +kernel
theorem x123LLLRLLR_ok : x123.left.left.left.right.left.left.right.ok sub120Knots samples sector123.left 18432 2048 = true := by decide +kernel
theorem y123LLLRL_ok : y123.left.left.left.right.left.ok sub120Knots samples sector123.right 16384 8192 = true := by decide +kernel
theorem y107LLLRR_ok : y107.left.left.left.right.right.ok sub120Knots samples sector107.right 24576 8192 = true := by decide +kernel
theorem x123LRLLLL_ok : x123.left.right.left.left.left.left.ok sub120Knots samples sector123.left 65536 4096 = true := by decide +kernel
theorem x123LLRLR_ok : x123.left.left.right.left.right.ok sub120Knots samples sector123.left 40960 8192 = true := by decide +kernel
theorem x107LLLRLRL_ok : x107.left.left.left.right.left.right.left.ok sub120Knots samples sector107.left 20480 2048 = true := by decide +kernel
theorem x123LRR_ok : x123.left.right.right.ok sub120Knots samples sector123.left 98304 32768 = true := by decide +kernel
theorem x59R_ok : x59.right.ok sub120Knots samples sector59.left 131072 131072 = true := by decide +kernel
theorem x91LRLRL_ok : x91.left.right.left.right.left.ok sub120Knots samples sector91.left 81920 8192 = true := by decide +kernel
theorem x91LRRR_ok : x91.left.right.right.right.ok sub120Knots samples sector91.left 114688 16384 = true := by decide +kernel
theorem sector43_ok : sector43.ok ends = true := by decide +kernel
theorem x139LRR_ok : x139.left.right.right.ok sub120Knots samples sector139.left 98304 32768 = true := by decide +kernel
theorem x139LLLRLR_ok : x139.left.left.left.right.left.right.ok sub120Knots samples sector139.left 20480 4096 = true := by decide +kernel
theorem y27_ok : y27.ok sub120Knots samples sector27.right 0 262144 = true := by decide +kernel
theorem x43LL_ok : x43.left.left.ok sub120Knots samples sector43.left 0 65536 = true := by decide +kernel
theorem x107LLLL_ok : x107.left.left.left.left.ok sub120Knots samples sector107.left 0 16384 = true := by decide +kernel
theorem tiles123AAABBA_ok : tiles123AAABBA.ok sector123 16384 8192 4096 x123.left.left.left.right.left.left y123.left.left.left.left.right.left = true := by decide +kernel
theorem tiles155AAAACBBC_ok : tiles155AAAACBBC.ok sector155 13312 10240 1024 x155.left.left.left.left.right.right.left.right y155.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem y11_ok : y11.ok sub120Knots samples sector11.right 0 262144 = true := by decide +kernel
theorem tiles139AABBB_ok : tiles139AABBB.ok sector139 32768 24576 8192 x139.left.left.right.left.left y139.left.left.left.right.right = true := by decide +kernel
theorem tiles107AABB_ok : tiles107AABB.ok sector107 32768 16384 16384 x107.left.left.right.left y107.left.left.left.right = true := by decide +kernel
theorem tiles139ABBA_ok : tiles139ABBA.ok sector139 65536 32768 16384 x139.left.right.left.left y139.left.left.right.left = true := by decide +kernel
theorem tiles43ABA_ok : tiles43ABA.ok sector43 65536 0 32768 x43.left.right.left y43.left.left.left = true := by decide +kernel
theorem tiles75ABCD_ok : tiles75ABCD.ok sector75 114688 16384 16384 x75.left.right.right.right y75.left.left.left.right = true := by decide +kernel
theorem tiles123AAAC_ok : tiles123AAAC.ok sector123 16384 16384 16384 x123.left.left.left.right y123.left.left.left.right = true := by decide +kernel
theorem y155LLLLRL_head : rootCheck sector155.right 8192 4096 y155.left.left.left.left.right.left = true := by decide +kernel
theorem y139LLLR_head : rootCheck sector139.right 16384 16384 y139.left.left.left.right = true := by decide +kernel
theorem y123LLR_head : rootCheck sector123.right 32768 32768 y123.left.left.right = true := by decide +kernel
theorem y123LLLL_head : rootCheck sector123.right 0 16384 y123.left.left.left.left = true := by decide +kernel
theorem x155LLRR_head : rootCheck sector155.left 49152 16384 x155.left.left.right.right = true := by decide +kernel
theorem x155LLLLRRL_head : rootCheck sector155.left 12288 2048 x155.left.left.left.left.right.right.left = true := by decide +kernel
theorem tiles107ABBCD_ok : tiles107ABBCD.ok sector107 90112 40960 8192 x107.left.right.left.right.right y107.left.left.right.left.right = true := by decide +kernel
theorem x139LLRL_head : rootCheck sector139.left 32768 16384 x139.left.left.right.left = true := by decide +kernel
theorem tiles123AAC_ok : tiles123AAC.ok sector123 32768 32768 32768 x123.left.left.right y123.left.left.right = true := by decide +kernel
theorem x123LR_head : rootCheck sector123.left 65536 65536 x123.left.right = true := by decide +kernel
theorem x123LRLL_head : rootCheck sector123.left 65536 16384 x123.left.right.left.left = true := by decide +kernel
theorem x123LLLRLL_head : rootCheck sector123.left 16384 4096 x123.left.left.left.right.left.left = true := by decide +kernel
theorem x107LRL_head : rootCheck sector107.left 65536 32768 x107.left.right.left = true := by decide +kernel
theorem x107LLLR_head : rootCheck sector107.left 16384 16384 x107.left.left.left.right = true := by decide +kernel
theorem tiles107B_ok : tiles107B.ok sector107 131072 0 131072 x107.right y107.left = true := by decide +kernel
theorem x91LLRL_head : rootCheck sector91.left 32768 16384 x91.left.left.right.left = true := by decide +kernel
theorem y43LL_head : rootCheck sector43.right 0 65536 y43.left.left = true := by decide +kernel
theorem tiles123ABD_ok : tiles123ABD.ok sector123 98304 32768 32768 x123.left.right.right y123.left.left.right = true := by decide +kernel
theorem x59_head : rootCheck sector59.left 0 262144 x59 = true := by decide +kernel
theorem x59LR_head : rootCheck sector59.left 65536 65536 x59.left.right = true := by decide +kernel
theorem x43_head : rootCheck sector43.left 0 262144 x43 = true := by decide +kernel
theorem x27LR_head : rootCheck sector27.left 65536 65536 x27.left.right = true := by decide +kernel
theorem tiles155AACABC_ok : tiles155AACABC.ok sector155 45056 32768 4096 x155.left.left.right.left.right.right y155.left.left.right.left.left.left = true := by decide +kernel
theorem tiles91ABC_ok : tiles91ABC.ok sector91 98304 0 32768 x91.left.right.right y91.left.left.left = true := by decide +kernel
theorem tiles75AC_ok : tiles75AC.ok sector75 65536 65536 65536 x75.left.right y75.left.right = true := by decide +kernel
theorem tiles59C_ok : tiles59C.ok sector59 131072 131072 131072 x59.right y59.right = true := by decide +kernel
theorem tiles155ABC_ok : tiles155ABC.ok sector155 98304 0 32768 x155.left.right.right y155.left.left.left = true := by decide +kernel
theorem tiles155AAAACBC_ok : tiles155AAAACBC.ok sector155 14336 8192 2048 x155.left.left.left.left.right.right.right y155.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles139AABD_ok : tiles139AABD.ok sector139 49152 16384 16384 x139.left.left.right.right y139.left.left.left.right = true := by decide +kernel
theorem tiles123ABBAB_ok : tiles123ABBAB.ok sector123 65536 40960 8192 x123.left.right.left.left.left y123.left.left.right.left.right = true := by decide +kernel
theorem tiles107ABDC_ok : tiles107ABDC.ok sector107 114688 32768 16384 x107.left.right.right.right y107.left.left.right.left = true := by decide +kernel
theorem tiles107AAABBD_ok : tiles107AAABBD.ok sector107 20480 12288 4096 x107.left.left.left.right.left.right y107.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
