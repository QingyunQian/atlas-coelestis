import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y139LLRLR_ok : y139.left.left.right.left.right.ok sub120Knots samples sector139.right 40960 8192 = true := by decide +kernel
theorem x139LRLLL_ok : x139.left.right.left.left.left.ok sub120Knots samples sector139.left 65536 8192 = true := by decide +kernel
theorem y155LLLLRLL_ok : y155.left.left.left.left.right.left.left.ok sub120Knots samples sector155.right 8192 2048 = true := by decide +kernel
theorem y155LLLRLL_ok : y155.left.left.left.right.left.left.ok sub120Knots samples sector155.right 16384 4096 = true := by decide +kernel
theorem y139LLLRL_ok : y139.left.left.left.right.left.ok sub120Knots samples sector139.right 16384 8192 = true := by decide +kernel
theorem y91LLLRL_ok : y91.left.left.left.right.left.ok sub120Knots samples sector91.right 16384 8192 = true := by decide +kernel
theorem x139LLRLL_ok : x139.left.left.right.left.left.ok sub120Knots samples sector139.left 32768 8192 = true := by decide +kernel
theorem x91LLRLL_ok : x91.left.left.right.left.left.ok sub120Knots samples sector91.left 32768 8192 = true := by decide +kernel
theorem y139LR_ok : y139.left.right.ok sub120Knots samples sector139.right 65536 65536 = true := by decide +kernel
theorem x139LLLLL_ok : x139.left.left.left.left.left.ok sub120Knots samples sector139.left 0 8192 = true := by decide +kernel
theorem y139LLLLRR_ok : y139.left.left.left.left.right.right.ok sub120Knots samples sector139.right 12288 4096 = true := by decide +kernel
theorem x91LRLRR_ok : x91.left.right.left.right.right.ok sub120Knots samples sector91.left 90112 8192 = true := by decide +kernel
theorem y139LLLLRLRR_ok : y139.left.left.left.left.right.left.right.right.ok sub120Knots samples sector139.right 11264 1024 = true := by decide +kernel
theorem x123LLLL_ok : x123.left.left.left.left.ok sub120Knots samples sector123.left 0 16384 = true := by decide +kernel
theorem sector11_ok : sector11.ok ends = true := by decide +kernel
theorem y123LR_ok : y123.left.right.ok sub120Knots samples sector123.right 65536 65536 = true := by decide +kernel
theorem y107LLLLL_ok : y107.left.left.left.left.left.ok sub120Knots samples sector107.right 0 8192 = true := by decide +kernel
theorem x107LRRLR_ok : x107.left.right.right.left.right.ok sub120Knots samples sector107.left 106496 8192 = true := by decide +kernel
theorem x27R_ok : x27.right.ok sub120Knots samples sector27.left 131072 131072 = true := by decide +kernel
theorem x27LRR_ok : x27.left.right.right.ok sub120Knots samples sector27.left 98304 32768 = true := by decide +kernel
theorem tiles139AAAACBA_ok : tiles139AAAACBA.ok sector139 12288 8192 2048 x139.left.left.left.left.right.right.left y139.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles91AABD_ok : tiles91AABD.ok sector91 49152 16384 16384 x91.left.left.right.right y91.left.left.left.right = true := by decide +kernel
theorem tiles75AABA_ok : tiles75AABA.ok sector75 32768 0 16384 x75.left.left.right.left y75.left.left.left.left = true := by decide +kernel
theorem x59LLL_ok : x59.left.left.left.ok sub120Knots samples sector59.left 0 32768 = true := by decide +kernel
theorem tiles91ABADD_ok : tiles91ABADD.ok sector91 90112 24576 8192 x91.left.right.left.right.right y91.left.left.left.right.right = true := by decide +kernel
theorem tiles123AABD_ok : tiles123AABD.ok sector123 49152 16384 16384 x123.left.left.right.right y123.left.left.left.right = true := by decide +kernel
theorem tiles123ABBC_ok : tiles123ABBC.ok sector123 81920 32768 16384 x123.left.right.left.right y123.left.left.right.left = true := by decide +kernel
theorem y155_head : rootCheck sector155.right 0 262144 y155 = true := by decide +kernel
theorem y155LLRRL_head : rootCheck sector155.right 49152 8192 y155.left.left.right.right.left = true := by decide +kernel
theorem y155LLLLL_head : rootCheck sector155.right 0 8192 y155.left.left.left.left.left = true := by decide +kernel
theorem y139LLLLR_head : rootCheck sector139.right 8192 8192 y139.left.left.left.left.right = true := by decide +kernel
theorem y123LLLLR_head : rootCheck sector123.right 8192 8192 y123.left.left.left.left.right = true := by decide +kernel
theorem x155LLRRR_head : rootCheck sector155.left 57344 8192 x155.left.left.right.right.right = true := by decide +kernel
theorem x155LLLLL_head : rootCheck sector155.left 0 8192 x155.left.left.left.left.left = true := by decide +kernel
theorem tiles107ABBCC_ok : tiles107ABBCC.ok sector107 90112 32768 8192 x107.left.right.left.right.right y107.left.left.right.left.left = true := by decide +kernel
theorem x139LLL_head : rootCheck sector139.left 0 32768 x139.left.left.left = true := by decide +kernel
theorem y91_head : rootCheck sector91.right 0 262144 y91 = true := by decide +kernel
theorem y91L_head : rootCheck sector91.right 0 131072 y91.left = true := by decide +kernel
theorem x123LRLLR_head : rootCheck sector123.left 73728 8192 x123.left.right.left.left.right = true := by decide +kernel
theorem tiles75AABC_ok : tiles75AABC.ok sector75 49152 0 16384 x75.left.left.right.right y75.left.left.left.left = true := by decide +kernel
theorem x107LRLR_head : rootCheck sector107.left 81920 16384 x107.left.right.left.right = true := by decide +kernel
theorem x107LLLRR_head : rootCheck sector107.left 24576 8192 x107.left.left.left.right.right = true := by decide +kernel
theorem tiles155AACBD_ok : tiles155AACBD.ok sector155 57344 40960 8192 x155.left.left.right.right.right y155.left.left.right.left.right = true := by decide +kernel
theorem x91LRL_head : rootCheck sector91.left 65536 32768 x91.left.right.left = true := by decide +kernel
theorem tiles123AABBD_ok : tiles123AABBD.ok sector123 40960 24576 8192 x123.left.left.right.left.right y123.left.left.left.right.right = true := by decide +kernel
theorem x75LRLR_head : rootCheck sector75.left 81920 16384 x75.left.right.left.right = true := by decide +kernel
theorem x59L_head : rootCheck sector59.left 0 131072 x59.left = true := by decide +kernel
theorem x59LRR_head : rootCheck sector59.left 98304 32768 x59.left.right.right = true := by decide +kernel
theorem x43L_head : rootCheck sector43.left 0 131072 x43.left = true := by decide +kernel
theorem tiles91AAABB_ok : tiles91AAABB.ok sector91 16384 8192 8192 x91.left.left.left.right.left y91.left.left.left.left.right = true := by decide +kernel
theorem tiles139C_ok : tiles139C.ok sector139 131072 131072 131072 x139.right y139.right = true := by decide +kernel
theorem tiles91ABADC_ok : tiles91ABADC.ok sector91 90112 16384 8192 x91.left.right.left.right.right y91.left.left.left.right.left = true := by decide +kernel
theorem tiles75ABCC_ok : tiles75ABCC.ok sector75 114688 0 16384 x75.left.right.right.right y75.left.left.left.left = true := by decide +kernel
theorem tiles59AC_ok : tiles59AC.ok sector59 65536 65536 65536 x59.left.right y59.left.right = true := by decide +kernel
theorem tiles155ABBD_ok : tiles155ABBD.ok sector155 81920 49152 16384 x155.left.right.left.right y155.left.left.right.right = true := by decide +kernel
theorem tiles155AAAACBBB_ok : tiles155AAAACBBB.ok sector155 12288 11264 1024 x155.left.left.left.left.right.right.left.left y155.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles139AABC_ok : tiles139AABC.ok sector139 49152 0 16384 x139.left.left.right.right y139.left.left.left.left = true := by decide +kernel
theorem tiles123ABA_ok : tiles123ABA.ok sector123 65536 0 32768 x123.left.right.left y123.left.left.left = true := by decide +kernel
theorem tiles107ABC_ok : tiles107ABC.ok sector107 98304 0 32768 x107.left.right.right y107.left.left.left = true := by decide +kernel
theorem tiles107AAABBB_ok : tiles107AAABBB.ok sector107 16384 12288 4096 x107.left.left.left.right.left.left y107.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
