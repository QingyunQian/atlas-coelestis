import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x139LLLRLL_ok : x139.left.left.left.right.left.left.ok sub120Knots samples sector139.left 16384 4096 = true := by decide +kernel
theorem x155LLLRR_ok : x155.left.left.left.right.right.ok sub120Knots samples sector155.left 24576 8192 = true := by decide +kernel
theorem x155LLRRRL_ok : x155.left.left.right.right.right.left.ok sub120Knots samples sector155.left 57344 4096 = true := by decide +kernel
theorem x155LLLRLR_ok : x155.left.left.left.right.left.right.ok sub120Knots samples sector155.left 20480 4096 = true := by decide +kernel
theorem y155LLLRR_ok : y155.left.left.left.right.right.ok sub120Knots samples sector155.right 24576 8192 = true := by decide +kernel
theorem x155LLRRL_ok : x155.left.left.right.right.left.ok sub120Knots samples sector155.left 49152 8192 = true := by decide +kernel
theorem y155LLRLLL_ok : y155.left.left.right.left.left.left.ok sub120Knots samples sector155.right 32768 4096 = true := by decide +kernel
theorem x123LLLRR_ok : x123.left.left.left.right.right.ok sub120Knots samples sector123.left 24576 8192 = true := by decide +kernel
theorem x75LRRLL_ok : x75.left.right.right.left.left.ok sub120Knots samples sector75.left 98304 8192 = true := by decide +kernel
theorem x107LLRRR_ok : x107.left.left.right.right.right.ok sub120Knots samples sector107.left 57344 8192 = true := by decide +kernel
theorem x75LLRLL_ok : x75.left.left.right.left.left.ok sub120Knots samples sector75.left 32768 8192 = true := by decide +kernel
theorem x91LRRLL_ok : x91.left.right.right.left.left.ok sub120Knots samples sector91.left 98304 8192 = true := by decide +kernel
theorem x75LRRLR_ok : x75.left.right.right.left.right.ok sub120Knots samples sector75.left 106496 8192 = true := by decide +kernel
theorem sector59_ok : sector59.ok ends = true := by decide +kernel
theorem x139R_ok : x139.right.ok sub120Knots samples sector139.left 131072 131072 = true := by decide +kernel
theorem x59LLRL_ok : x59.left.left.right.left.ok sub120Knots samples sector59.left 32768 16384 = true := by decide +kernel
theorem y155LLLLLR_ok : y155.left.left.left.left.left.right.ok sub120Knots samples sector155.right 4096 4096 = true := by decide +kernel
theorem x75LRLRR_ok : x75.left.right.left.right.right.ok sub120Knots samples sector75.left 90112 8192 = true := by decide +kernel
theorem y43LLLR_ok : y43.left.left.left.right.ok sub120Knots samples sector43.right 16384 16384 = true := by decide +kernel
theorem tiles155AAAACBBD_ok : tiles155AAAACBBD.ok sector155 13312 11264 1024 x155.left.left.left.left.right.right.left.right y155.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles139AACBD_ok : tiles139AACBD.ok sector139 57344 40960 8192 x139.left.left.right.right.right y139.left.left.right.left.right = true := by decide +kernel
theorem x11R_ok : x11.right.ok sub120Knots samples sector11.left 131072 131072 = true := by decide +kernel
theorem tiles139ABBD_ok : tiles139ABBD.ok sector139 81920 49152 16384 x139.left.right.left.right y139.left.left.right.right = true := by decide +kernel
theorem tiles75ABCBD_ok : tiles75ABCBD.ok sector75 106496 24576 8192 x75.left.right.right.left.right y75.left.left.left.right.right = true := by decide +kernel
theorem tiles75ABAD_ok : tiles75ABAD.ok sector75 81920 16384 16384 x75.left.right.left.right y75.left.left.left.right = true := by decide +kernel
theorem tiles155AAAAA_ok : tiles155AAAAA.ok sector155 0 0 8192 x155.left.left.left.left.left y155.left.left.left.left.left = true := by decide +kernel
theorem tiles155AAAACC_ok : tiles155AAAACC.ok sector155 12288 12288 4096 x155.left.left.left.left.right.right y155.left.left.left.left.right.right = true := by decide +kernel
theorem tiles59B_ok : tiles59B.ok sector59 131072 0 131072 x59.right y59.left = true := by decide +kernel
theorem y155LLLRL_head : rootCheck sector155.right 16384 8192 y155.left.left.left.right.left = true := by decide +kernel
theorem y139LLRR_head : rootCheck sector139.right 49152 16384 y139.left.left.right.right = true := by decide +kernel
theorem y123_head : rootCheck sector123.right 0 262144 y123 = true := by decide +kernel
theorem y123LLRLL_head : rootCheck sector123.right 32768 8192 y123.left.left.right.left.left = true := by decide +kernel
theorem x155LRLL_head : rootCheck sector155.left 65536 16384 x155.left.right.left.left = true := by decide +kernel
theorem x155LLLL_head : rootCheck sector155.left 0 16384 x155.left.left.left.left = true := by decide +kernel
theorem y107LLLL_head : rootCheck sector107.right 0 16384 y107.left.left.left.left = true := by decide +kernel
theorem x139LL_head : rootCheck sector139.left 0 65536 x139.left.left = true := by decide +kernel
theorem x139LLLLRR_head : rootCheck sector139.left 12288 4096 x139.left.left.left.left.right.right = true := by decide +kernel
theorem y91LLLLR_head : rootCheck sector91.right 8192 8192 y91.left.left.left.left.right = true := by decide +kernel
theorem x123LLRL_head : rootCheck sector123.left 32768 16384 x123.left.left.right.left = true := by decide +kernel
theorem y75LLL_head : rootCheck sector75.right 0 32768 y75.left.left.left = true := by decide +kernel
theorem x107L_head : rootCheck sector107.left 0 131072 x107.left = true := by decide +kernel
theorem x107LLR_head : rootCheck sector107.left 32768 32768 x107.left.left.right = true := by decide +kernel
theorem y59_head : rootCheck sector59.right 0 262144 y59 = true := by decide +kernel
theorem x91LRLL_head : rootCheck sector91.left 65536 16384 x91.left.right.left.left = true := by decide +kernel
theorem tiles75AAA_ok : tiles75AAA.ok sector75 0 0 32768 x75.left.left.left y75.left.left.left = true := by decide +kernel
theorem x75LRRL_head : rootCheck sector75.left 98304 16384 x75.left.right.right.left = true := by decide +kernel
theorem tiles123B_ok : tiles123B.ok sector123 131072 0 131072 x123.right y123.left = true := by decide +kernel
theorem tiles107AAAA_ok : tiles107AAAA.ok sector107 0 0 16384 x107.left.left.left.left y107.left.left.left.left = true := by decide +kernel
theorem x43LRL_head : rootCheck sector43.left 65536 32768 x43.left.right.left = true := by decide +kernel
theorem tiles75AABD_ok : tiles75AABD.ok sector75 49152 16384 16384 x75.left.left.right.right y75.left.left.left.right = true := by decide +kernel
theorem tiles139AAAACA_ok : tiles139AAAACA.ok sector139 8192 8192 4096 x139.left.left.left.left.right.left y139.left.left.left.left.right.left = true := by decide +kernel
theorem tiles91ABAC_ok : tiles91ABAC.ok sector91 81920 0 16384 x91.left.right.left.right y91.left.left.left.left = true := by decide +kernel
theorem tiles75ABCBA_ok : tiles75ABCBA.ok sector75 98304 16384 8192 x75.left.right.right.left.left y75.left.left.left.right.left = true := by decide +kernel
theorem tiles59ABB_ok : tiles59ABB.ok sector59 65536 32768 32768 x59.left.right.left y59.left.left.right = true := by decide +kernel
theorem tiles155ABBBC_ok : tiles155ABBBC.ok sector155 73728 49152 8192 x155.left.right.left.left.right y155.left.left.right.right.left = true := by decide +kernel
theorem tiles139ABC_ok : tiles139ABC.ok sector139 98304 0 32768 x139.left.right.right y139.left.left.left = true := by decide +kernel
theorem tiles139AABA_ok : tiles139AABA.ok sector139 32768 0 16384 x139.left.left.right.left y139.left.left.left.left = true := by decide +kernel
theorem tiles123AABBB_ok : tiles123AABBB.ok sector123 32768 24576 8192 x123.left.left.right.left.left y123.left.left.left.right.right = true := by decide +kernel
theorem tiles107ABBCB_ok : tiles107ABBCB.ok sector107 81920 40960 8192 x107.left.right.left.right.left y107.left.left.right.left.right = true := by decide +kernel
theorem y75R_ok : y75.right.ok sub120Knots samples sector75.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
