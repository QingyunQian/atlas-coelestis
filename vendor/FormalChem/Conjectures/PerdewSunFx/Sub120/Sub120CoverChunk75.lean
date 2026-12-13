import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y155LLLLRLRL_ok : y155.left.left.left.left.right.left.right.left.ok sub120Knots samples sector155.right 10240 1024 = true := by decide +kernel
theorem x155LLLLRRLL_ok : x155.left.left.left.left.right.right.left.left.ok sub120Knots samples sector155.left 12288 1024 = true := by decide +kernel
theorem y155LLRLR_ok : y155.left.left.right.left.right.ok sub120Knots samples sector155.right 40960 8192 = true := by decide +kernel
theorem y107LLLLRLL_ok : y107.left.left.left.left.right.left.left.ok sub120Knots samples sector107.right 8192 2048 = true := by decide +kernel
theorem y139LLLLL_ok : y139.left.left.left.left.left.ok sub120Knots samples sector139.right 0 8192 = true := by decide +kernel
theorem x139LRLLR_ok : x139.left.right.left.left.right.ok sub120Knots samples sector139.left 73728 8192 = true := by decide +kernel
theorem x139LLRLR_ok : x139.left.left.right.left.right.ok sub120Knots samples sector139.left 40960 8192 = true := by decide +kernel
theorem x123LLRRL_ok : x123.left.left.right.right.left.ok sub120Knots samples sector123.left 49152 8192 = true := by decide +kernel
theorem x139LLLLRRL_ok : x139.left.left.left.left.right.right.left.ok sub120Knots samples sector139.left 12288 2048 = true := by decide +kernel
theorem x123LLLRLLL_ok : x123.left.left.left.right.left.left.left.ok sub120Knots samples sector123.left 16384 2048 = true := by decide +kernel
theorem x91R_ok : x91.right.ok sub120Knots samples sector91.left 131072 131072 = true := by decide +kernel
theorem x91LLRRR_ok : x91.left.left.right.right.right.ok sub120Knots samples sector91.left 57344 8192 = true := by decide +kernel
theorem y123LLLLRR_ok : y123.left.left.left.left.right.right.ok sub120Knots samples sector123.right 12288 4096 = true := by decide +kernel
theorem x43R_ok : x43.right.ok sub120Knots samples sector43.left 131072 131072 = true := by decide +kernel
theorem y123LLRLLL_ok : y123.left.left.right.left.left.left.ok sub120Knots samples sector123.right 32768 4096 = true := by decide +kernel
theorem x75LLRLR_ok : x75.left.left.right.left.right.ok sub120Knots samples sector75.left 40960 8192 = true := by decide +kernel
theorem tiles139AAAB_ok : tiles139AAAB.ok sector139 16384 0 16384 x139.left.left.left.right y139.left.left.left.left = true := by decide +kernel
theorem x75LLL_ok : x75.left.left.left.ok sub120Knots samples sector75.left 0 32768 = true := by decide +kernel
theorem tiles107AAABBC_ok : tiles107AAABBC.ok sector107 20480 8192 4096 x107.left.left.left.right.left.right y107.left.left.left.left.right.left = true := by decide +kernel
theorem y107LR_ok : y107.left.right.ok sub120Knots samples sector107.right 65536 65536 = true := by decide +kernel
theorem tiles91ABAB_ok : tiles91ABAB.ok sector91 65536 16384 16384 x91.left.right.left.left y91.left.left.left.right = true := by decide +kernel
theorem tiles91AABA_ok : tiles91AABA.ok sector91 32768 0 16384 x91.left.left.right.left y91.left.left.left.left = true := by decide +kernel
theorem tiles155AAB_ok : tiles155AAB.ok sector155 32768 0 32768 x155.left.left.right y155.left.left.left = true := by decide +kernel
theorem tiles59ABC_ok : tiles59ABC.ok sector59 98304 0 32768 x59.left.right.right y59.left.left.left = true := by decide +kernel
theorem tiles27A_ok : tiles27A.ok sector27 0 0 131072 x27.left y27.left = true := by decide +kernel
theorem tiles155ABBBB_ok : tiles155ABBBB.ok sector155 65536 57344 8192 x155.left.right.left.left.left y155.left.left.right.right.right = true := by decide +kernel
theorem tiles155ABBBA_ok : tiles155ABBBA.ok sector155 65536 49152 8192 x155.left.right.left.left.left y155.left.left.right.right.left = true := by decide +kernel
theorem y155LL_head : rootCheck sector155.right 0 65536 y155.left.left = true := by decide +kernel
theorem y155LLLR_head : rootCheck sector155.right 16384 16384 y155.left.left.left.right = true := by decide +kernel
theorem y139LLR_head : rootCheck sector139.right 32768 32768 y139.left.left.right = true := by decide +kernel
theorem tiles123AAAA_ok : tiles123AAAA.ok sector123 0 0 16384 x123.left.left.left.left y123.left.left.left.left = true := by decide +kernel
theorem x155LR_head : rootCheck sector155.left 65536 65536 x155.left.right = true := by decide +kernel
theorem x155LLLR_head : rootCheck sector155.left 16384 16384 x155.left.left.left.right = true := by decide +kernel
theorem y107LL_head : rootCheck sector107.right 0 65536 y107.left.left = true := by decide +kernel
theorem y107LLLR_head : rootCheck sector107.right 16384 16384 y107.left.left.left.right = true := by decide +kernel
theorem x139LRLL_head : rootCheck sector139.left 65536 16384 x139.left.right.left.left = true := by decide +kernel
theorem x139LLLLR_head : rootCheck sector139.left 8192 8192 x139.left.left.left.left.right = true := by decide +kernel
theorem y91LLLL_head : rootCheck sector91.right 0 16384 y91.left.left.left.left = true := by decide +kernel
theorem x123LLRR_head : rootCheck sector123.left 49152 16384 x123.left.left.right.right = true := by decide +kernel
theorem y75LL_head : rootCheck sector75.right 0 65536 y75.left.left = true := by decide +kernel
theorem x107_head : rootCheck sector107.left 0 262144 x107 = true := by decide +kernel
theorem x107LL_head : rootCheck sector107.left 0 65536 x107.left.left = true := by decide +kernel
theorem tiles139AC_ok : tiles139AC.ok sector139 65536 65536 65536 x139.left.right y139.left.right = true := by decide +kernel
theorem x91LLL_head : rootCheck sector91.left 0 32768 x91.left.left.left = true := by decide +kernel
theorem y43LLL_head : rootCheck sector43.right 0 32768 y43.left.left.left = true := by decide +kernel
theorem x75LRR_head : rootCheck sector75.left 98304 32768 x75.left.right.right = true := by decide +kernel
theorem tiles139AACA_ok : tiles139AACA.ok sector139 32768 32768 16384 x139.left.left.right.left y139.left.left.right.left = true := by decide +kernel
theorem tiles155AAAAB_ok : tiles155AAAAB.ok sector155 8192 0 8192 x155.left.left.left.left.right y155.left.left.left.left.left = true := by decide +kernel
theorem x43LRR_head : rootCheck sector43.left 98304 32768 x43.left.right.right = true := by decide +kernel
theorem tiles155C_ok : tiles155C.ok sector155 131072 131072 131072 x155.right y155.right = true := by decide +kernel
theorem x11_head : rootCheck sector11.left 0 262144 x11 = true := by decide +kernel
theorem tiles91ABADA_ok : tiles91ABADA.ok sector91 81920 16384 8192 x91.left.right.left.right.left y91.left.left.left.right.left = true := by decide +kernel
theorem tiles75ABCBC_ok : tiles75ABCBC.ok sector75 106496 16384 8192 x75.left.right.right.left.right y75.left.left.left.right.left = true := by decide +kernel
theorem tiles59ABD_ok : tiles59ABD.ok sector59 98304 32768 32768 x59.left.right.right y59.left.left.right = true := by decide +kernel
theorem tiles155ABBC_ok : tiles155ABBC.ok sector155 81920 32768 16384 x155.left.right.left.right y155.left.left.right.left = true := by decide +kernel
theorem tiles139ABD_ok : tiles139ABD.ok sector139 98304 32768 32768 x139.left.right.right y139.left.left.right = true := by decide +kernel
theorem tiles139AABBC_ok : tiles139AABBC.ok sector139 40960 16384 8192 x139.left.left.right.left.right y139.left.left.left.right.left = true := by decide +kernel
theorem tiles123AABC_ok : tiles123AABC.ok sector123 49152 0 16384 x123.left.left.right.right y123.left.left.left.left = true := by decide +kernel
theorem tiles107ABBD_ok : tiles107ABBD.ok sector107 81920 49152 16384 x107.left.right.left.right y107.left.left.right.right = true := by decide +kernel
theorem y91R_ok : y91.right.ok sub120Knots samples sector91.right 131072 131072 = true := by decide +kernel
theorem y107R_ok : y107.right.ok sub120Knots samples sector107.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
