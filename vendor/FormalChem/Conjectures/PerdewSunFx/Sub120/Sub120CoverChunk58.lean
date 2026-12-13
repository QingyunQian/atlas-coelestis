import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x155LRLLL_ok : x155.left.right.left.left.left.ok sub120Knots samples sector155.left 65536 8192 = true := by decide +kernel
theorem x139LLLLRRRR_ok : x139.left.left.left.left.right.right.right.right.ok sub120Knots samples sector139.left 15360 1024 = true := by decide +kernel
theorem y155LR_ok : y155.left.right.ok sub120Knots samples sector155.right 65536 65536 = true := by decide +kernel
theorem y107LLLRL_ok : y107.left.left.left.right.left.ok sub120Knots samples sector107.right 16384 8192 = true := by decide +kernel
theorem y139LLLRR_ok : y139.left.left.left.right.right.ok sub120Knots samples sector139.right 24576 8192 = true := by decide +kernel
theorem x107LLLRLRR_ok : x107.left.left.left.right.left.right.right.ok sub120Knots samples sector107.left 22528 2048 = true := by decide +kernel
theorem y123LLLLRLL_ok : y123.left.left.left.left.right.left.left.ok sub120Knots samples sector123.right 8192 2048 = true := by decide +kernel
theorem x123LRLRL_ok : x123.left.right.left.right.left.ok sub120Knots samples sector123.left 81920 8192 = true := by decide +kernel
theorem y91LLLRR_ok : y91.left.left.left.right.right.ok sub120Knots samples sector91.right 24576 8192 = true := by decide +kernel
theorem x155LRLLR_ok : x155.left.right.left.left.right.ok sub120Knots samples sector155.left 73728 8192 = true := by decide +kernel
theorem x91LRLLR_ok : x91.left.right.left.left.right.ok sub120Knots samples sector91.left 73728 8192 = true := by decide +kernel
theorem y43LLLL_ok : y43.left.left.left.left.ok sub120Knots samples sector43.right 0 16384 = true := by decide +kernel
theorem y107LLLLRR_ok : y107.left.left.left.left.right.right.ok sub120Knots samples sector107.right 12288 4096 = true := by decide +kernel
theorem sector27_ok : sector27.ok ends = true := by decide +kernel
theorem x139LLRRRL_ok : x139.left.left.right.right.right.left.ok sub120Knots samples sector139.left 57344 4096 = true := by decide +kernel
theorem x59LRRL_ok : x59.left.right.right.left.ok sub120Knots samples sector59.left 98304 16384 = true := by decide +kernel
theorem y75LLR_ok : y75.left.left.right.ok sub120Knots samples sector75.right 32768 32768 = true := by decide +kernel
theorem x155R_ok : x155.right.ok sub120Knots samples sector155.left 131072 131072 = true := by decide +kernel
theorem x43LRLL_ok : x43.left.right.left.left.ok sub120Knots samples sector43.left 65536 16384 = true := by decide +kernel
theorem x155LLLLLR_ok : x155.left.left.left.left.left.right.ok sub120Knots samples sector155.left 4096 4096 = true := by decide +kernel
theorem tiles139ABBBC_ok : tiles139ABBBC.ok sector139 73728 49152 8192 x139.left.right.left.left.right y139.left.left.right.right.left = true := by decide +kernel
theorem tiles155AACABA_ok : tiles155AACABA.ok sector155 40960 32768 4096 x155.left.left.right.left.right.left y155.left.left.right.left.left.left = true := by decide +kernel
theorem tiles91ABADB_ok : tiles91ABADB.ok sector91 81920 24576 8192 x91.left.right.left.right.left y91.left.left.left.right.right = true := by decide +kernel
theorem y91LR_ok : y91.left.right.ok sub120Knots samples sector91.right 65536 65536 = true := by decide +kernel
theorem tiles59AA_ok : tiles59AA.ok sector59 0 0 65536 x59.left.left y59.left.left = true := by decide +kernel
theorem tiles155AC_ok : tiles155AC.ok sector155 65536 65536 65536 x155.left.right y155.left.right = true := by decide +kernel
theorem tiles123AAABD_ok : tiles123AAABD.ok sector123 24576 8192 8192 x123.left.left.left.right.right y123.left.left.left.left.right = true := by decide +kernel
theorem y155L_head : rootCheck sector155.right 0 131072 y155.left = true := by decide +kernel
theorem y155LLL_head : rootCheck sector155.right 0 32768 y155.left.left.left = true := by decide +kernel
theorem y139LL_head : rootCheck sector139.right 0 65536 y139.left.left = true := by decide +kernel
theorem tiles75B_ok : tiles75B.ok sector75 131072 0 131072 x75.right y75.left = true := by decide +kernel
theorem x155L_head : rootCheck sector155.left 0 131072 x155.left = true := by decide +kernel
theorem x155LLL_head : rootCheck sector155.left 0 32768 x155.left.left.left = true := by decide +kernel
theorem y107L_head : rootCheck sector107.right 0 131072 y107.left = true := by decide +kernel
theorem y107LLL_head : rootCheck sector107.right 0 32768 y107.left.left.left = true := by decide +kernel
theorem x139LRL_head : rootCheck sector139.left 65536 32768 x139.left.right.left = true := by decide +kernel
theorem x139LLLL_head : rootCheck sector139.left 0 16384 x139.left.left.left.left = true := by decide +kernel
theorem y91LLLR_head : rootCheck sector91.right 16384 16384 y91.left.left.left.right = true := by decide +kernel
theorem x123LLR_head : rootCheck sector123.left 32768 32768 x123.left.left.right = true := by decide +kernel
theorem y75L_head : rootCheck sector75.right 0 131072 y75.left = true := by decide +kernel
theorem tiles123AAABBD_ok : tiles123AAABBD.ok sector123 20480 12288 4096 x123.left.left.left.right.left.right y123.left.left.left.left.right.right = true := by decide +kernel
theorem x107LLLRLR_head : rootCheck sector107.left 20480 4096 x107.left.left.left.right.left.right = true := by decide +kernel
theorem x91L_head : rootCheck sector91.left 0 131072 x91.left = true := by decide +kernel
theorem x91LRRL_head : rootCheck sector91.left 98304 16384 x91.left.right.right.left = true := by decide +kernel
theorem x91LLLRR_head : rootCheck sector91.left 24576 8192 x91.left.left.left.right.right = true := by decide +kernel
theorem x75LR_head : rootCheck sector75.left 65536 65536 x75.left.right = true := by decide +kernel
theorem x75LLRL_head : rootCheck sector75.left 32768 16384 x75.left.left.right.left = true := by decide +kernel
theorem tiles91AABB_ok : tiles91AABB.ok sector91 32768 16384 16384 x91.left.left.right.left y91.left.left.left.right = true := by decide +kernel
theorem x43LR_head : rootCheck sector43.left 65536 65536 x43.left.right = true := by decide +kernel
theorem tiles123AC_ok : tiles123AC.ok sector123 65536 65536 65536 x123.left.right y123.left.right = true := by decide +kernel
theorem tiles91ABDD_ok : tiles91ABDD.ok sector91 114688 49152 16384 x91.left.right.right.right y91.left.left.right.right = true := by decide +kernel
theorem tiles91ABDAB_ok : tiles91ABDAB.ok sector91 98304 40960 8192 x91.left.right.right.left.left y91.left.left.right.left.right = true := by decide +kernel
theorem tiles75C_ok : tiles75C.ok sector75 131072 131072 131072 x75.right y75.right = true := by decide +kernel
theorem tiles75AABB_ok : tiles75AABB.ok sector75 32768 16384 16384 x75.left.left.right.left y75.left.left.left.right = true := by decide +kernel
theorem tiles155ABD_ok : tiles155ABD.ok sector155 98304 32768 32768 x155.left.right.right y155.left.left.right = true := by decide +kernel
theorem tiles155AACAC_ok : tiles155AACAC.ok sector155 40960 40960 8192 x155.left.left.right.left.right y155.left.left.right.left.right = true := by decide +kernel
theorem tiles139AACBB_ok : tiles139AACBB.ok sector139 49152 40960 8192 x139.left.left.right.right.left y139.left.left.right.left.right = true := by decide +kernel
theorem tiles123ABBB_ok : tiles123ABBB.ok sector123 65536 49152 16384 x123.left.right.left.left y123.left.left.right.right = true := by decide +kernel
theorem tiles107AC_ok : tiles107AC.ok sector107 65536 65536 65536 x107.left.right y107.left.right = true := by decide +kernel
theorem tiles107AAABC_ok : tiles107AAABC.ok sector107 24576 0 8192 x107.left.left.left.right.right y107.left.left.left.left.left = true := by decide +kernel
theorem y123R_ok : y123.right.ok sub120Knots samples sector123.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
