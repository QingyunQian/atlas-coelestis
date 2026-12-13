import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y123LLRLR_ok : y123.left.left.right.left.right.ok sub120Knots samples sector123.right 40960 8192 = true := by decide +kernel
theorem y139LLLLRLRL_ok : y139.left.left.left.left.right.left.right.left.ok sub120Knots samples sector139.right 10240 1024 = true := by decide +kernel
theorem x123LRLLRL_ok : x123.left.right.left.left.right.left.ok sub120Knots samples sector123.left 73728 4096 = true := by decide +kernel
theorem x107LRLRR_ok : x107.left.right.left.right.right.ok sub120Knots samples sector107.left 90112 8192 = true := by decide +kernel
theorem x91LLLRRL_ok : x91.left.left.left.right.right.left.ok sub120Knots samples sector91.left 24576 4096 = true := by decide +kernel
theorem y75LLLRR_ok : y75.left.left.left.right.right.ok sub120Knots samples sector75.right 24576 8192 = true := by decide +kernel
theorem x139LLRRL_ok : x139.left.left.right.right.left.ok sub120Knots samples sector139.left 49152 8192 = true := by decide +kernel
theorem x123LLRRR_ok : x123.left.left.right.right.right.ok sub120Knots samples sector123.left 57344 8192 = true := by decide +kernel
theorem x91LRRLR_ok : x91.left.right.right.left.right.ok sub120Knots samples sector91.left 106496 8192 = true := by decide +kernel
theorem x123LLLRLR_ok : x123.left.left.left.right.left.right.ok sub120Knots samples sector123.left 20480 4096 = true := by decide +kernel
theorem x123LRLRR_ok : x123.left.right.left.right.right.ok sub120Knots samples sector123.left 90112 8192 = true := by decide +kernel
theorem y123LLLLL_ok : y123.left.left.left.left.left.ok sub120Knots samples sector123.right 0 8192 = true := by decide +kernel
theorem x75LRLL_ok : x75.left.right.left.left.ok sub120Knots samples sector75.left 65536 16384 = true := by decide +kernel
theorem sector155_ok : sector155.ok ends = true := by decide +kernel
theorem x91LRLLL_ok : x91.left.right.left.left.left.ok sub120Knots samples sector91.left 65536 8192 = true := by decide +kernel
theorem x91LLRRL_ok : x91.left.left.right.right.left.ok sub120Knots samples sector91.left 49152 8192 = true := by decide +kernel
theorem x43LRRR_ok : x43.left.right.right.right.ok sub120Knots samples sector43.left 114688 16384 = true := by decide +kernel
theorem tiles155AAACA_ok : tiles155AAACA.ok sector155 16384 16384 8192 x155.left.left.left.right.left y155.left.left.left.right.left = true := by decide +kernel
theorem tiles155AAAACBBA_ok : tiles155AAAACBBA.ok sector155 12288 10240 1024 x155.left.left.left.left.right.right.left.left y155.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem x91LLLRL_ok : x91.left.left.left.right.left.ok sub120Knots samples sector91.left 16384 8192 = true := by decide +kernel
theorem tiles155AACCB_ok : tiles155AACCB.ok sector155 57344 49152 8192 x155.left.left.right.right.right y155.left.left.right.right.left = true := by decide +kernel
theorem x91LLLL_ok : x91.left.left.left.left.ok sub120Knots samples sector91.left 0 16384 = true := by decide +kernel
theorem tiles155AAAB_ok : tiles155AAAB.ok sector155 16384 0 16384 x155.left.left.left.right y155.left.left.left.left = true := by decide +kernel
theorem tiles107ABA_ok : tiles107ABA.ok sector107 65536 0 32768 x107.left.right.left y107.left.left.left = true := by decide +kernel
theorem tiles107ABBCA_ok : tiles107ABBCA.ok sector107 81920 32768 8192 x107.left.right.left.right.left y107.left.left.right.left.left = true := by decide +kernel
theorem tiles107AABDD_ok : tiles107AABDD.ok sector107 57344 24576 8192 x107.left.left.right.right.right y107.left.left.left.right.right = true := by decide +kernel
theorem tiles123ABBD_ok : tiles123ABBD.ok sector123 81920 49152 16384 x123.left.right.left.right y123.left.left.right.right = true := by decide +kernel
theorem tiles75ABAB_ok : tiles75ABAB.ok sector75 65536 16384 16384 x75.left.right.left.left y75.left.left.left.right = true := by decide +kernel
theorem y155LLRLL_head : rootCheck sector155.right 32768 8192 y155.left.left.right.left.left = true := by decide +kernel
theorem y139L_head : rootCheck sector139.right 0 131072 y139.left = true := by decide +kernel
theorem y139LLLLRLR_head : rootCheck sector139.right 10240 2048 y139.left.left.left.left.right.left.right = true := by decide +kernel
theorem x155_head : rootCheck sector155.left 0 262144 x155 = true := by decide +kernel
theorem x155LLRLR_head : rootCheck sector155.left 40960 8192 x155.left.left.right.left.right = true := by decide +kernel
theorem y107_head : rootCheck sector107.right 0 262144 y107 = true := by decide +kernel
theorem y107LLRL_head : rootCheck sector107.right 32768 16384 y107.left.left.right.left = true := by decide +kernel
theorem x139LR_head : rootCheck sector139.left 65536 65536 x139.left.right = true := by decide +kernel
theorem x139LLLRL_head : rootCheck sector139.left 16384 8192 x139.left.left.left.right.left = true := by decide +kernel
theorem y91LLL_head : rootCheck sector91.right 0 32768 y91.left.left.left = true := by decide +kernel
theorem x123LL_head : rootCheck sector123.left 0 65536 x123.left.left = true := by decide +kernel
theorem y75_head : rootCheck sector75.right 0 262144 y75 = true := by decide +kernel
theorem tiles91ABB_ok : tiles91ABB.ok sector91 65536 32768 32768 x91.left.right.left y91.left.left.right = true := by decide +kernel
theorem tiles27B_ok : tiles27B.ok sector27 131072 0 131072 x27.right y27.left = true := by decide +kernel
theorem x91LR_head : rootCheck sector91.left 65536 65536 x91.left.right = true := by decide +kernel
theorem x91LRLR_head : rootCheck sector91.left 81920 16384 x91.left.right.left.right = true := by decide +kernel
theorem y43LLR_ok : y43.left.left.right.ok sub120Knots samples sector43.right 32768 32768 = true := by decide +kernel
theorem x75L_head : rootCheck sector75.left 0 131072 x75.left = true := by decide +kernel
theorem x75LLR_head : rootCheck sector75.left 32768 32768 x75.left.left.right = true := by decide +kernel
theorem tiles107ABDD_ok : tiles107ABDD.ok sector107 114688 49152 16384 x107.left.right.right.right y107.left.left.right.right = true := by decide +kernel
theorem tiles155AACABB_ok : tiles155AACABB.ok sector155 40960 36864 4096 x155.left.left.right.left.right.left y155.left.left.right.left.left.right = true := by decide +kernel
theorem tiles75ABD_ok : tiles75ABD.ok sector75 98304 32768 32768 x75.left.right.right y75.left.left.right = true := by decide +kernel
theorem tiles91AC_ok : tiles91AC.ok sector91 65536 65536 65536 x91.left.right y91.left.right = true := by decide +kernel
theorem tiles91ABDAD_ok : tiles91ABDAD.ok sector91 106496 40960 8192 x91.left.right.right.left.right y91.left.left.right.left.right = true := by decide +kernel
theorem tiles91AAABC_ok : tiles91AAABC.ok sector91 24576 0 8192 x91.left.left.left.right.right y91.left.left.left.left.left = true := by decide +kernel
theorem tiles75AAC_ok : tiles75AAC.ok sector75 32768 32768 32768 x75.left.left.right y75.left.left.right = true := by decide +kernel
theorem tiles27C_ok : tiles27C.ok sector27 131072 131072 131072 x27.right y27.right = true := by decide +kernel
theorem tiles155AACBC_ok : tiles155AACBC.ok sector155 57344 32768 8192 x155.left.left.right.right.right y155.left.left.right.left.left = true := by decide +kernel
theorem tiles139AACC_ok : tiles139AACC.ok sector139 49152 49152 16384 x139.left.left.right.right y139.left.left.right.right = true := by decide +kernel
theorem tiles123ABC_ok : tiles123ABC.ok sector123 98304 0 32768 x123.left.right.right y123.left.left.left = true := by decide +kernel
theorem tiles107C_ok : tiles107C.ok sector107 131072 131072 131072 x107.right y107.right = true := by decide +kernel
theorem tiles107AAAC_ok : tiles107AAAC.ok sector107 16384 16384 16384 x107.left.left.left.right y107.left.left.left.right = true := by decide +kernel
theorem y43LR_ok : y43.left.right.ok sub120Knots samples sector43.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
