import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x155LLLLLL_ok : x155.left.left.left.left.left.left.ok sub120Knots samples sector155.left 0 4096 = true := by decide +kernel
theorem y123LLRLLR_ok : y123.left.left.right.left.left.right.ok sub120Knots samples sector123.right 36864 4096 = true := by decide +kernel
theorem x139LLLLRRRL_ok : x139.left.left.left.left.right.right.right.left.ok sub120Knots samples sector139.left 14336 1024 = true := by decide +kernel
theorem x139LRLR_ok : x139.left.right.left.right.ok sub120Knots samples sector139.left 81920 16384 = true := by decide +kernel
theorem y139LLRLL_ok : y139.left.left.right.left.left.ok sub120Knots samples sector139.right 32768 8192 = true := by decide +kernel
theorem x155LLRLL_ok : x155.left.left.right.left.left.ok sub120Knots samples sector155.left 32768 8192 = true := by decide +kernel
theorem y107LLLLRLR_ok : y107.left.left.left.left.right.left.right.ok sub120Knots samples sector107.right 10240 2048 = true := by decide +kernel
theorem x91LLLRRR_ok : x91.left.left.left.right.right.right.ok sub120Knots samples sector91.left 28672 4096 = true := by decide +kernel
theorem x107LRLLR_ok : x107.left.right.left.left.right.ok sub120Knots samples sector107.left 73728 8192 = true := by decide +kernel
theorem x107LLRLL_ok : x107.left.left.right.left.left.ok sub120Knots samples sector107.left 32768 8192 = true := by decide +kernel
theorem y155LLLLRR_ok : y155.left.left.left.left.right.right.ok sub120Knots samples sector155.right 12288 4096 = true := by decide +kernel
theorem x155LLRLRR_ok : x155.left.left.right.left.right.right.ok sub120Knots samples sector155.left 45056 4096 = true := by decide +kernel
theorem x155LRLR_ok : x155.left.right.left.right.ok sub120Knots samples sector155.left 81920 16384 = true := by decide +kernel
theorem x123R_ok : x123.right.ok sub120Knots samples sector123.left 131072 131072 = true := by decide +kernel
theorem sector139_ok : sector139.ok ends = true := by decide +kernel
theorem x59LRLR_ok : x59.left.right.left.right.ok sub120Knots samples sector59.left 81920 16384 = true := by decide +kernel
theorem tiles139AAAACBDC_ok : tiles139AAAACBDC.ok sector139 15360 10240 1024 x139.left.left.left.left.right.right.right.right y139.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem x43LRLR_ok : x43.left.right.left.right.ok sub120Knots samples sector43.left 81920 16384 = true := by decide +kernel
theorem y107LLRR_ok : y107.left.left.right.right.ok sub120Knots samples sector107.right 49152 16384 = true := by decide +kernel
theorem tiles139AABBD_ok : tiles139AABBD.ok sector139 40960 24576 8192 x139.left.left.right.left.right y139.left.left.left.right.right = true := by decide +kernel
theorem tiles107AAABD_ok : tiles107AAABD.ok sector107 24576 8192 8192 x107.left.left.left.right.right y107.left.left.left.left.right = true := by decide +kernel
theorem tiles91ABDAC_ok : tiles91ABDAC.ok sector91 106496 32768 8192 x91.left.right.right.left.right y91.left.left.right.left.left = true := by decide +kernel
theorem tiles107ABDA_ok : tiles107ABDA.ok sector107 98304 32768 16384 x107.left.right.right.left y107.left.left.right.left = true := by decide +kernel
theorem tiles155AACBB_ok : tiles155AACBB.ok sector155 49152 40960 8192 x155.left.left.right.right.left y155.left.left.right.left.right = true := by decide +kernel
theorem tiles155AAACC_ok : tiles155AAACC.ok sector155 24576 24576 8192 x155.left.left.left.right.right y155.left.left.left.right.right = true := by decide +kernel
theorem tiles11_ok : tiles11.ok sector11 0 0 262144 x11 y11 = true := by decide +kernel
theorem tiles107ABBA_ok : tiles107ABBA.ok sector107 65536 32768 16384 x107.left.right.left.left y107.left.left.right.left = true := by decide +kernel
theorem y155LLR_head : rootCheck sector155.right 32768 32768 y155.left.left.right = true := by decide +kernel
theorem y155LLLL_head : rootCheck sector155.right 0 16384 y155.left.left.left.left = true := by decide +kernel
theorem y139LLRL_head : rootCheck sector139.right 32768 16384 y139.left.left.right.left = true := by decide +kernel
theorem y123L_head : rootCheck sector123.right 0 131072 y123.left = true := by decide +kernel
theorem y123LLL_head : rootCheck sector123.right 0 32768 y123.left.left.left = true := by decide +kernel
theorem x155LL_head : rootCheck sector155.left 0 65536 x155.left.left = true := by decide +kernel
theorem x155LLLLR_head : rootCheck sector155.left 8192 8192 x155.left.left.left.left.right = true := by decide +kernel
theorem y107LLLLRL_head : rootCheck sector107.right 8192 4096 y107.left.left.left.left.right.left = true := by decide +kernel
theorem x139LLRR_head : rootCheck sector139.left 49152 16384 x139.left.left.right.right = true := by decide +kernel
theorem tiles91ABDC_ok : tiles91ABDC.ok sector91 114688 32768 16384 x91.left.right.right.right y91.left.left.right.left = true := by decide +kernel
theorem x123_head : rootCheck sector123.left 0 262144 x123 = true := by decide +kernel
theorem x123LRL_head : rootCheck sector123.left 65536 32768 x123.left.right.left = true := by decide +kernel
theorem x123LLLR_head : rootCheck sector123.left 16384 16384 x123.left.left.left.right = true := by decide +kernel
theorem x107LRR_head : rootCheck sector107.left 98304 32768 x107.left.right.right = true := by decide +kernel
theorem x107LLRL_head : rootCheck sector107.left 32768 16384 x107.left.left.right.left = true := by decide +kernel
theorem y59LL_head : rootCheck sector59.right 0 65536 y59.left.left = true := by decide +kernel
theorem x91LLR_head : rootCheck sector91.left 32768 32768 x91.left.left.right = true := by decide +kernel
theorem y43_head : rootCheck sector43.right 0 262144 y43 = true := by decide +kernel
theorem tiles155AAAACBA_ok : tiles155AAAACBA.ok sector155 12288 8192 2048 x155.left.left.left.left.right.right.left y155.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles123AABBC_ok : tiles123AABBC.ok sector123 40960 16384 8192 x123.left.left.right.left.right y123.left.left.left.right.left = true := by decide +kernel
theorem x59LLR_head : rootCheck sector59.left 32768 32768 x59.left.left.right = true := by decide +kernel
theorem tiles139AAAACBDD_ok : tiles139AAAACBDD.ok sector139 15360 11264 1024 x139.left.left.left.left.right.right.right.right y139.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem x27_head : rootCheck sector27.left 0 262144 x27 = true := by decide +kernel
theorem tiles123ABBAC_ok : tiles123ABBAC.ok sector123 73728 32768 8192 x123.left.right.left.left.right y123.left.left.right.left.left = true := by decide +kernel
theorem tiles91AAC_ok : tiles91AAC.ok sector91 32768 32768 32768 x91.left.left.right y91.left.left.right = true := by decide +kernel
theorem tiles75ABB_ok : tiles75ABB.ok sector75 65536 32768 32768 x75.left.right.left y75.left.left.right = true := by decide +kernel
theorem tiles43AC_ok : tiles43AC.ok sector43 65536 65536 65536 x43.left.right y43.left.right = true := by decide +kernel
theorem tiles155ABA_ok : tiles155ABA.ok sector155 65536 0 32768 x155.left.right.left y155.left.left.left = true := by decide +kernel
theorem tiles139ABBBD_ok : tiles139ABBBD.ok sector139 73728 57344 8192 x139.left.right.left.left.right y139.left.left.right.right.right = true := by decide +kernel
theorem tiles139AAAACBDB_ok : tiles139AAAACBDB.ok sector139 14336 11264 1024 x139.left.left.left.left.right.right.right.left y139.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles123AAABC_ok : tiles123AAABC.ok sector123 24576 0 8192 x123.left.left.left.right.right y123.left.left.left.left.left = true := by decide +kernel
theorem tiles107AAC_ok : tiles107AAC.ok sector107 32768 32768 32768 x107.left.left.right y107.left.left.right = true := by decide +kernel
theorem y59R_ok : y59.right.ok sub120Knots samples sector59.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
