import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y155LLRRLL_ok : y155.left.left.right.right.left.left.ok sub120Knots samples sector155.right 49152 4096 = true := by decide +kernel
theorem y155LLRRR_ok : y155.left.left.right.right.right.ok sub120Knots samples sector155.right 57344 8192 = true := by decide +kernel
theorem x139LLRRRR_ok : x139.left.left.right.right.right.right.ok sub120Knots samples sector139.left 61440 4096 = true := by decide +kernel
theorem y123LLLLRLR_ok : y123.left.left.left.left.right.left.right.ok sub120Knots samples sector123.right 10240 2048 = true := by decide +kernel
theorem x107LRRLL_ok : x107.left.right.right.left.left.ok sub120Knots samples sector107.left 98304 8192 = true := by decide +kernel
theorem x155LLLLRRR_ok : x155.left.left.left.left.right.right.right.ok sub120Knots samples sector155.left 14336 2048 = true := by decide +kernel
theorem y123LLRR_ok : y123.left.left.right.right.ok sub120Knots samples sector123.right 49152 16384 = true := by decide +kernel
theorem x155LLLLRL_ok : x155.left.left.left.left.right.left.ok sub120Knots samples sector155.left 8192 4096 = true := by decide +kernel
theorem y139LLRRR_ok : y139.left.left.right.right.right.ok sub120Knots samples sector139.right 57344 8192 = true := by decide +kernel
theorem x155LLLRLL_ok : x155.left.left.left.right.left.left.ok sub120Knots samples sector155.left 16384 4096 = true := by decide +kernel
theorem x91LLRLR_ok : x91.left.left.right.left.right.ok sub120Knots samples sector91.left 40960 8192 = true := by decide +kernel
theorem x75LRRR_ok : x75.left.right.right.right.ok sub120Knots samples sector75.left 114688 16384 = true := by decide +kernel
theorem y59LLLR_ok : y59.left.left.left.right.ok sub120Knots samples sector59.right 16384 16384 = true := by decide +kernel
theorem sector91_ok : sector91.ok ends = true := by decide +kernel
theorem sector123_ok : sector123.ok ends = true := by decide +kernel
theorem x59LRLL_ok : x59.left.right.left.left.ok sub120Knots samples sector59.left 65536 16384 = true := by decide +kernel
theorem y91LLLLL_ok : y91.left.left.left.left.left.ok sub120Knots samples sector91.right 0 8192 = true := by decide +kernel
theorem x43LRRL_ok : x43.left.right.right.left.ok sub120Knots samples sector43.left 98304 16384 = true := by decide +kernel
theorem tiles91AAABD_ok : tiles91AAABD.ok sector91 24576 8192 8192 x91.left.left.left.right.right y91.left.left.left.left.right = true := by decide +kernel
theorem x27LRL_ok : x27.left.right.left.ok sub120Knots samples sector27.left 65536 32768 = true := by decide +kernel
theorem tiles155AAACB_ok : tiles155AAACB.ok sector155 24576 16384 8192 x155.left.left.left.right.right y155.left.left.left.right.left = true := by decide +kernel
theorem x11L_ok : x11.left.ok sub120Knots samples sector11.left 0 131072 = true := by decide +kernel
theorem tiles43ABC_ok : tiles43ABC.ok sector43 98304 0 32768 x43.left.right.right y43.left.left.left = true := by decide +kernel
theorem tiles155AAAACBD_ok : tiles155AAAACBD.ok sector155 14336 10240 2048 x155.left.left.left.left.right.right.right y155.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles155AACABD_ok : tiles155AACABD.ok sector155 45056 36864 4096 x155.left.left.right.left.right.right y155.left.left.right.left.left.right = true := by decide +kernel
theorem tiles75ABCBB_ok : tiles75ABCBB.ok sector75 98304 24576 8192 x75.left.right.right.left.left y75.left.left.left.right.right = true := by decide +kernel
theorem x27LL_ok : x27.left.left.ok sub120Knots samples sector27.left 0 65536 = true := by decide +kernel
theorem tiles155ABBBD_ok : tiles155ABBBD.ok sector155 73728 57344 8192 x155.left.right.left.left.right y155.left.left.right.right.right = true := by decide +kernel
theorem y155LLLLR_head : rootCheck sector155.right 8192 8192 y155.left.left.left.left.right = true := by decide +kernel
theorem y139LLL_head : rootCheck sector139.right 0 32768 y139.left.left.left = true := by decide +kernel
theorem y123LL_head : rootCheck sector123.right 0 65536 y123.left.left = true := by decide +kernel
theorem y123LLLR_head : rootCheck sector123.right 16384 16384 y123.left.left.left.right = true := by decide +kernel
theorem x155LLR_head : rootCheck sector155.left 32768 32768 x155.left.left.right = true := by decide +kernel
theorem x155LLLLRR_head : rootCheck sector155.left 12288 4096 x155.left.left.left.left.right.right = true := by decide +kernel
theorem tiles91B_ok : tiles91B.ok sector91 131072 0 131072 x91.right y91.left = true := by decide +kernel
theorem x139LLRRR_head : rootCheck sector139.left 57344 8192 x139.left.left.right.right.right = true := by decide +kernel
theorem tiles43AA_ok : tiles43AA.ok sector43 0 0 65536 x43.left.left y43.left.left = true := by decide +kernel
theorem x123L_head : rootCheck sector123.left 0 131072 x123.left = true := by decide +kernel
theorem x123LRLR_head : rootCheck sector123.left 81920 16384 x123.left.right.left.right = true := by decide +kernel
theorem x123LLLRL_head : rootCheck sector123.left 16384 8192 x123.left.left.left.right.left = true := by decide +kernel
theorem x107LRRL_head : rootCheck sector107.left 98304 16384 x107.left.right.right.left = true := by decide +kernel
theorem x107LLL_head : rootCheck sector107.left 0 32768 x107.left.left.left = true := by decide +kernel
theorem y59LLL_head : rootCheck sector59.right 0 32768 y59.left.left.left = true := by decide +kernel
theorem x91LLRR_head : rootCheck sector91.left 49152 16384 x91.left.left.right.right = true := by decide +kernel
theorem y43L_head : rootCheck sector43.right 0 131072 y43.left = true := by decide +kernel
theorem tiles139B_ok : tiles139B.ok sector139 131072 0 131072 x139.right y139.left = true := by decide +kernel
theorem tiles107AAABBA_ok : tiles107AAABBA.ok sector107 16384 8192 4096 x107.left.left.left.right.left.left y107.left.left.left.left.right.left = true := by decide +kernel
theorem x59LRL_head : rootCheck sector59.left 65536 32768 x59.left.right.left = true := by decide +kernel
theorem tiles155B_ok : tiles155B.ok sector155 131072 0 131072 x155.right y155.left = true := by decide +kernel
theorem x27L_head : rootCheck sector27.left 0 131072 x27.left = true := by decide +kernel
theorem tiles107ABDB_ok : tiles107ABDB.ok sector107 98304 49152 16384 x107.left.right.right.left y107.left.left.right.right = true := by decide +kernel
theorem tiles91AABC_ok : tiles91AABC.ok sector91 49152 0 16384 x91.left.left.right.right y91.left.left.left.left = true := by decide +kernel
theorem tiles75ABAC_ok : tiles75ABAC.ok sector75 81920 0 16384 x75.left.right.left.right y75.left.left.left.left = true := by decide +kernel
theorem tiles43ABD_ok : tiles43ABD.ok sector43 98304 32768 32768 x43.left.right.right y43.left.left.right = true := by decide +kernel
theorem tiles155AACCC_ok : tiles155AACCC.ok sector155 57344 57344 8192 x155.left.left.right.right.right y155.left.left.right.right.right = true := by decide +kernel
theorem tiles139ABBBB_ok : tiles139ABBBB.ok sector139 65536 57344 8192 x139.left.right.left.left.left y139.left.left.right.right.right = true := by decide +kernel
theorem tiles139AAAACBB_ok : tiles139AAAACBB.ok sector139 12288 10240 2048 x139.left.left.left.left.right.right.left y139.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles123AAABBB_ok : tiles123AAABBB.ok sector123 16384 12288 4096 x123.left.left.left.right.left.left y123.left.left.left.left.right.right = true := by decide +kernel
theorem tiles107AABDC_ok : tiles107AABDC.ok sector107 57344 16384 8192 x107.left.left.right.right.right y107.left.left.left.right.left = true := by decide +kernel
theorem y59LR_ok : y59.left.right.ok sub120Knots samples sector59.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
