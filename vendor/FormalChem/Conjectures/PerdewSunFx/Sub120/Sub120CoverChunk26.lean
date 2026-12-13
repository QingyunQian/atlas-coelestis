import Conjectures.PerdewSunFx.Sub120.Sub120CoverData11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y139LLLLRLL_ok : y139.left.left.left.left.right.left.left.ok sub120Knots samples sector139.right 8192 2048 = true := by decide +kernel
theorem y139LLRRL_ok : y139.left.left.right.right.left.ok sub120Knots samples sector139.right 49152 8192 = true := by decide +kernel
theorem y155LLLLRLRR_ok : y155.left.left.left.left.right.left.right.right.ok sub120Knots samples sector155.right 11264 1024 = true := by decide +kernel
theorem x155LLRLRL_ok : x155.left.left.right.left.right.left.ok sub120Knots samples sector155.left 40960 4096 = true := by decide +kernel
theorem y75LLLL_ok : y75.left.left.left.left.ok sub120Knots samples sector75.right 0 16384 = true := by decide +kernel
theorem x155LLRRRR_ok : x155.left.left.right.right.right.right.ok sub120Knots samples sector155.left 61440 4096 = true := by decide +kernel
theorem y155LLRLLR_ok : y155.left.left.right.left.left.right.ok sub120Knots samples sector155.right 36864 4096 = true := by decide +kernel
theorem x123LLRLL_ok : x123.left.left.right.left.left.ok sub120Knots samples sector123.left 32768 8192 = true := by decide +kernel
theorem x75R_ok : x75.right.ok sub120Knots samples sector75.left 131072 131072 = true := by decide +kernel
theorem x107LRLLL_ok : x107.left.right.left.left.left.ok sub120Knots samples sector107.left 65536 8192 = true := by decide +kernel
theorem y59LLLL_ok : y59.left.left.left.left.ok sub120Knots samples sector59.right 0 16384 = true := by decide +kernel
theorem y75LLLRL_ok : y75.left.left.left.right.left.ok sub120Knots samples sector75.right 16384 8192 = true := by decide +kernel
theorem x107R_ok : x107.right.ok sub120Knots samples sector107.left 131072 131072 = true := by decide +kernel
theorem sector75_ok : sector75.ok ends = true := by decide +kernel
theorem sector107_ok : sector107.ok ends = true := by decide +kernel
theorem x123LRLLRR_ok : x123.left.right.left.left.right.right.ok sub120Knots samples sector123.left 77824 4096 = true := by decide +kernel
theorem x107LLLRRR_ok : x107.left.left.left.right.right.right.ok sub120Knots samples sector107.left 28672 4096 = true := by decide +kernel
theorem x107LRRR_ok : x107.left.right.right.right.ok sub120Knots samples sector107.left 114688 16384 = true := by decide +kernel
theorem tiles139AAAC_ok : tiles139AAAC.ok sector139 16384 16384 16384 x139.left.left.left.right y139.left.left.left.right = true := by decide +kernel
theorem x107LLLRLL_ok : x107.left.left.left.right.left.left.ok sub120Knots samples sector107.left 16384 4096 = true := by decide +kernel
theorem x139LLLLRL_ok : x139.left.left.left.left.right.left.ok sub120Knots samples sector139.left 8192 4096 = true := by decide +kernel
theorem tiles91ABDAA_ok : tiles91ABDAA.ok sector91 98304 32768 8192 x91.left.right.right.left.left y91.left.left.right.left.left = true := by decide +kernel
theorem tiles139AACBA_ok : tiles139AACBA.ok sector139 49152 32768 8192 x139.left.left.right.right.left y139.left.left.right.left.left = true := by decide +kernel
theorem tiles123ABBAD_ok : tiles123ABBAD.ok sector123 73728 40960 8192 x123.left.right.left.left.right y123.left.left.right.left.right = true := by decide +kernel
theorem tiles107AABA_ok : tiles107AABA.ok sector107 32768 0 16384 x107.left.left.right.left y107.left.left.left.left = true := by decide +kernel
theorem tiles123AABBA_ok : tiles123AABBA.ok sector123 32768 16384 8192 x123.left.left.right.left.left y123.left.left.left.right.left = true := by decide +kernel
theorem tiles43B_ok : tiles43B.ok sector43 131072 0 131072 x43.right y43.left = true := by decide +kernel
theorem y139R_ok : y139.right.ok sub120Knots samples sector139.right 131072 131072 = true := by decide +kernel
theorem y155LLRL_head : rootCheck sector155.right 32768 16384 y155.left.left.right.left = true := by decide +kernel
theorem y139_head : rootCheck sector139.right 0 262144 y139 = true := by decide +kernel
theorem y139LLLLRL_head : rootCheck sector139.right 8192 4096 y139.left.left.left.left.right.left = true := by decide +kernel
theorem y123LLLLRL_head : rootCheck sector123.right 8192 4096 y123.left.left.left.left.right.left = true := by decide +kernel
theorem x155LLRL_head : rootCheck sector155.left 32768 16384 x155.left.left.right.left = true := by decide +kernel
theorem tiles139ABBBA_ok : tiles139ABBBA.ok sector139 65536 49152 8192 x139.left.right.left.left.left y139.left.left.right.right.left = true := by decide +kernel
theorem x139_head : rootCheck sector139.left 0 262144 x139 = true := by decide +kernel
theorem x139L_head : rootCheck sector139.left 0 131072 x139.left = true := by decide +kernel
theorem x139LLLR_head : rootCheck sector139.left 16384 16384 x139.left.left.left.right = true := by decide +kernel
theorem y91LL_head : rootCheck sector91.right 0 65536 y91.left.left = true := by decide +kernel
theorem x123LRLLL_head : rootCheck sector123.left 65536 8192 x123.left.right.left.left.left = true := by decide +kernel
theorem tiles123AAABBC_ok : tiles123AAABBC.ok sector123 20480 8192 4096 x123.left.left.left.right.left.right y123.left.left.left.left.right.left = true := by decide +kernel
theorem x107LRLL_head : rootCheck sector107.left 65536 16384 x107.left.right.left.left = true := by decide +kernel
theorem x107LLLRL_head : rootCheck sector107.left 16384 8192 x107.left.left.left.right.left = true := by decide +kernel
theorem x91_head : rootCheck sector91.left 0 262144 x91 = true := by decide +kernel
theorem x91LRR_head : rootCheck sector91.left 98304 32768 x91.left.right.right = true := by decide +kernel
theorem x91LLLR_head : rootCheck sector91.left 16384 16384 x91.left.left.left.right = true := by decide +kernel
theorem x75_head : rootCheck sector75.left 0 262144 x75 = true := by decide +kernel
theorem x75LL_head : rootCheck sector75.left 0 65536 x75.left.left = true := by decide +kernel
theorem tiles139AAAAB_ok : tiles139AAAAB.ok sector139 8192 0 8192 x139.left.left.left.left.right y139.left.left.left.left.left = true := by decide +kernel
theorem tiles107AAABA_ok : tiles107AAABA.ok sector107 16384 0 8192 x107.left.left.left.right.left y107.left.left.left.left.left = true := by decide +kernel
theorem tiles91AAAA_ok : tiles91AAAA.ok sector91 0 0 16384 x91.left.left.left.left y91.left.left.left.left = true := by decide +kernel
theorem tiles91C_ok : tiles91C.ok sector91 131072 131072 131072 x91.right y91.right = true := by decide +kernel
theorem tiles91ABDB_ok : tiles91ABDB.ok sector91 98304 49152 16384 x91.left.right.right.left y91.left.left.right.right = true := by decide +kernel
theorem tiles91AAAC_ok : tiles91AAAC.ok sector91 16384 16384 16384 x91.left.left.left.right y91.left.left.left.right = true := by decide +kernel
theorem tiles75ABAA_ok : tiles75ABAA.ok sector75 65536 0 16384 x75.left.right.left.left y75.left.left.left.left = true := by decide +kernel
theorem tiles43ABB_ok : tiles43ABB.ok sector43 65536 32768 32768 x43.left.right.left y43.left.left.right = true := by decide +kernel
theorem tiles155AACCA_ok : tiles155AACCA.ok sector155 49152 49152 8192 x155.left.left.right.right.left y155.left.left.right.right.left = true := by decide +kernel
theorem tiles139ABA_ok : tiles139ABA.ok sector139 65536 0 32768 x139.left.right.left y139.left.left.left = true := by decide +kernel
theorem tiles123C_ok : tiles123C.ok sector123 131072 131072 131072 x123.right y123.right = true := by decide +kernel
theorem tiles123AAABA_ok : tiles123AAABA.ok sector123 16384 0 8192 x123.left.left.left.right.left y123.left.left.left.left.left = true := by decide +kernel
theorem tiles107AABC_ok : tiles107AABC.ok sector107 49152 0 16384 x107.left.left.right.right y107.left.left.left.left = true := by decide +kernel
theorem y43R_ok : y43.right.ok sub120Knots samples sector43.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
