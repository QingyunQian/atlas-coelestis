import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y126LLRLL_ok : y126.left.left.right.left.left.ok sub120Knots samples sector126.right 32768 8192 = true := by decide +kernel
theorem x158LLRRL_ok : x158.left.left.right.right.left.ok sub120Knots samples sector158.left 49152 8192 = true := by decide +kernel
theorem x126LRLLL_ok : x126.left.right.left.left.left.ok sub120Knots samples sector126.left 65536 8192 = true := by decide +kernel
theorem y126LLLLRLR_ok : y126.left.left.left.left.right.left.right.ok sub120Knots samples sector126.right 10240 2048 = true := by decide +kernel
theorem x158LLLRLL_ok : x158.left.left.left.right.left.left.ok sub120Knots samples sector158.left 16384 4096 = true := by decide +kernel
theorem y142LLRLR_ok : y142.left.left.right.left.right.ok sub120Knots samples sector142.right 40960 8192 = true := by decide +kernel
theorem x78LLRLL_ok : x78.left.left.right.left.left.ok sub120Knots samples sector78.left 32768 8192 = true := by decide +kernel
theorem x142LLLLL_ok : x142.left.left.left.left.left.ok sub120Knots samples sector142.left 0 8192 = true := by decide +kernel
theorem y94LLLRL_ok : y94.left.left.left.right.left.ok sub120Knots samples sector94.right 16384 8192 = true := by decide +kernel
theorem x158LRLLR_ok : x158.left.right.left.left.right.ok sub120Knots samples sector158.left 73728 8192 = true := by decide +kernel
theorem x78LRRR_ok : x78.left.right.right.right.ok sub120Knots samples sector78.left 114688 16384 = true := by decide +kernel
theorem x94LRLLR_ok : x94.left.right.left.left.right.ok sub120Knots samples sector94.left 73728 8192 = true := by decide +kernel
theorem x78LLL_ok : x78.left.left.left.ok sub120Knots samples sector78.left 0 32768 = true := by decide +kernel
theorem y110LLRR_ok : y110.left.left.right.right.ok sub120Knots samples sector110.right 49152 16384 = true := by decide +kernel
theorem sector142_ok : sector142.ok ends = true := by decide +kernel
theorem x158LLLRRL_ok : x158.left.left.left.right.right.left.ok sub120Knots samples sector158.left 24576 4096 = true := by decide +kernel
theorem tiles126AAABBA_ok : tiles126AAABBA.ok sector126 16384 8192 4096 x126.left.left.left.right.left.left y126.left.left.left.left.right.left = true := by decide +kernel
theorem x46LRRL_ok : x46.left.right.right.left.ok sub120Knots samples sector46.left 98304 16384 = true := by decide +kernel
theorem tiles142AAAACBD_ok : tiles142AAAACBD.ok sector142 14336 10240 2048 x142.left.left.left.left.right.right.right y142.left.left.left.left.right.left.right = true := by decide +kernel
theorem y158R_ok : y158.right.ok sub120Knots samples sector158.right 131072 131072 = true := by decide +kernel
theorem tiles110ABBCDC_ok : tiles110ABBCDC.ok sector110 94208 40960 4096 x110.left.right.left.right.right.right y110.left.left.right.left.right.left = true := by decide +kernel
theorem tiles110ABDA_ok : tiles110ABDA.ok sector110 98304 32768 16384 x110.left.right.right.left y110.left.left.right.left = true := by decide +kernel
theorem tiles158AAACAA_ok : tiles158AAACAA.ok sector158 16384 16384 4096 x158.left.left.left.right.left.left y158.left.left.left.right.left.left = true := by decide +kernel
theorem tiles94ABDA_ok : tiles94ABDA.ok sector94 98304 32768 16384 x94.left.right.right.left y94.left.left.right.left = true := by decide +kernel
theorem tiles110AABBC_ok : tiles110AABBC.ok sector110 40960 16384 8192 x110.left.left.right.left.right y110.left.left.left.right.left = true := by decide +kernel
theorem tiles126ABBAA_ok : tiles126ABBAA.ok sector126 65536 32768 8192 x126.left.right.left.left.left y126.left.left.right.left.left = true := by decide +kernel
theorem tiles110AAABBA_ok : tiles110AAABBA.ok sector110 16384 8192 4096 x110.left.left.left.right.left.left y110.left.left.left.left.right.left = true := by decide +kernel
theorem y158LLLR_head : rootCheck sector158.right 16384 16384 y158.left.left.left.right = true := by decide +kernel
theorem y142_head : rootCheck sector142.right 0 262144 y142 = true := by decide +kernel
theorem y142LLLLRL_head : rootCheck sector142.right 8192 4096 y142.left.left.left.left.right.left = true := by decide +kernel
theorem y126LLL_head : rootCheck sector126.right 0 32768 y126.left.left.left = true := by decide +kernel
theorem x158LL_head : rootCheck sector158.left 0 65536 x158.left.left = true := by decide +kernel
theorem x158LLLL_head : rootCheck sector158.left 0 16384 x158.left.left.left.left = true := by decide +kernel
theorem y110L_head : rootCheck sector110.right 0 131072 y110.left = true := by decide +kernel
theorem y110LLLLR_head : rootCheck sector110.right 8192 8192 y110.left.left.left.left.right = true := by decide +kernel
theorem x142LLRR_head : rootCheck sector142.left 49152 16384 x142.left.left.right.right = true := by decide +kernel
theorem tiles158AACAA_ok : tiles158AACAA.ok sector158 32768 32768 8192 x158.left.left.right.left.left y158.left.left.right.left.left = true := by decide +kernel
theorem x126_head : rootCheck sector126.left 0 262144 x126 = true := by decide +kernel
theorem x126LLRR_head : rootCheck sector126.left 49152 16384 x126.left.left.right.right = true := by decide +kernel
theorem y78LLL_head : rootCheck sector78.right 0 32768 y78.left.left.left = true := by decide +kernel
theorem x110LRLL_head : rootCheck sector110.left 65536 16384 x110.left.right.left.left = true := by decide +kernel
theorem tiles142AAAAA_ok : tiles142AAAAA.ok sector142 0 0 8192 x142.left.left.left.left.left y142.left.left.left.left.left = true := by decide +kernel
theorem x94_head : rootCheck sector94.left 0 262144 x94 = true := by decide +kernel
theorem x94LR_head : rootCheck sector94.left 65536 65536 x94.left.right = true := by decide +kernel
theorem x94LLLR_head : rootCheck sector94.left 16384 16384 x94.left.left.left.right = true := by decide +kernel
theorem tiles110ABBAA_ok : tiles110ABBAA.ok sector110 65536 32768 8192 x110.left.right.left.left.left y110.left.left.right.left.left = true := by decide +kernel
theorem tiles142ABBA_ok : tiles142ABBA.ok sector142 65536 32768 16384 x142.left.right.left.left y142.left.left.right.left = true := by decide +kernel
theorem tiles94AAABB_ok : tiles94AAABB.ok sector94 16384 8192 8192 x94.left.left.left.right.left y94.left.left.left.left.right = true := by decide +kernel
theorem x46_head : rootCheck sector46.left 0 262144 x46 = true := by decide +kernel
theorem tiles94AAABA_ok : tiles94AAABA.ok sector94 16384 0 8192 x94.left.left.left.right.left y94.left.left.left.left.left = true := by decide +kernel
theorem tiles142C_ok : tiles142C.ok sector142 131072 131072 131072 x142.right y142.right = true := by decide +kernel
theorem tiles94C_ok : tiles94C.ok sector94 131072 131072 131072 x94.right y94.right = true := by decide +kernel
theorem tiles94ABAA_ok : tiles94ABAA.ok sector94 65536 0 16384 x94.left.right.left.left y94.left.left.left.left = true := by decide +kernel
theorem tiles78ABCA_ok : tiles78ABCA.ok sector78 98304 0 16384 x78.left.right.right.left y78.left.left.left.left = true := by decide +kernel
theorem tiles46C_ok : tiles46C.ok sector46 131072 131072 131072 x46.right y46.right = true := by decide +kernel
theorem tiles158ABBBC_ok : tiles158ABBBC.ok sector158 73728 49152 8192 x158.left.right.left.left.right y158.left.left.right.right.left = true := by decide +kernel
theorem tiles142ABBC_ok : tiles142ABBC.ok sector142 81920 32768 16384 x142.left.right.left.right y142.left.left.right.left = true := by decide +kernel
theorem tiles142AAAACBB_ok : tiles142AAAACBB.ok sector142 12288 10240 2048 x142.left.left.left.left.right.right.left y142.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles126AAABBB_ok : tiles126AAABBB.ok sector126 16384 12288 4096 x126.left.left.left.right.left.left y126.left.left.left.left.right.right = true := by decide +kernel
theorem tiles110ABBAB_ok : tiles110ABBAB.ok sector110 65536 40960 8192 x110.left.right.left.left.left y110.left.left.right.left.right = true := by decide +kernel
theorem y94R_ok : y94.right.ok sub120Knots samples sector94.right 131072 131072 = true := by decide +kernel
theorem y126R_ok : y126.right.ok sub120Knots samples sector126.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
