import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x158LLLLRRLL_ok : x158.left.left.left.left.right.right.left.left.ok sub120Knots samples sector158.left 12288 1024 = true := by decide +kernel
theorem x142LRLLL_ok : x142.left.right.left.left.left.ok sub120Knots samples sector142.left 65536 8192 = true := by decide +kernel
theorem x142LLLLRRRL_ok : x142.left.left.left.left.right.right.right.left.ok sub120Knots samples sector142.left 14336 1024 = true := by decide +kernel
theorem x158LLRLL_ok : x158.left.left.right.left.left.ok sub120Knots samples sector158.left 32768 8192 = true := by decide +kernel
theorem y158LLRRR_ok : y158.left.left.right.right.right.ok sub120Knots samples sector158.right 57344 8192 = true := by decide +kernel
theorem y158LLLLRR_ok : y158.left.left.left.left.right.right.ok sub120Knots samples sector158.right 12288 4096 = true := by decide +kernel
theorem x94LLLRRL_ok : x94.left.left.left.right.right.left.ok sub120Knots samples sector94.left 24576 4096 = true := by decide +kernel
theorem x126LLRLR_ok : x126.left.left.right.left.right.ok sub120Knots samples sector126.left 40960 8192 = true := by decide +kernel
theorem x110LRLLR_ok : x110.left.right.left.left.right.ok sub120Knots samples sector110.left 73728 8192 = true := by decide +kernel
theorem x78LLRR_ok : x78.left.left.right.right.ok sub120Knots samples sector78.left 49152 16384 = true := by decide +kernel
theorem y46LLLL_ok : y46.left.left.left.left.ok sub120Knots samples sector46.right 0 16384 = true := by decide +kernel
theorem x94R_ok : x94.right.ok sub120Knots samples sector94.left 131072 131072 = true := by decide +kernel
theorem y78LLR_ok : y78.left.left.right.ok sub120Knots samples sector78.right 32768 32768 = true := by decide +kernel
theorem sector46_ok : sector46.ok ends = true := by decide +kernel
theorem y158LLLRRR_ok : y158.left.left.left.right.right.right.ok sub120Knots samples sector158.right 28672 4096 = true := by decide +kernel
theorem y158LLLLLR_ok : y158.left.left.left.left.left.right.ok sub120Knots samples sector158.right 4096 4096 = true := by decide +kernel
theorem x94LLLRL_ok : x94.left.left.left.right.left.ok sub120Knots samples sector94.left 16384 8192 = true := by decide +kernel
theorem y46LLLR_ok : y46.left.left.left.right.ok sub120Knots samples sector46.right 16384 16384 = true := by decide +kernel
theorem tiles158AAAACBBA_ok : tiles158AAAACBBA.ok sector158 12288 10240 1024 x158.left.left.left.left.right.right.left.left y158.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles110AAABBCD_ok : tiles110AAABBCD.ok sector110 22528 10240 2048 x110.left.left.left.right.left.right.right y110.left.left.left.left.right.left.right = true := by decide +kernel
theorem y62LLR_ok : y62.left.left.right.ok sub120Knots samples sector62.right 32768 32768 = true := by decide +kernel
theorem tiles62AA_ok : tiles62AA.ok sector62 0 0 65536 x62.left.left y62.left.left = true := by decide +kernel
theorem x62LLL_ok : x62.left.left.left.ok sub120Knots samples sector62.left 0 32768 = true := by decide +kernel
theorem tiles158AAAACBBB_ok : tiles158AAAACBBB.ok sector158 12288 11264 1024 x158.left.left.left.left.right.right.left.left y158.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles126AAABD_ok : tiles126AAABD.ok sector126 24576 8192 8192 x126.left.left.left.right.right y126.left.left.left.left.right = true := by decide +kernel
theorem tiles142AACBA_ok : tiles142AACBA.ok sector142 49152 32768 8192 x142.left.left.right.right.left y142.left.left.right.left.left = true := by decide +kernel
theorem y46LLR_ok : y46.left.left.right.ok sub120Knots samples sector46.right 32768 32768 = true := by decide +kernel
theorem y158LLRLL_head : rootCheck sector158.right 32768 8192 y158.left.left.right.left.left = true := by decide +kernel
theorem y158LLLLL_head : rootCheck sector158.right 0 8192 y158.left.left.left.left.left = true := by decide +kernel
theorem y142LLLL_head : rootCheck sector142.right 0 16384 y142.left.left.left.left = true := by decide +kernel
theorem y126LLR_head : rootCheck sector126.right 32768 32768 y126.left.left.right = true := by decide +kernel
theorem x158LRL_head : rootCheck sector158.left 65536 32768 x158.left.right.left = true := by decide +kernel
theorem x158LLLRL_head : rootCheck sector158.left 16384 8192 x158.left.left.left.right.left = true := by decide +kernel
theorem tiles110AABDA_ok : tiles110AABDA.ok sector110 49152 16384 8192 x110.left.left.right.right.left y110.left.left.left.right.left = true := by decide +kernel
theorem tiles46B_ok : tiles46B.ok sector46 131072 0 131072 x46.right y46.left = true := by decide +kernel
theorem x142LLRLR_head : rootCheck sector142.left 40960 8192 x142.left.left.right.left.right = true := by decide +kernel
theorem tiles126ABBAB_ok : tiles126ABBAB.ok sector126 65536 40960 8192 x126.left.right.left.left.left y126.left.left.right.left.right = true := by decide +kernel
theorem x126LR_head : rootCheck sector126.left 65536 65536 x126.left.right = true := by decide +kernel
theorem x126LLLR_head : rootCheck sector126.left 16384 16384 x126.left.left.left.right = true := by decide +kernel
theorem tiles126AABBC_ok : tiles126AABBC.ok sector126 40960 16384 8192 x126.left.left.right.left.right y126.left.left.left.right.left = true := by decide +kernel
theorem x110LLRR_head : rootCheck sector110.left 49152 16384 x110.left.left.right.right = true := by decide +kernel
theorem y62L_head : rootCheck sector62.right 0 131072 y62.left = true := by decide +kernel
theorem tiles78ABD_ok : tiles78ABD.ok sector78 98304 32768 32768 x78.left.right.right y78.left.left.right = true := by decide +kernel
theorem x94LRL_head : rootCheck sector94.left 65536 32768 x94.left.right.left = true := by decide +kernel
theorem tiles110AAABBCB_ok : tiles110AAABBCB.ok sector110 20480 10240 2048 x110.left.left.left.right.left.right.left y110.left.left.left.left.right.left.right = true := by decide +kernel
theorem x78LLRL_head : rootCheck sector78.left 32768 16384 x78.left.left.right.left = true := by decide +kernel
theorem x62LRR_head : rootCheck sector62.left 98304 32768 x62.left.right.right = true := by decide +kernel
theorem tiles78AABD_ok : tiles78AABD.ok sector78 49152 16384 16384 x78.left.left.right.right y78.left.left.left.right = true := by decide +kernel
theorem x46LRL_head : rootCheck sector46.left 65536 32768 x46.left.right.left = true := by decide +kernel
theorem x30L_head : rootCheck sector30.left 0 131072 x30.left = true := by decide +kernel
theorem tiles158B_ok : tiles158B.ok sector158 131072 0 131072 x158.right y158.left = true := by decide +kernel
theorem tiles94AAAC_ok : tiles94AAAC.ok sector94 16384 16384 16384 x94.left.left.left.right y94.left.left.left.right = true := by decide +kernel
theorem tiles78ABAA_ok : tiles78ABAA.ok sector78 65536 0 16384 x78.left.right.left.left y78.left.left.left.left = true := by decide +kernel
theorem tiles46ABB_ok : tiles46ABB.ok sector46 65536 32768 32768 x46.left.right.left y46.left.left.right = true := by decide +kernel
theorem tiles158AACCC_ok : tiles158AACCC.ok sector158 57344 57344 8192 x158.left.left.right.right.right y158.left.left.right.right.right = true := by decide +kernel
theorem tiles142AACC_ok : tiles142AACC.ok sector142 49152 49152 16384 x142.left.left.right.right y142.left.left.right.right = true := by decide +kernel
theorem tiles126ABBB_ok : tiles126ABBB.ok sector126 65536 49152 16384 x126.left.right.left.left y126.left.left.right.right = true := by decide +kernel
theorem tiles110AC_ok : tiles110AC.ok sector110 65536 65536 65536 x110.left.right y110.left.right = true := by decide +kernel
theorem tiles110AABC_ok : tiles110AABC.ok sector110 49152 0 16384 x110.left.left.right.right y110.left.left.left.left = true := by decide +kernel
theorem y62R_ok : y62.right.ok sub120Knots samples sector62.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
