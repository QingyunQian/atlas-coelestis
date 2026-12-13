import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x158LLLLRL_ok : x158.left.left.left.left.right.left.ok sub120Knots samples sector158.left 8192 4096 = true := by decide +kernel
theorem y158LLLRRL_ok : y158.left.left.left.right.right.left.ok sub120Knots samples sector158.right 24576 4096 = true := by decide +kernel
theorem x110LRLRRR_ok : x110.left.right.left.right.right.right.ok sub120Knots samples sector110.left 94208 4096 = true := by decide +kernel
theorem x110LLLRLRR_ok : x110.left.left.left.right.left.right.right.ok sub120Knots samples sector110.left 22528 2048 = true := by decide +kernel
theorem x158LLLLRRLR_ok : x158.left.left.left.left.right.right.left.right.ok sub120Knots samples sector158.left 13312 1024 = true := by decide +kernel
theorem y110LLRLL_ok : y110.left.left.right.left.left.ok sub120Knots samples sector110.right 32768 8192 = true := by decide +kernel
theorem y94LLLRR_ok : y94.left.left.left.right.right.ok sub120Knots samples sector94.right 24576 8192 = true := by decide +kernel
theorem x78LRLR_ok : x78.left.right.left.right.ok sub120Knots samples sector78.left 81920 16384 = true := by decide +kernel
theorem x110LRLLL_ok : x110.left.right.left.left.left.ok sub120Knots samples sector110.left 65536 8192 = true := by decide +kernel
theorem y142LLRRR_ok : y142.left.left.right.right.right.ok sub120Knots samples sector142.right 57344 8192 = true := by decide +kernel
theorem x62LLRL_ok : x62.left.left.right.left.ok sub120Knots samples sector62.left 32768 16384 = true := by decide +kernel
theorem x94LRLRR_ok : x94.left.right.left.right.right.ok sub120Knots samples sector94.left 90112 8192 = true := by decide +kernel
theorem x94LRLLL_ok : x94.left.right.left.left.left.ok sub120Knots samples sector94.left 65536 8192 = true := by decide +kernel
theorem sector78_ok : sector78.ok ends = true := by decide +kernel
theorem x46R_ok : x46.right.ok sub120Knots samples sector46.left 131072 131072 = true := by decide +kernel
theorem x62LLRR_ok : x62.left.left.right.right.ok sub120Knots samples sector62.left 49152 16384 = true := by decide +kernel
theorem y110LLLLL_ok : y110.left.left.left.left.left.ok sub120Knots samples sector110.right 0 8192 = true := by decide +kernel
theorem x46LRRR_ok : x46.left.right.right.right.ok sub120Knots samples sector46.left 114688 16384 = true := by decide +kernel
theorem x30LRR_ok : x30.left.right.right.ok sub120Knots samples sector30.left 98304 32768 = true := by decide +kernel
theorem y110LR_ok : y110.left.right.ok sub120Knots samples sector110.right 65536 65536 = true := by decide +kernel
theorem tiles158AACB_ok : tiles158AACB.ok sector158 49152 32768 16384 x158.left.left.right.right y158.left.left.right.left = true := by decide +kernel
theorem tiles110ABBAC_ok : tiles110ABBAC.ok sector110 73728 32768 8192 x110.left.right.left.left.right y110.left.left.right.left.left = true := by decide +kernel
theorem tiles126ABBAD_ok : tiles126ABBAD.ok sector126 73728 40960 8192 x126.left.right.left.left.right y126.left.left.right.left.right = true := by decide +kernel
theorem tiles62ABA_ok : tiles62ABA.ok sector62 65536 0 32768 x62.left.right.left y62.left.left.left = true := by decide +kernel
theorem tiles78ABAD_ok : tiles78ABAD.ok sector78 81920 16384 16384 x78.left.right.left.right y78.left.left.left.right = true := by decide +kernel
theorem tiles110AABBA_ok : tiles110AABBA.ok sector110 32768 16384 8192 x110.left.left.right.left.left y110.left.left.left.right.left = true := by decide +kernel
theorem tiles126AABBD_ok : tiles126AABBD.ok sector126 40960 24576 8192 x126.left.left.right.left.right y126.left.left.left.right.right = true := by decide +kernel
theorem y158LLRR_head : rootCheck sector158.right 49152 16384 y158.left.left.right.right = true := by decide +kernel
theorem y158LLLLR_head : rootCheck sector158.right 8192 8192 y158.left.left.left.left.right = true := by decide +kernel
theorem y142LLRL_head : rootCheck sector142.right 32768 16384 y142.left.left.right.left = true := by decide +kernel
theorem y126_head : rootCheck sector126.right 0 262144 y126 = true := by decide +kernel
theorem y126LLLLR_head : rootCheck sector126.right 8192 8192 y126.left.left.left.left.right = true := by decide +kernel
theorem x158LLRL_head : rootCheck sector158.left 32768 16384 x158.left.left.right.left = true := by decide +kernel
theorem x158LLLLRRL_head : rootCheck sector158.left 12288 2048 x158.left.left.left.left.right.right.left = true := by decide +kernel
theorem y110LLRL_head : rootCheck sector110.right 32768 16384 y110.left.left.right.left = true := by decide +kernel
theorem x142LR_head : rootCheck sector142.left 65536 65536 x142.left.right = true := by decide +kernel
theorem x142LLLL_head : rootCheck sector142.left 0 16384 x142.left.left.left.left = true := by decide +kernel
theorem y94LL_head : rootCheck sector94.right 0 65536 y94.left.left = true := by decide +kernel
theorem x126LRLL_head : rootCheck sector126.left 65536 16384 x126.left.right.left.left = true := by decide +kernel
theorem y78_head : rootCheck sector78.right 0 262144 y78 = true := by decide +kernel
theorem x110LRR_head : rootCheck sector110.left 98304 32768 x110.left.right.right = true := by decide +kernel
theorem x110LLLR_head : rootCheck sector110.left 16384 16384 x110.left.left.left.right = true := by decide +kernel
theorem tiles142AACA_ok : tiles142AACA.ok sector142 32768 32768 16384 x142.left.left.right.left y142.left.left.right.left = true := by decide +kernel
theorem x94LLRL_head : rootCheck sector94.left 32768 16384 x94.left.left.right.left = true := by decide +kernel
theorem tiles94ABABB_ok : tiles94ABABB.ok sector94 65536 24576 8192 x94.left.right.left.left.left y94.left.left.left.right.right = true := by decide +kernel
theorem x78LL_head : rootCheck sector78.left 0 65536 x78.left.left = true := by decide +kernel
theorem x62L_head : rootCheck sector62.left 0 131072 x62.left = true := by decide +kernel
theorem x62LL_head : rootCheck sector62.left 0 65536 x62.left.left = true := by decide +kernel
theorem x46LR_head : rootCheck sector46.left 65536 65536 x46.left.right = true := by decide +kernel
theorem tiles94AAAA_ok : tiles94AAAA.ok sector94 0 0 16384 x94.left.left.left.left y94.left.left.left.left = true := by decide +kernel
theorem tiles142AAAACA_ok : tiles142AAAACA.ok sector142 8192 8192 4096 x142.left.left.left.left.right.left y142.left.left.left.left.right.left = true := by decide +kernel
theorem tiles94ABAC_ok : tiles94ABAC.ok sector94 81920 0 16384 x94.left.right.left.right y94.left.left.left.left = true := by decide +kernel
theorem tiles78ABCBC_ok : tiles78ABCBC.ok sector78 106496 16384 8192 x78.left.right.right.left.right y78.left.left.left.right.left = true := by decide +kernel
theorem tiles62ABD_ok : tiles62ABD.ok sector62 98304 32768 32768 x62.left.right.right y62.left.left.right = true := by decide +kernel
theorem tiles158ABBD_ok : tiles158ABBD.ok sector158 81920 49152 16384 x158.left.right.left.right y158.left.left.right.right = true := by decide +kernel
theorem tiles142ABD_ok : tiles142ABD.ok sector142 98304 32768 32768 x142.left.right.right y142.left.left.right = true := by decide +kernel
theorem tiles142AABA_ok : tiles142AABA.ok sector142 32768 0 16384 x142.left.left.right.left y142.left.left.left.left = true := by decide +kernel
theorem tiles126AABA_ok : tiles126AABA.ok sector126 32768 0 16384 x126.left.left.right.left y126.left.left.left.left = true := by decide +kernel
theorem tiles110ABBB_ok : tiles110ABBB.ok sector110 65536 49152 16384 x110.left.right.left.left y110.left.left.right.right = true := by decide +kernel
theorem tiles110AAABBD_ok : tiles110AAABBD.ok sector110 20480 12288 4096 x110.left.left.left.right.left.right y110.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
