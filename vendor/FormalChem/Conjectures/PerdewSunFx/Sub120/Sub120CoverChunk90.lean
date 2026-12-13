import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y158LLLLLLL_ok : y158.left.left.left.left.left.left.left.ok sub120Knots samples sector158.right 0 2048 = true := by decide +kernel
theorem y142LLLLRLRL_ok : y142.left.left.left.left.right.left.right.left.ok sub120Knots samples sector142.right 10240 1024 = true := by decide +kernel
theorem y78LLLL_ok : y78.left.left.left.left.ok sub120Knots samples sector78.right 0 16384 = true := by decide +kernel
theorem x110LLLRLRL_ok : x110.left.left.left.right.left.right.left.ok sub120Knots samples sector110.left 20480 2048 = true := by decide +kernel
theorem y126LLRR_ok : y126.left.left.right.right.ok sub120Knots samples sector126.right 49152 16384 = true := by decide +kernel
theorem x158LLRRR_ok : x158.left.left.right.right.right.ok sub120Knots samples sector158.left 57344 8192 = true := by decide +kernel
theorem x142LLRLL_ok : x142.left.left.right.left.left.ok sub120Knots samples sector142.left 32768 8192 = true := by decide +kernel
theorem y110LLLLRLR_ok : y110.left.left.left.left.right.left.right.ok sub120Knots samples sector110.right 10240 2048 = true := by decide +kernel
theorem x110LLRLR_ok : x110.left.left.right.left.right.ok sub120Knots samples sector110.left 40960 8192 = true := by decide +kernel
theorem y126LLLLL_ok : y126.left.left.left.left.left.ok sub120Knots samples sector126.right 0 8192 = true := by decide +kernel
theorem x110LRLRRL_ok : x110.left.right.left.right.right.left.ok sub120Knots samples sector110.left 90112 4096 = true := by decide +kernel
theorem x158LLLRLRR_ok : x158.left.left.left.right.left.right.right.ok sub120Knots samples sector158.left 22528 2048 = true := by decide +kernel
theorem x78LRRLR_ok : x78.left.right.right.left.right.ok sub120Knots samples sector78.left 106496 8192 = true := by decide +kernel
theorem sector62_ok : sector62.ok ends = true := by decide +kernel
theorem x46LL_ok : x46.left.left.ok sub120Knots samples sector46.left 0 65536 = true := by decide +kernel
theorem y126LLLLRR_ok : y126.left.left.left.left.right.right.ok sub120Knots samples sector126.right 12288 4096 = true := by decide +kernel
theorem x94LRRLR_ok : x94.left.right.right.left.right.ok sub120Knots samples sector94.left 106496 8192 = true := by decide +kernel
theorem x78LLRLR_ok : x78.left.left.right.left.right.ok sub120Knots samples sector78.left 40960 8192 = true := by decide +kernel
theorem tiles158AAAACA_ok : tiles158AAAACA.ok sector158 8192 8192 4096 x158.left.left.left.left.right.left y158.left.left.left.left.right.left = true := by decide +kernel
theorem x142LLLLRL_ok : x142.left.left.left.left.right.left.ok sub120Knots samples sector142.left 8192 4096 = true := by decide +kernel
theorem tiles142AAAB_ok : tiles142AAAB.ok sector142 16384 0 16384 x142.left.left.left.right y142.left.left.left.left = true := by decide +kernel
theorem tiles158AACAB_ok : tiles158AACAB.ok sector158 40960 32768 8192 x158.left.left.right.left.right y158.left.left.right.left.left = true := by decide +kernel
theorem tiles126AAAC_ok : tiles126AAAC.ok sector126 16384 16384 16384 x126.left.left.left.right y126.left.left.left.right = true := by decide +kernel
theorem tiles78ABCBD_ok : tiles78ABCBD.ok sector78 106496 24576 8192 x78.left.right.right.left.right y78.left.left.left.right.right = true := by decide +kernel
theorem tiles158AC_ok : tiles158AC.ok sector158 65536 65536 65536 x158.left.right y158.left.right = true := by decide +kernel
theorem tiles126AABD_ok : tiles126AABD.ok sector126 49152 16384 16384 x126.left.left.right.right y126.left.left.left.right = true := by decide +kernel
theorem y142R_ok : y142.right.ok sub120Knots samples sector142.right 131072 131072 = true := by decide +kernel
theorem y158_head : rootCheck sector158.right 0 262144 y158 = true := by decide +kernel
theorem y158LLLRR_head : rootCheck sector158.right 24576 8192 y158.left.left.left.right.right = true := by decide +kernel
theorem y142L_head : rootCheck sector142.right 0 131072 y142.left = true := by decide +kernel
theorem y142LLLLRLR_head : rootCheck sector142.right 10240 2048 y142.left.left.left.left.right.left.right = true := by decide +kernel
theorem y126LLLR_head : rootCheck sector126.right 16384 16384 y126.left.left.left.right = true := by decide +kernel
theorem x158LLR_head : rootCheck sector158.left 32768 32768 x158.left.left.right = true := by decide +kernel
theorem x158LLLLR_head : rootCheck sector158.left 8192 8192 x158.left.left.left.left.right = true := by decide +kernel
theorem y110LL_head : rootCheck sector110.right 0 65536 y110.left.left = true := by decide +kernel
theorem x142_head : rootCheck sector142.left 0 262144 x142 = true := by decide +kernel
theorem x142LLL_head : rootCheck sector142.left 0 32768 x142.left.left.left = true := by decide +kernel
theorem y94_head : rootCheck sector94.right 0 262144 y94 = true := by decide +kernel
theorem x126LRL_head : rootCheck sector126.left 65536 32768 x126.left.right.left = true := by decide +kernel
theorem x126LLLRLL_head : rootCheck sector126.left 16384 4096 x126.left.left.left.right.left.left = true := by decide +kernel
theorem x110L_head : rootCheck sector110.left 0 131072 x110.left = true := by decide +kernel
theorem x110LLRL_head : rootCheck sector110.left 32768 16384 x110.left.left.right.left = true := by decide +kernel
theorem y62LL_head : rootCheck sector62.right 0 65536 y62.left.left = true := by decide +kernel
theorem x94LRLL_head : rootCheck sector94.left 65536 16384 x94.left.right.left.left = true := by decide +kernel
theorem y46L_head : rootCheck sector46.right 0 131072 y46.left = true := by decide +kernel
theorem x78LR_head : rootCheck sector78.left 65536 65536 x78.left.right = true := by decide +kernel
theorem tiles126AAABBC_ok : tiles126AAABBC.ok sector126 20480 8192 4096 x126.left.left.left.right.left.right y126.left.left.left.left.right.left = true := by decide +kernel
theorem tiles94ABABA_ok : tiles94ABABA.ok sector94 65536 16384 8192 x94.left.right.left.left.left y94.left.left.left.right.left = true := by decide +kernel
theorem tiles30AA_ok : tiles30AA.ok sector30 0 0 65536 x30.left.left y30.left.left = true := by decide +kernel
theorem x30LR_head : rootCheck sector30.left 65536 65536 x30.left.right = true := by decide +kernel
theorem tiles158AACCA_ok : tiles158AACCA.ok sector158 49152 49152 8192 x158.left.left.right.right.left y158.left.left.right.right.left = true := by decide +kernel
theorem tiles78C_ok : tiles78C.ok sector78 131072 131072 131072 x78.right y78.right = true := by decide +kernel
theorem tiles78AABB_ok : tiles78AABB.ok sector78 32768 16384 16384 x78.left.left.right.left y78.left.left.left.right = true := by decide +kernel
theorem tiles30AC_ok : tiles30AC.ok sector30 65536 65536 65536 x30.left.right y30.left.right = true := by decide +kernel
theorem tiles158AAAACBC_ok : tiles158AAAACBC.ok sector158 14336 8192 2048 x158.left.left.left.left.right.right.right y158.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles142AABD_ok : tiles142AABD.ok sector142 49152 16384 16384 x142.left.left.right.right y142.left.left.left.right = true := by decide +kernel
theorem tiles126ABA_ok : tiles126ABA.ok sector126 65536 0 32768 x126.left.right.left y126.left.left.left = true := by decide +kernel
theorem tiles110ABC_ok : tiles110ABC.ok sector110 98304 0 32768 x110.left.right.right y110.left.left.left = true := by decide +kernel
theorem tiles110AABBB_ok : tiles110AABBB.ok sector110 32768 24576 8192 x110.left.left.right.left.left y110.left.left.left.right.right = true := by decide +kernel
theorem y46R_ok : y46.right.ok sub120Knots samples sector46.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
