import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y158LLLLRLRL_ok : y158.left.left.left.left.right.left.right.left.ok sub120Knots samples sector158.right 10240 1024 = true := by decide +kernel
theorem x110LRRL_ok : x110.left.right.right.left.ok sub120Knots samples sector110.left 98304 16384 = true := by decide +kernel
theorem x110LLLRR_ok : x110.left.left.left.right.right.ok sub120Knots samples sector110.left 24576 8192 = true := by decide +kernel
theorem x126LLLRLLR_ok : x126.left.left.left.right.left.left.right.ok sub120Knots samples sector126.left 18432 2048 = true := by decide +kernel
theorem y158LLRRL_ok : y158.left.left.right.right.left.ok sub120Knots samples sector158.right 49152 8192 = true := by decide +kernel
theorem y126LLLRR_ok : y126.left.left.left.right.right.ok sub120Knots samples sector126.right 24576 8192 = true := by decide +kernel
theorem y142LLLLRLL_ok : y142.left.left.left.left.right.left.left.ok sub120Knots samples sector142.right 8192 2048 = true := by decide +kernel
theorem x126LRLRL_ok : x126.left.right.left.right.left.ok sub120Knots samples sector126.left 81920 8192 = true := by decide +kernel
theorem x126LLRLL_ok : x126.left.left.right.left.left.ok sub120Knots samples sector126.left 32768 8192 = true := by decide +kernel
theorem y62LLLR_ok : y62.left.left.left.right.ok sub120Knots samples sector62.right 16384 16384 = true := by decide +kernel
theorem x158LLLLRRR_ok : x158.left.left.left.left.right.right.right.ok sub120Knots samples sector158.left 14336 2048 = true := by decide +kernel
theorem y158LLRLRR_ok : y158.left.left.right.left.right.right.ok sub120Knots samples sector158.right 45056 4096 = true := by decide +kernel
theorem y110LLLLRR_ok : y110.left.left.left.left.right.right.ok sub120Knots samples sector110.right 12288 4096 = true := by decide +kernel
theorem sector94_ok : sector94.ok ends = true := by decide +kernel
theorem x94LLLRRR_ok : x94.left.left.left.right.right.right.ok sub120Knots samples sector94.left 28672 4096 = true := by decide +kernel
theorem x62LRRL_ok : x62.left.right.right.left.ok sub120Knots samples sector62.left 98304 16384 = true := by decide +kernel
theorem x142R_ok : x142.right.ok sub120Knots samples sector142.left 131072 131072 = true := by decide +kernel
theorem x46LRLR_ok : x46.left.right.left.right.ok sub120Knots samples sector46.left 81920 16384 = true := by decide +kernel
theorem x110LLLL_ok : x110.left.left.left.left.ok sub120Knots samples sector110.left 0 16384 = true := by decide +kernel
theorem tiles110AAABD_ok : tiles110AAABD.ok sector110 24576 8192 8192 x110.left.left.left.right.right y110.left.left.left.left.right = true := by decide +kernel
theorem y14_ok : y14.ok sub120Knots samples sector14.right 0 262144 = true := by decide +kernel
theorem tiles158ABBBB_ok : tiles158ABBBB.ok sector158 65536 57344 8192 x158.left.right.left.left.left y158.left.left.right.right.right = true := by decide +kernel
theorem x30LL_ok : x30.left.left.ok sub120Knots samples sector30.left 0 65536 = true := by decide +kernel
theorem tiles126AAAA_ok : tiles126AAAA.ok sector126 0 0 16384 x126.left.left.left.left y126.left.left.left.left = true := by decide +kernel
theorem tiles110AABA_ok : tiles110AABA.ok sector110 32768 0 16384 x110.left.left.right.left y110.left.left.left.left = true := by decide +kernel
theorem tiles126AAABBD_ok : tiles126AAABBD.ok sector126 20480 12288 4096 x126.left.left.left.right.left.right y126.left.left.left.left.right.right = true := by decide +kernel
theorem tiles94ABAD_ok : tiles94ABAD.ok sector94 81920 16384 16384 x94.left.right.left.right y94.left.left.left.right = true := by decide +kernel
theorem y158LLRL_head : rootCheck sector158.right 32768 16384 y158.left.left.right.left = true := by decide +kernel
theorem y158LLLLRL_head : rootCheck sector158.right 8192 4096 y158.left.left.left.left.right.left = true := by decide +kernel
theorem y142LLL_head : rootCheck sector142.right 0 32768 y142.left.left.left = true := by decide +kernel
theorem y126L_head : rootCheck sector126.right 0 131072 y126.left = true := by decide +kernel
theorem x158L_head : rootCheck sector158.left 0 131072 x158.left = true := by decide +kernel
theorem x158LLLR_head : rootCheck sector158.left 16384 16384 x158.left.left.left.right = true := by decide +kernel
theorem tiles78B_ok : tiles78B.ok sector78 131072 0 131072 x78.right y78.left = true := by decide +kernel
theorem y110LLLR_head : rootCheck sector110.right 16384 16384 y110.left.left.left.right = true := by decide +kernel
theorem x142LL_head : rootCheck sector142.left 0 65536 x142.left.left = true := by decide +kernel
theorem x142LLLLRRR_head : rootCheck sector142.left 14336 2048 x142.left.left.left.left.right.right.right = true := by decide +kernel
theorem y94LLLL_head : rootCheck sector94.right 0 16384 y94.left.left.left.left = true := by decide +kernel
theorem x126LLL_head : rootCheck sector126.left 0 32768 x126.left.left.left = true := by decide +kernel
theorem tiles30B_ok : tiles30B.ok sector30 131072 0 131072 x30.right y30.left = true := by decide +kernel
theorem x110LLR_head : rootCheck sector110.left 32768 32768 x110.left.left.right = true := by decide +kernel
theorem y62_head : rootCheck sector62.right 0 262144 y62 = true := by decide +kernel
theorem tiles94B_ok : tiles94B.ok sector94 131072 0 131072 x94.right y94.left = true := by decide +kernel
theorem x94LLR_head : rootCheck sector94.left 32768 32768 x94.left.left.right = true := by decide +kernel
theorem y46LLL_head : rootCheck sector46.right 0 32768 y46.left.left.left = true := by decide +kernel
theorem x78LRL_head : rootCheck sector78.left 65536 32768 x78.left.right.left = true := by decide +kernel
theorem x62_head : rootCheck sector62.left 0 262144 x62 = true := by decide +kernel
theorem x62LRL_head : rootCheck sector62.left 65536 32768 x62.left.right.left = true := by decide +kernel
theorem x46L_head : rootCheck sector46.left 0 131072 x46.left = true := by decide +kernel
theorem tiles126AC_ok : tiles126AC.ok sector126 65536 65536 65536 x126.left.right y126.left.right = true := by decide +kernel
theorem tiles142AACBC_ok : tiles142AACBC.ok sector142 57344 32768 8192 x142.left.left.right.right.right y142.left.left.right.left.left = true := by decide +kernel
theorem tiles94AC_ok : tiles94AC.ok sector94 65536 65536 65536 x94.left.right y94.left.right = true := by decide +kernel
theorem tiles94AAC_ok : tiles94AAC.ok sector94 32768 32768 32768 x94.left.left.right y94.left.left.right = true := by decide +kernel
theorem tiles78ABB_ok : tiles78ABB.ok sector78 65536 32768 32768 x78.left.right.left y78.left.left.right = true := by decide +kernel
theorem tiles46AC_ok : tiles46AC.ok sector46 65536 65536 65536 x46.left.right y46.left.right = true := by decide +kernel
theorem tiles158ABBA_ok : tiles158ABBA.ok sector158 65536 32768 16384 x158.left.right.left.left y158.left.left.right.left = true := by decide +kernel
theorem tiles142ABBBB_ok : tiles142ABBBB.ok sector142 65536 57344 8192 x142.left.right.left.left.left y142.left.left.right.right.right = true := by decide +kernel
theorem tiles126C_ok : tiles126C.ok sector126 131072 131072 131072 x126.right y126.right = true := by decide +kernel
theorem tiles126AAABA_ok : tiles126AAABA.ok sector126 16384 0 8192 x126.left.left.left.right.left y126.left.left.left.left.left = true := by decide +kernel
theorem tiles110AAC_ok : tiles110AAC.ok sector110 32768 32768 32768 x110.left.left.right y110.left.left.right = true := by decide +kernel
theorem y78R_ok : y78.right.ok sub120Knots samples sector78.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
