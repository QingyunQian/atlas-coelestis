import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y142LLLRR_ok : y142.left.left.left.right.right.ok sub120Knots samples sector142.right 24576 8192 = true := by decide +kernel
theorem y158LLRLRL_ok : y158.left.left.right.left.right.left.ok sub120Knots samples sector158.right 40960 4096 = true := by decide +kernel
theorem y110LLRLRL_ok : y110.left.left.right.left.right.left.ok sub120Knots samples sector110.right 40960 4096 = true := by decide +kernel
theorem y126LLRLR_ok : y126.left.left.right.left.right.ok sub120Knots samples sector126.right 40960 8192 = true := by decide +kernel
theorem y142LLLLL_ok : y142.left.left.left.left.left.ok sub120Knots samples sector142.right 0 8192 = true := by decide +kernel
theorem x158LRLLL_ok : x158.left.right.left.left.left.ok sub120Knots samples sector158.left 65536 8192 = true := by decide +kernel
theorem y62LLLL_ok : y62.left.left.left.left.ok sub120Knots samples sector62.right 0 16384 = true := by decide +kernel
theorem y78LLLRR_ok : y78.left.left.left.right.right.ok sub120Knots samples sector78.right 24576 8192 = true := by decide +kernel
theorem x110LRLRL_ok : x110.left.right.left.right.left.ok sub120Knots samples sector110.left 81920 8192 = true := by decide +kernel
theorem x110LLRLL_ok : x110.left.left.right.left.left.ok sub120Knots samples sector110.left 32768 8192 = true := by decide +kernel
theorem x78R_ok : x78.right.ok sub120Knots samples sector78.left 131072 131072 = true := by decide +kernel
theorem x94LRLRL_ok : x94.left.right.left.right.left.ok sub120Knots samples sector94.left 81920 8192 = true := by decide +kernel
theorem x126LRLRR_ok : x126.left.right.left.right.right.ok sub120Knots samples sector126.left 90112 8192 = true := by decide +kernel
theorem y110LLRLRR_ok : y110.left.left.right.left.right.right.ok sub120Knots samples sector110.right 45056 4096 = true := by decide +kernel
theorem sector110_ok : sector110.ok ends = true := by decide +kernel
theorem x62LRLR_ok : x62.left.right.left.right.ok sub120Knots samples sector62.left 81920 16384 = true := by decide +kernel
theorem y158LLLLLLR_ok : y158.left.left.left.left.left.left.right.ok sub120Knots samples sector158.right 2048 2048 = true := by decide +kernel
theorem x158LRLR_ok : x158.left.right.left.right.ok sub120Knots samples sector158.left 81920 16384 = true := by decide +kernel
theorem x158LRR_ok : x158.left.right.right.ok sub120Knots samples sector158.left 98304 32768 = true := by decide +kernel
theorem x110LRRR_ok : x110.left.right.right.right.ok sub120Knots samples sector110.left 114688 16384 = true := by decide +kernel
theorem x94LLLL_ok : x94.left.left.left.left.ok sub120Knots samples sector94.left 0 16384 = true := by decide +kernel
theorem tiles158AACCB_ok : tiles158AACCB.ok sector158 57344 49152 8192 x158.left.left.right.right.right y158.left.left.right.right.left = true := by decide +kernel
theorem tiles62ABC_ok : tiles62ABC.ok sector62 98304 0 32768 x62.left.right.right y62.left.left.left = true := by decide +kernel
theorem tiles110AABDD_ok : tiles110AABDD.ok sector110 57344 24576 8192 x110.left.left.right.right.right y110.left.left.left.right.right = true := by decide +kernel
theorem tiles142AABBD_ok : tiles142AABBD.ok sector142 40960 24576 8192 x142.left.left.right.left.right y142.left.left.left.right.right = true := by decide +kernel
theorem tiles94AABD_ok : tiles94AABD.ok sector94 49152 16384 16384 x94.left.left.right.right y94.left.left.left.right = true := by decide +kernel
theorem tiles78AAA_ok : tiles78AAA.ok sector78 0 0 32768 x78.left.left.left y78.left.left.left = true := by decide +kernel
theorem y158LL_head : rootCheck sector158.right 0 65536 y158.left.left = true := by decide +kernel
theorem y158LLLRLL_head : rootCheck sector158.right 16384 4096 y158.left.left.left.right.left.left = true := by decide +kernel
theorem y142LLR_head : rootCheck sector142.right 32768 32768 y142.left.left.right = true := by decide +kernel
theorem tiles62B_ok : tiles62B.ok sector62 131072 0 131072 x62.right y62.left = true := by decide +kernel
theorem y126LLLLRL_head : rootCheck sector126.right 8192 4096 y126.left.left.left.left.right.left = true := by decide +kernel
theorem x158LLRLR_head : rootCheck sector158.left 40960 8192 x158.left.left.right.left.right = true := by decide +kernel
theorem x158LLLLL_head : rootCheck sector158.left 0 8192 x158.left.left.left.left.left = true := by decide +kernel
theorem y110LLRLR_head : rootCheck sector110.right 40960 8192 y110.left.left.right.left.right = true := by decide +kernel
theorem x142LRL_head : rootCheck sector142.left 65536 32768 x142.left.right.left = true := by decide +kernel
theorem x142LLLLR_head : rootCheck sector142.left 8192 8192 x142.left.left.left.left.right = true := by decide +kernel
theorem y94LLL_head : rootCheck sector94.right 0 32768 y94.left.left.left = true := by decide +kernel
theorem x126LL_head : rootCheck sector126.left 0 65536 x126.left.left = true := by decide +kernel
theorem y78L_head : rootCheck sector78.right 0 131072 y78.left = true := by decide +kernel
theorem x110LRL_head : rootCheck sector110.left 65536 32768 x110.left.right.left = true := by decide +kernel
theorem x110LLLRL_head : rootCheck sector110.left 16384 8192 x110.left.left.left.right.left = true := by decide +kernel
theorem tiles110B_ok : tiles110B.ok sector110 131072 0 131072 x110.right y110.left = true := by decide +kernel
theorem x94LLL_head : rootCheck sector94.left 0 32768 x94.left.left.left = true := by decide +kernel
theorem tiles78ABCD_ok : tiles78ABCD.ok sector78 114688 16384 16384 x78.left.right.right.right y78.left.left.left.right = true := by decide +kernel
theorem x78LLR_head : rootCheck sector78.left 32768 32768 x78.left.left.right = true := by decide +kernel
theorem x62LR_head : rootCheck sector62.left 65536 65536 x62.left.right = true := by decide +kernel
theorem x62LLR_head : rootCheck sector62.left 32768 32768 x62.left.left.right = true := by decide +kernel
theorem x46LRR_head : rootCheck sector46.left 98304 32768 x46.left.right.right = true := by decide +kernel
theorem x30_head : rootCheck sector30.left 0 262144 x30 = true := by decide +kernel
theorem tiles158C_ok : tiles158C.ok sector158 131072 131072 131072 x158.right y158.right = true := by decide +kernel
theorem tiles94AABC_ok : tiles94AABC.ok sector94 49152 0 16384 x94.left.left.right.right y94.left.left.left.left = true := by decide +kernel
theorem tiles78ABAC_ok : tiles78ABAC.ok sector78 81920 0 16384 x78.left.right.left.right y78.left.left.left.left = true := by decide +kernel
theorem tiles46ABD_ok : tiles46ABD.ok sector46 98304 32768 32768 x46.left.right.right y46.left.left.right = true := by decide +kernel
theorem tiles158ABA_ok : tiles158ABA.ok sector158 65536 0 32768 x158.left.right.left y158.left.left.left = true := by decide +kernel
theorem tiles142ABA_ok : tiles142ABA.ok sector142 65536 0 32768 x142.left.right.left y142.left.left.left = true := by decide +kernel
theorem tiles126ABC_ok : tiles126ABC.ok sector126 98304 0 32768 x126.left.right.right y126.left.left.left = true := by decide +kernel
theorem tiles110C_ok : tiles110C.ok sector110 131072 131072 131072 x110.right y110.right = true := by decide +kernel
theorem tiles110AABDC_ok : tiles110AABDC.ok sector110 57344 16384 8192 x110.left.left.right.right.right y110.left.left.left.right.left = true := by decide +kernel
theorem y78LR_ok : y78.left.right.ok sub120Knots samples sector78.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
