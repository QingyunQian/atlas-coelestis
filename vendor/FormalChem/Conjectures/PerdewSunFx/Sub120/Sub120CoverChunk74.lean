import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x158LLLLLLL_ok : x158.left.left.left.left.left.left.left.ok sub120Knots samples sector158.left 0 2048 = true := by decide +kernel
theorem x158LLRLRR_ok : x158.left.left.right.left.right.right.ok sub120Knots samples sector158.left 45056 4096 = true := by decide +kernel
theorem x142LLLRR_ok : x142.left.left.left.right.right.ok sub120Knots samples sector142.left 24576 8192 = true := by decide +kernel
theorem y110LLLLRLL_ok : y110.left.left.left.left.right.left.left.ok sub120Knots samples sector110.right 8192 2048 = true := by decide +kernel
theorem x126LLLRLLL_ok : x126.left.left.left.right.left.left.left.ok sub120Knots samples sector126.left 16384 2048 = true := by decide +kernel
theorem x94LLRR_ok : x94.left.left.right.right.ok sub120Knots samples sector94.left 49152 16384 = true := by decide +kernel
theorem x142LLRRR_ok : x142.left.left.right.right.right.ok sub120Knots samples sector142.left 57344 8192 = true := by decide +kernel
theorem y142LR_ok : y142.left.right.ok sub120Knots samples sector142.right 65536 65536 = true := by decide +kernel
theorem x110LLRRL_ok : x110.left.left.right.right.left.ok sub120Knots samples sector110.left 49152 8192 = true := by decide +kernel
theorem x142LLLLRRL_ok : x142.left.left.left.left.right.right.left.ok sub120Knots samples sector142.left 12288 2048 = true := by decide +kernel
theorem x94LLRLL_ok : x94.left.left.right.left.left.ok sub120Knots samples sector94.left 32768 8192 = true := by decide +kernel
theorem x110R_ok : x110.right.ok sub120Knots samples sector110.left 131072 131072 = true := by decide +kernel
theorem x126LLLRLR_ok : x126.left.left.left.right.left.right.ok sub120Knots samples sector126.left 20480 4096 = true := by decide +kernel
theorem x126R_ok : x126.right.ok sub120Knots samples sector126.left 131072 131072 = true := by decide +kernel
theorem sector126_ok : sector126.ok ends = true := by decide +kernel
theorem x62LRRR_ok : x62.left.right.right.right.ok sub120Knots samples sector62.left 114688 16384 = true := by decide +kernel
theorem x62LRLL_ok : x62.left.right.left.left.ok sub120Knots samples sector62.left 65536 16384 = true := by decide +kernel
theorem x46LRLL_ok : x46.left.right.left.left.ok sub120Knots samples sector46.left 65536 16384 = true := by decide +kernel
theorem tiles142AAAC_ok : tiles142AAAC.ok sector142 16384 16384 16384 x142.left.left.left.right y142.left.left.left.right = true := by decide +kernel
theorem tiles110AAABBCA_ok : tiles110AAABBCA.ok sector110 20480 8192 2048 x110.left.left.left.right.left.right.left y110.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles158AAAAA_ok : tiles158AAAAA.ok sector158 0 0 8192 x158.left.left.left.left.left y158.left.left.left.left.left = true := by decide +kernel
theorem tiles158AAAACC_ok : tiles158AAAACC.ok sector158 12288 12288 4096 x158.left.left.left.left.right.right y158.left.left.left.left.right.right = true := by decide +kernel
theorem tiles158AAACC_ok : tiles158AAACC.ok sector158 24576 24576 8192 x158.left.left.left.right.right y158.left.left.left.right.right = true := by decide +kernel
theorem y94LR_ok : y94.left.right.ok sub120Knots samples sector94.right 65536 65536 = true := by decide +kernel
theorem tiles14_ok : tiles14.ok sector14 0 0 262144 x14 y14 = true := by decide +kernel
theorem tiles158AACAC_ok : tiles158AACAC.ok sector158 40960 40960 8192 x158.left.left.right.left.right y158.left.left.right.left.right = true := by decide +kernel
theorem tiles142AACBD_ok : tiles142AACBD.ok sector142 57344 40960 8192 x142.left.left.right.right.right y142.left.left.right.left.right = true := by decide +kernel
theorem y158LLR_head : rootCheck sector158.right 32768 32768 y158.left.left.right = true := by decide +kernel
theorem y158LLLL_head : rootCheck sector158.right 0 16384 y158.left.left.left.left = true := by decide +kernel
theorem y142LLRR_head : rootCheck sector142.right 49152 16384 y142.left.left.right.right = true := by decide +kernel
theorem tiles142ABBBC_ok : tiles142ABBBC.ok sector142 73728 49152 8192 x142.left.right.left.left.right y142.left.left.right.right.left = true := by decide +kernel
theorem x158_head : rootCheck sector158.left 0 262144 x158 = true := by decide +kernel
theorem x158LLL_head : rootCheck sector158.left 0 32768 x158.left.left.left = true := by decide +kernel
theorem x158LLLLLL_head : rootCheck sector158.left 0 4096 x158.left.left.left.left.left.left = true := by decide +kernel
theorem y110LLL_head : rootCheck sector110.right 0 32768 y110.left.left.left = true := by decide +kernel
theorem x142LRLL_head : rootCheck sector142.left 65536 16384 x142.left.right.left.left = true := by decide +kernel
theorem x142LLLLRR_head : rootCheck sector142.left 12288 4096 x142.left.left.left.left.right.right = true := by decide +kernel
theorem y94LLLR_head : rootCheck sector94.right 16384 16384 y94.left.left.left.right = true := by decide +kernel
theorem x126LLR_head : rootCheck sector126.left 32768 32768 x126.left.left.right = true := by decide +kernel
theorem y78LL_head : rootCheck sector78.right 0 65536 y78.left.left = true := by decide +kernel
theorem x110LRLR_head : rootCheck sector110.left 81920 16384 x110.left.right.left.right = true := by decide +kernel
theorem x110LLLRLR_head : rootCheck sector110.left 20480 4096 x110.left.left.left.right.left.right = true := by decide +kernel
theorem tiles78AABC_ok : tiles78AABC.ok sector78 49152 0 16384 x78.left.left.right.right y78.left.left.left.left = true := by decide +kernel
theorem x94LRLR_head : rootCheck sector94.left 81920 16384 x94.left.right.left.right = true := by decide +kernel
theorem y46_head : rootCheck sector46.right 0 262144 y46 = true := by decide +kernel
theorem x78L_head : rootCheck sector78.left 0 131072 x78.left = true := by decide +kernel
theorem tiles126ABD_ok : tiles126ABD.ok sector126 98304 32768 32768 x126.left.right.right y126.left.left.right = true := by decide +kernel
theorem tiles110AAAA_ok : tiles110AAAA.ok sector110 0 0 16384 x110.left.left.left.left y110.left.left.left.left = true := by decide +kernel
theorem tiles110ABBCB_ok : tiles110ABBCB.ok sector110 81920 40960 8192 x110.left.right.left.right.left y110.left.left.right.left.right = true := by decide +kernel
theorem tiles110AAABBCC_ok : tiles110AAABBCC.ok sector110 22528 8192 2048 x110.left.left.left.right.left.right.right y110.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles110ABBCC_ok : tiles110ABBCC.ok sector110 90112 32768 8192 x110.left.right.left.right.right y110.left.left.right.left.left = true := by decide +kernel
theorem tiles94ABDD_ok : tiles94ABDD.ok sector94 114688 49152 16384 x94.left.right.right.right y94.left.left.right.right = true := by decide +kernel
theorem tiles94AAABC_ok : tiles94AAABC.ok sector94 24576 0 8192 x94.left.left.left.right.right y94.left.left.left.left.left = true := by decide +kernel
theorem tiles78AAC_ok : tiles78AAC.ok sector78 32768 32768 32768 x78.left.left.right y78.left.left.right = true := by decide +kernel
theorem tiles30C_ok : tiles30C.ok sector30 131072 131072 131072 x30.right y30.right = true := by decide +kernel
theorem tiles158AAAACBD_ok : tiles158AAAACBD.ok sector158 14336 10240 2048 x158.left.left.left.left.right.right.right y158.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles142AACBB_ok : tiles142AACBB.ok sector142 49152 40960 8192 x142.left.left.right.right.left y142.left.left.right.left.right = true := by decide +kernel
theorem tiles126ABBAC_ok : tiles126ABBAC.ok sector126 73728 32768 8192 x126.left.right.left.left.right y126.left.left.right.left.left = true := by decide +kernel
theorem tiles110ABDC_ok : tiles110ABDC.ok sector110 114688 32768 16384 x110.left.right.right.right y110.left.left.right.left = true := by decide +kernel
theorem tiles110AABBD_ok : tiles110AABBD.ok sector110 40960 24576 8192 x110.left.left.right.left.right y110.left.left.left.right.right = true := by decide +kernel
theorem y62LR_ok : y62.left.right.ok sub120Knots samples sector62.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
