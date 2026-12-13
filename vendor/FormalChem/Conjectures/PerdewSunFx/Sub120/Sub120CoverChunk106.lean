import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y142LLRLL_ok : y142.left.left.right.left.left.ok sub120Knots samples sector142.right 32768 8192 = true := by decide +kernel
theorem y94LLLLRL_ok : y94.left.left.left.left.right.left.ok sub120Knots samples sector94.right 8192 4096 = true := by decide +kernel
theorem y158LR_ok : y158.left.right.ok sub120Knots samples sector158.right 65536 65536 = true := by decide +kernel
theorem y158LLRLLR_ok : y158.left.left.right.left.left.right.ok sub120Knots samples sector158.right 36864 4096 = true := by decide +kernel
theorem x158LLLRLRL_ok : x158.left.left.left.right.left.right.left.ok sub120Knots samples sector158.left 20480 2048 = true := by decide +kernel
theorem x142LRLR_ok : x142.left.right.left.right.ok sub120Knots samples sector142.left 81920 16384 = true := by decide +kernel
theorem x142LRLLR_ok : x142.left.right.left.left.right.ok sub120Knots samples sector142.left 73728 8192 = true := by decide +kernel
theorem y158LLLLRLL_ok : y158.left.left.left.left.right.left.left.ok sub120Knots samples sector158.right 8192 2048 = true := by decide +kernel
theorem x110LLRRR_ok : x110.left.left.right.right.right.ok sub120Knots samples sector110.left 57344 8192 = true := by decide +kernel
theorem x142LLRLRR_ok : x142.left.left.right.left.right.right.ok sub120Knots samples sector142.left 45056 4096 = true := by decide +kernel
theorem x94LLRLR_ok : x94.left.left.right.left.right.ok sub120Knots samples sector94.left 40960 8192 = true := by decide +kernel
theorem y158LLRLLL_ok : y158.left.left.right.left.left.left.ok sub120Knots samples sector158.right 32768 4096 = true := by decide +kernel
theorem x78LRLL_ok : x78.left.right.left.left.ok sub120Knots samples sector78.left 65536 16384 = true := by decide +kernel
theorem y30_ok : y30.ok sub120Knots samples sector30.right 0 262144 = true := by decide +kernel
theorem sector14_ok : sector14.ok ends = true := by decide +kernel
theorem x158LLRLRL_ok : x158.left.left.right.left.right.left.ok sub120Knots samples sector158.left 40960 4096 = true := by decide +kernel
theorem x110LLLRLL_ok : x110.left.left.left.right.left.left.ok sub120Knots samples sector110.left 16384 4096 = true := by decide +kernel
theorem x30R_ok : x30.right.ok sub120Knots samples sector30.left 131072 131072 = true := by decide +kernel
theorem y94LLLLL_ok : y94.left.left.left.left.left.ok sub120Knots samples sector94.right 0 8192 = true := by decide +kernel
theorem x14L_ok : x14.left.ok sub120Knots samples sector14.left 0 131072 = true := by decide +kernel
theorem x14R_ok : x14.right.ok sub120Knots samples sector14.left 131072 131072 = true := by decide +kernel
theorem tiles126AAC_ok : tiles126AAC.ok sector126 32768 32768 32768 x126.left.left.right y126.left.left.right = true := by decide +kernel
theorem tiles30AB_ok : tiles30AB.ok sector30 65536 0 65536 x30.left.right y30.left.left = true := by decide +kernel
theorem tiles94AABA_ok : tiles94AABA.ok sector94 32768 0 16384 x94.left.left.right.left y94.left.left.left.left = true := by decide +kernel
theorem tiles110ABA_ok : tiles110ABA.ok sector110 65536 0 32768 x110.left.right.left y110.left.left.left = true := by decide +kernel
theorem tiles142ABBBA_ok : tiles142ABBBA.ok sector142 65536 49152 8192 x142.left.right.left.left.left y142.left.left.right.right.left = true := by decide +kernel
theorem tiles78ABAB_ok : tiles78ABAB.ok sector78 65536 16384 16384 x78.left.right.left.left y78.left.left.left.right = true := by decide +kernel
theorem y158L_head : rootCheck sector158.right 0 131072 y158.left = true := by decide +kernel
theorem y158LLLRL_head : rootCheck sector158.right 16384 8192 y158.left.left.left.right.left = true := by decide +kernel
theorem y142LL_head : rootCheck sector142.right 0 65536 y142.left.left = true := by decide +kernel
theorem tiles94ABABD_ok : tiles94ABABD.ok sector94 73728 24576 8192 x94.left.right.left.left.right y94.left.left.left.right.right = true := by decide +kernel
theorem y126LLLL_head : rootCheck sector126.right 0 16384 y126.left.left.left.left = true := by decide +kernel
theorem x158LLRR_head : rootCheck sector158.left 49152 16384 x158.left.left.right.right = true := by decide +kernel
theorem x158LLLLRR_head : rootCheck sector158.left 12288 4096 x158.left.left.left.left.right.right = true := by decide +kernel
theorem y110LLR_head : rootCheck sector110.right 32768 32768 y110.left.left.right = true := by decide +kernel
theorem x142L_head : rootCheck sector142.left 0 131072 x142.left = true := by decide +kernel
theorem x142LLLR_head : rootCheck sector142.left 16384 16384 x142.left.left.left.right = true := by decide +kernel
theorem y94L_head : rootCheck sector94.right 0 131072 y94.left = true := by decide +kernel
theorem x126LRLR_head : rootCheck sector126.left 81920 16384 x126.left.right.left.right = true := by decide +kernel
theorem tiles110AABDB_ok : tiles110AABDB.ok sector110 49152 24576 8192 x110.left.left.right.right.left y110.left.left.left.right.right = true := by decide +kernel
theorem x110LR_head : rootCheck sector110.left 65536 65536 x110.left.right = true := by decide +kernel
theorem x110LLL_head : rootCheck sector110.left 0 32768 x110.left.left.left = true := by decide +kernel
theorem y62LLL_head : rootCheck sector62.right 0 32768 y62.left.left.left = true := by decide +kernel
theorem x94LL_head : rootCheck sector94.left 0 65536 x94.left.left = true := by decide +kernel
theorem y46LL_head : rootCheck sector46.right 0 65536 y46.left.left = true := by decide +kernel
theorem x78LRR_head : rootCheck sector78.left 98304 32768 x78.left.right.right = true := by decide +kernel
theorem tiles110ABDB_ok : tiles110ABDB.ok sector110 98304 49152 16384 x110.left.right.right.left y110.left.left.right.right = true := by decide +kernel
theorem tiles142AAAAB_ok : tiles142AAAAB.ok sector142 8192 0 8192 x142.left.left.left.left.right y142.left.left.left.left.left = true := by decide +kernel
theorem tiles158ABBBD_ok : tiles158ABBBD.ok sector158 73728 57344 8192 x158.left.right.left.left.right y158.left.left.right.right.right = true := by decide +kernel
theorem tiles158ABBBA_ok : tiles158ABBBA.ok sector158 65536 49152 8192 x158.left.right.left.left.left y158.left.left.right.right.left = true := by decide +kernel
theorem tiles110AAABA_ok : tiles110AAABA.ok sector110 16384 0 8192 x110.left.left.left.right.left y110.left.left.left.left.left = true := by decide +kernel
theorem tiles94ABABC_ok : tiles94ABABC.ok sector94 73728 16384 8192 x94.left.right.left.left.right y94.left.left.left.right.left = true := by decide +kernel
theorem tiles78ABCBA_ok : tiles78ABCBA.ok sector78 98304 16384 8192 x78.left.right.right.left.left y78.left.left.left.right.left = true := by decide +kernel
theorem tiles62ABB_ok : tiles62ABB.ok sector62 65536 32768 32768 x62.left.right.left y62.left.left.right = true := by decide +kernel
theorem tiles158ABBC_ok : tiles158ABBC.ok sector158 81920 32768 16384 x158.left.right.left.right y158.left.left.right.left = true := by decide +kernel
theorem tiles142ABC_ok : tiles142ABC.ok sector142 98304 0 32768 x142.left.right.right y142.left.left.left = true := by decide +kernel
theorem tiles142AAAACC_ok : tiles142AAAACC.ok sector142 12288 12288 4096 x142.left.left.left.left.right.right y142.left.left.left.left.right.right = true := by decide +kernel
theorem tiles126AAABC_ok : tiles126AAABC.ok sector126 24576 0 8192 x126.left.left.left.right.right y126.left.left.left.left.left = true := by decide +kernel
theorem tiles110ABBAD_ok : tiles110ABBAD.ok sector110 73728 40960 8192 x110.left.right.left.left.right y110.left.left.right.left.right = true := by decide +kernel
theorem tiles110AAABBB_ok : tiles110AAABBB.ok sector110 16384 12288 4096 x110.left.left.left.right.left.left y110.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
