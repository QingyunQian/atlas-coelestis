import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y142LLLRL_ok : y142.left.left.left.right.left.ok sub120Knots samples sector142.right 16384 8192 = true := by decide +kernel
theorem y94LLR_ok : y94.left.left.right.ok sub120Knots samples sector94.right 32768 32768 = true := by decide +kernel
theorem x126LLRRR_ok : x126.left.left.right.right.right.ok sub120Knots samples sector126.left 57344 8192 = true := by decide +kernel
theorem y158LLLLRLRR_ok : y158.left.left.left.left.right.left.right.right.ok sub120Knots samples sector158.right 11264 1024 = true := by decide +kernel
theorem x142LLRLRL_ok : x142.left.left.right.left.right.left.ok sub120Knots samples sector142.left 40960 4096 = true := by decide +kernel
theorem y126LLLLRLL_ok : y126.left.left.left.left.right.left.left.ok sub120Knots samples sector126.right 8192 2048 = true := by decide +kernel
theorem y110LLLRL_ok : y110.left.left.left.right.left.ok sub120Knots samples sector110.right 16384 8192 = true := by decide +kernel
theorem x126LLRRL_ok : x126.left.left.right.right.left.ok sub120Knots samples sector126.left 49152 8192 = true := by decide +kernel
theorem x126LLLL_ok : x126.left.left.left.left.ok sub120Knots samples sector126.left 0 16384 = true := by decide +kernel
theorem x126LRR_ok : x126.left.right.right.ok sub120Knots samples sector126.left 98304 32768 = true := by decide +kernel
theorem x142LLLLRRRR_ok : x142.left.left.left.left.right.right.right.right.ok sub120Knots samples sector142.left 15360 1024 = true := by decide +kernel
theorem y142LLLLRR_ok : y142.left.left.left.left.right.right.ok sub120Knots samples sector142.right 12288 4096 = true := by decide +kernel
theorem y126LR_ok : y126.left.right.ok sub120Knots samples sector126.right 65536 65536 = true := by decide +kernel
theorem y94LLLLRR_ok : y94.left.left.left.left.right.right.ok sub120Knots samples sector94.right 12288 4096 = true := by decide +kernel
theorem sector158_ok : sector158.ok ends = true := by decide +kernel
theorem x78LRRLL_ok : x78.left.right.right.left.left.ok sub120Knots samples sector78.left 98304 8192 = true := by decide +kernel
theorem x158LLLLLLR_ok : x158.left.left.left.left.left.left.right.ok sub120Knots samples sector158.left 2048 2048 = true := by decide +kernel
theorem x94LRRR_ok : x94.left.right.right.right.ok sub120Knots samples sector94.left 114688 16384 = true := by decide +kernel
theorem tiles158AAACAB_ok : tiles158AAACAB.ok sector158 20480 16384 4096 x158.left.left.left.right.left.right y158.left.left.left.right.left.left = true := by decide +kernel
theorem tiles158AAAACBBD_ok : tiles158AAAACBBD.ok sector158 13312 11264 1024 x158.left.left.left.left.right.right.left.right y158.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles78AABA_ok : tiles78AABA.ok sector78 32768 0 16384 x78.left.left.right.left y78.left.left.left.left = true := by decide +kernel
theorem tiles126AABBA_ok : tiles126AABBA.ok sector126 32768 16384 8192 x126.left.left.right.left.left y126.left.left.left.right.left = true := by decide +kernel
theorem tiles110ABBCA_ok : tiles110ABBCA.ok sector110 81920 32768 8192 x110.left.right.left.right.left y110.left.left.right.left.left = true := by decide +kernel
theorem tiles142AABBB_ok : tiles142AABBB.ok sector142 32768 24576 8192 x142.left.left.right.left.left y142.left.left.left.right.right = true := by decide +kernel
theorem tiles142AAAACBA_ok : tiles142AAAACBA.ok sector142 12288 8192 2048 x142.left.left.left.left.right.right.left y142.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles78ABCBB_ok : tiles78ABCBB.ok sector78 98304 24576 8192 x78.left.right.right.left.left y78.left.left.left.right.right = true := by decide +kernel
theorem tiles158AAB_ok : tiles158AAB.ok sector158 32768 0 32768 x158.left.left.right y158.left.left.left = true := by decide +kernel
theorem y158LLRLR_head : rootCheck sector158.right 40960 8192 y158.left.left.right.left.right = true := by decide +kernel
theorem y158LLLLRLR_head : rootCheck sector158.right 10240 2048 y158.left.left.left.left.right.left.right = true := by decide +kernel
theorem y142LLLR_head : rootCheck sector142.right 16384 16384 y142.left.left.left.right = true := by decide +kernel
theorem y126LL_head : rootCheck sector126.right 0 65536 y126.left.left = true := by decide +kernel
theorem x158LR_head : rootCheck sector158.left 65536 65536 x158.left.right = true := by decide +kernel
theorem x158LLLRR_head : rootCheck sector158.left 24576 8192 x158.left.left.left.right.right = true := by decide +kernel
theorem tiles46AA_ok : tiles46AA.ok sector46 0 0 65536 x46.left.left y46.left.left = true := by decide +kernel
theorem y110LLLLRL_head : rootCheck sector110.right 8192 4096 y110.left.left.left.left.right.left = true := by decide +kernel
theorem x142LLRL_head : rootCheck sector142.left 32768 16384 x142.left.left.right.left = true := by decide +kernel
theorem tiles142ABBD_ok : tiles142ABBD.ok sector142 81920 49152 16384 x142.left.right.left.right y142.left.left.right.right = true := by decide +kernel
theorem x126L_head : rootCheck sector126.left 0 131072 x126.left = true := by decide +kernel
theorem x126LLRL_head : rootCheck sector126.left 32768 16384 x126.left.left.right.left = true := by decide +kernel
theorem y78LLLR_head : rootCheck sector78.right 16384 16384 y78.left.left.left.right = true := by decide +kernel
theorem x110LL_head : rootCheck sector110.left 0 65536 x110.left.left = true := by decide +kernel
theorem tiles126ABBC_ok : tiles126ABBC.ok sector126 81920 32768 16384 x126.left.right.left.right y126.left.left.right.left = true := by decide +kernel
theorem x94L_head : rootCheck sector94.left 0 131072 x94.left = true := by decide +kernel
theorem x94LRR_head : rootCheck sector94.left 98304 32768 x94.left.right.right = true := by decide +kernel
theorem x94LLLRR_head : rootCheck sector94.left 24576 8192 x94.left.left.left.right.right = true := by decide +kernel
theorem x78_head : rootCheck sector78.left 0 262144 x78 = true := by decide +kernel
theorem tiles158AAACAC_ok : tiles158AAACAC.ok sector158 20480 20480 4096 x158.left.left.left.right.left.right y158.left.left.left.right.left.right = true := by decide +kernel
theorem tiles142B_ok : tiles142B.ok sector142 131072 0 131072 x142.right y142.left = true := by decide +kernel
theorem tiles158AAAAB_ok : tiles158AAAAB.ok sector158 8192 0 8192 x158.left.left.left.left.right y158.left.left.left.left.left = true := by decide +kernel
theorem tiles110ABBCDD_ok : tiles110ABBCDD.ok sector110 94208 45056 4096 x110.left.right.left.right.right.right y110.left.left.right.left.right.right = true := by decide +kernel
theorem tiles142AAAACBC_ok : tiles142AAAACBC.ok sector142 14336 8192 2048 x142.left.left.left.left.right.right.right y142.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles94ABC_ok : tiles94ABC.ok sector94 98304 0 32768 x94.left.right.right y94.left.left.left = true := by decide +kernel
theorem tiles78ABCC_ok : tiles78ABCC.ok sector78 114688 0 16384 x78.left.right.right.right y78.left.left.left.left = true := by decide +kernel
theorem tiles62AC_ok : tiles62AC.ok sector62 65536 65536 65536 x62.left.right y62.left.right = true := by decide +kernel
theorem tiles158ABC_ok : tiles158ABC.ok sector158 98304 0 32768 x158.left.right.right y158.left.left.left = true := by decide +kernel
theorem tiles158AAAACBA_ok : tiles158AAAACBA.ok sector158 12288 8192 2048 x158.left.left.left.left.right.right.left y158.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles142AABBC_ok : tiles142AABBC.ok sector142 40960 16384 8192 x142.left.left.right.left.right y142.left.left.left.right.left = true := by decide +kernel
theorem tiles126AABBB_ok : tiles126AABBB.ok sector126 32768 24576 8192 x126.left.left.right.left.left y126.left.left.left.right.right = true := by decide +kernel
theorem tiles110ABBCDB_ok : tiles110ABBCDB.ok sector110 90112 45056 4096 x110.left.right.left.right.right.left y110.left.left.right.left.right.right = true := by decide +kernel
theorem tiles110AAABC_ok : tiles110AAABC.ok sector110 24576 0 8192 x110.left.left.left.right.right y110.left.left.left.left.left = true := by decide +kernel
theorem y110R_ok : y110.right.ok sub120Knots samples sector110.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
