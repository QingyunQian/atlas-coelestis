import Conjectures.PerdewSunFx.Sub120.Sub120CoverData14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x142LLLRL_ok : x142.left.left.left.right.left.ok sub120Knots samples sector142.left 16384 8192 = true := by decide +kernel
theorem y142LLRRL_ok : y142.left.left.right.right.left.ok sub120Knots samples sector142.right 49152 8192 = true := by decide +kernel
theorem x158LLLRRR_ok : x158.left.left.left.right.right.right.ok sub120Knots samples sector158.left 28672 4096 = true := by decide +kernel
theorem y158LLLRLLL_ok : y158.left.left.left.right.left.left.left.ok sub120Knots samples sector158.right 16384 2048 = true := by decide +kernel
theorem x142LLRRL_ok : x142.left.left.right.right.left.ok sub120Knots samples sector142.left 49152 8192 = true := by decide +kernel
theorem y126LLLRL_ok : y126.left.left.left.right.left.ok sub120Knots samples sector126.right 16384 8192 = true := by decide +kernel
theorem y110LLLRR_ok : y110.left.left.left.right.right.ok sub120Knots samples sector110.right 24576 8192 = true := by decide +kernel
theorem x126LRLLR_ok : x126.left.right.left.left.right.ok sub120Knots samples sector126.left 73728 8192 = true := by decide +kernel
theorem x126LLLRR_ok : x126.left.left.left.right.right.ok sub120Knots samples sector126.left 24576 8192 = true := by decide +kernel
theorem y158LLLRLLR_ok : y158.left.left.left.right.left.left.right.ok sub120Knots samples sector158.right 18432 2048 = true := by decide +kernel
theorem x62R_ok : x62.right.ok sub120Knots samples sector62.left 131072 131072 = true := by decide +kernel
theorem x94LRRLL_ok : x94.left.right.right.left.left.ok sub120Knots samples sector94.left 98304 8192 = true := by decide +kernel
theorem y78LLLRL_ok : y78.left.left.left.right.left.ok sub120Knots samples sector78.right 16384 8192 = true := by decide +kernel
theorem sector30_ok : sector30.ok ends = true := by decide +kernel
theorem y158LLLRLR_ok : y158.left.left.left.right.left.right.ok sub120Knots samples sector158.right 20480 4096 = true := by decide +kernel
theorem y142LLLLRLRR_ok : y142.left.left.left.left.right.left.right.right.ok sub120Knots samples sector142.right 11264 1024 = true := by decide +kernel
theorem x142LRR_ok : x142.left.right.right.ok sub120Knots samples sector142.left 98304 32768 = true := by decide +kernel
theorem x30LRL_ok : x30.left.right.left.ok sub120Knots samples sector30.left 65536 32768 = true := by decide +kernel
theorem x158R_ok : x158.right.ok sub120Knots samples sector158.left 131072 131072 = true := by decide +kernel
theorem x158LLLLLR_ok : x158.left.left.left.left.left.right.ok sub120Knots samples sector158.left 4096 4096 = true := by decide +kernel
theorem tiles94AAABD_ok : tiles94AAABD.ok sector94 24576 8192 8192 x94.left.left.left.right.right y94.left.left.left.left.right = true := by decide +kernel
theorem tiles126ABBD_ok : tiles126ABBD.ok sector126 81920 49152 16384 x126.left.right.left.right y126.left.left.right.right = true := by decide +kernel
theorem tiles158AAACB_ok : tiles158AAACB.ok sector158 24576 16384 8192 x158.left.left.left.right.right y158.left.left.left.right.left = true := by decide +kernel
theorem tiles158AAAB_ok : tiles158AAAB.ok sector158 16384 0 16384 x158.left.left.left.right y158.left.left.left.left = true := by decide +kernel
theorem tiles110ABBCDA_ok : tiles110ABBCDA.ok sector110 90112 40960 4096 x110.left.right.left.right.right.left y110.left.left.right.left.right.left = true := by decide +kernel
theorem tiles46ABC_ok : tiles46ABC.ok sector46 98304 0 32768 x46.left.right.right y46.left.left.left = true := by decide +kernel
theorem tiles46ABA_ok : tiles46ABA.ok sector46 65536 0 32768 x46.left.right.left y46.left.left.left = true := by decide +kernel
theorem y158LLL_head : rootCheck sector158.right 0 32768 y158.left.left.left = true := by decide +kernel
theorem y158LLLLLL_head : rootCheck sector158.right 0 4096 y158.left.left.left.left.left.left = true := by decide +kernel
theorem y142LLLLR_head : rootCheck sector142.right 8192 8192 y142.left.left.left.left.right = true := by decide +kernel
theorem y126LLRL_head : rootCheck sector126.right 32768 16384 y126.left.left.right.left = true := by decide +kernel
theorem x158LRLL_head : rootCheck sector158.left 65536 16384 x158.left.right.left.left = true := by decide +kernel
theorem x158LLLRLR_head : rootCheck sector158.left 20480 4096 x158.left.left.left.right.left.right = true := by decide +kernel
theorem y110_head : rootCheck sector110.right 0 262144 y110 = true := by decide +kernel
theorem y110LLLL_head : rootCheck sector110.right 0 16384 y110.left.left.left.left = true := by decide +kernel
theorem x142LLR_head : rootCheck sector142.left 32768 32768 x142.left.left.right = true := by decide +kernel
theorem tiles94ABB_ok : tiles94ABB.ok sector94 65536 32768 32768 x94.left.right.left y94.left.left.right = true := by decide +kernel
theorem y94LLLLR_head : rootCheck sector94.right 8192 8192 y94.left.left.left.left.right = true := by decide +kernel
theorem x126LLLRL_head : rootCheck sector126.left 16384 8192 x126.left.left.left.right.left = true := by decide +kernel
theorem x110_head : rootCheck sector110.left 0 262144 x110 = true := by decide +kernel
theorem x110LRLRR_head : rootCheck sector110.left 90112 8192 x110.left.right.left.right.right = true := by decide +kernel
theorem tiles142AABBA_ok : tiles142AABBA.ok sector142 32768 16384 8192 x142.left.left.right.left.left y142.left.left.left.right.left = true := by decide +kernel
theorem tiles142AC_ok : tiles142AC.ok sector142 65536 65536 65536 x142.left.right y142.left.right = true := by decide +kernel
theorem x94LRRL_head : rootCheck sector94.left 98304 16384 x94.left.right.right.left = true := by decide +kernel
theorem tiles126B_ok : tiles126B.ok sector126 131072 0 131072 x126.right y126.left = true := by decide +kernel
theorem x78LRRL_head : rootCheck sector78.left 98304 16384 x78.left.right.right.left = true := by decide +kernel
theorem tiles94ABDC_ok : tiles94ABDC.ok sector94 114688 32768 16384 x94.left.right.right.right y94.left.left.right.left = true := by decide +kernel
theorem tiles94AABB_ok : tiles94AABB.ok sector94 32768 16384 16384 x94.left.left.right.left y94.left.left.left.right = true := by decide +kernel
theorem tiles110ABDD_ok : tiles110ABDD.ok sector110 114688 49152 16384 x110.left.right.right.right y110.left.left.right.right = true := by decide +kernel
theorem tiles142ABBBD_ok : tiles142ABBBD.ok sector142 73728 57344 8192 x142.left.right.left.left.right y142.left.left.right.right.right = true := by decide +kernel
theorem x14_head : rootCheck sector14.left 0 262144 x14 = true := by decide +kernel
theorem tiles94ABDB_ok : tiles94ABDB.ok sector94 98304 49152 16384 x94.left.right.right.left y94.left.left.right.right = true := by decide +kernel
theorem tiles78AC_ok : tiles78AC.ok sector78 65536 65536 65536 x78.left.right y78.left.right = true := by decide +kernel
theorem tiles62C_ok : tiles62C.ok sector62 131072 131072 131072 x62.right y62.right = true := by decide +kernel
theorem tiles158ABD_ok : tiles158ABD.ok sector158 98304 32768 32768 x158.left.right.right y158.left.left.right = true := by decide +kernel
theorem tiles158AAAACBBC_ok : tiles158AAAACBBC.ok sector158 13312 10240 1024 x158.left.left.left.left.right.right.left.right y158.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles142AABC_ok : tiles142AABC.ok sector142 49152 0 16384 x142.left.left.right.right y142.left.left.left.left = true := by decide +kernel
theorem tiles126AABC_ok : tiles126AABC.ok sector126 49152 0 16384 x126.left.left.right.right y126.left.left.left.left = true := by decide +kernel
theorem tiles110ABBD_ok : tiles110ABBD.ok sector110 81920 49152 16384 x110.left.right.left.right y110.left.left.right.right = true := by decide +kernel
theorem tiles110AAAC_ok : tiles110AAAC.ok sector110 16384 16384 16384 x110.left.left.left.right y110.left.left.left.right = true := by decide +kernel
theorem y46LR_ok : y46.left.right.ok sub120Knots samples sector46.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
