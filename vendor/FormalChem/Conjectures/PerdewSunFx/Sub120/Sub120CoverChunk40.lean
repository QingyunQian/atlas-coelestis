import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x157LLLRLR_ok : x157.left.left.left.right.left.right.ok sub120Knots samples sector157.left 20480 4096 = true := by decide +kernel
theorem x141LLLLRRRL_ok : x141.left.left.left.left.right.right.right.left.ok sub120Knots samples sector141.left 14336 1024 = true := by decide +kernel
theorem x125LRLLLL_ok : x125.left.right.left.left.left.left.ok sub120Knots samples sector125.left 65536 4096 = true := by decide +kernel
theorem y109LLLLRLL_ok : y109.left.left.left.left.right.left.left.ok sub120Knots samples sector109.right 8192 2048 = true := by decide +kernel
theorem y125LLRR_ok : y125.left.left.right.right.ok sub120Knots samples sector125.right 49152 16384 = true := by decide +kernel
theorem y125LLLLRLL_ok : y125.left.left.left.left.right.left.left.ok sub120Knots samples sector125.right 8192 2048 = true := by decide +kernel
theorem x109LRRLL_ok : x109.left.right.right.left.left.ok sub120Knots samples sector109.left 98304 8192 = true := by decide +kernel
theorem x141LLLRLL_ok : x141.left.left.left.right.left.left.ok sub120Knots samples sector141.left 16384 4096 = true := by decide +kernel
theorem x93LLLRRL_ok : x93.left.left.left.right.right.left.ok sub120Knots samples sector93.left 24576 4096 = true := by decide +kernel
theorem x109LRLRRR_ok : x109.left.right.left.right.right.right.ok sub120Knots samples sector109.left 94208 4096 = true := by decide +kernel
theorem x157LLRLRL_ok : x157.left.left.right.left.right.left.ok sub120Knots samples sector157.left 40960 4096 = true := by decide +kernel
theorem x125LRLRR_ok : x125.left.right.left.right.right.ok sub120Knots samples sector125.left 90112 8192 = true := by decide +kernel
theorem y125LR_ok : y125.left.right.ok sub120Knots samples sector125.right 65536 65536 = true := by decide +kernel
theorem x77LRRLR_ok : x77.left.right.right.left.right.ok sub120Knots samples sector77.left 106496 8192 = true := by decide +kernel
theorem sector77_ok : sector77.ok ends = true := by decide +kernel
theorem y77LLR_ok : y77.left.left.right.ok sub120Knots samples sector77.right 32768 32768 = true := by decide +kernel
theorem tiles141AAAACBD_ok : tiles141AAAACBD.ok sector141 14336 10240 2048 x141.left.left.left.left.right.right.right y141.left.left.left.left.right.left.right = true := by decide +kernel
theorem x45LRRR_ok : x45.left.right.right.right.ok sub120Knots samples sector45.left 114688 16384 = true := by decide +kernel
theorem x45LRLR_ok : x45.left.right.left.right.ok sub120Knots samples sector45.left 81920 16384 = true := by decide +kernel
theorem tiles109AAABB_ok : tiles109AAABB.ok sector109 16384 8192 8192 x109.left.left.left.right.left y109.left.left.left.left.right = true := by decide +kernel
theorem x141LLLLRL_ok : x141.left.left.left.left.right.left.ok sub120Knots samples sector141.left 8192 4096 = true := by decide +kernel
theorem tiles125ABBAA_ok : tiles125ABBAA.ok sector125 65536 32768 8192 x125.left.right.left.left.left y125.left.left.right.left.left = true := by decide +kernel
theorem x29LL_ok : x29.left.left.ok sub120Knots samples sector29.left 0 65536 = true := by decide +kernel
theorem tiles157AAACAA_ok : tiles157AAACAA.ok sector157 16384 16384 4096 x157.left.left.left.right.left.left y157.left.left.left.right.left.left = true := by decide +kernel
theorem tiles157ABBBB_ok : tiles157ABBBB.ok sector157 65536 57344 8192 x157.left.right.left.left.left y157.left.left.right.right.right = true := by decide +kernel
theorem tiles93AABD_ok : tiles93AABD.ok sector93 49152 16384 16384 x93.left.left.right.right y93.left.left.left.right = true := by decide +kernel
theorem tiles45B_ok : tiles45B.ok sector45 131072 0 131072 x45.right y45.left = true := by decide +kernel
theorem y157LL_head : rootCheck sector157.right 0 65536 y157.left.left = true := by decide +kernel
theorem y157LLRLR_head : rootCheck sector157.right 40960 8192 y157.left.left.right.left.right = true := by decide +kernel
theorem y157LLLLRLR_head : rootCheck sector157.right 10240 2048 y157.left.left.left.left.right.left.right = true := by decide +kernel
theorem y141LLLR_head : rootCheck sector141.right 16384 16384 y141.left.left.left.right = true := by decide +kernel
theorem y125LL_head : rootCheck sector125.right 0 65536 y125.left.left = true := by decide +kernel
theorem x157L_head : rootCheck sector157.left 0 131072 x157.left = true := by decide +kernel
theorem x157LLRLL_head : rootCheck sector157.left 32768 8192 x157.left.left.right.left.left = true := by decide +kernel
theorem x157LLLLLL_head : rootCheck sector157.left 0 4096 x157.left.left.left.left.left.left = true := by decide +kernel
theorem x141L_head : rootCheck sector141.left 0 131072 x141.left = true := by decide +kernel
theorem x141LLRR_head : rootCheck sector141.left 49152 16384 x141.left.left.right.right = true := by decide +kernel
theorem tiles125AABBC_ok : tiles125AABBC.ok sector125 40960 16384 8192 x125.left.left.right.left.right y125.left.left.left.right.left = true := by decide +kernel
theorem x125LRLR_head : rootCheck sector125.left 81920 16384 x125.left.right.left.right = true := by decide +kernel
theorem x125LLRR_head : rootCheck sector125.left 49152 16384 x125.left.left.right.right = true := by decide +kernel
theorem tiles157AACCBC_ok : tiles157AACCBC.ok sector157 61440 49152 4096 x157.left.left.right.right.right.right y157.left.left.right.right.left.left = true := by decide +kernel
theorem x109_head : rootCheck sector109.left 0 262144 x109 = true := by decide +kernel
theorem x109LLR_head : rootCheck sector109.left 32768 32768 x109.left.left.right = true := by decide +kernel
theorem tiles157AACABA_ok : tiles157AACABA.ok sector157 40960 32768 4096 x157.left.left.right.left.right.left y157.left.left.right.left.left.left = true := by decide +kernel
theorem x93LLLR_head : rootCheck sector93.left 16384 16384 x93.left.left.left.right = true := by decide +kernel
theorem tiles125ABD_ok : tiles125ABD.ok sector125 98304 32768 32768 x125.left.right.right y125.left.left.right = true := by decide +kernel
theorem tiles77ABCD_ok : tiles77ABCD.ok sector77 114688 16384 16384 x77.left.right.right.right y77.left.left.left.right = true := by decide +kernel
theorem x61LR_head : rootCheck sector61.left 65536 65536 x61.left.right = true := by decide +kernel
theorem x61LLR_head : rootCheck sector61.left 32768 32768 x61.left.left.right = true := by decide +kernel
theorem tiles109AAAA_ok : tiles109AAAA.ok sector109 0 0 16384 x109.left.left.left.left y109.left.left.left.left = true := by decide +kernel
theorem tiles109ABDB_ok : tiles109ABDB.ok sector109 98304 49152 16384 x109.left.right.right.left y109.left.left.right.right = true := by decide +kernel
theorem tiles109AAABA_ok : tiles109AAABA.ok sector109 16384 0 8192 x109.left.left.left.right.left y109.left.left.left.left.left = true := by decide +kernel
theorem tiles77C_ok : tiles77C.ok sector77 131072 131072 131072 x77.right y77.right = true := by decide +kernel
theorem tiles61AC_ok : tiles61AC.ok sector61 65536 65536 65536 x61.left.right y61.left.right = true := by decide +kernel
theorem tiles29ABB_ok : tiles29ABB.ok sector29 65536 32768 32768 x29.left.right.left y29.left.left.right = true := by decide +kernel
theorem tiles157AACCA_ok : tiles157AACCA.ok sector157 49152 49152 8192 x157.left.left.right.right.left y157.left.left.right.right.left = true := by decide +kernel
theorem tiles141ABA_ok : tiles141ABA.ok sector141 65536 0 32768 x141.left.right.left y141.left.left.left = true := by decide +kernel
theorem tiles125C_ok : tiles125C.ok sector125 131072 131072 131072 x125.right y125.right = true := by decide +kernel
theorem tiles125AAABA_ok : tiles125AAABA.ok sector125 16384 0 8192 x125.left.left.left.right.left y125.left.left.left.left.left = true := by decide +kernel
theorem tiles109AAC_ok : tiles109AAC.ok sector109 32768 32768 32768 x109.left.left.right y109.left.left.right = true := by decide +kernel
theorem y45R_ok : y45.right.ok sub120Knots samples sector45.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
