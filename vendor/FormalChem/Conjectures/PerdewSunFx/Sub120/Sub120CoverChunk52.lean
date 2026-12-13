import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y162LR_ok : y162.left.right.ok sub120Knots samples sector162.right 65536 65536 = true := by decide +kernel
theorem y162LLRLLR_ok : y162.left.left.right.left.left.right.ok sub120Knots samples sector162.right 36864 4096 = true := by decide +kernel
theorem x162LLLLRRLL_ok : x162.left.left.left.left.right.right.left.left.ok sub120Knots samples sector162.left 12288 1024 = true := by decide +kernel
theorem x146LLRLRR_ok : x146.left.left.right.left.right.right.ok sub120Knots samples sector146.left 45056 4096 = true := by decide +kernel
theorem y162LLRRR_ok : y162.left.left.right.right.right.ok sub120Knots samples sector162.right 57344 8192 = true := by decide +kernel
theorem y130LLRLL_ok : y130.left.left.right.left.left.ok sub120Knots samples sector130.right 32768 8192 = true := by decide +kernel
theorem x162LLRLLL_ok : x162.left.left.right.left.left.left.ok sub120Knots samples sector162.left 32768 4096 = true := by decide +kernel
theorem y130LLLLL_ok : y130.left.left.left.left.left.ok sub120Knots samples sector130.right 0 8192 = true := by decide +kernel
theorem y66LLLL_ok : y66.left.left.left.left.ok sub120Knots samples sector66.right 0 16384 = true := by decide +kernel
theorem x114LLRLL_ok : x114.left.left.right.left.left.ok sub120Knots samples sector114.left 32768 8192 = true := by decide +kernel
theorem y162LLLLLR_ok : y162.left.left.left.left.left.right.ok sub120Knots samples sector162.right 4096 4096 = true := by decide +kernel
theorem x98LRLLR_ok : x98.left.right.left.left.right.ok sub120Knots samples sector98.left 73728 8192 = true := by decide +kernel
theorem y34_ok : y34.ok sub120Knots samples sector34.right 0 262144 = true := by decide +kernel
theorem y50LLLR_ok : y50.left.left.left.right.ok sub120Knots samples sector50.right 16384 16384 = true := by decide +kernel
theorem x130R_ok : x130.right.ok sub120Knots samples sector130.left 131072 131072 = true := by decide +kernel
theorem sector146_ok : sector146.ok ends = true := by decide +kernel
theorem x162LLRLRR_ok : x162.left.left.right.left.right.right.ok sub120Knots samples sector162.left 45056 4096 = true := by decide +kernel
theorem x50LRLL_ok : x50.left.right.left.left.ok sub120Knots samples sector50.left 65536 16384 = true := by decide +kernel
theorem x146R_ok : x146.right.ok sub120Knots samples sector146.left 131072 131072 = true := by decide +kernel
theorem x162R_ok : x162.right.ok sub120Knots samples sector162.left 131072 131072 = true := by decide +kernel
theorem tiles146AAACB_ok : tiles146AAACB.ok sector146 24576 16384 8192 x146.left.left.left.right.right y146.left.left.left.right.left = true := by decide +kernel
theorem tiles162AAACAA_ok : tiles162AAACAA.ok sector162 16384 16384 4096 x162.left.left.left.right.left.left y162.left.left.left.right.left.left = true := by decide +kernel
theorem tiles98ABB_ok : tiles98ABB.ok sector98 65536 32768 32768 x98.left.right.left y98.left.left.right = true := by decide +kernel
theorem y98LR_ok : y98.left.right.ok sub120Knots samples sector98.right 65536 65536 = true := by decide +kernel
theorem tiles82ABD_ok : tiles82ABD.ok sector82 98304 32768 32768 x82.left.right.right y82.left.left.right = true := by decide +kernel
theorem tiles130AABBA_ok : tiles130AABBA.ok sector130 32768 16384 8192 x130.left.left.right.left.left y130.left.left.left.right.left = true := by decide +kernel
theorem y162_head : rootCheck sector162.right 0 262144 y162 = true := by decide +kernel
theorem y162LL_head : rootCheck sector162.right 0 65536 y162.left.left = true := by decide +kernel
theorem y162LLLLR_head : rootCheck sector162.right 8192 8192 y162.left.left.left.left.right = true := by decide +kernel
theorem y146LLRR_head : rootCheck sector146.right 49152 16384 y146.left.left.right.right = true := by decide +kernel
theorem y130_head : rootCheck sector130.right 0 262144 y130 = true := by decide +kernel
theorem x162_head : rootCheck sector162.left 0 262144 x162 = true := by decide +kernel
theorem x162LLRLL_head : rootCheck sector162.left 32768 8192 x162.left.left.right.left.left = true := by decide +kernel
theorem x162LLLLL_head : rootCheck sector162.left 0 8192 x162.left.left.left.left.left = true := by decide +kernel
theorem y114_head : rootCheck sector114.right 0 262144 y114 = true := by decide +kernel
theorem x146L_head : rootCheck sector146.left 0 131072 x146.left = true := by decide +kernel
theorem x146LLL_head : rootCheck sector146.left 0 32768 x146.left.left.left = true := by decide +kernel
theorem y98_head : rootCheck sector98.right 0 262144 y98 = true := by decide +kernel
theorem x130_head : rootCheck sector130.left 0 262144 x130 = true := by decide +kernel
theorem x130LLLR_head : rootCheck sector130.left 16384 16384 x130.left.left.left.right = true := by decide +kernel
theorem y82L_head : rootCheck sector82.right 0 131072 y82.left = true := by decide +kernel
theorem y66LLL_head : rootCheck sector66.right 0 32768 y66.left.left.left = true := by decide +kernel
theorem x114LLRL_head : rootCheck sector114.left 32768 16384 x114.left.left.right.left = true := by decide +kernel
theorem x18LL_ok : x18.left.left.ok sub120Knots samples sector18.left 0 65536 = true := by decide +kernel
theorem x98LRLR_head : rootCheck sector98.left 81920 16384 x98.left.right.left.right = true := by decide +kernel
theorem tiles98B_ok : tiles98B.ok sector98 131072 0 131072 x98.right y98.left = true := by decide +kernel
theorem x66_head : rootCheck sector66.left 0 262144 x66 = true := by decide +kernel
theorem x66LL_head : rootCheck sector66.left 0 65536 x66.left.left = true := by decide +kernel
theorem tiles146B_ok : tiles146B.ok sector146 131072 0 131072 x146.right y146.left = true := by decide +kernel
theorem x34L_head : rootCheck sector34.left 0 131072 x34.left = true := by decide +kernel
theorem tiles114AABA_ok : tiles114AABA.ok sector114 32768 0 16384 x114.left.left.right.left y114.left.left.left.left = true := by decide +kernel
theorem tiles98AC_ok : tiles98AC.ok sector98 65536 65536 65536 x98.left.right y98.left.right = true := by decide +kernel
theorem tiles98ABC_ok : tiles98ABC.ok sector98 98304 0 32768 x98.left.right.right y98.left.left.left = true := by decide +kernel
theorem tiles82C_ok : tiles82C.ok sector82 131072 131072 131072 x82.right y82.right = true := by decide +kernel
theorem tiles66ABD_ok : tiles66ABD.ok sector66 98304 32768 32768 x66.left.right.right y66.left.left.right = true := by decide +kernel
theorem tiles34AC_ok : tiles34AC.ok sector34 65536 65536 65536 x34.left.right y34.left.right = true := by decide +kernel
theorem tiles146AACBC_ok : tiles146AACBC.ok sector146 57344 32768 8192 x146.left.left.right.right.right y146.left.left.right.left.left = true := by decide +kernel
theorem tiles130ABBC_ok : tiles130ABBC.ok sector130 81920 32768 16384 x130.left.right.left.right y130.left.left.right.left = true := by decide +kernel
theorem tiles114AC_ok : tiles114AC.ok sector114 65536 65536 65536 x114.left.right y114.left.right = true := by decide +kernel
theorem y98R_ok : y98.right.ok sub120Knots samples sector98.right 131072 131072 = true := by decide +kernel
theorem y114R_ok : y114.right.ok sub120Knots samples sector114.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
