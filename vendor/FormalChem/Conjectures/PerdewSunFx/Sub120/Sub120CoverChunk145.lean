import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y146LLLRR_ok : y146.left.left.left.right.right.ok sub120Knots samples sector146.right 24576 8192 = true := by decide +kernel
theorem x162LRLL_ok : x162.left.right.left.left.ok sub120Knots samples sector162.left 65536 16384 = true := by decide +kernel
theorem x130LLLRLLL_ok : x130.left.left.left.right.left.left.left.ok sub120Knots samples sector130.left 16384 2048 = true := by decide +kernel
theorem x130LLRLR_ok : x130.left.left.right.left.right.ok sub120Knots samples sector130.left 40960 8192 = true := by decide +kernel
theorem y146LLLLL_ok : y146.left.left.left.left.left.ok sub120Knots samples sector146.right 0 8192 = true := by decide +kernel
theorem x146LLLRLR_ok : x146.left.left.left.right.left.right.ok sub120Knots samples sector146.left 20480 4096 = true := by decide +kernel
theorem x146LRLLR_ok : x146.left.right.left.left.right.ok sub120Knots samples sector146.left 73728 8192 = true := by decide +kernel
theorem x130LRLLL_ok : x130.left.right.left.left.left.ok sub120Knots samples sector130.left 65536 8192 = true := by decide +kernel
theorem x114LRLRL_ok : x114.left.right.left.right.left.ok sub120Knots samples sector114.left 81920 8192 = true := by decide +kernel
theorem x114LLRRR_ok : x114.left.left.right.right.right.ok sub120Knots samples sector114.left 57344 8192 = true := by decide +kernel
theorem x114LLLRLL_ok : x114.left.left.left.right.left.left.ok sub120Knots samples sector114.left 16384 4096 = true := by decide +kernel
theorem x98LRLRL_ok : x98.left.right.left.right.left.ok sub120Knots samples sector98.left 81920 8192 = true := by decide +kernel
theorem x82LLRR_ok : x82.left.left.right.right.ok sub120Knots samples sector82.left 49152 16384 = true := by decide +kernel
theorem y130LR_ok : y130.left.right.ok sub120Knots samples sector130.right 65536 65536 = true := by decide +kernel
theorem x98LLRRL_ok : x98.left.left.right.right.left.ok sub120Knots samples sector98.left 49152 8192 = true := by decide +kernel
theorem sector2_ok : sector2.ok ends = true := by decide +kernel
theorem x66LRRL_ok : x66.left.right.right.left.ok sub120Knots samples sector66.left 98304 16384 = true := by decide +kernel
theorem x146LRLLLL_ok : x146.left.right.left.left.left.left.ok sub120Knots samples sector146.left 65536 4096 = true := by decide +kernel
theorem tiles162AAAACA_ok : tiles162AAAACA.ok sector162 8192 8192 4096 x162.left.left.left.left.right.left y162.left.left.left.left.right.left = true := by decide +kernel
theorem tiles130AAABBA_ok : tiles130AAABBA.ok sector130 16384 8192 4096 x130.left.left.left.right.left.left y130.left.left.left.left.right.left = true := by decide +kernel
theorem x66LLL_ok : x66.left.left.left.ok sub120Knots samples sector66.left 0 32768 = true := by decide +kernel
theorem tiles130AAC_ok : tiles130AAC.ok sector130 32768 32768 32768 x130.left.left.right y130.left.left.right = true := by decide +kernel
theorem tiles130AABBD_ok : tiles130AABBD.ok sector130 40960 24576 8192 x130.left.left.right.left.right y130.left.left.left.right.right = true := by decide +kernel
theorem tiles82AABA_ok : tiles82AABA.ok sector82 32768 0 16384 x82.left.left.right.left y82.left.left.left.left = true := by decide +kernel
theorem tiles162AB_ok : tiles162AB.ok sector162 65536 0 65536 x162.left.right y162.left.left = true := by decide +kernel
theorem tiles50AA_ok : tiles50AA.ok sector50 0 0 65536 x50.left.left y50.left.left = true := by decide +kernel
theorem tiles162AACB_ok : tiles162AACB.ok sector162 49152 32768 16384 x162.left.left.right.right y162.left.left.right.left = true := by decide +kernel
theorem y162LLLR_head : rootCheck sector162.right 16384 16384 y162.left.left.left.right = true := by decide +kernel
theorem y146L_head : rootCheck sector146.right 0 131072 y146.left = true := by decide +kernel
theorem y146LLLLR_head : rootCheck sector146.right 8192 8192 y146.left.left.left.left.right = true := by decide +kernel
theorem y130LLLL_head : rootCheck sector130.right 0 16384 y130.left.left.left.left = true := by decide +kernel
theorem x162LLRRL_head : rootCheck sector162.left 49152 8192 x162.left.left.right.right.left = true := by decide +kernel
theorem x162LLLLRRL_head : rootCheck sector162.left 12288 2048 x162.left.left.left.left.right.right.left = true := by decide +kernel
theorem tiles162AAACB_ok : tiles162AAACB.ok sector162 24576 16384 8192 x162.left.left.left.right.right y162.left.left.left.right.left = true := by decide +kernel
theorem y114LLLL_head : rootCheck sector114.right 0 16384 y114.left.left.left.left = true := by decide +kernel
theorem x146LLRR_head : rootCheck sector146.left 49152 16384 x146.left.left.right.right = true := by decide +kernel
theorem x146LLLLRRR_head : rootCheck sector146.left 14336 2048 x146.left.left.left.left.right.right.right = true := by decide +kernel
theorem y98LLLLRL_head : rootCheck sector98.right 8192 4096 y98.left.left.left.left.right.left = true := by decide +kernel
theorem x130LLRR_head : rootCheck sector130.left 49152 16384 x130.left.left.right.right = true := by decide +kernel
theorem tiles114AABDD_ok : tiles114AABDD.ok sector114 57344 24576 8192 x114.left.left.right.right.right y114.left.left.left.right.right = true := by decide +kernel
theorem y66LL_head : rootCheck sector66.right 0 65536 y66.left.left = true := by decide +kernel
theorem x114LL_head : rootCheck sector114.left 0 65536 x114.left.left = true := by decide +kernel
theorem tiles114AABDB_ok : tiles114AABDB.ok sector114 49152 24576 8192 x114.left.left.right.right.left y114.left.left.left.right.right = true := by decide +kernel
theorem x98LR_head : rootCheck sector98.left 65536 65536 x98.left.right = true := by decide +kernel
theorem x98LLL_head : rootCheck sector98.left 0 32768 x98.left.left.left = true := by decide +kernel
theorem x82LR_head : rootCheck sector82.left 65536 65536 x82.left.right = true := by decide +kernel
theorem x82LRLR_head : rootCheck sector82.left 81920 16384 x82.left.right.left.right = true := by decide +kernel
theorem x66LRR_head : rootCheck sector66.left 98304 32768 x66.left.right.right = true := by decide +kernel
theorem x50LR_head : rootCheck sector50.left 65536 65536 x50.left.right = true := by decide +kernel
theorem tiles98AAAA_ok : tiles98AAAA.ok sector98 0 0 16384 x98.left.left.left.left y98.left.left.left.left = true := by decide +kernel
theorem x18_head : rootCheck sector18.left 0 262144 x18 = true := by decide +kernel
theorem tiles146ABBA_ok : tiles146ABBA.ok sector146 65536 32768 16384 x146.left.right.left.left y146.left.left.right.left = true := by decide +kernel
theorem tiles98ABAA_ok : tiles98ABAA.ok sector98 65536 0 16384 x98.left.right.left.left y98.left.left.left.left = true := by decide +kernel
theorem tiles82ABAC_ok : tiles82ABAC.ok sector82 81920 0 16384 x82.left.right.left.right y82.left.left.left.left = true := by decide +kernel
theorem tiles50AC_ok : tiles50AC.ok sector50 65536 65536 65536 x50.left.right y50.left.right = true := by decide +kernel
theorem tiles146ABD_ok : tiles146ABD.ok sector146 98304 32768 32768 x146.left.right.right y146.left.left.right = true := by decide +kernel
theorem tiles146AABA_ok : tiles146AABA.ok sector146 32768 0 16384 x146.left.left.right.left y146.left.left.left.left = true := by decide +kernel
theorem tiles130AABBC_ok : tiles130AABBC.ok sector130 40960 16384 8192 x130.left.left.right.left.right y130.left.left.left.right.left = true := by decide +kernel
theorem tiles114ABBB_ok : tiles114ABBB.ok sector114 65536 49152 16384 x114.left.right.left.left y114.left.left.right.right = true := by decide +kernel
theorem y50R_ok : y50.right.ok sub120Knots samples sector50.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
