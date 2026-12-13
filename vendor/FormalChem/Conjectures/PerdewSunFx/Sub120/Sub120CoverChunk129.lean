import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x162LLLLRLRR_ok : x162.left.left.left.left.right.left.right.right.ok sub120Knots samples sector162.left 11264 1024 = true := by decide +kernel
theorem x130LLLL_ok : x130.left.left.left.left.ok sub120Knots samples sector130.left 0 16384 = true := by decide +kernel
theorem y146LLRLLL_ok : y146.left.left.right.left.left.left.ok sub120Knots samples sector146.right 32768 4096 = true := by decide +kernel
theorem y162LLRLLL_ok : y162.left.left.right.left.left.left.ok sub120Knots samples sector162.right 32768 4096 = true := by decide +kernel
theorem x98LRRL_ok : x98.left.right.right.left.ok sub120Knots samples sector98.left 98304 16384 = true := by decide +kernel
theorem x146LLLLL_ok : x146.left.left.left.left.left.ok sub120Knots samples sector146.left 0 8192 = true := by decide +kernel
theorem x146LLLRRR_ok : x146.left.left.left.right.right.right.ok sub120Knots samples sector146.left 28672 4096 = true := by decide +kernel
theorem x130LLRRR_ok : x130.left.left.right.right.right.ok sub120Knots samples sector130.left 57344 8192 = true := by decide +kernel
theorem x114LRLLR_ok : x114.left.right.left.left.right.ok sub120Knots samples sector114.left 73728 8192 = true := by decide +kernel
theorem x114LLRRL_ok : x114.left.left.right.right.left.ok sub120Knots samples sector114.left 49152 8192 = true := by decide +kernel
theorem x98LLLRL_ok : x98.left.left.left.right.left.ok sub120Knots samples sector98.left 16384 8192 = true := by decide +kernel
theorem x98LRLRR_ok : x98.left.right.left.right.right.ok sub120Knots samples sector98.left 90112 8192 = true := by decide +kernel
theorem x82LRLRL_ok : x82.left.right.left.right.left.ok sub120Knots samples sector82.left 81920 8192 = true := by decide +kernel
theorem x82LRRLL_ok : x82.left.right.right.left.left.ok sub120Knots samples sector82.left 98304 8192 = true := by decide +kernel
theorem x162LLLLRRLR_ok : x162.left.left.left.left.right.right.left.right.ok sub120Knots samples sector162.left 13312 1024 = true := by decide +kernel
theorem sector114_ok : sector114.ok ends = true := by decide +kernel
theorem x130LLLRLR_ok : x130.left.left.left.right.left.right.ok sub120Knots samples sector130.left 20480 4096 = true := by decide +kernel
theorem x162LRLR_ok : x162.left.right.left.right.ok sub120Knots samples sector162.left 81920 16384 = true := by decide +kernel
theorem x50LRLR_ok : x50.left.right.left.right.ok sub120Knots samples sector50.left 81920 16384 = true := by decide +kernel
theorem x18LR_ok : x18.left.right.ok sub120Knots samples sector18.left 65536 65536 = true := by decide +kernel
theorem x18R_ok : x18.right.ok sub120Knots samples sector18.left 131072 131072 = true := by decide +kernel
theorem tiles130AAAA_ok : tiles130AAAA.ok sector130 0 0 16384 x130.left.left.left.left y130.left.left.left.left = true := by decide +kernel
theorem tiles66AAB_ok : tiles66AAB.ok sector66 32768 0 32768 x66.left.left.right y66.left.left.left = true := by decide +kernel
theorem tiles114AAABD_ok : tiles114AAABD.ok sector114 24576 8192 8192 x114.left.left.left.right.right y114.left.left.left.left.right = true := by decide +kernel
theorem tiles162AAACC_ok : tiles162AAACC.ok sector162 24576 24576 8192 x162.left.left.left.right.right y162.left.left.left.right.right = true := by decide +kernel
theorem tiles98ABABD_ok : tiles98ABABD.ok sector98 73728 24576 8192 x98.left.right.left.left.right y98.left.left.left.right.right = true := by decide +kernel
theorem tiles146ABBBD_ok : tiles146ABBBD.ok sector146 73728 57344 8192 x146.left.right.left.left.right y146.left.left.right.right.right = true := by decide +kernel
theorem y162LLL_head : rootCheck sector162.right 0 32768 y162.left.left.left = true := by decide +kernel
theorem y146_head : rootCheck sector146.right 0 262144 y146 = true := by decide +kernel
theorem y146LLLL_head : rootCheck sector146.right 0 16384 y146.left.left.left.left = true := by decide +kernel
theorem y130LLLR_head : rootCheck sector130.right 16384 16384 y130.left.left.left.right = true := by decide +kernel
theorem x162LLRR_head : rootCheck sector162.left 49152 16384 x162.left.left.right.right = true := by decide +kernel
theorem x162LLLLRR_head : rootCheck sector162.left 12288 4096 x162.left.left.left.left.right.right = true := by decide +kernel
theorem tiles50ABCB_ok : tiles50ABCB.ok sector50 98304 16384 16384 x50.left.right.right.left y50.left.left.left.right = true := by decide +kernel
theorem y114LLLR_head : rootCheck sector114.right 16384 16384 y114.left.left.left.right = true := by decide +kernel
theorem x146LLR_head : rootCheck sector146.left 32768 32768 x146.left.left.right = true := by decide +kernel
theorem x146LLLLRR_head : rootCheck sector146.left 12288 4096 x146.left.left.left.left.right.right = true := by decide +kernel
theorem y98LLLLR_head : rootCheck sector98.right 8192 8192 y98.left.left.left.left.right = true := by decide +kernel
theorem x130LLR_head : rootCheck sector130.left 32768 32768 x130.left.left.right = true := by decide +kernel
theorem tiles130AAABD_ok : tiles130AAABD.ok sector130 24576 8192 8192 x130.left.left.left.right.right y130.left.left.left.left.right = true := by decide +kernel
theorem y66L_head : rootCheck sector66.right 0 131072 y66.left = true := by decide +kernel
theorem x114LRLL_head : rootCheck sector114.left 65536 16384 x114.left.right.left.left = true := by decide +kernel
theorem tiles130AABD_ok : tiles130AABD.ok sector130 49152 16384 16384 x130.left.left.right.right y130.left.left.left.right = true := by decide +kernel
theorem x98L_head : rootCheck sector98.left 0 131072 x98.left = true := by decide +kernel
theorem x98LLRL_head : rootCheck sector98.left 32768 16384 x98.left.left.right.left = true := by decide +kernel
theorem x82L_head : rootCheck sector82.left 0 131072 x82.left = true := by decide +kernel
theorem x82LRL_head : rootCheck sector82.left 65536 32768 x82.left.right.left = true := by decide +kernel
theorem x66LR_head : rootCheck sector66.left 65536 65536 x66.left.right = true := by decide +kernel
theorem x50L_head : rootCheck sector50.left 0 131072 x50.left = true := by decide +kernel
theorem tiles98AAABA_ok : tiles98AAABA.ok sector98 16384 0 8192 x98.left.left.left.right.left y98.left.left.left.left.left = true := by decide +kernel
theorem tiles114ABA_ok : tiles114ABA.ok sector114 65536 0 32768 x114.left.right.left y114.left.left.left = true := by decide +kernel
theorem tiles130AABBB_ok : tiles130AABBB.ok sector130 32768 24576 8192 x130.left.left.right.left.left y130.left.left.left.right.right = true := by decide +kernel
theorem tiles98ABABA_ok : tiles98ABABA.ok sector98 65536 16384 8192 x98.left.right.left.left.left y98.left.left.left.right.left = true := by decide +kernel
theorem tiles82ABADC_ok : tiles82ABADC.ok sector82 90112 16384 8192 x82.left.right.left.right.right y82.left.left.left.right.left = true := by decide +kernel
theorem tiles50C_ok : tiles50C.ok sector50 131072 131072 131072 x50.right y50.right = true := by decide +kernel
theorem tiles18C_ok : tiles18C.ok sector18 131072 131072 131072 x18.right y18.right = true := by decide +kernel
theorem tiles146AABBC_ok : tiles146AABBC.ok sector146 40960 16384 8192 x146.left.left.right.left.right y146.left.left.left.right.left = true := by decide +kernel
theorem tiles130AABC_ok : tiles130AABC.ok sector130 49152 0 16384 x130.left.left.right.right y130.left.left.left.left = true := by decide +kernel
theorem tiles114ABBCC_ok : tiles114ABBCC.ok sector114 90112 32768 8192 x114.left.right.left.right.right y114.left.left.right.left.left = true := by decide +kernel
theorem y66LR_ok : y66.left.right.ok sub120Knots samples sector66.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
