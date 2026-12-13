import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y162LLLLRLRL_ok : y162.left.left.left.left.right.left.right.left.ok sub120Knots samples sector162.right 10240 1024 = true := by decide +kernel
theorem y162LLLLLLLL_ok : y162.left.left.left.left.left.left.left.left.ok sub120Knots samples sector162.right 0 1024 = true := by decide +kernel
theorem x162LLRLLR_ok : x162.left.left.right.left.left.right.ok sub120Knots samples sector162.left 36864 4096 = true := by decide +kernel
theorem x146LLRRL_ok : x146.left.left.right.right.left.ok sub120Knots samples sector146.left 49152 8192 = true := by decide +kernel
theorem x114LRR_ok : x114.left.right.right.ok sub120Knots samples sector114.left 98304 32768 = true := by decide +kernel
theorem x162LLLRR_ok : x162.left.left.left.right.right.ok sub120Knots samples sector162.left 24576 8192 = true := by decide +kernel
theorem y114LLLRL_ok : y114.left.left.left.right.left.ok sub120Knots samples sector114.right 16384 8192 = true := by decide +kernel
theorem x130LRLLR_ok : x130.left.right.left.left.right.ok sub120Knots samples sector130.left 73728 8192 = true := by decide +kernel
theorem x130LLRLL_ok : x130.left.left.right.left.left.ok sub120Knots samples sector130.left 32768 8192 = true := by decide +kernel
theorem x162LLLLRLRL_ok : x162.left.left.left.left.right.left.right.left.ok sub120Knots samples sector162.left 10240 1024 = true := by decide +kernel
theorem x82LRRR_ok : x82.left.right.right.right.ok sub120Knots samples sector82.left 114688 16384 = true := by decide +kernel
theorem x98LLRRR_ok : x98.left.left.right.right.right.ok sub120Knots samples sector98.left 57344 8192 = true := by decide +kernel
theorem x82LRRLR_ok : x82.left.right.right.left.right.ok sub120Knots samples sector82.left 106496 8192 = true := by decide +kernel
theorem x50LRRR_ok : x50.left.right.right.right.ok sub120Knots samples sector50.left 114688 16384 = true := by decide +kernel
theorem sector82_ok : sector82.ok ends = true := by decide +kernel
theorem sector34_ok : sector34.ok ends = true := by decide +kernel
theorem x66LRRR_ok : x66.left.right.right.right.ok sub120Knots samples sector66.left 114688 16384 = true := by decide +kernel
theorem x146LRR_ok : x146.left.right.right.ok sub120Knots samples sector146.left 98304 32768 = true := by decide +kernel
theorem x98LRRR_ok : x98.left.right.right.right.ok sub120Knots samples sector98.left 114688 16384 = true := by decide +kernel
theorem tiles162AAAAA_ok : tiles162AAAAA.ok sector162 0 0 8192 x162.left.left.left.left.left y162.left.left.left.left.left = true := by decide +kernel
theorem tiles146AAAB_ok : tiles146AAAB.ok sector146 16384 0 16384 x146.left.left.left.right y146.left.left.left.left = true := by decide +kernel
theorem tiles130AAAC_ok : tiles130AAAC.ok sector130 16384 16384 16384 x130.left.left.left.right y130.left.left.left.right = true := by decide +kernel
theorem tiles130ABBD_ok : tiles130ABBD.ok sector130 81920 49152 16384 x130.left.right.left.right y130.left.left.right.right = true := by decide +kernel
theorem tiles146AACA_ok : tiles146AACA.ok sector146 32768 32768 16384 x146.left.left.right.left y146.left.left.right.left = true := by decide +kernel
theorem y50LLR_ok : y50.left.left.right.ok sub120Knots samples sector50.right 32768 32768 = true := by decide +kernel
theorem tiles130ABBAD_ok : tiles130ABBAD.ok sector130 73728 40960 8192 x130.left.right.left.left.right y130.left.left.right.left.right = true := by decide +kernel
theorem tiles98AAABB_ok : tiles98AAABB.ok sector98 16384 8192 8192 x98.left.left.left.right.left y98.left.left.left.left.right = true := by decide +kernel
theorem y162LLRR_head : rootCheck sector162.right 49152 16384 y162.left.left.right.right = true := by decide +kernel
theorem y162LLLLRLR_head : rootCheck sector162.right 10240 2048 y162.left.left.left.left.right.left.right = true := by decide +kernel
theorem y146LLRLL_head : rootCheck sector146.right 32768 8192 y146.left.left.right.left.left = true := by decide +kernel
theorem y130LL_head : rootCheck sector130.right 0 65536 y130.left.left = true := by decide +kernel
theorem x162LR_head : rootCheck sector162.left 65536 65536 x162.left.right = true := by decide +kernel
theorem x162LLLR_head : rootCheck sector162.left 16384 16384 x162.left.left.left.right = true := by decide +kernel
theorem x162LLLLLLL_head : rootCheck sector162.left 0 2048 x162.left.left.left.left.left.left.left = true := by decide +kernel
theorem y114LL_head : rootCheck sector114.right 0 65536 y114.left.left = true := by decide +kernel
theorem x146LRL_head : rootCheck sector146.left 65536 32768 x146.left.right.left = true := by decide +kernel
theorem x146LLLRR_head : rootCheck sector146.left 24576 8192 x146.left.left.left.right.right = true := by decide +kernel
theorem y98LL_head : rootCheck sector98.right 0 65536 y98.left.left = true := by decide +kernel
theorem x130LR_head : rootCheck sector130.left 65536 65536 x130.left.right = true := by decide +kernel
theorem x130LLLRLL_head : rootCheck sector130.left 16384 4096 x130.left.left.left.right.left.left = true := by decide +kernel
theorem y82LLL_head : rootCheck sector82.right 0 32768 y82.left.left.left = true := by decide +kernel
theorem x114L_head : rootCheck sector114.left 0 131072 x114.left = true := by decide +kernel
theorem x114LLLR_head : rootCheck sector114.left 16384 16384 x114.left.left.left.right = true := by decide +kernel
theorem y50_head : rootCheck sector50.right 0 262144 y50 = true := by decide +kernel
theorem x98LRR_head : rootCheck sector98.left 98304 32768 x98.left.right.right = true := by decide +kernel
theorem x98LLLRR_head : rootCheck sector98.left 24576 8192 x98.left.left.left.right.right = true := by decide +kernel
theorem tiles114B_ok : tiles114B.ok sector114 131072 0 131072 x114.right y114.left = true := by decide +kernel
theorem tiles34AA_ok : tiles34AA.ok sector34 0 0 65536 x34.left.left y34.left.left = true := by decide +kernel
theorem x50LRL_head : rootCheck sector50.left 65536 32768 x50.left.right.left = true := by decide +kernel
theorem tiles130ABBAA_ok : tiles130ABBAA.ok sector130 65536 32768 8192 x130.left.right.left.left.left y130.left.left.right.left.left = true := by decide +kernel
theorem tiles98AAABDD_ok : tiles98AAABDD.ok sector98 28672 12288 4096 x98.left.left.left.right.right.right y98.left.left.left.left.right.right = true := by decide +kernel
theorem tiles130AAABBB_ok : tiles130AAABBB.ok sector130 16384 12288 4096 x130.left.left.left.right.left.left y130.left.left.left.left.right.right = true := by decide +kernel
theorem tiles98AABC_ok : tiles98AABC.ok sector98 49152 0 16384 x98.left.left.right.right y98.left.left.left.left = true := by decide +kernel
theorem tiles82AAC_ok : tiles82AAC.ok sector82 32768 32768 32768 x82.left.left.right y82.left.left.right = true := by decide +kernel
theorem tiles50ABCC_ok : tiles50ABCC.ok sector50 114688 0 16384 x50.left.right.right.right y50.left.left.left.left = true := by decide +kernel
theorem tiles146ABBC_ok : tiles146ABBC.ok sector146 81920 32768 16384 x146.left.right.left.right y146.left.left.right.left = true := by decide +kernel
theorem tiles146AAAACC_ok : tiles146AAAACC.ok sector146 12288 12288 4096 x146.left.left.left.left.right.right y146.left.left.left.left.right.right = true := by decide +kernel
theorem tiles130AAABC_ok : tiles130AAABC.ok sector130 24576 0 8192 x130.left.left.left.right.right y130.left.left.left.left.left = true := by decide +kernel
theorem tiles114AABDC_ok : tiles114AABDC.ok sector114 57344 16384 8192 x114.left.left.right.right.right y114.left.left.left.right.left = true := by decide +kernel
theorem y130R_ok : y130.right.ok sub120Knots samples sector130.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
