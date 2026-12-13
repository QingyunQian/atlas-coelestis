import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x162LLRLRL_ok : x162.left.left.right.left.right.left.ok sub120Knots samples sector162.left 40960 4096 = true := by decide +kernel
theorem x130LRLR_ok : x130.left.right.left.right.ok sub120Knots samples sector130.left 81920 16384 = true := by decide +kernel
theorem y162LLLLRR_ok : y162.left.left.left.left.right.right.ok sub120Knots samples sector162.right 12288 4096 = true := by decide +kernel
theorem y162LLRRL_ok : y162.left.left.right.right.left.ok sub120Knots samples sector162.right 49152 8192 = true := by decide +kernel
theorem x146LLRRR_ok : x146.left.left.right.right.right.ok sub120Knots samples sector146.left 57344 8192 = true := by decide +kernel
theorem y146LLLRLL_ok : y146.left.left.left.right.left.left.ok sub120Knots samples sector146.right 16384 4096 = true := by decide +kernel
theorem x162LLRRLL_ok : x162.left.left.right.right.left.left.ok sub120Knots samples sector162.left 49152 4096 = true := by decide +kernel
theorem y146LR_ok : y146.left.right.ok sub120Knots samples sector146.right 65536 65536 = true := by decide +kernel
theorem x130LLRRL_ok : x130.left.left.right.right.left.ok sub120Knots samples sector130.left 49152 8192 = true := by decide +kernel
theorem x98LLRLR_ok : x98.left.left.right.left.right.ok sub120Knots samples sector98.left 40960 8192 = true := by decide +kernel
theorem y146LLLLRLRR_ok : y146.left.left.left.left.right.left.right.right.ok sub120Knots samples sector146.right 11264 1024 = true := by decide +kernel
theorem y82LLR_ok : y82.left.left.right.ok sub120Knots samples sector82.right 32768 32768 = true := by decide +kernel
theorem y162LLRLRL_ok : y162.left.left.right.left.right.left.ok sub120Knots samples sector162.right 40960 4096 = true := by decide +kernel
theorem x50R_ok : x50.right.ok sub120Knots samples sector50.left 131072 131072 = true := by decide +kernel
theorem x98LLLRRLR_ok : x98.left.left.left.right.right.left.right.ok sub120Knots samples sector98.left 26624 2048 = true := by decide +kernel
theorem sector162_ok : sector162.ok ends = true := by decide +kernel
theorem x66LRLL_ok : x66.left.right.left.left.ok sub120Knots samples sector66.left 65536 16384 = true := by decide +kernel
theorem x34LRL_ok : x34.left.right.left.ok sub120Knots samples sector34.left 65536 32768 = true := by decide +kernel
theorem x82LLRLR_ok : x82.left.left.right.left.right.ok sub120Knots samples sector82.left 40960 8192 = true := by decide +kernel
theorem tiles98AAABDA_ok : tiles98AAABDA.ok sector98 24576 8192 4096 x98.left.left.left.right.right.left y98.left.left.left.left.right.left = true := by decide +kernel
theorem y66LLR_ok : y66.left.left.right.ok sub120Knots samples sector66.right 32768 32768 = true := by decide +kernel
theorem tiles146AABBB_ok : tiles146AABBB.ok sector146 32768 24576 8192 x146.left.left.right.left.left y146.left.left.left.right.right = true := by decide +kernel
theorem tiles162AAACAC_ok : tiles162AAACAC.ok sector162 20480 20480 4096 x162.left.left.left.right.left.right y162.left.left.left.right.left.right = true := by decide +kernel
theorem tiles66ABA_ok : tiles66ABA.ok sector66 65536 0 32768 x66.left.right.left y66.left.left.left = true := by decide +kernel
theorem tiles146AAAACBA_ok : tiles146AAAACBA.ok sector146 12288 8192 2048 x146.left.left.left.left.right.right.left y146.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles98ABABB_ok : tiles98ABABB.ok sector98 65536 24576 8192 x98.left.right.left.left.left y98.left.left.left.right.right = true := by decide +kernel
theorem tiles18A_ok : tiles18A.ok sector18 0 0 131072 x18.left y18.left = true := by decide +kernel
theorem y162LLRLL_head : rootCheck sector162.right 32768 8192 y162.left.left.right.left.left = true := by decide +kernel
theorem y162LLLLLLL_head : rootCheck sector162.right 0 2048 y162.left.left.left.left.left.left.left = true := by decide +kernel
theorem y146LLLRL_head : rootCheck sector146.right 16384 8192 y146.left.left.left.right.left = true := by decide +kernel
theorem y130LLL_head : rootCheck sector130.right 0 32768 y130.left.left.left = true := by decide +kernel
theorem x162LLR_head : rootCheck sector162.left 32768 32768 x162.left.left.right = true := by decide +kernel
theorem x162LLLLR_head : rootCheck sector162.left 8192 8192 x162.left.left.left.left.right = true := by decide +kernel
theorem tiles98AAABDC_ok : tiles98AAABDC.ok sector98 28672 8192 4096 x98.left.left.left.right.right.right y98.left.left.left.left.right.left = true := by decide +kernel
theorem y114LLL_head : rootCheck sector114.right 0 32768 y114.left.left.left = true := by decide +kernel
theorem x146LL_head : rootCheck sector146.left 0 65536 x146.left.left = true := by decide +kernel
theorem x146LLLLR_head : rootCheck sector146.left 8192 8192 x146.left.left.left.left.right = true := by decide +kernel
theorem y98LLLL_head : rootCheck sector98.right 0 16384 y98.left.left.left.left = true := by decide +kernel
theorem x130LL_head : rootCheck sector130.left 0 65536 x130.left.left = true := by decide +kernel
theorem tiles162AAAB_ok : tiles162AAAB.ok sector162 16384 0 16384 x162.left.left.left.right y162.left.left.left.left = true := by decide +kernel
theorem y66_head : rootCheck sector66.right 0 262144 y66 = true := by decide +kernel
theorem x114LRLR_head : rootCheck sector114.left 81920 16384 x114.left.right.left.right = true := by decide +kernel
theorem tiles146ABBD_ok : tiles146ABBD.ok sector146 81920 49152 16384 x146.left.right.left.right y146.left.left.right.right = true := by decide +kernel
theorem x98_head : rootCheck sector98.left 0 262144 x98 = true := by decide +kernel
theorem x98LLRR_head : rootCheck sector98.left 49152 16384 x98.left.left.right.right = true := by decide +kernel
theorem x82_head : rootCheck sector82.left 0 262144 x82 = true := by decide +kernel
theorem x82LRRL_head : rootCheck sector82.left 98304 16384 x82.left.right.right.left = true := by decide +kernel
theorem x66L_head : rootCheck sector66.left 0 131072 x66.left = true := by decide +kernel
theorem x50_head : rootCheck sector50.left 0 262144 x50 = true := by decide +kernel
theorem tiles146AAAAB_ok : tiles146AAAAB.ok sector146 8192 0 8192 x146.left.left.left.left.right y146.left.left.left.left.left = true := by decide +kernel
theorem tiles162B_ok : tiles162B.ok sector162 131072 0 131072 x162.right y162.left = true := by decide +kernel
theorem tiles146C_ok : tiles146C.ok sector146 131072 131072 131072 x146.right y146.right = true := by decide +kernel
theorem tiles98ABABC_ok : tiles98ABABC.ok sector98 73728 16384 8192 x98.left.right.left.left.right y98.left.left.left.right.left = true := by decide +kernel
theorem tiles82ABB_ok : tiles82ABB.ok sector82 65536 32768 32768 x82.left.right.left y82.left.left.right = true := by decide +kernel
theorem tiles66AAC_ok : tiles66AAC.ok sector66 32768 32768 32768 x66.left.left.right y66.left.left.right = true := by decide +kernel
theorem tiles34ABB_ok : tiles34ABB.ok sector34 65536 32768 32768 x34.left.right.left y34.left.left.right = true := by decide +kernel
theorem tiles146AABC_ok : tiles146AABC.ok sector146 49152 0 16384 x146.left.left.right.right y146.left.left.left.left = true := by decide +kernel
theorem tiles130ABA_ok : tiles130ABA.ok sector130 65536 0 32768 x130.left.right.left y130.left.left.left = true := by decide +kernel
theorem tiles114ABBD_ok : tiles114ABBD.ok sector114 81920 49152 16384 x114.left.right.left.right y114.left.left.right.right = true := by decide +kernel
theorem y66R_ok : y66.right.ok sub120Knots samples sector66.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
