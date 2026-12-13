import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y146LLLLRLRL_ok : y146.left.left.left.left.right.left.right.left.ok sub120Knots samples sector146.right 10240 1024 = true := by decide +kernel
theorem y82LLLL_ok : y82.left.left.left.left.ok sub120Knots samples sector82.right 0 16384 = true := by decide +kernel
theorem y130LLRR_ok : y130.left.left.right.right.ok sub120Knots samples sector130.right 49152 16384 = true := by decide +kernel
theorem y162LLLLRLL_ok : y162.left.left.left.left.right.left.left.ok sub120Knots samples sector162.right 8192 2048 = true := by decide +kernel
theorem y162LLLRLL_ok : y162.left.left.left.right.left.left.ok sub120Knots samples sector162.right 16384 4096 = true := by decide +kernel
theorem y130LLLRL_ok : y130.left.left.left.right.left.ok sub120Knots samples sector130.right 16384 8192 = true := by decide +kernel
theorem y114LLRLL_ok : y114.left.left.right.left.left.ok sub120Knots samples sector114.right 32768 8192 = true := by decide +kernel
theorem x98LLLRRLL_ok : x98.left.left.left.right.right.left.left.ok sub120Knots samples sector98.left 24576 2048 = true := by decide +kernel
theorem x114LLLRR_ok : x114.left.left.left.right.right.ok sub120Knots samples sector114.left 24576 8192 = true := by decide +kernel
theorem x146LLLRRL_ok : x146.left.left.left.right.right.left.ok sub120Knots samples sector146.left 24576 4096 = true := by decide +kernel
theorem x82R_ok : x82.right.ok sub120Knots samples sector82.left 131072 131072 = true := by decide +kernel
theorem x98LRLLL_ok : x98.left.right.left.left.left.ok sub120Knots samples sector98.left 65536 8192 = true := by decide +kernel
theorem x162LLLLLLLR_ok : x162.left.left.left.left.left.left.left.right.ok sub120Knots samples sector162.left 1024 1024 = true := by decide +kernel
theorem y130LLLLRR_ok : y130.left.left.left.left.right.right.ok sub120Knots samples sector130.right 12288 4096 = true := by decide +kernel
theorem x98LLLRRR_ok : x98.left.left.left.right.right.right.ok sub120Knots samples sector98.left 28672 4096 = true := by decide +kernel
theorem sector18_ok : sector18.ok ends = true := by decide +kernel
theorem x66LRLR_ok : x66.left.right.left.right.ok sub120Knots samples sector66.left 81920 16384 = true := by decide +kernel
theorem x146LLRLRL_ok : x146.left.left.right.left.right.left.ok sub120Knots samples sector146.left 40960 4096 = true := by decide +kernel
theorem y114LR_ok : y114.left.right.ok sub120Knots samples sector114.right 65536 65536 = true := by decide +kernel
theorem x162LRR_ok : x162.left.right.right.ok sub120Knots samples sector162.left 98304 32768 = true := by decide +kernel
theorem tiles146AAAACBB_ok : tiles146AAAACBB.ok sector146 12288 10240 2048 x146.left.left.left.left.right.right.left y146.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles162AAACAB_ok : tiles162AAACAB.ok sector162 20480 16384 4096 x162.left.left.left.right.left.right y162.left.left.left.right.left.left = true := by decide +kernel
theorem tiles114AABB_ok : tiles114AABB.ok sector114 32768 16384 16384 x114.left.left.right.left y114.left.left.left.right = true := by decide +kernel
theorem tiles146AACBD_ok : tiles146AACBD.ok sector146 57344 40960 8192 x146.left.left.right.right.right y146.left.left.right.left.right = true := by decide +kernel
theorem tiles130AAABBD_ok : tiles130AAABBD.ok sector130 20480 12288 4096 x130.left.left.left.right.left.right y130.left.left.left.left.right.right = true := by decide +kernel
theorem tiles82ABADD_ok : tiles82ABADD.ok sector82 90112 24576 8192 x82.left.right.left.right.right y82.left.left.left.right.right = true := by decide +kernel
theorem y162L_head : rootCheck sector162.right 0 131072 y162.left = true := by decide +kernel
theorem y162LLR_head : rootCheck sector162.right 32768 32768 y162.left.left.right = true := by decide +kernel
theorem y162LLLLRL_head : rootCheck sector162.right 8192 4096 y162.left.left.left.left.right.left = true := by decide +kernel
theorem y146LLRL_head : rootCheck sector146.right 32768 16384 y146.left.left.right.left = true := by decide +kernel
theorem y130L_head : rootCheck sector130.right 0 131072 y130.left = true := by decide +kernel
theorem x162L_head : rootCheck sector162.left 0 131072 x162.left = true := by decide +kernel
theorem x162LLL_head : rootCheck sector162.left 0 32768 x162.left.left.left = true := by decide +kernel
theorem x162LLLLLL_head : rootCheck sector162.left 0 4096 x162.left.left.left.left.left.left = true := by decide +kernel
theorem y114L_head : rootCheck sector114.right 0 131072 y114.left = true := by decide +kernel
theorem x146LR_head : rootCheck sector146.left 65536 65536 x146.left.right = true := by decide +kernel
theorem x146LLLR_head : rootCheck sector146.left 16384 16384 x146.left.left.left.right = true := by decide +kernel
theorem y98L_head : rootCheck sector98.right 0 131072 y98.left = true := by decide +kernel
theorem x130L_head : rootCheck sector130.left 0 131072 x130.left = true := by decide +kernel
theorem x130LLLRL_head : rootCheck sector130.left 16384 8192 x130.left.left.left.right.left = true := by decide +kernel
theorem y82LL_head : rootCheck sector82.right 0 65536 y82.left.left = true := by decide +kernel
theorem x114_head : rootCheck sector114.left 0 262144 x114 = true := by decide +kernel
theorem x114LLL_head : rootCheck sector114.left 0 32768 x114.left.left.left = true := by decide +kernel
theorem tiles146ABBBC_ok : tiles146ABBBC.ok sector146 73728 49152 8192 x146.left.right.left.left.right y146.left.left.right.right.left = true := by decide +kernel
theorem x98LRLL_head : rootCheck sector98.left 65536 16384 x98.left.right.left.left = true := by decide +kernel
theorem tiles2_ok : tiles2.ok sector2 0 0 262144 x2 y2 = true := by decide +kernel
theorem tiles82AABD_ok : tiles82AABD.ok sector82 49152 16384 16384 x82.left.left.right.right y82.left.left.left.right = true := by decide +kernel
theorem tiles146AAAACA_ok : tiles146AAAACA.ok sector146 8192 8192 4096 x146.left.left.left.left.right.left y146.left.left.left.left.right.left = true := by decide +kernel
theorem tiles130AC_ok : tiles130AC.ok sector130 65536 65536 65536 x130.left.right y130.left.right = true := by decide +kernel
theorem x34LR_head : rootCheck sector34.left 65536 65536 x34.left.right = true := by decide +kernel
theorem tiles162C_ok : tiles162C.ok sector162 131072 131072 131072 x162.right y162.right = true := by decide +kernel
theorem tiles114AABDA_ok : tiles114AABDA.ok sector114 49152 16384 8192 x114.left.left.right.right.left y114.left.left.left.right.left = true := by decide +kernel
theorem tiles98AAAC_ok : tiles98AAAC.ok sector98 16384 16384 16384 x98.left.left.left.right y98.left.left.left.right = true := by decide +kernel
theorem tiles82AABB_ok : tiles82AABB.ok sector82 32768 16384 16384 x82.left.left.right.left y82.left.left.left.right = true := by decide +kernel
theorem tiles50ABCA_ok : tiles50ABCA.ok sector50 98304 0 16384 x50.left.right.right.left y50.left.left.left.left = true := by decide +kernel
theorem tiles146ABBBB_ok : tiles146ABBBB.ok sector146 65536 57344 8192 x146.left.right.left.left.left y146.left.left.right.right.right = true := by decide +kernel
theorem tiles146AAAACBC_ok : tiles146AAAACBC.ok sector146 14336 8192 2048 x146.left.left.left.left.right.right.right y146.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles130AAABBC_ok : tiles130AAABBC.ok sector130 20480 8192 4096 x130.left.left.left.right.left.right y130.left.left.left.left.right.left = true := by decide +kernel
theorem tiles114AABC_ok : tiles114AABC.ok sector114 49152 0 16384 x114.left.left.right.right y114.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
