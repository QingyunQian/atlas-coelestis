import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x146LLRLL_ok : x146.left.left.right.left.left.ok sub120Knots samples sector146.left 32768 8192 = true := by decide +kernel
theorem y162LLLRR_ok : y162.left.left.left.right.right.ok sub120Knots samples sector162.right 24576 8192 = true := by decide +kernel
theorem y162LLRLRR_ok : y162.left.left.right.left.right.right.ok sub120Knots samples sector162.right 45056 4096 = true := by decide +kernel
theorem y98LLLLRLL_ok : y98.left.left.left.left.right.left.left.ok sub120Knots samples sector98.right 8192 2048 = true := by decide +kernel
theorem y146LLLRLR_ok : y146.left.left.left.right.left.right.ok sub120Knots samples sector146.right 20480 4096 = true := by decide +kernel
theorem x162LLLRLL_ok : x162.left.left.left.right.left.left.ok sub120Knots samples sector162.left 16384 4096 = true := by decide +kernel
theorem y98LLLRR_ok : y98.left.left.left.right.right.ok sub120Knots samples sector98.right 24576 8192 = true := by decide +kernel
theorem y146LLLLRLL_ok : y146.left.left.left.left.right.left.left.ok sub120Knots samples sector146.right 8192 2048 = true := by decide +kernel
theorem y82LLLRR_ok : y82.left.left.left.right.right.ok sub120Knots samples sector82.right 24576 8192 = true := by decide +kernel
theorem y146LLLLRR_ok : y146.left.left.left.left.right.right.ok sub120Knots samples sector146.right 12288 4096 = true := by decide +kernel
theorem y162LLLLLLR_ok : y162.left.left.left.left.left.left.right.ok sub120Knots samples sector162.right 2048 2048 = true := by decide +kernel
theorem x98LLRLL_ok : x98.left.left.right.left.left.ok sub120Knots samples sector98.left 32768 8192 = true := by decide +kernel
theorem x82LRLL_ok : x82.left.right.left.left.ok sub120Knots samples sector82.left 65536 16384 = true := by decide +kernel
theorem x130LRR_ok : x130.left.right.right.ok sub120Knots samples sector130.left 98304 32768 = true := by decide +kernel
theorem sector98_ok : sector98.ok ends = true := by decide +kernel
theorem sector66_ok : sector66.ok ends = true := by decide +kernel
theorem y82LLLRL_ok : y82.left.left.left.right.left.ok sub120Knots samples sector82.right 16384 8192 = true := by decide +kernel
theorem x114R_ok : x114.right.ok sub120Knots samples sector114.left 131072 131072 = true := by decide +kernel
theorem y98LLLLL_ok : y98.left.left.left.left.left.ok sub120Knots samples sector98.right 0 8192 = true := by decide +kernel
theorem x114LLLL_ok : x114.left.left.left.left.ok sub120Knots samples sector114.left 0 16384 = true := by decide +kernel
theorem x34LL_ok : x34.left.left.ok sub120Knots samples sector34.left 0 65536 = true := by decide +kernel
theorem tiles98ABDA_ok : tiles98ABDA.ok sector98 98304 32768 16384 x98.left.right.right.left y98.left.left.right.left = true := by decide +kernel
theorem y146R_ok : y146.right.ok sub120Knots samples sector146.right 131072 131072 = true := by decide +kernel
theorem tiles66ABC_ok : tiles66ABC.ok sector66 98304 0 32768 x66.left.right.right y66.left.left.left = true := by decide +kernel
theorem tiles114ABBA_ok : tiles114ABBA.ok sector114 65536 32768 16384 x114.left.right.left.left y114.left.left.right.left = true := by decide +kernel
theorem tiles50B_ok : tiles50B.ok sector50 131072 0 131072 x50.right y50.left = true := by decide +kernel
theorem tiles34ABC_ok : tiles34ABC.ok sector34 98304 0 32768 x34.left.right.right y34.left.left.left = true := by decide +kernel
theorem y162LLRL_head : rootCheck sector162.right 32768 16384 y162.left.left.right.left = true := by decide +kernel
theorem y162LLLLL_head : rootCheck sector162.right 0 8192 y162.left.left.left.left.left = true := by decide +kernel
theorem y146LLL_head : rootCheck sector146.right 0 32768 y146.left.left.left = true := by decide +kernel
theorem y130LLR_head : rootCheck sector130.right 32768 32768 y130.left.left.right = true := by decide +kernel
theorem x162LRL_head : rootCheck sector162.left 65536 32768 x162.left.right.left = true := by decide +kernel
theorem x162LLLRL_head : rootCheck sector162.left 16384 8192 x162.left.left.left.right.left = true := by decide +kernel
theorem tiles34ABA_ok : tiles34ABA.ok sector34 65536 0 32768 x34.left.right.left y34.left.left.left = true := by decide +kernel
theorem y114LLR_head : rootCheck sector114.right 32768 32768 y114.left.left.right = true := by decide +kernel
theorem x146LRLL_head : rootCheck sector146.left 65536 16384 x146.left.right.left.left = true := by decide +kernel
theorem x146LLLRL_head : rootCheck sector146.left 16384 8192 x146.left.left.left.right.left = true := by decide +kernel
theorem y98LLL_head : rootCheck sector98.right 0 32768 y98.left.left.left = true := by decide +kernel
theorem x130LRL_head : rootCheck sector130.left 65536 32768 x130.left.right.left = true := by decide +kernel
theorem tiles162AACCA_ok : tiles162AACCA.ok sector162 49152 49152 8192 x162.left.left.right.right.left y162.left.left.right.right.left = true := by decide +kernel
theorem y82LLLR_head : rootCheck sector82.right 16384 16384 y82.left.left.left.right = true := by decide +kernel
theorem x114LR_head : rootCheck sector114.left 65536 65536 x114.left.right = true := by decide +kernel
theorem x114LLLRL_head : rootCheck sector114.left 16384 8192 x114.left.left.left.right.left = true := by decide +kernel
theorem y50L_head : rootCheck sector50.right 0 131072 y50.left = true := by decide +kernel
theorem x98LRL_head : rootCheck sector98.left 65536 32768 x98.left.right.left = true := by decide +kernel
theorem x98LLLRRL_head : rootCheck sector98.left 24576 4096 x98.left.left.left.right.right.left = true := by decide +kernel
theorem y2_ok : y2.ok sub120Knots samples sector2.right 0 262144 = true := by decide +kernel
theorem tiles146AACBB_ok : tiles146AACBB.ok sector146 49152 40960 8192 x146.left.left.right.right.left y146.left.left.right.left.right = true := by decide +kernel
theorem x50LL_head : rootCheck sector50.left 0 65536 x50.left.left = true := by decide +kernel
theorem x34_head : rootCheck sector34.left 0 262144 x34 = true := by decide +kernel
theorem tiles130ABBB_ok : tiles130ABBB.ok sector130 65536 49152 16384 x130.left.right.left.left y130.left.left.right.right = true := by decide +kernel
theorem tiles98C_ok : tiles98C.ok sector98 131072 131072 131072 x98.right y98.right = true := by decide +kernel
theorem tiles98ABDB_ok : tiles98ABDB.ok sector98 98304 49152 16384 x98.left.right.right.left y98.left.left.right.right = true := by decide +kernel
theorem tiles98AAABC_ok : tiles98AAABC.ok sector98 24576 0 8192 x98.left.left.left.right.right y98.left.left.left.left.left = true := by decide +kernel
theorem tiles66AC_ok : tiles66AC.ok sector66 65536 65536 65536 x66.left.right y66.left.right = true := by decide +kernel
theorem tiles34C_ok : tiles34C.ok sector34 131072 131072 131072 x34.right y34.right = true := by decide +kernel
theorem tiles146AACC_ok : tiles146AACC.ok sector146 49152 49152 16384 x146.left.left.right.right y146.left.left.right.right = true := by decide +kernel
theorem tiles130ABC_ok : tiles130ABC.ok sector130 98304 0 32768 x130.left.right.right y130.left.left.left = true := by decide +kernel
theorem tiles114C_ok : tiles114C.ok sector114 131072 131072 131072 x114.right y114.right = true := by decide +kernel
theorem tiles114AAABC_ok : tiles114AAABC.ok sector114 24576 0 8192 x114.left.left.left.right.right y114.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
