import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x146LLLLRRL_ok : x146.left.left.left.left.right.right.left.ok sub120Knots samples sector146.left 12288 2048 = true := by decide +kernel
theorem y114LLLLRL_ok : y114.left.left.left.left.right.left.ok sub120Knots samples sector114.right 8192 4096 = true := by decide +kernel
theorem y130LLLRR_ok : y130.left.left.left.right.right.ok sub120Knots samples sector130.right 24576 8192 = true := by decide +kernel
theorem y146LLRLR_ok : y146.left.left.right.left.right.ok sub120Knots samples sector146.right 40960 8192 = true := by decide +kernel
theorem y130LLRLR_ok : y130.left.left.right.left.right.ok sub120Knots samples sector130.right 40960 8192 = true := by decide +kernel
theorem x162LLRRR_ok : x162.left.left.right.right.right.ok sub120Knots samples sector162.left 57344 8192 = true := by decide +kernel
theorem y114LLLRR_ok : y114.left.left.left.right.right.ok sub120Knots samples sector114.right 24576 8192 = true := by decide +kernel
theorem x162LLRRLR_ok : x162.left.left.right.right.left.right.ok sub120Knots samples sector162.left 53248 4096 = true := by decide +kernel
theorem y162LLLRLR_ok : y162.left.left.left.right.left.right.ok sub120Knots samples sector162.right 20480 4096 = true := by decide +kernel
theorem x114LLRLR_ok : x114.left.left.right.left.right.ok sub120Knots samples sector114.left 40960 8192 = true := by decide +kernel
theorem x130LLLRLLR_ok : x130.left.left.left.right.left.left.right.ok sub120Knots samples sector130.left 18432 2048 = true := by decide +kernel
theorem x66R_ok : x66.right.ok sub120Knots samples sector66.left 131072 131072 = true := by decide +kernel
theorem y162LLLLLLLR_ok : y162.left.left.left.left.left.left.left.right.ok sub120Knots samples sector162.right 1024 1024 = true := by decide +kernel
theorem x82LRLRR_ok : x82.left.right.left.right.right.ok sub120Knots samples sector82.left 90112 8192 = true := by decide +kernel
theorem x162LLLLRLL_ok : x162.left.left.left.left.right.left.left.ok sub120Knots samples sector162.left 8192 2048 = true := by decide +kernel
theorem y98LLLLRLR_ok : y98.left.left.left.left.right.left.right.ok sub120Knots samples sector98.right 10240 2048 = true := by decide +kernel
theorem x66LLRR_ok : x66.left.left.right.right.ok sub120Knots samples sector66.left 49152 16384 = true := by decide +kernel
theorem x34R_ok : x34.right.ok sub120Knots samples sector34.left 131072 131072 = true := by decide +kernel
theorem x50LRRL_ok : x50.left.right.right.left.ok sub120Knots samples sector50.left 98304 16384 = true := by decide +kernel
theorem y162R_ok : y162.right.ok sub120Knots samples sector162.right 131072 131072 = true := by decide +kernel
theorem x98LLLL_ok : x98.left.left.left.left.ok sub120Knots samples sector98.left 0 16384 = true := by decide +kernel
theorem tiles146ABBBA_ok : tiles146ABBBA.ok sector146 65536 49152 8192 x146.left.right.left.left.left y146.left.left.right.right.left = true := by decide +kernel
theorem tiles98AABD_ok : tiles98AABD.ok sector98 49152 16384 16384 x98.left.left.right.right y98.left.left.left.right = true := by decide +kernel
theorem x50LLL_ok : x50.left.left.left.ok sub120Knots samples sector50.left 0 32768 = true := by decide +kernel
theorem tiles162AC_ok : tiles162AC.ok sector162 65536 65536 65536 x162.left.right y162.left.right = true := by decide +kernel
theorem x2_ok : x2.ok sub120Knots samples sector2.left 0 262144 = true := by decide +kernel
theorem tiles130ABBAB_ok : tiles130ABBAB.ok sector130 65536 40960 8192 x130.left.right.left.left.left y130.left.left.right.left.right = true := by decide +kernel
theorem y162LLLL_head : rootCheck sector162.right 0 16384 y162.left.left.left.left = true := by decide +kernel
theorem y146LLR_head : rootCheck sector146.right 32768 32768 y146.left.left.right = true := by decide +kernel
theorem y146LLLLRLR_head : rootCheck sector146.right 10240 2048 y146.left.left.left.left.right.left.right = true := by decide +kernel
theorem y130LLLLRL_head : rootCheck sector130.right 8192 4096 y130.left.left.left.left.right.left = true := by decide +kernel
theorem x162LLRLR_head : rootCheck sector162.left 40960 8192 x162.left.left.right.left.right = true := by decide +kernel
theorem x162LLLLRLR_head : rootCheck sector162.left 10240 2048 x162.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles114ABBCD_ok : tiles114ABBCD.ok sector114 90112 40960 8192 x114.left.right.left.right.right y114.left.left.right.left.right = true := by decide +kernel
theorem x146_head : rootCheck sector146.left 0 262144 x146 = true := by decide +kernel
theorem x146LLRLR_head : rootCheck sector146.left 40960 8192 x146.left.left.right.left.right = true := by decide +kernel
theorem tiles82ABADB_ok : tiles82ABADB.ok sector82 81920 24576 8192 x82.left.right.left.right.left y82.left.left.left.right.right = true := by decide +kernel
theorem tiles34B_ok : tiles34B.ok sector34 131072 0 131072 x34.right y34.left = true := by decide +kernel
theorem x130LLL_head : rootCheck sector130.left 0 32768 x130.left.left.left = true := by decide +kernel
theorem y82_head : rootCheck sector82.right 0 262144 y82 = true := by decide +kernel
theorem tiles98AABB_ok : tiles98AABB.ok sector98 32768 16384 16384 x98.left.left.right.left y98.left.left.left.right = true := by decide +kernel
theorem x114LRL_head : rootCheck sector114.left 65536 32768 x114.left.right.left = true := by decide +kernel
theorem tiles98ABAD_ok : tiles98ABAD.ok sector98 81920 16384 16384 x98.left.right.left.right y98.left.left.left.right = true := by decide +kernel
theorem y50LLL_head : rootCheck sector50.right 0 32768 y50.left.left.left = true := by decide +kernel
theorem x98LLR_head : rootCheck sector98.left 32768 32768 x98.left.left.right = true := by decide +kernel
theorem tiles130B_ok : tiles130B.ok sector130 131072 0 131072 x130.right y130.left = true := by decide +kernel
theorem x82LLRL_head : rootCheck sector82.left 32768 16384 x82.left.left.right.left = true := by decide +kernel
theorem tiles98ABDC_ok : tiles98ABDC.ok sector98 114688 32768 16384 x98.left.right.right.right y98.left.left.right.left = true := by decide +kernel
theorem tiles114AAAA_ok : tiles114AAAA.ok sector114 0 0 16384 x114.left.left.left.left y114.left.left.left.left = true := by decide +kernel
theorem tiles66AAA_ok : tiles66AAA.ok sector66 0 0 32768 x66.left.left.left y66.left.left.left = true := by decide +kernel
theorem tiles114ABBCA_ok : tiles114ABBCA.ok sector114 81920 32768 8192 x114.left.right.left.right.left y114.left.left.right.left.left = true := by decide +kernel
theorem tiles98ABDD_ok : tiles98ABDD.ok sector98 114688 49152 16384 x98.left.right.right.right y98.left.left.right.right = true := by decide +kernel
theorem tiles98ABAC_ok : tiles98ABAC.ok sector98 81920 0 16384 x98.left.right.left.right y98.left.left.left.left = true := by decide +kernel
theorem tiles82AC_ok : tiles82AC.ok sector82 65536 65536 65536 x82.left.right y82.left.right = true := by decide +kernel
theorem tiles66ABB_ok : tiles66ABB.ok sector66 65536 32768 32768 x66.left.right.left y66.left.left.right = true := by decide +kernel
theorem tiles34ABD_ok : tiles34ABD.ok sector34 98304 32768 32768 x34.left.right.right y34.left.left.right = true := by decide +kernel
theorem tiles146AABD_ok : tiles146AABD.ok sector146 49152 16384 16384 x146.left.left.right.right y146.left.left.left.right = true := by decide +kernel
theorem tiles130ABBAC_ok : tiles130ABBAC.ok sector130 73728 32768 8192 x130.left.right.left.left.right y130.left.left.right.left.left = true := by decide +kernel
theorem tiles114ABC_ok : tiles114ABC.ok sector114 98304 0 32768 x114.left.right.right y114.left.left.left = true := by decide +kernel
theorem y82R_ok : y82.right.ok sub120Knots samples sector82.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
