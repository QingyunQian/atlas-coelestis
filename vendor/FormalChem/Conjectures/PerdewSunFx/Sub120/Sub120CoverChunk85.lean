import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y98LLR_ok : y98.left.left.right.ok sub120Knots samples sector98.right 32768 32768 = true := by decide +kernel
theorem x146LLLLRRRL_ok : x146.left.left.left.left.right.right.right.left.ok sub120Knots samples sector146.left 14336 1024 = true := by decide +kernel
theorem y130LLLLRLR_ok : y130.left.left.left.left.right.left.right.ok sub120Knots samples sector130.right 10240 2048 = true := by decide +kernel
theorem y114LLRLR_ok : y114.left.left.right.left.right.ok sub120Knots samples sector114.right 40960 8192 = true := by decide +kernel
theorem x114LLLRLR_ok : x114.left.left.left.right.left.right.ok sub120Knots samples sector114.left 20480 4096 = true := by decide +kernel
theorem y146LLRRR_ok : y146.left.left.right.right.right.ok sub120Knots samples sector146.right 57344 8192 = true := by decide +kernel
theorem y130LLLLRLL_ok : y130.left.left.left.left.right.left.left.ok sub120Knots samples sector130.right 8192 2048 = true := by decide +kernel
theorem x82LLL_ok : x82.left.left.left.ok sub120Knots samples sector82.left 0 32768 = true := by decide +kernel
theorem x130LLLRR_ok : x130.left.left.left.right.right.ok sub120Knots samples sector130.left 24576 8192 = true := by decide +kernel
theorem x82LLRLL_ok : x82.left.left.right.left.left.ok sub120Knots samples sector82.left 32768 8192 = true := by decide +kernel
theorem x162LLLLLLR_ok : x162.left.left.left.left.left.left.right.ok sub120Knots samples sector162.left 2048 2048 = true := by decide +kernel
theorem x50LLR_ok : x50.left.left.right.ok sub120Knots samples sector50.left 32768 32768 = true := by decide +kernel
theorem x98R_ok : x98.right.ok sub120Knots samples sector98.left 131072 131072 = true := by decide +kernel
theorem y98LLLLRR_ok : y98.left.left.left.left.right.right.ok sub120Knots samples sector98.right 12288 4096 = true := by decide +kernel
theorem x162LLLLRRR_ok : x162.left.left.left.left.right.right.right.ok sub120Knots samples sector162.left 14336 2048 = true := by decide +kernel
theorem sector130_ok : sector130.ok ends = true := by decide +kernel
theorem x162LLLLLR_ok : x162.left.left.left.left.left.right.ok sub120Knots samples sector162.left 4096 4096 = true := by decide +kernel
theorem x34LRR_ok : x34.left.right.right.ok sub120Knots samples sector34.left 98304 32768 = true := by decide +kernel
theorem y114LLLLL_ok : y114.left.left.left.left.left.ok sub120Knots samples sector114.right 0 8192 = true := by decide +kernel
theorem y18_ok : y18.ok sub120Knots samples sector18.right 0 262144 = true := by decide +kernel
theorem tiles162AAAACB_ok : tiles162AAAACB.ok sector162 12288 8192 4096 x162.left.left.left.left.right.right y162.left.left.left.left.right.left = true := by decide +kernel
theorem tiles162AAAACC_ok : tiles162AAAACC.ok sector162 12288 12288 4096 x162.left.left.left.left.right.right y162.left.left.left.left.right.right = true := by decide +kernel
theorem tiles82ABC_ok : tiles82ABC.ok sector82 98304 0 32768 x82.left.right.right y82.left.left.left = true := by decide +kernel
theorem tiles50ABCD_ok : tiles50ABCD.ok sector50 114688 16384 16384 x50.left.right.right.right y50.left.left.left.right = true := by decide +kernel
theorem tiles98AABA_ok : tiles98AABA.ok sector98 32768 0 16384 x98.left.left.right.left y98.left.left.left.left = true := by decide +kernel
theorem tiles82AAA_ok : tiles82AAA.ok sector82 0 0 32768 x82.left.left.left y82.left.left.left = true := by decide +kernel
theorem tiles146AACBA_ok : tiles146AACBA.ok sector146 49152 32768 8192 x146.left.left.right.right.left y146.left.left.right.left.left = true := by decide +kernel
theorem y162LLLRL_head : rootCheck sector162.right 16384 8192 y162.left.left.left.right.left = true := by decide +kernel
theorem y146LL_head : rootCheck sector146.right 0 65536 y146.left.left = true := by decide +kernel
theorem y146LLLLRL_head : rootCheck sector146.right 8192 4096 y146.left.left.left.left.right.left = true := by decide +kernel
theorem y130LLLLR_head : rootCheck sector130.right 8192 8192 y130.left.left.left.left.right = true := by decide +kernel
theorem x162LLRL_head : rootCheck sector162.left 32768 16384 x162.left.left.right.left = true := by decide +kernel
theorem x162LLLLRL_head : rootCheck sector162.left 8192 4096 x162.left.left.left.left.right.left = true := by decide +kernel
theorem tiles114ABD_ok : tiles114ABD.ok sector114 98304 32768 32768 x114.left.right.right y114.left.left.right = true := by decide +kernel
theorem y114LLLLR_head : rootCheck sector114.right 8192 8192 y114.left.left.left.left.right = true := by decide +kernel
theorem x146LLRL_head : rootCheck sector146.left 32768 16384 x146.left.left.right.left = true := by decide +kernel
theorem tiles82B_ok : tiles82B.ok sector82 131072 0 131072 x82.right y82.left = true := by decide +kernel
theorem tiles66B_ok : tiles66B.ok sector66 131072 0 131072 x66.right y66.left = true := by decide +kernel
theorem x130LLRL_head : rootCheck sector130.left 32768 16384 x130.left.left.right.left = true := by decide +kernel
theorem y82LR_ok : y82.left.right.ok sub120Knots samples sector82.right 65536 65536 = true := by decide +kernel
theorem tiles146AC_ok : tiles146AC.ok sector146 65536 65536 65536 x146.left.right y146.left.right = true := by decide +kernel
theorem x114LLRR_head : rootCheck sector114.left 49152 16384 x114.left.left.right.right = true := by decide +kernel
theorem tiles146AAAAA_ok : tiles146AAAAA.ok sector146 0 0 8192 x146.left.left.left.left.left y146.left.left.left.left.left = true := by decide +kernel
theorem y50LL_head : rootCheck sector50.right 0 65536 y50.left.left = true := by decide +kernel
theorem x98LL_head : rootCheck sector98.left 0 65536 x98.left.left = true := by decide +kernel
theorem tiles162AACCC_ok : tiles162AACCC.ok sector162 57344 57344 8192 x162.left.left.right.right.right y162.left.left.right.right.right = true := by decide +kernel
theorem x82LLR_head : rootCheck sector82.left 32768 32768 x82.left.left.right = true := by decide +kernel
theorem x66LLR_head : rootCheck sector66.left 32768 32768 x66.left.left.right = true := by decide +kernel
theorem tiles82AABC_ok : tiles82AABC.ok sector82 49152 0 16384 x82.left.left.right.right y82.left.left.left.left = true := by decide +kernel
theorem tiles162AAAAB_ok : tiles162AAAAB.ok sector162 8192 0 8192 x162.left.left.left.left.right y162.left.left.left.left.left = true := by decide +kernel
theorem tiles82ABADA_ok : tiles82ABADA.ok sector82 81920 16384 8192 x82.left.right.left.right.left y82.left.left.left.right.left = true := by decide +kernel
theorem tiles114AAABA_ok : tiles114AAABA.ok sector114 16384 0 8192 x114.left.left.left.right.left y114.left.left.left.left.left = true := by decide +kernel
theorem tiles98AAABDB_ok : tiles98AAABDB.ok sector98 24576 12288 4096 x98.left.left.left.right.right.left y98.left.left.left.left.right.right = true := by decide +kernel
theorem tiles66C_ok : tiles66C.ok sector66 131072 131072 131072 x66.right y66.right = true := by decide +kernel
theorem tiles50ABB_ok : tiles50ABB.ok sector50 65536 32768 32768 x50.left.right.left y50.left.left.right = true := by decide +kernel
theorem tiles146ABA_ok : tiles146ABA.ok sector146 65536 0 32768 x146.left.right.left y146.left.left.left = true := by decide +kernel
theorem tiles130C_ok : tiles130C.ok sector130 131072 131072 131072 x130.right y130.right = true := by decide +kernel
theorem tiles130AAABA_ok : tiles130AAABA.ok sector130 16384 0 8192 x130.left.left.left.right.left y130.left.left.left.left.left = true := by decide +kernel
theorem tiles114AAAC_ok : tiles114AAAC.ok sector114 16384 16384 16384 x114.left.left.left.right y114.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
