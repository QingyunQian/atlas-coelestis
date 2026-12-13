import Conjectures.PerdewSunFx.Sub120.Sub120CoverData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y146LLRRL_ok : y146.left.left.right.right.left.ok sub120Knots samples sector146.right 49152 8192 = true := by decide +kernel
theorem x146LRLLLR_ok : x146.left.right.left.left.left.right.ok sub120Knots samples sector146.left 69632 4096 = true := by decide +kernel
theorem x162LLLLLLLL_ok : x162.left.left.left.left.left.left.left.left.ok sub120Knots samples sector162.left 0 1024 = true := by decide +kernel
theorem y162LLLLRLRR_ok : y162.left.left.left.left.right.left.right.right.ok sub120Knots samples sector162.right 11264 1024 = true := by decide +kernel
theorem x114LRLRR_ok : x114.left.right.left.right.right.ok sub120Knots samples sector114.left 90112 8192 = true := by decide +kernel
theorem y98LLLRL_ok : y98.left.left.left.right.left.ok sub120Knots samples sector98.right 16384 8192 = true := by decide +kernel
theorem x162LLLRLR_ok : x162.left.left.left.right.left.right.ok sub120Knots samples sector162.left 20480 4096 = true := by decide +kernel
theorem x146LRLR_ok : x146.left.right.left.right.ok sub120Knots samples sector146.left 81920 16384 = true := by decide +kernel
theorem y66LLLR_ok : y66.left.left.left.right.ok sub120Knots samples sector66.right 16384 16384 = true := by decide +kernel
theorem x114LRLLL_ok : x114.left.right.left.left.left.ok sub120Knots samples sector114.left 65536 8192 = true := by decide +kernel
theorem x66LLRL_ok : x66.left.left.right.left.ok sub120Knots samples sector66.left 32768 16384 = true := by decide +kernel
theorem y50LLLL_ok : y50.left.left.left.left.ok sub120Knots samples sector50.right 0 16384 = true := by decide +kernel
theorem x146LLLRLL_ok : x146.left.left.left.right.left.left.ok sub120Knots samples sector146.left 16384 4096 = true := by decide +kernel
theorem x146LLLLRRRR_ok : x146.left.left.left.left.right.right.right.right.ok sub120Knots samples sector146.left 15360 1024 = true := by decide +kernel
theorem y114LLLLRR_ok : y114.left.left.left.left.right.right.ok sub120Knots samples sector114.right 12288 4096 = true := by decide +kernel
theorem sector50_ok : sector50.ok ends = true := by decide +kernel
theorem y146LLRLLR_ok : y146.left.left.right.left.left.right.ok sub120Knots samples sector146.right 36864 4096 = true := by decide +kernel
theorem y114LLRR_ok : y114.left.left.right.right.ok sub120Knots samples sector114.right 49152 16384 = true := by decide +kernel
theorem tiles146AAAACBD_ok : tiles146AAAACBD.ok sector146 14336 10240 2048 x146.left.left.left.left.right.right.right y146.left.left.left.left.right.left.right = true := by decide +kernel
theorem x146LLLLRL_ok : x146.left.left.left.left.right.left.ok sub120Knots samples sector146.left 8192 4096 = true := by decide +kernel
theorem tiles114AAABB_ok : tiles114AAABB.ok sector114 16384 8192 8192 x114.left.left.left.right.left y114.left.left.left.left.right = true := by decide +kernel
theorem tiles146AAACA_ok : tiles146AAACA.ok sector146 16384 16384 8192 x146.left.left.left.right.left y146.left.left.left.right.left = true := by decide +kernel
theorem tiles162AACAA_ok : tiles162AACAA.ok sector162 32768 32768 8192 x162.left.left.right.left.left y162.left.left.right.left.left = true := by decide +kernel
theorem tiles50ABA_ok : tiles50ABA.ok sector50 65536 0 32768 x50.left.right.left y50.left.left.left = true := by decide +kernel
theorem tiles162AACAB_ok : tiles162AACAB.ok sector162 40960 32768 8192 x162.left.left.right.left.right y162.left.left.right.left.left = true := by decide +kernel
theorem tiles162AACCB_ok : tiles162AACCB.ok sector162 57344 49152 8192 x162.left.left.right.right.right y162.left.left.right.right.left = true := by decide +kernel
theorem tiles82ABAB_ok : tiles82ABAB.ok sector82 65536 16384 16384 x82.left.right.left.left y82.left.left.left.right = true := by decide +kernel
theorem y162LLRLR_head : rootCheck sector162.right 40960 8192 y162.left.left.right.left.right = true := by decide +kernel
theorem y162LLLLLL_head : rootCheck sector162.right 0 4096 y162.left.left.left.left.left.left = true := by decide +kernel
theorem y146LLLR_head : rootCheck sector146.right 16384 16384 y146.left.left.left.right = true := by decide +kernel
theorem y130LLRL_head : rootCheck sector130.right 32768 16384 y130.left.left.right.left = true := by decide +kernel
theorem x162LL_head : rootCheck sector162.left 0 65536 x162.left.left = true := by decide +kernel
theorem x162LLLL_head : rootCheck sector162.left 0 16384 x162.left.left.left.left = true := by decide +kernel
theorem tiles162AACAC_ok : tiles162AACAC.ok sector162 40960 40960 8192 x162.left.left.right.left.right y162.left.left.right.left.right = true := by decide +kernel
theorem y114LLRL_head : rootCheck sector114.right 32768 16384 y114.left.left.right.left = true := by decide +kernel
theorem x146LRLLL_head : rootCheck sector146.left 65536 8192 x146.left.right.left.left.left = true := by decide +kernel
theorem x146LLLL_head : rootCheck sector146.left 0 16384 x146.left.left.left.left = true := by decide +kernel
theorem y98LLLR_head : rootCheck sector98.right 16384 16384 y98.left.left.left.right = true := by decide +kernel
theorem x130LRLL_head : rootCheck sector130.left 65536 16384 x130.left.right.left.left = true := by decide +kernel
theorem tiles162AAB_ok : tiles162AAB.ok sector162 32768 0 32768 x162.left.left.right y162.left.left.left = true := by decide +kernel
theorem tiles18B_ok : tiles18B.ok sector18 131072 0 131072 x18.right y18.left = true := by decide +kernel
theorem x114LLR_head : rootCheck sector114.left 32768 32768 x114.left.left.right = true := by decide +kernel
theorem tiles146AABBD_ok : tiles146AABBD.ok sector146 40960 24576 8192 x146.left.left.right.left.right y146.left.left.left.right.right = true := by decide +kernel
theorem tiles114ABBCB_ok : tiles114ABBCB.ok sector114 81920 40960 8192 x114.left.right.left.right.left y114.left.left.right.left.right = true := by decide +kernel
theorem x98LLLR_head : rootCheck sector98.left 16384 16384 x98.left.left.left.right = true := by decide +kernel
theorem x82LRR_head : rootCheck sector82.left 98304 32768 x82.left.right.right = true := by decide +kernel
theorem x82LL_head : rootCheck sector82.left 0 65536 x82.left.left = true := by decide +kernel
theorem x66LRL_head : rootCheck sector66.left 65536 32768 x66.left.right.left = true := by decide +kernel
theorem x50LRR_head : rootCheck sector50.left 98304 32768 x50.left.right.right = true := by decide +kernel
theorem tiles130ABD_ok : tiles130ABD.ok sector130 98304 32768 32768 x130.left.right.right y130.left.left.right = true := by decide +kernel
theorem x18L_head : rootCheck sector18.left 0 131072 x18.left = true := by decide +kernel
theorem tiles146AABBA_ok : tiles146AABBA.ok sector146 32768 16384 8192 x146.left.left.right.left.left y146.left.left.left.right.left = true := by decide +kernel
theorem tiles98AAC_ok : tiles98AAC.ok sector98 32768 32768 32768 x98.left.left.right y98.left.left.right = true := by decide +kernel
theorem tiles82ABAA_ok : tiles82ABAA.ok sector82 65536 0 16384 x82.left.right.left.left y82.left.left.left.left = true := by decide +kernel
theorem tiles50ABD_ok : tiles50ABD.ok sector50 98304 32768 32768 x50.left.right.right y50.left.left.right = true := by decide +kernel
theorem tiles146ABC_ok : tiles146ABC.ok sector146 98304 0 32768 x146.left.right.right y146.left.left.left = true := by decide +kernel
theorem tiles146AAACC_ok : tiles146AAACC.ok sector146 24576 24576 8192 x146.left.left.left.right.right y146.left.left.left.right.right = true := by decide +kernel
theorem tiles130AABA_ok : tiles130AABA.ok sector130 32768 0 16384 x130.left.left.right.left y130.left.left.left.left = true := by decide +kernel
theorem tiles114AAC_ok : tiles114AAC.ok sector114 32768 32768 32768 x114.left.left.right y114.left.left.right = true := by decide +kernel
theorem y50LR_ok : y50.left.right.ok sub120Knots samples sector50.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
