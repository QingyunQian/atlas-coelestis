import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y137LLRR_ok : y137.left.left.right.right.ok sub120Knots samples sector137.right 49152 16384 = true := by decide +kernel
theorem y153LLLLRLRR_ok : y153.left.left.left.left.right.left.right.right.ok sub120Knots samples sector153.right 11264 1024 = true := by decide +kernel
theorem x153LLLRLR_ok : x153.left.left.left.right.left.right.ok sub120Knots samples sector153.left 20480 4096 = true := by decide +kernel
theorem y153LLLRR_ok : y153.left.left.left.right.right.ok sub120Knots samples sector153.right 24576 8192 = true := by decide +kernel
theorem x153LLRRR_ok : x153.left.left.right.right.right.ok sub120Knots samples sector153.left 57344 8192 = true := by decide +kernel
theorem x137LRLLR_ok : x137.left.right.left.left.right.ok sub120Knots samples sector137.left 73728 8192 = true := by decide +kernel
theorem x153LRLLR_ok : x153.left.right.left.left.right.ok sub120Knots samples sector153.left 73728 8192 = true := by decide +kernel
theorem x121LLRLR_ok : x121.left.left.right.left.right.ok sub120Knots samples sector121.left 40960 8192 = true := by decide +kernel
theorem x121LLLRLR_ok : x121.left.left.left.right.left.right.ok sub120Knots samples sector121.left 20480 4096 = true := by decide +kernel
theorem x105LLRLL_ok : x105.left.left.right.left.left.ok sub120Knots samples sector105.left 32768 8192 = true := by decide +kernel
theorem x89LRLRR_ok : x89.left.right.left.right.right.ok sub120Knots samples sector89.left 90112 8192 = true := by decide +kernel
theorem y137LLLLRR_ok : y137.left.left.left.left.right.right.ok sub120Knots samples sector137.right 12288 4096 = true := by decide +kernel
theorem x89R_ok : x89.right.ok sub120Knots samples sector89.left 131072 131072 = true := by decide +kernel
theorem x41LRL_ok : x41.left.right.left.ok sub120Knots samples sector41.left 65536 32768 = true := by decide +kernel
theorem x137R_ok : x137.right.ok sub120Knots samples sector137.left 131072 131072 = true := by decide +kernel
theorem x153LRLR_ok : x153.left.right.left.right.ok sub120Knots samples sector153.left 81920 16384 = true := by decide +kernel
theorem x57LRLL_ok : x57.left.right.left.left.ok sub120Knots samples sector57.left 65536 16384 = true := by decide +kernel
theorem tiles137AAAB_ok : tiles137AAAB.ok sector137 16384 0 16384 x137.left.left.left.right y137.left.left.left.left = true := by decide +kernel
theorem x73LLL_ok : x73.left.left.left.ok sub120Knots samples sector73.left 0 32768 = true := by decide +kernel
theorem x105LLLRLL_ok : x105.left.left.left.right.left.left.ok sub120Knots samples sector105.left 16384 4096 = true := by decide +kernel
theorem tiles105AAABD_ok : tiles105AAABD.ok sector105 24576 8192 8192 x105.left.left.left.right.right y105.left.left.left.left.right = true := by decide +kernel
theorem tiles153AAAB_ok : tiles153AAAB.ok sector153 16384 0 16384 x153.left.left.left.right y153.left.left.left.left = true := by decide +kernel
theorem tiles137AABBA_ok : tiles137AABBA.ok sector137 32768 16384 8192 x137.left.left.right.left.left y137.left.left.left.right.left = true := by decide +kernel
theorem tiles153AAAACA_ok : tiles153AAAACA.ok sector153 8192 8192 4096 x153.left.left.left.left.right.left y153.left.left.left.left.right.left = true := by decide +kernel
theorem tiles121ABBC_ok : tiles121ABBC.ok sector121 81920 32768 16384 x121.left.right.left.right y121.left.left.right.left = true := by decide +kernel
theorem tiles153AACABD_ok : tiles153AACABD.ok sector153 45056 36864 4096 x153.left.left.right.left.right.right y153.left.left.right.left.left.right = true := by decide +kernel
theorem y153LLL_head : rootCheck sector153.right 0 32768 y153.left.left.left = true := by decide +kernel
theorem y137LL_head : rootCheck sector137.right 0 65536 y137.left.left = true := by decide +kernel
theorem tiles41B_ok : tiles41B.ok sector41 131072 0 131072 x41.right y41.left = true := by decide +kernel
theorem y121LLLR_head : rootCheck sector121.right 16384 16384 y121.left.left.left.right = true := by decide +kernel
theorem x153LL_head : rootCheck sector153.left 0 65536 x153.left.left = true := by decide +kernel
theorem x153LLLLR_head : rootCheck sector153.left 8192 8192 x153.left.left.left.left.right = true := by decide +kernel
theorem y105_head : rootCheck sector105.right 0 262144 y105 = true := by decide +kernel
theorem y105L_head : rootCheck sector105.right 0 131072 y105.left = true := by decide +kernel
theorem x137L_head : rootCheck sector137.left 0 131072 x137.left = true := by decide +kernel
theorem x137LLL_head : rootCheck sector137.left 0 32768 x137.left.left.left = true := by decide +kernel
theorem tiles105ABBCC_ok : tiles105ABBCC.ok sector105 90112 32768 8192 x105.left.right.left.right.right y105.left.left.right.left.left = true := by decide +kernel
theorem x121LR_head : rootCheck sector121.left 65536 65536 x121.left.right = true := by decide +kernel
theorem x121LLLR_head : rootCheck sector121.left 16384 16384 x121.left.left.left.right = true := by decide +kernel
theorem tiles25B_ok : tiles25B.ok sector25 131072 0 131072 x25.right y25.left = true := by decide +kernel
theorem x105LRR_head : rootCheck sector105.left 98304 32768 x105.left.right.right = true := by decide +kernel
theorem x105LLL_head : rootCheck sector105.left 0 32768 x105.left.left.left = true := by decide +kernel
theorem tiles121ABD_ok : tiles121ABD.ok sector121 98304 32768 32768 x121.left.right.right y121.left.left.right = true := by decide +kernel
theorem x89LL_head : rootCheck sector89.left 0 65536 x89.left.left = true := by decide +kernel
theorem tiles121B_ok : tiles121B.ok sector121 131072 0 131072 x121.right y121.left = true := by decide +kernel
theorem x73LRR_head : rootCheck sector73.left 98304 32768 x73.left.right.right = true := by decide +kernel
theorem x57L_head : rootCheck sector57.left 0 131072 x57.left = true := by decide +kernel
theorem x41_head : rootCheck sector41.left 0 262144 x41 = true := by decide +kernel
theorem x25_head : rootCheck sector25.left 0 262144 x25 = true := by decide +kernel
theorem tiles137AAAACA_ok : tiles137AAAACA.ok sector137 8192 8192 4096 x137.left.left.left.left.right.left y137.left.left.left.left.right.left = true := by decide +kernel
theorem tiles89ABB_ok : tiles89ABB.ok sector89 65536 32768 32768 x89.left.right.left y89.left.left.right = true := by decide +kernel
theorem tiles73AAC_ok : tiles73AAC.ok sector73 32768 32768 32768 x73.left.left.right y73.left.left.right = true := by decide +kernel
theorem tiles41ABD_ok : tiles41ABD.ok sector41 98304 32768 32768 x41.left.right.right y41.left.left.right = true := by decide +kernel
theorem tiles153ABBA_ok : tiles153ABBA.ok sector153 65536 32768 16384 x153.left.right.left.left y153.left.left.right.left = true := by decide +kernel
theorem tiles137ABA_ok : tiles137ABA.ok sector137 65536 0 32768 x137.left.right.left y137.left.left.left = true := by decide +kernel
theorem tiles121C_ok : tiles121C.ok sector121 131072 131072 131072 x121.right y121.right = true := by decide +kernel
theorem tiles121AAABBB_ok : tiles121AAABBB.ok sector121 16384 12288 4096 x121.left.left.left.right.left.left y121.left.left.left.left.right.right = true := by decide +kernel
theorem tiles105AABDB_ok : tiles105AABDB.ok sector105 49152 24576 8192 x105.left.left.right.right.left y105.left.left.left.right.right = true := by decide +kernel
theorem y105R_ok : y105.right.ok sub120Knots samples sector105.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
