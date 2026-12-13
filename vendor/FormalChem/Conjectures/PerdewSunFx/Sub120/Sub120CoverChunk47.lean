import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y137LLRLR_ok : y137.left.left.right.left.right.ok sub120Knots samples sector137.right 40960 8192 = true := by decide +kernel
theorem x153LLLLRRR_ok : x153.left.left.left.left.right.right.right.ok sub120Knots samples sector153.left 14336 2048 = true := by decide +kernel
theorem x137LLLLRRRL_ok : x137.left.left.left.left.right.right.right.left.ok sub120Knots samples sector137.left 14336 1024 = true := by decide +kernel
theorem x121LLLRLLR_ok : x121.left.left.left.right.left.left.right.ok sub120Knots samples sector121.left 18432 2048 = true := by decide +kernel
theorem x137LLRRRR_ok : x137.left.left.right.right.right.right.ok sub120Knots samples sector137.left 61440 4096 = true := by decide +kernel
theorem x137LLLRR_ok : x137.left.left.left.right.right.ok sub120Knots samples sector137.left 24576 8192 = true := by decide +kernel
theorem x121LRLLL_ok : x121.left.right.left.left.left.ok sub120Knots samples sector121.left 65536 8192 = true := by decide +kernel
theorem y73LLLR_ok : y73.left.left.left.right.ok sub120Knots samples sector73.right 16384 16384 = true := by decide +kernel
theorem x105LLLRRL_ok : x105.left.left.left.right.right.left.ok sub120Knots samples sector105.left 24576 4096 = true := by decide +kernel
theorem y153LLLLRR_ok : y153.left.left.left.left.right.right.ok sub120Knots samples sector153.right 12288 4096 = true := by decide +kernel
theorem y105LLRLR_ok : y105.left.left.right.left.right.ok sub120Knots samples sector105.right 40960 8192 = true := by decide +kernel
theorem x89LRLRL_ok : x89.left.right.left.right.left.ok sub120Knots samples sector89.left 81920 8192 = true := by decide +kernel
theorem x89LLLRRL_ok : x89.left.left.left.right.right.left.ok sub120Knots samples sector89.left 24576 4096 = true := by decide +kernel
theorem x73LLRR_ok : x73.left.left.right.right.ok sub120Knots samples sector73.left 49152 16384 = true := by decide +kernel
theorem x89LRRR_ok : x89.left.right.right.right.ok sub120Knots samples sector89.left 114688 16384 = true := by decide +kernel
theorem x57LLRR_ok : x57.left.left.right.right.ok sub120Knots samples sector57.left 49152 16384 = true := by decide +kernel
theorem x153LRR_ok : x153.left.right.right.ok sub120Knots samples sector153.left 98304 32768 = true := by decide +kernel
theorem y153LLLLLR_ok : y153.left.left.left.left.left.right.ok sub120Knots samples sector153.right 4096 4096 = true := by decide +kernel
theorem x41LL_ok : x41.left.left.ok sub120Knots samples sector41.left 0 65536 = true := by decide +kernel
theorem y105LR_ok : y105.left.right.ok sub120Knots samples sector105.right 65536 65536 = true := by decide +kernel
theorem tiles89AAA_ok : tiles89AAA.ok sector89 0 0 32768 x89.left.left.left y89.left.left.left = true := by decide +kernel
theorem tiles137ABBA_ok : tiles137ABBA.ok sector137 65536 32768 16384 x137.left.right.left.left y137.left.left.right.left = true := by decide +kernel
theorem tiles25AB_ok : tiles25AB.ok sector25 65536 0 65536 x25.left.right y25.left.left = true := by decide +kernel
theorem tiles137AACBA_ok : tiles137AACBA.ok sector137 49152 32768 8192 x137.left.left.right.right.left y137.left.left.right.left.left = true := by decide +kernel
theorem tiles41ABC_ok : tiles41ABC.ok sector41 98304 0 32768 x41.left.right.right y41.left.left.left = true := by decide +kernel
theorem tiles57B_ok : tiles57B.ok sector57 131072 0 131072 x57.right y57.left = true := by decide +kernel
theorem y153LLRLL_head : rootCheck sector153.right 32768 8192 y153.left.left.right.left.left = true := by decide +kernel
theorem y137L_head : rootCheck sector137.right 0 131072 y137.left = true := by decide +kernel
theorem y137LLLLRLR_head : rootCheck sector137.right 10240 2048 y137.left.left.left.left.right.left.right = true := by decide +kernel
theorem y121LLL_head : rootCheck sector121.right 0 32768 y121.left.left.left = true := by decide +kernel
theorem x153LRLL_head : rootCheck sector153.left 65536 16384 x153.left.right.left.left = true := by decide +kernel
theorem x153LLLL_head : rootCheck sector153.left 0 16384 x153.left.left.left.left = true := by decide +kernel
theorem tiles105ABBCA_ok : tiles105ABBCA.ok sector105 81920 32768 8192 x105.left.right.left.right.left y105.left.left.right.left.left = true := by decide +kernel
theorem x137_head : rootCheck sector137.left 0 262144 x137 = true := by decide +kernel
theorem x137LLRL_head : rootCheck sector137.left 32768 16384 x137.left.left.right.left = true := by decide +kernel
theorem tiles121ABBD_ok : tiles121ABBD.ok sector121 81920 49152 16384 x121.left.right.left.right y121.left.left.right.right = true := by decide +kernel
theorem y89L_head : rootCheck sector89.right 0 131072 y89.left = true := by decide +kernel
theorem y89LLL_head : rootCheck sector89.right 0 32768 y89.left.left.left = true := by decide +kernel
theorem x121LRLL_head : rootCheck sector121.left 65536 16384 x121.left.right.left.left = true := by decide +kernel
theorem tiles105AABDD_ok : tiles105AABDD.ok sector105 57344 24576 8192 x105.left.left.right.right.right y105.left.left.left.right.right = true := by decide +kernel
theorem x105LL_head : rootCheck sector105.left 0 65536 x105.left.left = true := by decide +kernel
theorem y57_head : rootCheck sector57.right 0 262144 y57 = true := by decide +kernel
theorem tiles121AAABBD_ok : tiles121AAABBD.ok sector121 20480 12288 4096 x121.left.left.left.right.left.right y121.left.left.left.left.right.right = true := by decide +kernel
theorem x89LLR_head : rootCheck sector89.left 32768 32768 x89.left.left.right = true := by decide +kernel
theorem tiles137AC_ok : tiles137AC.ok sector137 65536 65536 65536 x137.left.right y137.left.right = true := by decide +kernel
theorem x73_head : rootCheck sector73.left 0 262144 x73 = true := by decide +kernel
theorem tiles137B_ok : tiles137B.ok sector137 131072 0 131072 x137.right y137.left = true := by decide +kernel
theorem tiles105AAABA_ok : tiles105AAABA.ok sector105 16384 0 8192 x105.left.left.left.right.left y105.left.left.left.left.left = true := by decide +kernel
theorem x25L_head : rootCheck sector25.left 0 131072 x25.left = true := by decide +kernel
theorem tiles105ABBCD_ok : tiles105ABBCD.ok sector105 90112 40960 8192 x105.left.right.left.right.right y105.left.left.right.left.right = true := by decide +kernel
theorem tiles89ABAC_ok : tiles89ABAC.ok sector89 81920 0 16384 x89.left.right.left.right y89.left.left.left.left = true := by decide +kernel
theorem tiles73AABD_ok : tiles73AABD.ok sector73 49152 16384 16384 x73.left.left.right.right y73.left.left.left.right = true := by decide +kernel
theorem tiles41ABB_ok : tiles41ABB.ok sector41 65536 32768 32768 x41.left.right.left y41.left.left.right = true := by decide +kernel
theorem tiles153ABA_ok : tiles153ABA.ok sector153 65536 0 32768 x153.left.right.left y153.left.left.left = true := by decide +kernel
theorem tiles137AACC_ok : tiles137AACC.ok sector137 49152 49152 16384 x137.left.left.right.right y137.left.left.right.right = true := by decide +kernel
theorem tiles121ABC_ok : tiles121ABC.ok sector121 98304 0 32768 x121.left.right.right y121.left.left.left = true := by decide +kernel
theorem tiles121AAABA_ok : tiles121AAABA.ok sector121 16384 0 8192 x121.left.left.left.right.left y121.left.left.left.left.left = true := by decide +kernel
theorem tiles105AABC_ok : tiles105AABC.ok sector105 49152 0 16384 x105.left.left.right.right y105.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
