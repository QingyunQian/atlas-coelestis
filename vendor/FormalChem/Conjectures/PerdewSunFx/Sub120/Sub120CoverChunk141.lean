import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x153LLLLRRLR_ok : x153.left.left.left.left.right.right.left.right.ok sub120Knots samples sector153.left 13312 1024 = true := by decide +kernel
theorem x153LRLLL_ok : x153.left.right.left.left.left.ok sub120Knots samples sector153.left 65536 8192 = true := by decide +kernel
theorem y89LLR_ok : y89.left.left.right.ok sub120Knots samples sector89.right 32768 32768 = true := by decide +kernel
theorem x137LRLR_ok : x137.left.right.left.right.ok sub120Knots samples sector137.left 81920 16384 = true := by decide +kernel
theorem y121LLLRL_ok : y121.left.left.left.right.left.ok sub120Knots samples sector121.right 16384 8192 = true := by decide +kernel
theorem x153LLRLRL_ok : x153.left.left.right.left.right.left.ok sub120Knots samples sector153.left 40960 4096 = true := by decide +kernel
theorem x73LLRL_ok : x73.left.left.right.left.ok sub120Knots samples sector73.left 32768 16384 = true := by decide +kernel
theorem x121LLRRR_ok : x121.left.left.right.right.right.ok sub120Knots samples sector121.left 57344 8192 = true := by decide +kernel
theorem y121LLRR_ok : y121.left.left.right.right.ok sub120Knots samples sector121.right 49152 16384 = true := by decide +kernel
theorem x105LRLLL_ok : x105.left.right.left.left.left.ok sub120Knots samples sector105.left 65536 8192 = true := by decide +kernel
theorem x153LLLRLL_ok : x153.left.left.left.right.left.left.ok sub120Knots samples sector153.left 16384 4096 = true := by decide +kernel
theorem y89LLLLRR_ok : y89.left.left.left.left.right.right.ok sub120Knots samples sector89.right 12288 4096 = true := by decide +kernel
theorem x121R_ok : x121.right.ok sub120Knots samples sector121.left 131072 131072 = true := by decide +kernel
theorem x41R_ok : x41.right.ok sub120Knots samples sector41.left 131072 131072 = true := by decide +kernel
theorem sector153_ok : sector153.ok ends = true := by decide +kernel
theorem x121LLLL_ok : x121.left.left.left.left.ok sub120Knots samples sector121.left 0 16384 = true := by decide +kernel
theorem y25_ok : y25.ok sub120Knots samples sector25.right 0 262144 = true := by decide +kernel
theorem y89LLLLL_ok : y89.left.left.left.left.left.ok sub120Knots samples sector89.right 0 8192 = true := by decide +kernel
theorem x25LRR_ok : x25.left.right.right.ok sub120Knots samples sector25.left 98304 32768 = true := by decide +kernel
theorem tiles137AAAACBC_ok : tiles137AAAACBC.ok sector137 14336 8192 2048 x137.left.left.left.left.right.right.right y137.left.left.left.left.right.left.left = true := by decide +kernel
theorem y57LLR_ok : y57.left.left.right.ok sub120Knots samples sector57.right 32768 32768 = true := by decide +kernel
theorem tiles57ABC_ok : tiles57ABC.ok sector57 98304 0 32768 x57.left.right.right y57.left.left.left = true := by decide +kernel
theorem tiles57ABA_ok : tiles57ABA.ok sector57 65536 0 32768 x57.left.right.left y57.left.left.left = true := by decide +kernel
theorem tiles153AAB_ok : tiles153AAB.ok sector153 32768 0 32768 x153.left.left.right y153.left.left.left = true := by decide +kernel
theorem tiles89AABD_ok : tiles89AABD.ok sector89 49152 16384 16384 x89.left.left.right.right y89.left.left.left.right = true := by decide +kernel
theorem y137R_ok : y137.right.ok sub120Knots samples sector137.right 131072 131072 = true := by decide +kernel
theorem y153LLRR_head : rootCheck sector153.right 49152 16384 y153.left.left.right.right = true := by decide +kernel
theorem y153LLLLL_head : rootCheck sector153.right 0 8192 y153.left.left.left.left.left = true := by decide +kernel
theorem y137LLLLR_head : rootCheck sector137.right 8192 8192 y137.left.left.left.left.right = true := by decide +kernel
theorem y121LLR_head : rootCheck sector121.right 32768 32768 y121.left.left.right = true := by decide +kernel
theorem x153L_head : rootCheck sector153.left 0 131072 x153.left = true := by decide +kernel
theorem x153LLL_head : rootCheck sector153.left 0 32768 x153.left.left.left = true := by decide +kernel
theorem tiles153ABBBA_ok : tiles153ABBBA.ok sector153 65536 49152 8192 x153.left.right.left.left.left y153.left.left.right.right.left = true := by decide +kernel
theorem y105LLLR_head : rootCheck sector105.right 16384 16384 y105.left.left.left.right = true := by decide +kernel
theorem x137LLR_head : rootCheck sector137.left 32768 32768 x137.left.left.right = true := by decide +kernel
theorem x137LLLLRR_head : rootCheck sector137.left 12288 4096 x137.left.left.left.left.right.right = true := by decide +kernel
theorem tiles153AAAACBA_ok : tiles153AAAACBA.ok sector153 12288 8192 2048 x153.left.left.left.left.right.right.left y153.left.left.left.left.right.left.left = true := by decide +kernel
theorem x121_head : rootCheck sector121.left 0 262144 x121 = true := by decide +kernel
theorem x121LLRL_head : rootCheck sector121.left 32768 16384 x121.left.left.right.left = true := by decide +kernel
theorem y73LL_head : rootCheck sector73.right 0 65536 y73.left.left = true := by decide +kernel
theorem x105L_head : rootCheck sector105.left 0 131072 x105.left = true := by decide +kernel
theorem x105LLRR_head : rootCheck sector105.left 49152 16384 x105.left.left.right.right = true := by decide +kernel
theorem y57LL_head : rootCheck sector57.right 0 65536 y57.left.left = true := by decide +kernel
theorem x89LRRL_head : rootCheck sector89.left 98304 16384 x89.left.right.right.left = true := by decide +kernel
theorem tiles121AABBC_ok : tiles121AABBC.ok sector121 40960 16384 8192 x121.left.left.right.left.right y121.left.left.left.right.left = true := by decide +kernel
theorem tiles105ABBA_ok : tiles105ABBA.ok sector105 65536 32768 16384 x105.left.right.left.left y105.left.left.right.left = true := by decide +kernel
theorem x57LLR_head : rootCheck sector57.left 32768 32768 x57.left.left.right = true := by decide +kernel
theorem tiles105AAAA_ok : tiles105AAAA.ok sector105 0 0 16384 x105.left.left.left.left y105.left.left.left.left = true := by decide +kernel
theorem tiles121AC_ok : tiles121AC.ok sector121 65536 65536 65536 x121.left.right y121.left.right = true := by decide +kernel
theorem tiles153AACAA_ok : tiles153AACAA.ok sector153 32768 32768 8192 x153.left.left.right.left.left y153.left.left.right.left.left = true := by decide +kernel
theorem tiles89ABDAB_ok : tiles89ABDAB.ok sector89 98304 40960 8192 x89.left.right.right.left.left y89.left.left.right.left.right = true := by decide +kernel
theorem tiles73ABB_ok : tiles73ABB.ok sector73 65536 32768 32768 x73.left.right.left y73.left.left.right = true := by decide +kernel
theorem tiles41AC_ok : tiles41AC.ok sector41 65536 65536 65536 x41.left.right y41.left.right = true := by decide +kernel
theorem tiles153ABBBC_ok : tiles153ABBBC.ok sector153 73728 49152 8192 x153.left.right.left.left.right y153.left.left.right.right.left = true := by decide +kernel
theorem tiles137ABBC_ok : tiles137ABBC.ok sector137 81920 32768 16384 x137.left.right.left.right y137.left.left.right.left = true := by decide +kernel
theorem tiles137AAAACBB_ok : tiles137AAAACBB.ok sector137 12288 10240 2048 x137.left.left.left.left.right.right.left y137.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles121AAABC_ok : tiles121AAABC.ok sector121 24576 0 8192 x121.left.left.left.right.right y121.left.left.left.left.left = true := by decide +kernel
theorem tiles105AAC_ok : tiles105AAC.ok sector105 32768 32768 32768 x105.left.left.right y105.left.left.right = true := by decide +kernel
theorem y57LR_ok : y57.left.right.ok sub120Knots samples sector57.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
