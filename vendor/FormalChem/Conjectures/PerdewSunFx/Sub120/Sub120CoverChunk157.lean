import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x153LLLLLL_ok : x153.left.left.left.left.left.left.ok sub120Knots samples sector153.left 0 4096 = true := by decide +kernel
theorem y153LLLLLL_ok : y153.left.left.left.left.left.left.ok sub120Knots samples sector153.right 0 4096 = true := by decide +kernel
theorem y137LLRLL_ok : y137.left.left.right.left.left.ok sub120Knots samples sector137.right 32768 8192 = true := by decide +kernel
theorem y137LLLRL_ok : y137.left.left.left.right.left.ok sub120Knots samples sector137.right 16384 8192 = true := by decide +kernel
theorem y73LLLL_ok : y73.left.left.left.left.ok sub120Knots samples sector73.right 0 16384 = true := by decide +kernel
theorem y105LLRLL_ok : y105.left.left.right.left.left.ok sub120Knots samples sector105.right 32768 8192 = true := by decide +kernel
theorem y153LLRLLR_ok : y153.left.left.right.left.left.right.ok sub120Knots samples sector153.right 36864 4096 = true := by decide +kernel
theorem y153LLRLLL_ok : y153.left.left.right.left.left.left.ok sub120Knots samples sector153.right 32768 4096 = true := by decide +kernel
theorem x105LLRLR_ok : x105.left.left.right.left.right.ok sub120Knots samples sector105.left 40960 8192 = true := by decide +kernel
theorem x121LRLRR_ok : x121.left.right.left.right.right.ok sub120Knots samples sector121.left 90112 8192 = true := by decide +kernel
theorem y57LLLR_ok : y57.left.left.left.right.ok sub120Knots samples sector57.right 16384 16384 = true := by decide +kernel
theorem x89LLLRRR_ok : x89.left.left.left.right.right.right.ok sub120Knots samples sector89.left 28672 4096 = true := by decide +kernel
theorem x121LLLRLLL_ok : x121.left.left.left.right.left.left.left.ok sub120Knots samples sector121.left 16384 2048 = true := by decide +kernel
theorem sector89_ok : sector89.ok ends = true := by decide +kernel
theorem sector41_ok : sector41.ok ends = true := by decide +kernel
theorem x73LRRR_ok : x73.left.right.right.right.ok sub120Knots samples sector73.left 114688 16384 = true := by decide +kernel
theorem y105LLLLL_ok : y105.left.left.left.left.left.ok sub120Knots samples sector105.right 0 8192 = true := by decide +kernel
theorem y73LLR_ok : y73.left.left.right.ok sub120Knots samples sector73.right 32768 32768 = true := by decide +kernel
theorem x105LRRR_ok : x105.left.right.right.right.ok sub120Knots samples sector105.left 114688 16384 = true := by decide +kernel
theorem tiles137AAAC_ok : tiles137AAAC.ok sector137 16384 16384 16384 x137.left.left.left.right y137.left.left.left.right = true := by decide +kernel
theorem tiles89ABAD_ok : tiles89ABAD.ok sector89 81920 16384 16384 x89.left.right.left.right y89.left.left.left.right = true := by decide +kernel
theorem x137LLLLRL_ok : x137.left.left.left.left.right.left.ok sub120Knots samples sector137.left 8192 4096 = true := by decide +kernel
theorem tiles137AABBD_ok : tiles137AABBD.ok sector137 40960 24576 8192 x137.left.left.right.left.right y137.left.left.left.right.right = true := by decide +kernel
theorem tiles121AABBA_ok : tiles121AABBA.ok sector121 32768 16384 8192 x121.left.left.right.left.left y121.left.left.left.right.left = true := by decide +kernel
theorem tiles121AAABD_ok : tiles121AAABD.ok sector121 24576 8192 8192 x121.left.left.left.right.right y121.left.left.left.left.right = true := by decide +kernel
theorem tiles89ABAB_ok : tiles89ABAB.ok sector89 65536 16384 16384 x89.left.right.left.left y89.left.left.left.right = true := by decide +kernel
theorem y153LLRL_head : rootCheck sector153.right 32768 16384 y153.left.left.right.left = true := by decide +kernel
theorem y137_head : rootCheck sector137.right 0 262144 y137 = true := by decide +kernel
theorem y137LLLLRL_head : rootCheck sector137.right 8192 4096 y137.left.left.left.left.right.left = true := by decide +kernel
theorem y121LLRL_head : rootCheck sector121.right 32768 16384 y121.left.left.right.left = true := by decide +kernel
theorem x153LR_head : rootCheck sector153.left 65536 65536 x153.left.right = true := by decide +kernel
theorem x153LLLR_head : rootCheck sector153.left 16384 16384 x153.left.left.left.right = true := by decide +kernel
theorem tiles153AACC_ok : tiles153AACC.ok sector153 49152 49152 16384 x153.left.left.right.right y153.left.left.right.right = true := by decide +kernel
theorem y105LLLL_head : rootCheck sector105.right 0 16384 y105.left.left.left.left = true := by decide +kernel
theorem x137LLRR_head : rootCheck sector137.left 49152 16384 x137.left.left.right.right = true := by decide +kernel
theorem x137LLLLRRR_head : rootCheck sector137.left 14336 2048 x137.left.left.left.left.right.right.right = true := by decide +kernel
theorem tiles121AAAA_ok : tiles121AAAA.ok sector121 0 0 16384 x121.left.left.left.left y121.left.left.left.left = true := by decide +kernel
theorem x121L_head : rootCheck sector121.left 0 131072 x121.left = true := by decide +kernel
theorem x121LLL_head : rootCheck sector121.left 0 32768 x121.left.left.left = true := by decide +kernel
theorem y73LLL_head : rootCheck sector73.right 0 32768 y73.left.left.left = true := by decide +kernel
theorem x105LR_head : rootCheck sector105.left 65536 65536 x105.left.right = true := by decide +kernel
theorem x105LLRL_head : rootCheck sector105.left 32768 16384 x105.left.left.right.left = true := by decide +kernel
theorem y57LLL_head : rootCheck sector57.right 0 32768 y57.left.left.left = true := by decide +kernel
theorem x89LRL_head : rootCheck sector89.left 65536 32768 x89.left.right.left = true := by decide +kernel
theorem tiles41AA_ok : tiles41AA.ok sector41 0 0 65536 x41.left.left y41.left.left = true := by decide +kernel
theorem x73L_head : rootCheck sector73.left 0 131072 x73.left = true := by decide +kernel
theorem tiles73AAA_ok : tiles73AAA.ok sector73 0 0 32768 x73.left.left.left y73.left.left.left = true := by decide +kernel
theorem tiles153B_ok : tiles153B.ok sector153 131072 0 131072 x153.right y153.left = true := by decide +kernel
theorem tiles153AACBA_ok : tiles153AACBA.ok sector153 49152 32768 8192 x153.left.left.right.right.left y153.left.left.right.left.left = true := by decide +kernel
theorem tiles137C_ok : tiles137C.ok sector137 131072 131072 131072 x137.right y137.right = true := by decide +kernel
theorem tiles89C_ok : tiles89C.ok sector89 131072 131072 131072 x89.right y89.right = true := by decide +kernel
theorem tiles89AAC_ok : tiles89AAC.ok sector89 32768 32768 32768 x89.left.left.right y89.left.left.right = true := by decide +kernel
theorem tiles57C_ok : tiles57C.ok sector57 131072 131072 131072 x57.right y57.right = true := by decide +kernel
theorem tiles25AC_ok : tiles25AC.ok sector25 65536 65536 65536 x25.left.right y25.left.right = true := by decide +kernel
theorem tiles153AACAC_ok : tiles153AACAC.ok sector153 40960 40960 8192 x153.left.left.right.left.right y153.left.left.right.left.right = true := by decide +kernel
theorem tiles137AABD_ok : tiles137AABD.ok sector137 49152 16384 16384 x137.left.left.right.right y137.left.left.left.right = true := by decide +kernel
theorem tiles121ABBAB_ok : tiles121ABBAB.ok sector121 65536 40960 8192 x121.left.right.left.left.left y121.left.left.right.left.right = true := by decide +kernel
theorem tiles105AC_ok : tiles105AC.ok sector105 65536 65536 65536 x105.left.right y105.left.right = true := by decide +kernel
theorem tiles105AAABC_ok : tiles105AAABC.ok sector105 24576 0 8192 x105.left.left.left.right.right y105.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
