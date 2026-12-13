import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y153LLLRL_ok : y153.left.left.left.right.left.ok sub120Knots samples sector153.right 16384 8192 = true := by decide +kernel
theorem x105LLLRLR_ok : x105.left.left.left.right.left.right.ok sub120Knots samples sector105.left 20480 4096 = true := by decide +kernel
theorem y105LLLRL_ok : y105.left.left.left.right.left.ok sub120Knots samples sector105.right 16384 8192 = true := by decide +kernel
theorem y153LLRRL_ok : y153.left.left.right.right.left.ok sub120Knots samples sector153.right 49152 8192 = true := by decide +kernel
theorem y121LLLRR_ok : y121.left.left.left.right.right.ok sub120Knots samples sector121.right 24576 8192 = true := by decide +kernel
theorem x89LLRR_ok : x89.left.left.right.right.ok sub120Knots samples sector89.left 49152 16384 = true := by decide +kernel
theorem y121LLLLRLL_ok : y121.left.left.left.left.right.left.left.ok sub120Knots samples sector121.right 8192 2048 = true := by decide +kernel
theorem x121LLRRL_ok : x121.left.left.right.right.left.ok sub120Knots samples sector121.left 49152 8192 = true := by decide +kernel
theorem y89LLLRR_ok : y89.left.left.left.right.right.ok sub120Knots samples sector89.right 24576 8192 = true := by decide +kernel
theorem x105LLRRL_ok : x105.left.left.right.right.left.ok sub120Knots samples sector105.left 49152 8192 = true := by decide +kernel
theorem x89LRRLL_ok : x89.left.right.right.left.left.ok sub120Knots samples sector89.left 98304 8192 = true := by decide +kernel
theorem y89LLLRL_ok : y89.left.left.left.right.left.ok sub120Knots samples sector89.right 16384 8192 = true := by decide +kernel
theorem x137LLRRRL_ok : x137.left.left.right.right.right.left.ok sub120Knots samples sector137.left 57344 4096 = true := by decide +kernel
theorem sector73_ok : sector73.ok ends = true := by decide +kernel
theorem sector25_ok : sector25.ok ends = true := by decide +kernel
theorem x57LRRR_ok : x57.left.right.right.right.ok sub120Knots samples sector57.left 114688 16384 = true := by decide +kernel
theorem y105LLRR_ok : y105.left.left.right.right.ok sub120Knots samples sector105.right 49152 16384 = true := by decide +kernel
theorem x57LLRL_ok : x57.left.left.right.left.ok sub120Knots samples sector57.left 32768 16384 = true := by decide +kernel
theorem tiles121AAABBA_ok : tiles121AAABBA.ok sector121 16384 8192 4096 x121.left.left.left.right.left.left y121.left.left.left.left.right.left = true := by decide +kernel
theorem tiles153AAACB_ok : tiles153AAACB.ok sector153 24576 16384 8192 x153.left.left.left.right.right y153.left.left.left.right.left = true := by decide +kernel
theorem x9L_ok : x9.left.ok sub120Knots samples sector9.left 0 131072 = true := by decide +kernel
theorem tiles137ABBB_ok : tiles137ABBB.ok sector137 65536 49152 16384 x137.left.right.left.left y137.left.left.right.right = true := by decide +kernel
theorem tiles73AABA_ok : tiles73AABA.ok sector73 32768 0 16384 x73.left.left.right.left y73.left.left.left.left = true := by decide +kernel
theorem tiles105ABA_ok : tiles105ABA.ok sector105 65536 0 32768 x105.left.right.left y105.left.left.left = true := by decide +kernel
theorem tiles105AABB_ok : tiles105AABB.ok sector105 32768 16384 16384 x105.left.left.right.left y105.left.left.left.right = true := by decide +kernel
theorem tiles121AAABBC_ok : tiles121AAABBC.ok sector121 20480 8192 4096 x121.left.left.left.right.left.right y121.left.left.left.left.right.left = true := by decide +kernel
theorem y153L_head : rootCheck sector153.right 0 131072 y153.left = true := by decide +kernel
theorem y153LLLL_head : rootCheck sector153.right 0 16384 y153.left.left.left.left = true := by decide +kernel
theorem y137LLRL_head : rootCheck sector137.right 32768 16384 y137.left.left.right.left = true := by decide +kernel
theorem tiles121ABBAD_ok : tiles121ABBAD.ok sector121 73728 40960 8192 x121.left.right.left.left.right y121.left.left.right.left.right = true := by decide +kernel
theorem x153LRL_head : rootCheck sector153.left 65536 32768 x153.left.right.left = true := by decide +kernel
theorem x153LLLRL_head : rootCheck sector153.left 16384 8192 x153.left.left.left.right.left = true := by decide +kernel
theorem tiles121AAAC_ok : tiles121AAAC.ok sector121 16384 16384 16384 x121.left.left.left.right y121.left.left.left.right = true := by decide +kernel
theorem y105LLLLR_head : rootCheck sector105.right 8192 8192 y105.left.left.left.left.right = true := by decide +kernel
theorem x137LLRRR_head : rootCheck sector137.left 57344 8192 x137.left.left.right.right.right = true := by decide +kernel
theorem tiles153ABBBD_ok : tiles153ABBBD.ok sector153 73728 57344 8192 x153.left.right.left.left.right y153.left.left.right.right.right = true := by decide +kernel
theorem y89_head : rootCheck sector89.right 0 262144 y89 = true := by decide +kernel
theorem y89LL_head : rootCheck sector89.right 0 65536 y89.left.left = true := by decide +kernel
theorem x121LRLR_head : rootCheck sector121.left 81920 16384 x121.left.right.left.right = true := by decide +kernel
theorem x121LLLRLL_head : rootCheck sector121.left 16384 4096 x121.left.left.left.right.left.left = true := by decide +kernel
theorem x105LRLL_head : rootCheck sector105.left 65536 16384 x105.left.right.left.left = true := by decide +kernel
theorem tiles89ABDAA_ok : tiles89ABDAA.ok sector89 98304 32768 8192 x89.left.right.right.left.left y89.left.left.right.left.left = true := by decide +kernel
theorem tiles105B_ok : tiles105B.ok sector105 131072 0 131072 x105.right y105.left = true := by decide +kernel
theorem x89LRLR_head : rootCheck sector89.left 81920 16384 x89.left.right.left.right = true := by decide +kernel
theorem tiles153AACBD_ok : tiles153AACBD.ok sector153 57344 40960 8192 x153.left.left.right.right.right y153.left.left.right.left.right = true := by decide +kernel
theorem x73LR_head : rootCheck sector73.left 65536 65536 x73.left.right = true := by decide +kernel
theorem x57_head : rootCheck sector57.left 0 262144 x57 = true := by decide +kernel
theorem tiles153AAAAB_ok : tiles153AAAAB.ok sector153 8192 0 8192 x153.left.left.left.left.right y153.left.left.left.left.left = true := by decide +kernel
theorem tiles153C_ok : tiles153C.ok sector153 131072 131072 131072 x153.right y153.right = true := by decide +kernel
theorem tiles153AACABC_ok : tiles153AACABC.ok sector153 45056 32768 4096 x153.left.left.right.left.right.right y153.left.left.right.left.left.left = true := by decide +kernel
theorem tiles89AC_ok : tiles89AC.ok sector89 65536 65536 65536 x89.left.right y89.left.right = true := by decide +kernel
theorem tiles89AABB_ok : tiles89AABB.ok sector89 32768 16384 16384 x89.left.left.right.left y89.left.left.left.right = true := by decide +kernel
theorem tiles57AC_ok : tiles57AC.ok sector57 65536 65536 65536 x57.left.right y57.left.right = true := by decide +kernel
theorem tiles153ABD_ok : tiles153ABD.ok sector153 98304 32768 32768 x153.left.right.right y153.left.left.right = true := by decide +kernel
theorem tiles153AACABB_ok : tiles153AACABB.ok sector153 40960 36864 4096 x153.left.left.right.left.right.left y153.left.left.right.left.left.right = true := by decide +kernel
theorem tiles137AABC_ok : tiles137AABC.ok sector137 49152 0 16384 x137.left.left.right.right y137.left.left.left.left = true := by decide +kernel
theorem tiles121ABA_ok : tiles121ABA.ok sector121 65536 0 32768 x121.left.right.left y121.left.left.left = true := by decide +kernel
theorem tiles105ABC_ok : tiles105ABC.ok sector105 98304 0 32768 x105.left.right.right y105.left.left.left = true := by decide +kernel
theorem y89R_ok : y89.right.ok sub120Knots samples sector89.right 131072 131072 = true := by decide +kernel
theorem y121R_ok : y121.right.ok sub120Knots samples sector121.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
