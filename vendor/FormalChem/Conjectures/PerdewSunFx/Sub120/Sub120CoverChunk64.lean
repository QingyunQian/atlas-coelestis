import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y153LLLLRLRL_ok : y153.left.left.left.left.right.left.right.left.ok sub120Knots samples sector153.right 10240 1024 = true := by decide +kernel
theorem y153LLRRR_ok : y153.left.left.right.right.right.ok sub120Knots samples sector153.right 57344 8192 = true := by decide +kernel
theorem x153LLLLRRLL_ok : x153.left.left.left.left.right.right.left.left.ok sub120Knots samples sector153.left 12288 1024 = true := by decide +kernel
theorem y121LLRLR_ok : y121.left.left.right.left.right.ok sub120Knots samples sector121.right 40960 8192 = true := by decide +kernel
theorem x153LLRRL_ok : x153.left.left.right.right.left.ok sub120Knots samples sector153.left 49152 8192 = true := by decide +kernel
theorem x137LLRLR_ok : x137.left.left.right.left.right.ok sub120Knots samples sector137.left 40960 8192 = true := by decide +kernel
theorem x121LRLRL_ok : x121.left.right.left.right.left.ok sub120Knots samples sector121.left 81920 8192 = true := by decide +kernel
theorem x121LLLRR_ok : x121.left.left.left.right.right.ok sub120Knots samples sector121.left 24576 8192 = true := by decide +kernel
theorem y137LLLLL_ok : y137.left.left.left.left.left.ok sub120Knots samples sector137.right 0 8192 = true := by decide +kernel
theorem x105LRLLR_ok : x105.left.right.left.left.right.ok sub120Knots samples sector105.left 73728 8192 = true := by decide +kernel
theorem x73R_ok : x73.right.ok sub120Knots samples sector73.left 131072 131072 = true := by decide +kernel
theorem x57R_ok : x57.right.ok sub120Knots samples sector57.left 131072 131072 = true := by decide +kernel
theorem y121LLLLRR_ok : y121.left.left.left.left.right.right.ok sub120Knots samples sector121.right 12288 4096 = true := by decide +kernel
theorem x73LRRL_ok : x73.left.right.right.left.ok sub120Knots samples sector73.left 98304 16384 = true := by decide +kernel
theorem sector137_ok : sector137.ok ends = true := by decide +kernel
theorem x105LLLRRR_ok : x105.left.left.left.right.right.right.ok sub120Knots samples sector105.left 28672 4096 = true := by decide +kernel
theorem y121LR_ok : y121.left.right.ok sub120Knots samples sector121.right 65536 65536 = true := by decide +kernel
theorem x41LRRR_ok : x41.left.right.right.right.ok sub120Knots samples sector41.left 114688 16384 = true := by decide +kernel
theorem tiles153AAACA_ok : tiles153AAACA.ok sector153 16384 16384 8192 x153.left.left.left.right.left y153.left.left.left.right.left = true := by decide +kernel
theorem tiles105AAABB_ok : tiles105AAABB.ok sector105 16384 8192 8192 x105.left.left.left.right.left y105.left.left.left.left.right = true := by decide +kernel
theorem tiles137AACBD_ok : tiles137AACBD.ok sector137 57344 40960 8192 x137.left.left.right.right.right y137.left.left.right.left.right = true := by decide +kernel
theorem tiles105ABD_ok : tiles105ABD.ok sector105 98304 32768 32768 x105.left.right.right y105.left.left.right = true := by decide +kernel
theorem tiles153AACABA_ok : tiles153AACABA.ok sector153 40960 32768 4096 x153.left.left.right.left.right.left y153.left.left.right.left.left.left = true := by decide +kernel
theorem tiles9_ok : tiles9.ok sector9 0 0 262144 x9 y9 = true := by decide +kernel
theorem tiles105AABA_ok : tiles105AABA.ok sector105 32768 0 16384 x105.left.left.right.left y105.left.left.left.left = true := by decide +kernel
theorem tiles153ABBBB_ok : tiles153ABBBB.ok sector153 65536 57344 8192 x153.left.right.left.left.left y153.left.left.right.right.right = true := by decide +kernel
theorem y153LL_head : rootCheck sector153.right 0 65536 y153.left.left = true := by decide +kernel
theorem y153LLLLR_head : rootCheck sector153.right 8192 8192 y153.left.left.left.left.right = true := by decide +kernel
theorem y137LLL_head : rootCheck sector137.right 0 32768 y137.left.left.left = true := by decide +kernel
theorem y121_head : rootCheck sector121.right 0 262144 y121 = true := by decide +kernel
theorem y121LLLL_head : rootCheck sector121.right 0 16384 y121.left.left.left.left = true := by decide +kernel
theorem x153LLR_head : rootCheck sector153.left 32768 32768 x153.left.left.right = true := by decide +kernel
theorem x153LLLLRR_head : rootCheck sector153.left 12288 4096 x153.left.left.left.left.right.right = true := by decide +kernel
theorem y105LL_head : rootCheck sector105.right 0 65536 y105.left.left = true := by decide +kernel
theorem x137LR_head : rootCheck sector137.left 65536 65536 x137.left.right = true := by decide +kernel
theorem x137LLLR_head : rootCheck sector137.left 16384 16384 x137.left.left.left.right = true := by decide +kernel
theorem tiles105AABDA_ok : tiles105AABDA.ok sector105 49152 16384 8192 x105.left.left.right.right.left y105.left.left.left.right.left = true := by decide +kernel
theorem x121LRL_head : rootCheck sector121.left 65536 32768 x121.left.right.left = true := by decide +kernel
theorem x121LLLRL_head : rootCheck sector121.left 16384 8192 x121.left.left.left.right.left = true := by decide +kernel
theorem tiles137AACBC_ok : tiles137AACBC.ok sector137 57344 32768 8192 x137.left.left.right.right.right y137.left.left.right.left.left = true := by decide +kernel
theorem x105LRL_head : rootCheck sector105.left 65536 32768 x105.left.right.left = true := by decide +kernel
theorem x105LLLR_head : rootCheck sector105.left 16384 16384 x105.left.left.left.right = true := by decide +kernel
theorem tiles89B_ok : tiles89B.ok sector89 131072 0 131072 x89.right y89.left = true := by decide +kernel
theorem x89_head : rootCheck sector89.left 0 262144 x89 = true := by decide +kernel
theorem x89LLRL_head : rootCheck sector89.left 32768 16384 x89.left.left.right.left = true := by decide +kernel
theorem x73LRL_head : rootCheck sector73.left 65536 32768 x73.left.right.left = true := by decide +kernel
theorem x57LR_head : rootCheck sector57.left 65536 65536 x57.left.right = true := by decide +kernel
theorem x41L_head : rootCheck sector41.left 0 131072 x41.left = true := by decide +kernel
theorem x25LR_head : rootCheck sector25.left 65536 65536 x25.left.right = true := by decide +kernel
theorem tiles105AABDC_ok : tiles105AABDC.ok sector105 57344 16384 8192 x105.left.left.right.right.right y105.left.left.left.right.left = true := by decide +kernel
theorem tiles89ABAA_ok : tiles89ABAA.ok sector89 65536 0 16384 x89.left.right.left.left y89.left.left.left.left = true := by decide +kernel
theorem tiles73AABB_ok : tiles73AABB.ok sector73 32768 16384 16384 x73.left.left.right.left y73.left.left.left.right = true := by decide +kernel
theorem tiles25C_ok : tiles25C.ok sector25 131072 131072 131072 x25.right y25.right = true := by decide +kernel
theorem tiles153AACBC_ok : tiles153AACBC.ok sector153 57344 32768 8192 x153.left.left.right.right.right y153.left.left.right.left.left = true := by decide +kernel
theorem tiles137AACBB_ok : tiles137AACBB.ok sector137 49152 40960 8192 x137.left.left.right.right.left y137.left.left.right.left.right = true := by decide +kernel
theorem tiles121ABBB_ok : tiles121ABBB.ok sector121 65536 49152 16384 x121.left.right.left.left y121.left.left.right.right = true := by decide +kernel
theorem tiles105C_ok : tiles105C.ok sector105 131072 131072 131072 x105.right y105.right = true := by decide +kernel
theorem tiles105AAAC_ok : tiles105AAAC.ok sector105 16384 16384 16384 x105.left.left.left.right y105.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
