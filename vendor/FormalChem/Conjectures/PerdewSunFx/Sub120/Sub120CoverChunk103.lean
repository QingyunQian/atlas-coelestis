import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y105LLLLRL_ok : y105.left.left.left.left.right.left.ok sub120Knots samples sector105.right 8192 4096 = true := by decide +kernel
theorem y137LLLLRLRL_ok : y137.left.left.left.left.right.left.right.left.ok sub120Knots samples sector137.right 10240 1024 = true := by decide +kernel
theorem y153LR_ok : y153.left.right.ok sub120Knots samples sector153.right 65536 65536 = true := by decide +kernel
theorem y153LLRLR_ok : y153.left.left.right.left.right.ok sub120Knots samples sector153.right 40960 8192 = true := by decide +kernel
theorem y121LLLLRLR_ok : y121.left.left.left.left.right.left.right.ok sub120Knots samples sector121.right 10240 2048 = true := by decide +kernel
theorem y105LLLRR_ok : y105.left.left.left.right.right.ok sub120Knots samples sector105.right 24576 8192 = true := by decide +kernel
theorem y153LLLLRLL_ok : y153.left.left.left.left.right.left.left.ok sub120Knots samples sector153.right 8192 2048 = true := by decide +kernel
theorem y41_ok : y41.ok sub120Knots samples sector41.right 0 262144 = true := by decide +kernel
theorem x153LLRLRR_ok : x153.left.left.right.left.right.right.ok sub120Knots samples sector153.left 45056 4096 = true := by decide +kernel
theorem x105LLRRR_ok : x105.left.left.right.right.right.ok sub120Knots samples sector105.left 57344 8192 = true := by decide +kernel
theorem x89LRRLR_ok : x89.left.right.right.left.right.ok sub120Knots samples sector89.left 106496 8192 = true := by decide +kernel
theorem x89LLRLR_ok : x89.left.left.right.left.right.ok sub120Knots samples sector89.left 40960 8192 = true := by decide +kernel
theorem x105R_ok : x105.right.ok sub120Knots samples sector105.left 131072 131072 = true := by decide +kernel
theorem x73LRLR_ok : x73.left.right.left.right.ok sub120Knots samples sector73.left 81920 16384 = true := by decide +kernel
theorem sector121_ok : sector121.ok ends = true := by decide +kernel
theorem x137LLLRLR_ok : x137.left.left.left.right.left.right.ok sub120Knots samples sector137.left 20480 4096 = true := by decide +kernel
theorem x57LRRL_ok : x57.left.right.right.left.ok sub120Knots samples sector57.left 98304 16384 = true := by decide +kernel
theorem x25R_ok : x25.right.ok sub120Knots samples sector25.left 131072 131072 = true := by decide +kernel
theorem x105LLLL_ok : x105.left.left.left.left.ok sub120Knots samples sector105.left 0 16384 = true := by decide +kernel
theorem x89LLLRL_ok : x89.left.left.left.right.left.ok sub120Knots samples sector89.left 16384 8192 = true := by decide +kernel
theorem y9_ok : y9.ok sub120Knots samples sector9.right 0 262144 = true := by decide +kernel
theorem tiles153AAAACBD_ok : tiles153AAAACBD.ok sector153 14336 10240 2048 x153.left.left.left.left.right.right.right y153.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles73ABA_ok : tiles73ABA.ok sector73 65536 0 32768 x73.left.right.left y73.left.left.left = true := by decide +kernel
theorem tiles137ABBD_ok : tiles137ABBD.ok sector137 81920 49152 16384 x137.left.right.left.right y137.left.left.right.right = true := by decide +kernel
theorem tiles121ABBAA_ok : tiles121ABBAA.ok sector121 65536 32768 8192 x121.left.right.left.left.left y121.left.left.right.left.left = true := by decide +kernel
theorem tiles153AAACC_ok : tiles153AAACC.ok sector153 24576 24576 8192 x153.left.left.left.right.right y153.left.left.left.right.right = true := by decide +kernel
theorem tiles137AABBB_ok : tiles137AABBB.ok sector137 32768 24576 8192 x137.left.left.right.left.left y137.left.left.left.right.right = true := by decide +kernel
theorem y153LLLLRLR_head : rootCheck sector153.right 10240 2048 y153.left.left.left.left.right.left.right = true := by decide +kernel
theorem y137LLLL_head : rootCheck sector137.right 0 16384 y137.left.left.left.left = true := by decide +kernel
theorem y121LL_head : rootCheck sector121.right 0 65536 y121.left.left = true := by decide +kernel
theorem y121LLLLRL_head : rootCheck sector121.right 8192 4096 y121.left.left.left.left.right.left = true := by decide +kernel
theorem x153LLRL_head : rootCheck sector153.left 32768 16384 x153.left.left.right.left = true := by decide +kernel
theorem x153LLLLL_head : rootCheck sector153.left 0 8192 x153.left.left.left.left.left = true := by decide +kernel
theorem y105LLRL_head : rootCheck sector105.right 32768 16384 y105.left.left.right.left = true := by decide +kernel
theorem x137LRLL_head : rootCheck sector137.left 65536 16384 x137.left.right.left.left = true := by decide +kernel
theorem x137LLLL_head : rootCheck sector137.left 0 16384 x137.left.left.left.left = true := by decide +kernel
theorem tiles73B_ok : tiles73B.ok sector73 131072 0 131072 x73.right y73.left = true := by decide +kernel
theorem y89LLLL_head : rootCheck sector89.right 0 16384 y89.left.left.left.left = true := by decide +kernel
theorem x121LLR_head : rootCheck sector121.left 32768 32768 x121.left.left.right = true := by decide +kernel
theorem y73_head : rootCheck sector73.right 0 262144 y73 = true := by decide +kernel
theorem tiles121AAC_ok : tiles121AAC.ok sector121 32768 32768 32768 x121.left.left.right y121.left.left.right = true := by decide +kernel
theorem x105LLLRL_head : rootCheck sector105.left 16384 8192 x105.left.left.left.right.left = true := by decide +kernel
theorem tiles137AAAAA_ok : tiles137AAAAA.ok sector137 0 0 8192 x137.left.left.left.left.left y137.left.left.left.left.left = true := by decide +kernel
theorem x89LR_head : rootCheck sector89.left 65536 65536 x89.left.right = true := by decide +kernel
theorem x89LLLR_head : rootCheck sector89.left 16384 16384 x89.left.left.left.right = true := by decide +kernel
theorem x73LLR_head : rootCheck sector73.left 32768 32768 x73.left.left.right = true := by decide +kernel
theorem x57LRL_head : rootCheck sector57.left 65536 32768 x57.left.right.left = true := by decide +kernel
theorem x41LRR_head : rootCheck sector41.left 98304 32768 x41.left.right.right = true := by decide +kernel
theorem tiles25AA_ok : tiles25AA.ok sector25 0 0 65536 x25.left.left y25.left.left = true := by decide +kernel
theorem tiles89AABC_ok : tiles89AABC.ok sector89 49152 0 16384 x89.left.left.right.right y89.left.left.left.left = true := by decide +kernel
theorem tiles89ABDB_ok : tiles89ABDB.ok sector89 98304 49152 16384 x89.left.right.right.left y89.left.left.right.right = true := by decide +kernel
theorem tiles73AC_ok : tiles73AC.ok sector73 65536 65536 65536 x73.left.right y73.left.right = true := by decide +kernel
theorem tiles57ABB_ok : tiles57ABB.ok sector57 65536 32768 32768 x57.left.right.left y57.left.left.right = true := by decide +kernel
theorem tiles153ABBD_ok : tiles153ABBD.ok sector153 81920 49152 16384 x153.left.right.left.right y153.left.left.right.right = true := by decide +kernel
theorem tiles137ABD_ok : tiles137ABD.ok sector137 98304 32768 32768 x137.left.right.right y137.left.left.right = true := by decide +kernel
theorem tiles137AABA_ok : tiles137AABA.ok sector137 32768 0 16384 x137.left.left.right.left y137.left.left.left.left = true := by decide +kernel
theorem tiles121AABBB_ok : tiles121AABBB.ok sector121 32768 24576 8192 x121.left.left.right.left.left y121.left.left.left.right.right = true := by decide +kernel
theorem tiles105ABBCB_ok : tiles105ABBCB.ok sector105 81920 40960 8192 x105.left.right.left.right.left y105.left.left.right.left.right = true := by decide +kernel
theorem y73LR_ok : y73.left.right.ok sub120Knots samples sector73.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
