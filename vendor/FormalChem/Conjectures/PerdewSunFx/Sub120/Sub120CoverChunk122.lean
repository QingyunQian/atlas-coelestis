import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x137LLLRLL_ok : x137.left.left.left.right.left.left.ok sub120Knots samples sector137.left 16384 4096 = true := by decide +kernel
theorem x137LLLLRRRR_ok : x137.left.left.left.left.right.right.right.right.ok sub120Knots samples sector137.left 15360 1024 = true := by decide +kernel
theorem x105LRRL_ok : x105.left.right.right.left.ok sub120Knots samples sector105.left 98304 16384 = true := by decide +kernel
theorem y121LLRLL_ok : y121.left.left.right.left.left.ok sub120Knots samples sector121.right 32768 8192 = true := by decide +kernel
theorem x153LLRLL_ok : x153.left.left.right.left.left.ok sub120Knots samples sector153.left 32768 8192 = true := by decide +kernel
theorem x137LLRLL_ok : x137.left.left.right.left.left.ok sub120Knots samples sector137.left 32768 8192 = true := by decide +kernel
theorem x121LRLLR_ok : x121.left.right.left.left.right.ok sub120Knots samples sector121.left 73728 8192 = true := by decide +kernel
theorem x89LRLL_ok : x89.left.right.left.left.ok sub120Knots samples sector89.left 65536 16384 = true := by decide +kernel
theorem y57LLLL_ok : y57.left.left.left.left.ok sub120Knots samples sector57.right 0 16384 = true := by decide +kernel
theorem x105LRLRL_ok : x105.left.right.left.right.left.ok sub120Knots samples sector105.left 81920 8192 = true := by decide +kernel
theorem x89LLRLL_ok : x89.left.left.right.left.left.ok sub120Knots samples sector89.left 32768 8192 = true := by decide +kernel
theorem y121LLLLL_ok : y121.left.left.left.left.left.ok sub120Knots samples sector121.right 0 8192 = true := by decide +kernel
theorem y137LLLLRLRR_ok : y137.left.left.left.left.right.left.right.right.ok sub120Knots samples sector137.right 11264 1024 = true := by decide +kernel
theorem x73LRLL_ok : x73.left.right.left.left.ok sub120Knots samples sector73.left 65536 16384 = true := by decide +kernel
theorem sector105_ok : sector105.ok ends = true := by decide +kernel
theorem x137LLLLRRL_ok : x137.left.left.left.left.right.right.left.ok sub120Knots samples sector137.left 12288 2048 = true := by decide +kernel
theorem x57LRLR_ok : x57.left.right.left.right.ok sub120Knots samples sector57.left 81920 16384 = true := by decide +kernel
theorem tiles137AAAACBD_ok : tiles137AAAACBD.ok sector137 14336 10240 2048 x137.left.left.left.left.right.right.right y137.left.left.left.left.right.left.right = true := by decide +kernel
theorem x25LRL_ok : x25.left.right.left.ok sub120Knots samples sector25.left 65536 32768 = true := by decide +kernel
theorem x41LRRL_ok : x41.left.right.right.left.ok sub120Knots samples sector41.left 98304 16384 = true := by decide +kernel
theorem x89LLLL_ok : x89.left.left.left.left.ok sub120Knots samples sector89.left 0 16384 = true := by decide +kernel
theorem tiles89AABA_ok : tiles89AABA.ok sector89 32768 0 16384 x89.left.left.right.left y89.left.left.left.left = true := by decide +kernel
theorem tiles73ABC_ok : tiles73ABC.ok sector73 98304 0 32768 x73.left.right.right y73.left.left.left = true := by decide +kernel
theorem tiles121AABD_ok : tiles121AABD.ok sector121 49152 16384 16384 x121.left.left.right.right y121.left.left.left.right = true := by decide +kernel
theorem tiles153AACBB_ok : tiles153AACBB.ok sector153 49152 40960 8192 x153.left.left.right.right.left y153.left.left.right.left.right = true := by decide +kernel
theorem tiles153AC_ok : tiles153AC.ok sector153 65536 65536 65536 x153.left.right y153.left.right = true := by decide +kernel
theorem y153_head : rootCheck sector153.right 0 262144 y153 = true := by decide +kernel
theorem y153LLLR_head : rootCheck sector153.right 16384 16384 y153.left.left.left.right = true := by decide +kernel
theorem y137LLR_head : rootCheck sector137.right 32768 32768 y137.left.left.right = true := by decide +kernel
theorem tiles41ABA_ok : tiles41ABA.ok sector41 65536 0 32768 x41.left.right.left y41.left.left.left = true := by decide +kernel
theorem x153_head : rootCheck sector153.left 0 262144 x153 = true := by decide +kernel
theorem x153LLRLR_head : rootCheck sector153.left 40960 8192 x153.left.left.right.left.right = true := by decide +kernel
theorem tiles89ABDAC_ok : tiles89ABDAC.ok sector89 106496 32768 8192 x89.left.right.right.left.right y89.left.left.right.left.left = true := by decide +kernel
theorem y105LLL_head : rootCheck sector105.right 0 32768 y105.left.left.left = true := by decide +kernel
theorem x137LL_head : rootCheck sector137.left 0 65536 x137.left.left = true := by decide +kernel
theorem x137LLLLR_head : rootCheck sector137.left 8192 8192 x137.left.left.left.left.right = true := by decide +kernel
theorem tiles153AAAACC_ok : tiles153AAAACC.ok sector153 12288 12288 4096 x153.left.left.left.left.right.right y153.left.left.left.left.right.right = true := by decide +kernel
theorem y89LLLLR_head : rootCheck sector89.right 8192 8192 y89.left.left.left.left.right = true := by decide +kernel
theorem x121LLRR_head : rootCheck sector121.left 49152 16384 x121.left.left.right.right = true := by decide +kernel
theorem y73L_head : rootCheck sector73.right 0 131072 y73.left = true := by decide +kernel
theorem x105_head : rootCheck sector105.left 0 262144 x105 = true := by decide +kernel
theorem x105LLR_head : rootCheck sector105.left 32768 32768 x105.left.left.right = true := by decide +kernel
theorem y57L_head : rootCheck sector57.right 0 131072 y57.left = true := by decide +kernel
theorem x89LRR_head : rootCheck sector89.left 98304 32768 x89.left.right.right = true := by decide +kernel
theorem x89LLLRR_head : rootCheck sector89.left 24576 8192 x89.left.left.left.right.right = true := by decide +kernel
theorem tiles121AABBD_ok : tiles121AABBD.ok sector121 40960 24576 8192 x121.left.left.right.left.right y121.left.left.left.right.right = true := by decide +kernel
theorem x57LL_head : rootCheck sector57.left 0 65536 x57.left.left = true := by decide +kernel
theorem tiles121ABBAC_ok : tiles121ABBAC.ok sector121 73728 32768 8192 x121.left.right.left.left.right y121.left.left.right.left.left = true := by decide +kernel
theorem tiles137AAAAB_ok : tiles137AAAAB.ok sector137 8192 0 8192 x137.left.left.left.left.right y137.left.left.left.left.left = true := by decide +kernel
theorem tiles137AACA_ok : tiles137AACA.ok sector137 32768 32768 16384 x137.left.left.right.left y137.left.left.right.left = true := by decide +kernel
theorem tiles89ABDAD_ok : tiles89ABDAD.ok sector89 106496 40960 8192 x89.left.right.right.left.right y89.left.left.right.left.right = true := by decide +kernel
theorem tiles73ABD_ok : tiles73ABD.ok sector73 98304 32768 32768 x73.left.right.right y73.left.left.right = true := by decide +kernel
theorem tiles41C_ok : tiles41C.ok sector41 131072 131072 131072 x41.right y41.right = true := by decide +kernel
theorem tiles153ABBC_ok : tiles153ABBC.ok sector153 81920 32768 16384 x153.left.right.left.right y153.left.left.right.left = true := by decide +kernel
theorem tiles137ABC_ok : tiles137ABC.ok sector137 98304 0 32768 x137.left.right.right y137.left.left.left = true := by decide +kernel
theorem tiles137AAAACC_ok : tiles137AAAACC.ok sector137 12288 12288 4096 x137.left.left.left.left.right.right y137.left.left.left.left.right.right = true := by decide +kernel
theorem tiles121AABA_ok : tiles121AABA.ok sector121 32768 0 16384 x121.left.left.right.left y121.left.left.left.left = true := by decide +kernel
theorem tiles105ABBB_ok : tiles105ABBB.ok sector105 65536 49152 16384 x105.left.right.left.left y105.left.left.right.right = true := by decide +kernel
theorem y57R_ok : y57.right.ok sub120Knots samples sector57.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
