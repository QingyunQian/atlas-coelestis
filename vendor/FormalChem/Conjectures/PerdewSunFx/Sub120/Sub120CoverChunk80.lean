import Conjectures.PerdewSunFx.Sub120.Sub120CoverData9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y137LLLLRLL_ok : y137.left.left.left.left.right.left.left.ok sub120Knots samples sector137.right 8192 2048 = true := by decide +kernel
theorem x153LLLRR_ok : x153.left.left.left.right.right.ok sub120Knots samples sector153.left 24576 8192 = true := by decide +kernel
theorem x137LRLLL_ok : x137.left.right.left.left.left.ok sub120Knots samples sector137.left 65536 8192 = true := by decide +kernel
theorem y137LLLRR_ok : y137.left.left.left.right.right.ok sub120Knots samples sector137.right 24576 8192 = true := by decide +kernel
theorem y89LLLLRL_ok : y89.left.left.left.left.right.left.ok sub120Knots samples sector89.right 8192 4096 = true := by decide +kernel
theorem x137LLRRL_ok : x137.left.left.right.right.left.ok sub120Knots samples sector137.left 49152 8192 = true := by decide +kernel
theorem x121LRR_ok : x121.left.right.right.ok sub120Knots samples sector121.left 98304 32768 = true := by decide +kernel
theorem x121LLRLL_ok : x121.left.left.right.left.left.ok sub120Knots samples sector121.left 32768 8192 = true := by decide +kernel
theorem y137LR_ok : y137.left.right.ok sub120Knots samples sector137.right 65536 65536 = true := by decide +kernel
theorem x105LRLRR_ok : x105.left.right.left.right.right.ok sub120Knots samples sector105.left 90112 8192 = true := by decide +kernel
theorem x137LLLLL_ok : x137.left.left.left.left.left.ok sub120Knots samples sector137.left 0 8192 = true := by decide +kernel
theorem x153LLLLRL_ok : x153.left.left.left.left.right.left.ok sub120Knots samples sector153.left 8192 4096 = true := by decide +kernel
theorem y105LLLLRR_ok : y105.left.left.left.left.right.right.ok sub120Knots samples sector105.right 12288 4096 = true := by decide +kernel
theorem sector9_ok : sector9.ok ends = true := by decide +kernel
theorem sector57_ok : sector57.ok ends = true := by decide +kernel
theorem x137LRR_ok : x137.left.right.right.ok sub120Knots samples sector137.left 98304 32768 = true := by decide +kernel
theorem tiles153AAAACBB_ok : tiles153AAAACBB.ok sector153 12288 10240 2048 x153.left.left.left.left.right.right.left y153.left.left.left.left.right.left.right = true := by decide +kernel
theorem x153R_ok : x153.right.ok sub120Knots samples sector153.left 131072 131072 = true := by decide +kernel
theorem x153LLLLLR_ok : x153.left.left.left.left.left.right.ok sub120Knots samples sector153.left 4096 4096 = true := by decide +kernel
theorem x9R_ok : x9.right.ok sub120Knots samples sector9.left 131072 131072 = true := by decide +kernel
theorem y153R_ok : y153.right.ok sub120Knots samples sector153.right 131072 131072 = true := by decide +kernel
theorem x57LLL_ok : x57.left.left.left.ok sub120Knots samples sector57.left 0 32768 = true := by decide +kernel
theorem tiles153AAAAA_ok : tiles153AAAAA.ok sector153 0 0 8192 x153.left.left.left.left.left y153.left.left.left.left.left = true := by decide +kernel
theorem tiles57AA_ok : tiles57AA.ok sector57 0 0 65536 x57.left.left y57.left.left = true := by decide +kernel
theorem x25LL_ok : x25.left.left.ok sub120Knots samples sector25.left 0 65536 = true := by decide +kernel
theorem tiles137AAAACBA_ok : tiles137AAAACBA.ok sector137 12288 8192 2048 x137.left.left.left.left.right.right.left y137.left.left.left.left.right.left.left = true := by decide +kernel
theorem y153LLR_head : rootCheck sector153.right 32768 32768 y153.left.left.right = true := by decide +kernel
theorem y153LLLLRL_head : rootCheck sector153.right 8192 4096 y153.left.left.left.left.right.left = true := by decide +kernel
theorem y137LLLR_head : rootCheck sector137.right 16384 16384 y137.left.left.left.right = true := by decide +kernel
theorem y121L_head : rootCheck sector121.right 0 131072 y121.left = true := by decide +kernel
theorem y121LLLLR_head : rootCheck sector121.right 8192 8192 y121.left.left.left.left.right = true := by decide +kernel
theorem x153LLRR_head : rootCheck sector153.left 49152 16384 x153.left.left.right.right = true := by decide +kernel
theorem x153LLLLRRL_head : rootCheck sector153.left 12288 2048 x153.left.left.left.left.right.right.left = true := by decide +kernel
theorem y105LLR_head : rootCheck sector105.right 32768 32768 y105.left.left.right = true := by decide +kernel
theorem x137LRL_head : rootCheck sector137.left 65536 32768 x137.left.right.left = true := by decide +kernel
theorem x137LLLRL_head : rootCheck sector137.left 16384 8192 x137.left.left.left.right.left = true := by decide +kernel
theorem y89LR_ok : y89.left.right.ok sub120Knots samples sector89.right 65536 65536 = true := by decide +kernel
theorem y89LLLR_head : rootCheck sector89.right 16384 16384 y89.left.left.left.right = true := by decide +kernel
theorem x121LL_head : rootCheck sector121.left 0 65536 x121.left.left = true := by decide +kernel
theorem tiles73AABC_ok : tiles73AABC.ok sector73 49152 0 16384 x73.left.left.right.right y73.left.left.left.left = true := by decide +kernel
theorem x105LRLR_head : rootCheck sector105.left 81920 16384 x105.left.right.left.right = true := by decide +kernel
theorem x105LLLRR_head : rootCheck sector105.left 24576 8192 x105.left.left.left.right.right = true := by decide +kernel
theorem tiles89ABDC_ok : tiles89ABDC.ok sector89 114688 32768 16384 x89.left.right.right.right y89.left.left.right.left = true := by decide +kernel
theorem x89L_head : rootCheck sector89.left 0 131072 x89.left = true := by decide +kernel
theorem x89LLL_head : rootCheck sector89.left 0 32768 x89.left.left.left = true := by decide +kernel
theorem x73LL_head : rootCheck sector73.left 0 65536 x73.left.left = true := by decide +kernel
theorem x57LRR_head : rootCheck sector57.left 98304 32768 x57.left.right.right = true := by decide +kernel
theorem x41LR_head : rootCheck sector41.left 65536 65536 x41.left.right = true := by decide +kernel
theorem tiles89ABC_ok : tiles89ABC.ok sector89 98304 0 32768 x89.left.right.right y89.left.left.left = true := by decide +kernel
theorem x9_head : rootCheck sector9.left 0 262144 x9 = true := by decide +kernel
theorem tiles89ABDD_ok : tiles89ABDD.ok sector89 114688 49152 16384 x89.left.right.right.right y89.left.left.right.right = true := by decide +kernel
theorem tiles73C_ok : tiles73C.ok sector73 131072 131072 131072 x73.right y73.right = true := by decide +kernel
theorem tiles57ABD_ok : tiles57ABD.ok sector57 98304 32768 32768 x57.left.right.right y57.left.left.right = true := by decide +kernel
theorem tiles153ABC_ok : tiles153ABC.ok sector153 98304 0 32768 x153.left.right.right y153.left.left.left = true := by decide +kernel
theorem tiles153AAAACBC_ok : tiles153AAAACBC.ok sector153 14336 8192 2048 x153.left.left.left.left.right.right.right y153.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles137AABBC_ok : tiles137AABBC.ok sector137 40960 16384 8192 x137.left.left.right.left.right y137.left.left.left.right.left = true := by decide +kernel
theorem tiles121AABC_ok : tiles121AABC.ok sector121 49152 0 16384 x121.left.left.right.right y121.left.left.left.left = true := by decide +kernel
theorem tiles105ABBD_ok : tiles105ABBD.ok sector105 81920 49152 16384 x105.left.right.left.right y105.left.left.right.right = true := by decide +kernel
theorem y73R_ok : y73.right.ok sub120Knots samples sector73.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
