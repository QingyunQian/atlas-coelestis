import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y125LLRLR_ok : y125.left.left.right.left.right.ok sub120Knots samples sector125.right 40960 8192 = true := by decide +kernel
theorem x125LLRRR_ok : x125.left.left.right.right.right.ok sub120Knots samples sector125.left 57344 8192 = true := by decide +kernel
theorem x109LLLRR_ok : x109.left.left.left.right.right.ok sub120Knots samples sector109.left 24576 8192 = true := by decide +kernel
theorem x125LLLRLLL_ok : x125.left.left.left.right.left.left.left.ok sub120Knots samples sector125.left 16384 2048 = true := by decide +kernel
theorem y157LLRRR_ok : y157.left.left.right.right.right.ok sub120Knots samples sector157.right 57344 8192 = true := by decide +kernel
theorem x109LLLRLRR_ok : x109.left.left.left.right.left.right.right.ok sub120Knots samples sector109.left 22528 2048 = true := by decide +kernel
theorem x141LRLLR_ok : x141.left.right.left.left.right.ok sub120Knots samples sector141.left 73728 8192 = true := by decide +kernel
theorem x141LLRLL_ok : x141.left.left.right.left.left.ok sub120Knots samples sector141.left 32768 8192 = true := by decide +kernel
theorem x109LLRLR_ok : x109.left.left.right.left.right.ok sub120Knots samples sector109.left 40960 8192 = true := by decide +kernel
theorem x109LLRRL_ok : x109.left.left.right.right.left.ok sub120Knots samples sector109.left 49152 8192 = true := by decide +kernel
theorem x93LLRLR_ok : x93.left.left.right.left.right.ok sub120Knots samples sector93.left 40960 8192 = true := by decide +kernel
theorem x93LRLRR_ok : x93.left.right.left.right.right.ok sub120Knots samples sector93.left 90112 8192 = true := by decide +kernel
theorem x109R_ok : x109.right.ok sub120Knots samples sector109.left 131072 131072 = true := by decide +kernel
theorem x125R_ok : x125.right.ok sub120Knots samples sector125.left 131072 131072 = true := by decide +kernel
theorem sector125_ok : sector125.ok ends = true := by decide +kernel
theorem x61LRRL_ok : x61.left.right.right.left.ok sub120Knots samples sector61.left 98304 16384 = true := by decide +kernel
theorem x141LRR_ok : x141.left.right.right.ok sub120Knots samples sector141.left 98304 32768 = true := by decide +kernel
theorem x157LRR_ok : x157.left.right.right.ok sub120Knots samples sector157.left 98304 32768 = true := by decide +kernel
theorem x45LRRL_ok : x45.left.right.right.left.ok sub120Knots samples sector45.left 98304 16384 = true := by decide +kernel
theorem x109LRRR_ok : x109.left.right.right.right.ok sub120Knots samples sector109.left 114688 16384 = true := by decide +kernel
theorem tiles93AAAB_ok : tiles93AAAB.ok sector93 16384 0 16384 x93.left.left.left.right y93.left.left.left.left = true := by decide +kernel
theorem tiles61ABC_ok : tiles61ABC.ok sector61 98304 0 32768 x61.left.right.right y61.left.left.left = true := by decide +kernel
theorem tiles141AABBB_ok : tiles141AABBB.ok sector141 32768 24576 8192 x141.left.left.right.left.left y141.left.left.left.right.right = true := by decide +kernel
theorem tiles77ABA_ok : tiles77ABA.ok sector77 65536 0 32768 x77.left.right.left y77.left.left.left = true := by decide +kernel
theorem tiles61ABA_ok : tiles61ABA.ok sector61 65536 0 32768 x61.left.right.left y61.left.left.left = true := by decide +kernel
theorem tiles109ABBA_ok : tiles109ABBA.ok sector109 65536 32768 16384 x109.left.right.left.left y109.left.left.right.left = true := by decide +kernel
theorem tiles109AABA_ok : tiles109AABA.ok sector109 32768 0 16384 x109.left.left.right.left y109.left.left.left.left = true := by decide +kernel
theorem y157L_head : rootCheck sector157.right 0 131072 y157.left = true := by decide +kernel
theorem y157LLRL_head : rootCheck sector157.right 32768 16384 y157.left.left.right.left = true := by decide +kernel
theorem y157LLLLRL_head : rootCheck sector157.right 8192 4096 y157.left.left.left.left.right.left = true := by decide +kernel
theorem y141LLL_head : rootCheck sector141.right 0 32768 y141.left.left.left = true := by decide +kernel
theorem y125L_head : rootCheck sector125.right 0 131072 y125.left = true := by decide +kernel
theorem x157_head : rootCheck sector157.left 0 262144 x157 = true := by decide +kernel
theorem x157LLRLR_head : rootCheck sector157.left 40960 8192 x157.left.left.right.left.right = true := by decide +kernel
theorem x157LLLLL_head : rootCheck sector157.left 0 8192 x157.left.left.left.left.left = true := by decide +kernel
theorem y109LLLLRL_head : rootCheck sector109.right 8192 4096 y109.left.left.left.left.right.left = true := by decide +kernel
theorem x141LLLLRRR_head : rootCheck sector141.left 14336 2048 x141.left.left.left.left.right.right.right = true := by decide +kernel
theorem y93LLLLR_head : rootCheck sector93.right 8192 8192 y93.left.left.left.left.right = true := by decide +kernel
theorem x125LR_head : rootCheck sector125.left 65536 65536 x125.left.right = true := by decide +kernel
theorem x125LL_head : rootCheck sector125.left 0 65536 x125.left.left = true := by decide +kernel
theorem y77LL_head : rootCheck sector77.right 0 65536 y77.left.left = true := by decide +kernel
theorem x109LRLR_head : rootCheck sector109.left 81920 16384 x109.left.right.left.right = true := by decide +kernel
theorem x109LLLRLR_head : rootCheck sector109.left 20480 4096 x109.left.left.left.right.left.right = true := by decide +kernel
theorem x93LRRL_head : rootCheck sector93.left 98304 16384 x93.left.right.right.left = true := by decide +kernel
theorem x93LLRL_head : rootCheck sector93.left 32768 16384 x93.left.left.right.left = true := by decide +kernel
theorem tiles157AACAC_ok : tiles157AACAC.ok sector157 40960 40960 8192 x157.left.left.right.left.right y157.left.left.right.left.right = true := by decide +kernel
theorem x77LLRL_head : rootCheck sector77.left 32768 16384 x77.left.left.right.left = true := by decide +kernel
theorem x61_head : rootCheck sector61.left 0 262144 x61 = true := by decide +kernel
theorem x61LRL_head : rootCheck sector61.left 65536 32768 x61.left.right.left = true := by decide +kernel
theorem tiles157AAAAB_ok : tiles157AAAAB.ok sector157 8192 0 8192 x157.left.left.left.left.right y157.left.left.left.left.left = true := by decide +kernel
theorem tiles157B_ok : tiles157B.ok sector157 131072 0 131072 x157.right y157.left = true := by decide +kernel
theorem tiles141AAAACA_ok : tiles141AAAACA.ok sector141 8192 8192 4096 x141.left.left.left.left.right.left y141.left.left.left.left.right.left = true := by decide +kernel
theorem tiles93AABC_ok : tiles93AABC.ok sector93 49152 0 16384 x93.left.left.right.right y93.left.left.left.left = true := by decide +kernel
theorem tiles77AABB_ok : tiles77AABB.ok sector77 32768 16384 16384 x77.left.left.right.left y77.left.left.left.right = true := by decide +kernel
theorem tiles29AC_ok : tiles29AC.ok sector29 65536 65536 65536 x29.left.right y29.left.right = true := by decide +kernel
theorem tiles157AACCC_ok : tiles157AACCC.ok sector157 57344 57344 8192 x157.left.left.right.right.right y157.left.left.right.right.right = true := by decide +kernel
theorem tiles141ABBC_ok : tiles141ABBC.ok sector141 81920 32768 16384 x141.left.right.left.right y141.left.left.right.left = true := by decide +kernel
theorem tiles141AAAACC_ok : tiles141AAAACC.ok sector141 12288 12288 4096 x141.left.left.left.left.right.right y141.left.left.left.left.right.right = true := by decide +kernel
theorem tiles125AAABC_ok : tiles125AAABC.ok sector125 24576 0 8192 x125.left.left.left.right.right y125.left.left.left.left.left = true := by decide +kernel
theorem tiles109ABBCB_ok : tiles109ABBCB.ok sector109 81920 40960 8192 x109.left.right.left.right.left y109.left.left.right.left.right = true := by decide +kernel
theorem y61R_ok : y61.right.ok sub120Knots samples sector61.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
