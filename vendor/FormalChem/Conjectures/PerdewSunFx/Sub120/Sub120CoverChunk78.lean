import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x135LLLLRRR_ok : x135.left.left.left.left.right.right.right.ok sub120Knots samples sector135.left 14336 2048 = true := by decide +kernel
theorem y151LLRLLR_ok : y151.left.left.right.left.left.right.ok sub120Knots samples sector151.right 36864 4096 = true := by decide +kernel
theorem x103LRRL_ok : x103.left.right.right.left.ok sub120Knots samples sector103.left 98304 16384 = true := by decide +kernel
theorem x103LLLRLRR_ok : x103.left.left.left.right.left.right.right.ok sub120Knots samples sector103.left 22528 2048 = true := by decide +kernel
theorem y151LLLLRR_ok : y151.left.left.left.left.right.right.ok sub120Knots samples sector151.right 12288 4096 = true := by decide +kernel
theorem y119LLRLL_ok : y119.left.left.right.left.left.ok sub120Knots samples sector119.right 32768 8192 = true := by decide +kernel
theorem x135LLRLL_ok : x135.left.left.right.left.left.ok sub120Knots samples sector135.left 32768 8192 = true := by decide +kernel
theorem x119LRLRL_ok : x119.left.right.left.right.left.ok sub120Knots samples sector119.left 81920 8192 = true := by decide +kernel
theorem x119LLRRL_ok : x119.left.left.right.right.left.ok sub120Knots samples sector119.left 49152 8192 = true := by decide +kernel
theorem x87LRRR_ok : x87.left.right.right.right.ok sub120Knots samples sector87.left 114688 16384 = true := by decide +kernel
theorem x103LLRRR_ok : x103.left.left.right.right.right.ok sub120Knots samples sector103.left 57344 8192 = true := by decide +kernel
theorem x87LRLRL_ok : x87.left.right.left.right.left.ok sub120Knots samples sector87.left 81920 8192 = true := by decide +kernel
theorem y135LLLLRR_ok : y135.left.left.left.left.right.right.ok sub120Knots samples sector135.right 12288 4096 = true := by decide +kernel
theorem sector39_ok : sector39.ok ends = true := by decide +kernel
theorem x71LRLL_ok : x71.left.right.left.left.ok sub120Knots samples sector71.left 65536 16384 = true := by decide +kernel
theorem x135LLLRLR_ok : x135.left.left.left.right.left.right.ok sub120Knots samples sector135.left 20480 4096 = true := by decide +kernel
theorem x55LRRL_ok : x55.left.right.right.left.ok sub120Knots samples sector55.left 98304 16384 = true := by decide +kernel
theorem y87LLLLL_ok : y87.left.left.left.left.left.ok sub120Knots samples sector87.right 0 8192 = true := by decide +kernel
theorem tiles135AAAA_ok : tiles135AAAA.ok sector135 0 0 16384 x135.left.left.left.left y135.left.left.left.left = true := by decide +kernel
theorem x71LLL_ok : x71.left.left.left.ok sub120Knots samples sector71.left 0 32768 = true := by decide +kernel
theorem tiles103ABDA_ok : tiles103ABDA.ok sector103 98304 32768 16384 x103.left.right.right.left y103.left.left.right.left = true := by decide +kernel
theorem y55LLR_ok : y55.left.left.right.ok sub120Knots samples sector55.right 32768 32768 = true := by decide +kernel
theorem tiles119AAABD_ok : tiles119AAABD.ok sector119 24576 8192 8192 x119.left.left.left.right.right y119.left.left.left.left.right = true := by decide +kernel
theorem tiles71ABA_ok : tiles71ABA.ok sector71 65536 0 32768 x71.left.right.left y71.left.left.left = true := by decide +kernel
theorem tiles103ABABB_ok : tiles103ABABB.ok sector103 65536 24576 8192 x103.left.right.left.left.left y103.left.left.left.right.right = true := by decide +kernel
theorem tiles87ABDC_ok : tiles87ABDC.ok sector87 114688 32768 16384 x87.left.right.right.right y87.left.left.right.left = true := by decide +kernel
theorem tiles151AC_ok : tiles151AC.ok sector151 65536 65536 65536 x151.left.right y151.left.right = true := by decide +kernel
theorem y151LLRLL_head : rootCheck sector151.right 32768 8192 y151.left.left.right.left.left = true := by decide +kernel
theorem y135L_head : rootCheck sector135.right 0 131072 y135.left = true := by decide +kernel
theorem tiles87AABD_ok : tiles87AABD.ok sector87 49152 16384 16384 x87.left.left.right.right y87.left.left.left.right = true := by decide +kernel
theorem y119LLLLRL_head : rootCheck sector119.right 8192 4096 y119.left.left.left.left.right.left = true := by decide +kernel
theorem x151LLR_head : rootCheck sector151.left 32768 32768 x151.left.left.right = true := by decide +kernel
theorem x151LLLLR_head : rootCheck sector151.left 8192 8192 x151.left.left.left.left.right = true := by decide +kernel
theorem y103LLRL_head : rootCheck sector103.right 32768 16384 y103.left.left.right.left = true := by decide +kernel
theorem x135L_head : rootCheck sector135.left 0 131072 x135.left = true := by decide +kernel
theorem x135LLLR_head : rootCheck sector135.left 16384 16384 x135.left.left.left.right = true := by decide +kernel
theorem tiles71B_ok : tiles71B.ok sector71 131072 0 131072 x71.right y71.left = true := by decide +kernel
theorem y87LL_head : rootCheck sector87.right 0 65536 y87.left.left = true := by decide +kernel
theorem x119LRLL_head : rootCheck sector119.left 65536 16384 x119.left.right.left.left = true := by decide +kernel
theorem tiles119AABDD_ok : tiles119AABDD.ok sector119 57344 24576 8192 x119.left.left.right.right.right y119.left.left.left.right.right = true := by decide +kernel
theorem x103LR_head : rootCheck sector103.left 65536 65536 x103.left.right = true := by decide +kernel
theorem x103LRLL_head : rootCheck sector103.left 65536 16384 x103.left.right.left.left = true := by decide +kernel
theorem x103LLLRL_head : rootCheck sector103.left 16384 8192 x103.left.left.left.right.left = true := by decide +kernel
theorem tiles119AAC_ok : tiles119AAC.ok sector119 32768 32768 32768 x119.left.left.right y119.left.left.right = true := by decide +kernel
theorem x87LLLRR_head : rootCheck sector87.left 24576 8192 x87.left.left.left.right.right = true := by decide +kernel
theorem x71LL_head : rootCheck sector71.left 0 65536 x71.left.left = true := by decide +kernel
theorem x55_head : rootCheck sector55.left 0 262144 x55 = true := by decide +kernel
theorem x55LRL_head : rootCheck sector55.left 65536 32768 x55.left.right.left = true := by decide +kernel
theorem x23_head : rootCheck sector23.left 0 262144 x23 = true := by decide +kernel
theorem tiles151ABBD_ok : tiles151ABBD.ok sector151 81920 49152 16384 x151.left.right.left.right y151.left.left.right.right = true := by decide +kernel
theorem tiles87ABADC_ok : tiles87ABADC.ok sector87 90112 16384 8192 x87.left.right.left.right.right y87.left.left.left.right.left = true := by decide +kernel
theorem tiles71AC_ok : tiles71AC.ok sector71 65536 65536 65536 x71.left.right y71.left.right = true := by decide +kernel
theorem tiles55ABB_ok : tiles55ABB.ok sector55 65536 32768 32768 x55.left.right.left y55.left.left.right = true := by decide +kernel
theorem tiles151ABBBC_ok : tiles151ABBBC.ok sector151 73728 49152 8192 x151.left.right.left.left.right y151.left.left.right.right.left = true := by decide +kernel
theorem tiles135ABBC_ok : tiles135ABBC.ok sector135 81920 32768 16384 x135.left.right.left.right y135.left.left.right.left = true := by decide +kernel
theorem tiles119ABC_ok : tiles119ABC.ok sector119 98304 0 32768 x119.left.right.right y119.left.left.left = true := by decide +kernel
theorem tiles119AAABC_ok : tiles119AAABC.ok sector119 24576 0 8192 x119.left.left.left.right.right y119.left.left.left.left.left = true := by decide +kernel
theorem tiles103ABBCB_ok : tiles103ABBCB.ok sector103 81920 40960 8192 x103.left.right.left.right.left y103.left.left.right.left.right = true := by decide +kernel
theorem tiles103AABC_ok : tiles103AABC.ok sector103 49152 0 16384 x103.left.left.right.right y103.left.left.left.left = true := by decide +kernel
theorem y103R_ok : y103.right.ok sub120Knots samples sector103.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
