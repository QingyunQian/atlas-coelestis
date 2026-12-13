import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x151LLLLRRR_ok : x151.left.left.left.left.right.right.right.ok sub120Knots samples sector151.left 14336 2048 = true := by decide +kernel
theorem y87LLLR_ok : y87.left.left.left.right.ok sub120Knots samples sector87.right 16384 16384 = true := by decide +kernel
theorem x151LRLLR_ok : x151.left.right.left.left.right.ok sub120Knots samples sector151.left 73728 8192 = true := by decide +kernel
theorem y151LLRRLR_ok : y151.left.left.right.right.left.right.ok sub120Knots samples sector151.right 53248 4096 = true := by decide +kernel
theorem y135LLRLL_ok : y135.left.left.right.left.left.ok sub120Knots samples sector135.right 32768 8192 = true := by decide +kernel
theorem x151LLRRR_ok : x151.left.left.right.right.right.ok sub120Knots samples sector151.left 57344 8192 = true := by decide +kernel
theorem x135LLRRL_ok : x135.left.left.right.right.left.ok sub120Knots samples sector135.left 49152 8192 = true := by decide +kernel
theorem y151LLRRLL_ok : y151.left.left.right.right.left.left.ok sub120Knots samples sector151.right 49152 4096 = true := by decide +kernel
theorem x119LRLLL_ok : x119.left.right.left.left.left.ok sub120Knots samples sector119.left 65536 8192 = true := by decide +kernel
theorem x119LRLRR_ok : x119.left.right.left.right.right.ok sub120Knots samples sector119.left 90112 8192 = true := by decide +kernel
theorem x55R_ok : x55.right.ok sub120Knots samples sector55.left 131072 131072 = true := by decide +kernel
theorem x87LLRLL_ok : x87.left.left.right.left.left.ok sub120Knots samples sector87.left 32768 8192 = true := by decide +kernel
theorem y87LLLLRR_ok : y87.left.left.left.left.right.right.ok sub120Knots samples sector87.right 12288 4096 = true := by decide +kernel
theorem sector71_ok : sector71.ok ends = true := by decide +kernel
theorem x71LRRL_ok : x71.left.right.right.left.ok sub120Knots samples sector71.left 98304 16384 = true := by decide +kernel
theorem x71LRRR_ok : x71.left.right.right.right.ok sub120Knots samples sector71.left 114688 16384 = true := by decide +kernel
theorem x55LRLR_ok : x55.left.right.left.right.ok sub120Knots samples sector55.left 81920 16384 = true := by decide +kernel
theorem x103LRRR_ok : x103.left.right.right.right.ok sub120Knots samples sector103.left 114688 16384 = true := by decide +kernel
theorem x39LRLL_ok : x39.left.right.left.left.ok sub120Knots samples sector39.left 65536 16384 = true := by decide +kernel
theorem tiles151AAAACBD_ok : tiles151AAAACBD.ok sector151 14336 10240 2048 x151.left.left.left.left.right.right.right y151.left.left.left.left.right.left.right = true := by decide +kernel
theorem y103LR_ok : y103.left.right.ok sub120Knots samples sector103.right 65536 65536 = true := by decide +kernel
theorem y7_ok : y7.ok sub120Knots samples sector7.right 0 262144 = true := by decide +kernel
theorem tiles151AAAACBA_ok : tiles151AAAACBA.ok sector151 12288 8192 2048 x151.left.left.left.left.right.right.left y151.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles87ABADD_ok : tiles87ABADD.ok sector87 90112 24576 8192 x87.left.right.left.right.right y87.left.left.left.right.right = true := by decide +kernel
theorem tiles119ABBAA_ok : tiles119ABBAA.ok sector119 65536 32768 8192 x119.left.right.left.left.left y119.left.left.right.left.left = true := by decide +kernel
theorem tiles151AAAACA_ok : tiles151AAAACA.ok sector151 8192 8192 4096 x151.left.left.left.left.right.left y151.left.left.left.left.right.left = true := by decide +kernel
theorem tiles135ABBD_ok : tiles135ABBD.ok sector135 81920 49152 16384 x135.left.right.left.right y135.left.left.right.right = true := by decide +kernel
theorem y151LLLL_head : rootCheck sector151.right 0 16384 y151.left.left.left.left = true := by decide +kernel
theorem y135LLL_head : rootCheck sector135.right 0 32768 y135.left.left.left = true := by decide +kernel
theorem y119LL_head : rootCheck sector119.right 0 65536 y119.left.left = true := by decide +kernel
theorem x151_head : rootCheck sector151.left 0 262144 x151 = true := by decide +kernel
theorem x151LLRRL_head : rootCheck sector151.left 49152 8192 x151.left.left.right.right.left = true := by decide +kernel
theorem x151LLLLRRL_head : rootCheck sector151.left 12288 2048 x151.left.left.left.left.right.right.left = true := by decide +kernel
theorem y103LLLR_head : rootCheck sector103.right 16384 16384 y103.left.left.left.right = true := by decide +kernel
theorem x135LL_head : rootCheck sector135.left 0 65536 x135.left.left = true := by decide +kernel
theorem x135LLLLRR_head : rootCheck sector135.left 12288 4096 x135.left.left.left.left.right.right = true := by decide +kernel
theorem y87_head : rootCheck sector87.right 0 262144 y87 = true := by decide +kernel
theorem y87LLL_head : rootCheck sector87.right 0 32768 y87.left.left.left = true := by decide +kernel
theorem x119LL_head : rootCheck sector119.left 0 65536 x119.left.left = true := by decide +kernel
theorem tiles119AAAA_ok : tiles119AAAA.ok sector119 0 0 16384 x119.left.left.left.left y119.left.left.left.left = true := by decide +kernel
theorem x103LRR_head : rootCheck sector103.left 98304 32768 x103.left.right.right = true := by decide +kernel
theorem x103LL_head : rootCheck sector103.left 0 65536 x103.left.left = true := by decide +kernel
theorem x103LLLRLR_head : rootCheck sector103.left 20480 4096 x103.left.left.left.right.left.right = true := by decide +kernel
theorem tiles103B_ok : tiles103B.ok sector103 131072 0 131072 x103.right y103.left = true := by decide +kernel
theorem tiles135AC_ok : tiles135AC.ok sector135 65536 65536 65536 x135.left.right y135.left.right = true := by decide +kernel
theorem x71LLR_head : rootCheck sector71.left 32768 32768 x71.left.left.right = true := by decide +kernel
theorem x55L_head : rootCheck sector55.left 0 131072 x55.left = true := by decide +kernel
theorem x55LL_head : rootCheck sector55.left 0 65536 x55.left.left = true := by decide +kernel
theorem x23L_head : rootCheck sector23.left 0 131072 x23.left = true := by decide +kernel
theorem tiles135ABD_ok : tiles135ABD.ok sector135 98304 32768 32768 x135.left.right.right y135.left.left.right = true := by decide +kernel
theorem tiles87ABADA_ok : tiles87ABADA.ok sector87 81920 16384 8192 x87.left.right.left.right.left y87.left.left.left.right.left = true := by decide +kernel
theorem tiles71ABD_ok : tiles71ABD.ok sector71 98304 32768 32768 x71.left.right.right y71.left.left.right = true := by decide +kernel
theorem tiles39C_ok : tiles39C.ok sector39 131072 131072 131072 x39.right y39.right = true := by decide +kernel
theorem tiles151ABBA_ok : tiles151ABBA.ok sector151 65536 32768 16384 x151.left.right.left.left y151.left.left.right.left = true := by decide +kernel
theorem tiles135ABA_ok : tiles135ABA.ok sector135 65536 0 32768 x135.left.right.left y135.left.left.left = true := by decide +kernel
theorem tiles119ABBB_ok : tiles119ABBB.ok sector119 65536 49152 16384 x119.left.right.left.left y119.left.left.right.right = true := by decide +kernel
theorem tiles119AAABBB_ok : tiles119AAABBB.ok sector119 16384 12288 4096 x119.left.left.left.right.left.left y119.left.left.left.left.right.right = true := by decide +kernel
theorem tiles103ABBB_ok : tiles103ABBB.ok sector103 65536 49152 16384 x103.left.right.left.left y103.left.left.right.right = true := by decide +kernel
theorem tiles103AAAC_ok : tiles103AAAC.ok sector103 16384 16384 16384 x103.left.left.left.right y103.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
