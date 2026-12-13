import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y151LLRRR_ok : y151.left.left.right.right.right.ok sub120Knots samples sector151.right 57344 8192 = true := by decide +kernel
theorem y135LLLLRLR_ok : y135.left.left.left.left.right.left.right.ok sub120Knots samples sector135.right 10240 2048 = true := by decide +kernel
theorem x151LLRLL_ok : x151.left.left.right.left.left.ok sub120Knots samples sector151.left 32768 8192 = true := by decide +kernel
theorem y151LR_ok : y151.left.right.ok sub120Knots samples sector151.right 65536 65536 = true := by decide +kernel
theorem y151LLLLRLL_ok : y151.left.left.left.left.right.left.left.ok sub120Knots samples sector151.right 8192 2048 = true := by decide +kernel
theorem y119LLLRL_ok : y119.left.left.left.right.left.ok sub120Knots samples sector119.right 16384 8192 = true := by decide +kernel
theorem x135LLLRR_ok : x135.left.left.left.right.right.ok sub120Knots samples sector135.left 24576 8192 = true := by decide +kernel
theorem x119LRLLR_ok : x119.left.right.left.left.right.ok sub120Knots samples sector119.left 73728 8192 = true := by decide +kernel
theorem x119LLRLL_ok : x119.left.left.right.left.left.ok sub120Knots samples sector119.left 32768 8192 = true := by decide +kernel
theorem x87LLRR_ok : x87.left.left.right.right.ok sub120Knots samples sector87.left 49152 16384 = true := by decide +kernel
theorem x103LLRRL_ok : x103.left.left.right.right.left.ok sub120Knots samples sector103.left 49152 8192 = true := by decide +kernel
theorem x87LRLL_ok : x87.left.right.left.left.ok sub120Knots samples sector87.left 65536 16384 = true := by decide +kernel
theorem x87R_ok : x87.right.ok sub120Knots samples sector87.left 131072 131072 = true := by decide +kernel
theorem sector23_ok : sector23.ok ends = true := by decide +kernel
theorem x71LLRR_ok : x71.left.left.right.right.ok sub120Knots samples sector71.left 49152 16384 = true := by decide +kernel
theorem x135LLLLL_ok : x135.left.left.left.left.left.ok sub120Knots samples sector135.left 0 8192 = true := by decide +kernel
theorem x55LRLL_ok : x55.left.right.left.left.ok sub120Knots samples sector55.left 65536 16384 = true := by decide +kernel
theorem x23R_ok : x23.right.ok sub120Knots samples sector23.left 131072 131072 = true := by decide +kernel
theorem x39LRLR_ok : x39.left.right.left.right.ok sub120Knots samples sector39.left 81920 16384 = true := by decide +kernel
theorem tiles151AAACA_ok : tiles151AAACA.ok sector151 16384 16384 8192 x151.left.left.left.right.left y151.left.left.left.right.left = true := by decide +kernel
theorem tiles151AACAB_ok : tiles151AACAB.ok sector151 40960 32768 8192 x151.left.left.right.left.right y151.left.left.right.left.left = true := by decide +kernel
theorem tiles39ABC_ok : tiles39ABC.ok sector39 98304 0 32768 x39.left.right.right y39.left.left.left = true := by decide +kernel
theorem x7L_ok : x7.left.ok sub120Knots samples sector7.left 0 131072 = true := by decide +kernel
theorem tiles71ABC_ok : tiles71ABC.ok sector71 98304 0 32768 x71.left.right.right y71.left.left.left = true := by decide +kernel
theorem tiles71AABA_ok : tiles71AABA.ok sector71 32768 0 16384 x71.left.left.right.left y71.left.left.left.left = true := by decide +kernel
theorem x87LLLL_ok : x87.left.left.left.left.ok sub120Knots samples sector87.left 0 16384 = true := by decide +kernel
theorem tiles135ABBB_ok : tiles135ABBB.ok sector135 65536 49152 16384 x135.left.right.left.left y135.left.left.right.right = true := by decide +kernel
theorem y151LLLRL_head : rootCheck sector151.right 16384 8192 y151.left.left.left.right.left = true := by decide +kernel
theorem y135LLRL_head : rootCheck sector135.right 32768 16384 y135.left.left.right.left = true := by decide +kernel
theorem y119L_head : rootCheck sector119.right 0 131072 y119.left = true := by decide +kernel
theorem y119LLLL_head : rootCheck sector119.right 0 16384 y119.left.left.left.left = true := by decide +kernel
theorem x151LRLLL_head : rootCheck sector151.left 65536 8192 x151.left.right.left.left.left = true := by decide +kernel
theorem x151LLLRL_head : rootCheck sector151.left 16384 8192 x151.left.left.left.right.left = true := by decide +kernel
theorem y103LL_head : rootCheck sector103.right 0 65536 y103.left.left = true := by decide +kernel
theorem y103LLLLRL_head : rootCheck sector103.right 8192 4096 y103.left.left.left.left.right.left = true := by decide +kernel
theorem x135LLRL_head : rootCheck sector135.left 32768 16384 x135.left.left.right.left = true := by decide +kernel
theorem tiles119ABBD_ok : tiles119ABBD.ok sector119 81920 49152 16384 x119.left.right.left.right y119.left.left.right.right = true := by decide +kernel
theorem x119L_head : rootCheck sector119.left 0 131072 x119.left = true := by decide +kernel
theorem x119LRL_head : rootCheck sector119.left 65536 32768 x119.left.right.left = true := by decide +kernel
theorem x119LLLRL_head : rootCheck sector119.left 16384 8192 x119.left.left.left.right.left = true := by decide +kernel
theorem x103_head : rootCheck sector103.left 0 262144 x103 = true := by decide +kernel
theorem x103LRL_head : rootCheck sector103.left 65536 32768 x103.left.right.left = true := by decide +kernel
theorem x103LLLRR_head : rootCheck sector103.left 24576 8192 x103.left.left.left.right.right = true := by decide +kernel
theorem y55LLL_head : rootCheck sector55.right 0 32768 y55.left.left.left = true := by decide +kernel
theorem x87LLL_head : rootCheck sector87.left 0 32768 x87.left.left.left = true := by decide +kernel
theorem x71LRR_head : rootCheck sector71.left 98304 32768 x71.left.right.right = true := by decide +kernel
theorem tiles119AAABBD_ok : tiles119AAABBD.ok sector119 20480 12288 4096 x119.left.left.left.right.left.right y119.left.left.left.left.right.right = true := by decide +kernel
theorem x39_head : rootCheck sector39.left 0 262144 x39 = true := by decide +kernel
theorem x39LRR_head : rootCheck sector39.left 98304 32768 x39.left.right.right = true := by decide +kernel
theorem tiles119AC_ok : tiles119AC.ok sector119 65536 65536 65536 x119.left.right y119.left.right = true := by decide +kernel
theorem tiles87AABB_ok : tiles87AABB.ok sector87 32768 16384 16384 x87.left.left.right.left y87.left.left.left.right = true := by decide +kernel
theorem tiles55AC_ok : tiles55AC.ok sector55 65536 65536 65536 x55.left.right y55.left.right = true := by decide +kernel
theorem tiles151ABC_ok : tiles151ABC.ok sector151 98304 0 32768 x151.left.right.right y151.left.left.left = true := by decide +kernel
theorem tiles135C_ok : tiles135C.ok sector135 131072 131072 131072 x135.right y135.right = true := by decide +kernel
theorem tiles135AABA_ok : tiles135AABA.ok sector135 32768 0 16384 x135.left.left.right.left y135.left.left.left.left = true := by decide +kernel
theorem tiles119AABBB_ok : tiles119AABBB.ok sector119 32768 24576 8192 x119.left.left.right.left.left y119.left.left.left.right.right = true := by decide +kernel
theorem tiles103ABBD_ok : tiles103ABBD.ok sector103 81920 49152 16384 x103.left.right.left.right y103.left.left.right.right = true := by decide +kernel
theorem tiles103AAC_ok : tiles103AAC.ok sector103 32768 32768 32768 x103.left.left.right y103.left.left.right = true := by decide +kernel
theorem y135R_ok : y135.right.ok sub120Knots samples sector135.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
