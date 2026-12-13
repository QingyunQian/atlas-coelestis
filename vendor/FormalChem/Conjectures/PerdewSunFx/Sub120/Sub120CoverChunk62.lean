import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y151LLLLRLRL_ok : y151.left.left.left.left.right.left.right.left.ok sub120Knots samples sector151.right 10240 1024 = true := by decide +kernel
theorem x151LRLLLL_ok : x151.left.right.left.left.left.left.ok sub120Knots samples sector151.left 65536 4096 = true := by decide +kernel
theorem y135LLLLRLL_ok : y135.left.left.left.left.right.left.left.ok sub120Knots samples sector135.right 8192 2048 = true := by decide +kernel
theorem x135LRLR_ok : x135.left.right.left.right.ok sub120Knots samples sector135.left 81920 16384 = true := by decide +kernel
theorem y135LLRLR_ok : y135.left.left.right.left.right.ok sub120Knots samples sector135.right 40960 8192 = true := by decide +kernel
theorem y119LLLLRLR_ok : y119.left.left.left.left.right.left.right.ok sub120Knots samples sector119.right 10240 2048 = true := by decide +kernel
theorem y151LLLRLR_ok : y151.left.left.left.right.left.right.ok sub120Knots samples sector151.right 20480 4096 = true := by decide +kernel
theorem y39_ok : y39.ok sub120Knots samples sector39.right 0 262144 = true := by decide +kernel
theorem y103LLRLR_ok : y103.left.left.right.left.right.ok sub120Knots samples sector103.right 40960 8192 = true := by decide +kernel
theorem x55LLR_ok : x55.left.left.right.ok sub120Knots samples sector55.left 32768 32768 = true := by decide +kernel
theorem x103LRLRL_ok : x103.left.right.left.right.left.ok sub120Knots samples sector103.left 81920 8192 = true := by decide +kernel
theorem x71R_ok : x71.right.ok sub120Knots samples sector71.left 131072 131072 = true := by decide +kernel
theorem x103R_ok : x103.right.ok sub120Knots samples sector103.left 131072 131072 = true := by decide +kernel
theorem sector7_ok : sector7.ok ends = true := by decide +kernel
theorem y103LLLLRR_ok : y103.left.left.left.left.right.right.ok sub120Knots samples sector103.right 12288 4096 = true := by decide +kernel
theorem y23_ok : y23.ok sub120Knots samples sector23.right 0 262144 = true := by decide +kernel
theorem x103LLLRLRL_ok : x103.left.left.left.right.left.right.left.ok sub120Knots samples sector103.left 20480 2048 = true := by decide +kernel
theorem y71LLR_ok : y71.left.left.right.ok sub120Knots samples sector71.right 32768 32768 = true := by decide +kernel
theorem x39LRRL_ok : x39.left.right.right.left.ok sub120Knots samples sector39.left 98304 16384 = true := by decide +kernel
theorem tiles135AAAB_ok : tiles135AAAB.ok sector135 16384 0 16384 x135.left.left.left.right y135.left.left.left.left = true := by decide +kernel
theorem tiles87AABA_ok : tiles87AABA.ok sector87 32768 0 16384 x87.left.left.right.left y87.left.left.left.left = true := by decide +kernel
theorem tiles151ABBBA_ok : tiles151ABBBA.ok sector151 65536 49152 8192 x151.left.right.left.left.left y151.left.left.right.right.left = true := by decide +kernel
theorem tiles151AACBB_ok : tiles151AACBB.ok sector151 49152 40960 8192 x151.left.left.right.right.left y151.left.left.right.left.right = true := by decide +kernel
theorem tiles103ABBCA_ok : tiles103ABBCA.ok sector103 81920 32768 8192 x103.left.right.left.right.left y103.left.left.right.left.left = true := by decide +kernel
theorem tiles87ABAB_ok : tiles87ABAB.ok sector87 65536 16384 16384 x87.left.right.left.left y87.left.left.left.right = true := by decide +kernel
theorem tiles135ABBA_ok : tiles135ABBA.ok sector135 65536 32768 16384 x135.left.right.left.left y135.left.left.right.left = true := by decide +kernel
theorem tiles87ABC_ok : tiles87ABC.ok sector87 98304 0 32768 x87.left.right.right y87.left.left.left = true := by decide +kernel
theorem y151LLRL_head : rootCheck sector151.right 32768 16384 y151.left.left.right.left = true := by decide +kernel
theorem y135_head : rootCheck sector135.right 0 262144 y135 = true := by decide +kernel
theorem y135LLLLRL_head : rootCheck sector135.right 8192 4096 y135.left.left.left.left.right.left = true := by decide +kernel
theorem y119LLLLR_head : rootCheck sector119.right 8192 8192 y119.left.left.left.left.right = true := by decide +kernel
theorem x151LL_head : rootCheck sector151.left 0 65536 x151.left.left = true := by decide +kernel
theorem x151LLLL_head : rootCheck sector151.left 0 16384 x151.left.left.left.left = true := by decide +kernel
theorem y103LLR_head : rootCheck sector103.right 32768 32768 y103.left.left.right = true := by decide +kernel
theorem x135_head : rootCheck sector135.left 0 262144 x135 = true := by decide +kernel
theorem x135LLL_head : rootCheck sector135.left 0 32768 x135.left.left.left = true := by decide +kernel
theorem y87LR_ok : y87.left.right.ok sub120Knots samples sector87.right 65536 65536 = true := by decide +kernel
theorem y87L_head : rootCheck sector87.right 0 131072 y87.left = true := by decide +kernel
theorem x119LRLR_head : rootCheck sector119.left 81920 16384 x119.left.right.left.right = true := by decide +kernel
theorem x119LLLRLL_head : rootCheck sector119.left 16384 4096 x119.left.left.left.right.left.left = true := by decide +kernel
theorem x103L_head : rootCheck sector103.left 0 131072 x103.left = true := by decide +kernel
theorem x103LRLR_head : rootCheck sector103.left 81920 16384 x103.left.right.left.right = true := by decide +kernel
theorem x103LLLRRL_head : rootCheck sector103.left 24576 4096 x103.left.left.left.right.right.left = true := by decide +kernel
theorem tiles119B_ok : tiles119B.ok sector119 131072 0 131072 x119.right y119.left = true := by decide +kernel
theorem x87LLLR_head : rootCheck sector87.left 16384 16384 x87.left.left.left.right = true := by decide +kernel
theorem x71LRL_head : rootCheck sector71.left 65536 32768 x71.left.right.left = true := by decide +kernel
theorem tiles103ABBA_ok : tiles103ABBA.ok sector103 65536 32768 16384 x103.left.right.left.left y103.left.left.right.left = true := by decide +kernel
theorem x39L_head : rootCheck sector39.left 0 131072 x39.left = true := by decide +kernel
theorem x39LRL_head : rootCheck sector39.left 65536 32768 x39.left.right.left = true := by decide +kernel
theorem x7_head : rootCheck sector7.left 0 262144 x7 = true := by decide +kernel
theorem tiles87ABB_ok : tiles87ABB.ok sector87 65536 32768 32768 x87.left.right.left y87.left.left.right = true := by decide +kernel
theorem tiles71C_ok : tiles71C.ok sector71 131072 131072 131072 x71.right y71.right = true := by decide +kernel
theorem tiles55ABD_ok : tiles55ABD.ok sector55 98304 32768 32768 x55.left.right.right y55.left.left.right = true := by decide +kernel
theorem tiles151ABBC_ok : tiles151ABBC.ok sector151 81920 32768 16384 x151.left.right.left.right y151.left.left.right.left = true := by decide +kernel
theorem tiles135ABC_ok : tiles135ABC.ok sector135 98304 0 32768 x135.left.right.right y135.left.left.left = true := by decide +kernel
theorem tiles119C_ok : tiles119C.ok sector119 131072 131072 131072 x119.right y119.right = true := by decide +kernel
theorem tiles119AABA_ok : tiles119AABA.ok sector119 32768 0 16384 x119.left.left.right.left y119.left.left.left.left = true := by decide +kernel
theorem tiles103ABBCD_ok : tiles103ABBCD.ok sector103 90112 40960 8192 x103.left.right.left.right.right y103.left.left.right.left.right = true := by decide +kernel
theorem tiles103AABDB_ok : tiles103AABDB.ok sector103 49152 24576 8192 x103.left.left.right.right.left y103.left.left.left.right.right = true := by decide +kernel
theorem y119R_ok : y119.right.ok sub120Knots samples sector119.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
