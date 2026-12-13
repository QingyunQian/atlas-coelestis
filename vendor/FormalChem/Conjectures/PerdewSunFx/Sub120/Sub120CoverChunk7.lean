import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y151LLRLR_ok : y151.left.left.right.left.right.ok sub120Knots samples sector151.right 40960 8192 = true := by decide +kernel
theorem y151LLLRLL_ok : y151.left.left.left.right.left.left.ok sub120Knots samples sector151.right 16384 4096 = true := by decide +kernel
theorem y119LLLLRLL_ok : y119.left.left.left.left.right.left.left.ok sub120Knots samples sector119.right 8192 2048 = true := by decide +kernel
theorem y151LLRLLL_ok : y151.left.left.right.left.left.left.ok sub120Knots samples sector151.right 32768 4096 = true := by decide +kernel
theorem y119LLRLR_ok : y119.left.left.right.left.right.ok sub120Knots samples sector119.right 40960 8192 = true := by decide +kernel
theorem y87LLLLRL_ok : y87.left.left.left.left.right.left.ok sub120Knots samples sector87.right 8192 4096 = true := by decide +kernel
theorem x135LLRRR_ok : x135.left.left.right.right.right.ok sub120Knots samples sector135.left 57344 8192 = true := by decide +kernel
theorem y103LLLRL_ok : y103.left.left.left.right.left.ok sub120Knots samples sector103.right 16384 8192 = true := by decide +kernel
theorem y71LLLR_ok : y71.left.left.left.right.ok sub120Knots samples sector71.right 16384 16384 = true := by decide +kernel
theorem y135LR_ok : y135.left.right.ok sub120Knots samples sector135.right 65536 65536 = true := by decide +kernel
theorem y55LLLL_ok : y55.left.left.left.left.ok sub120Knots samples sector55.right 0 16384 = true := by decide +kernel
theorem x87LRRLL_ok : x87.left.right.right.left.left.ok sub120Knots samples sector87.left 98304 8192 = true := by decide +kernel
theorem x151LRLR_ok : x151.left.right.left.right.ok sub120Knots samples sector151.left 81920 16384 = true := by decide +kernel
theorem sector135_ok : sector135.ok ends = true := by decide +kernel
theorem x119LLLL_ok : x119.left.left.left.left.ok sub120Knots samples sector119.left 0 16384 = true := by decide +kernel
theorem x103LLLRRR_ok : x103.left.left.left.right.right.right.ok sub120Knots samples sector103.left 28672 4096 = true := by decide +kernel
theorem x71LLRLL_ok : x71.left.left.right.left.left.ok sub120Knots samples sector71.left 32768 8192 = true := by decide +kernel
theorem y103LLLLL_ok : y103.left.left.left.left.left.ok sub120Knots samples sector103.right 0 8192 = true := by decide +kernel
theorem x39LL_ok : x39.left.left.ok sub120Knots samples sector39.left 0 65536 = true := by decide +kernel
theorem y151R_ok : y151.right.ok sub120Knots samples sector151.right 131072 131072 = true := by decide +kernel
theorem tiles87AAA_ok : tiles87AAA.ok sector87 0 0 32768 x87.left.left.left y87.left.left.left = true := by decide +kernel
theorem tiles151AAB_ok : tiles151AAB.ok sector151 32768 0 32768 x151.left.left.right y151.left.left.left = true := by decide +kernel
theorem tiles103AABA_ok : tiles103AABA.ok sector103 32768 0 16384 x103.left.left.right.left y103.left.left.left.left = true := by decide +kernel
theorem tiles135AACBA_ok : tiles135AACBA.ok sector135 49152 32768 8192 x135.left.left.right.right.left y135.left.left.right.left.left = true := by decide +kernel
theorem tiles103AABB_ok : tiles103AABB.ok sector103 32768 16384 16384 x103.left.left.right.left y103.left.left.left.right = true := by decide +kernel
theorem tiles103AABDA_ok : tiles103AABDA.ok sector103 49152 16384 8192 x103.left.left.right.right.left y103.left.left.left.right.left = true := by decide +kernel
theorem y151LL_head : rootCheck sector151.right 0 65536 y151.left.left = true := by decide +kernel
theorem y151LLRRL_head : rootCheck sector151.right 49152 8192 y151.left.left.right.right.left = true := by decide +kernel
theorem y151LLLLRLR_head : rootCheck sector151.right 10240 2048 y151.left.left.left.left.right.left.right = true := by decide +kernel
theorem y135LLLLR_head : rootCheck sector135.right 8192 8192 y135.left.left.left.left.right = true := by decide +kernel
theorem y119LLL_head : rootCheck sector119.right 0 32768 y119.left.left.left = true := by decide +kernel
theorem x151LRL_head : rootCheck sector151.left 65536 32768 x151.left.right.left = true := by decide +kernel
theorem x151LLL_head : rootCheck sector151.left 0 32768 x151.left.left.left = true := by decide +kernel
theorem y103_head : rootCheck sector103.right 0 262144 y103 = true := by decide +kernel
theorem y103LLLL_head : rootCheck sector103.right 0 16384 y103.left.left.left.left = true := by decide +kernel
theorem x135LLR_head : rootCheck sector135.left 32768 32768 x135.left.left.right = true := by decide +kernel
theorem tiles151AACBD_ok : tiles151AACBD.ok sector151 57344 40960 8192 x151.left.left.right.right.right y151.left.left.right.left.right = true := by decide +kernel
theorem tiles135AABBB_ok : tiles135AABBB.ok sector135 32768 24576 8192 x135.left.left.right.left.left y135.left.left.left.right.right = true := by decide +kernel
theorem x119LLL_head : rootCheck sector119.left 0 32768 x119.left.left.left = true := by decide +kernel
theorem y71LLL_head : rootCheck sector71.right 0 32768 y71.left.left.left = true := by decide +kernel
theorem tiles119AAAC_ok : tiles119AAAC.ok sector119 16384 16384 16384 x119.left.left.left.right y119.left.left.left.right = true := by decide +kernel
theorem x103LLLR_head : rootCheck sector103.left 16384 16384 x103.left.left.left.right = true := by decide +kernel
theorem y55LL_head : rootCheck sector55.right 0 65536 y55.left.left = true := by decide +kernel
theorem x87LR_head : rootCheck sector87.left 65536 65536 x87.left.right = true := by decide +kernel
theorem x87LL_head : rootCheck sector87.left 0 65536 x87.left.left = true := by decide +kernel
theorem x71_head : rootCheck sector71.left 0 262144 x71 = true := by decide +kernel
theorem x71LLRL_head : rootCheck sector71.left 32768 16384 x71.left.left.right.left = true := by decide +kernel
theorem tiles103ABDD_ok : tiles103ABDD.ok sector103 114688 49152 16384 x103.left.right.right.right y103.left.left.right.right = true := by decide +kernel
theorem tiles103AAABA_ok : tiles103AAABA.ok sector103 16384 0 8192 x103.left.left.left.right.left y103.left.left.left.left.left = true := by decide +kernel
theorem tiles103ABDC_ok : tiles103ABDC.ok sector103 114688 32768 16384 x103.left.right.right.right y103.left.left.right.left = true := by decide +kernel
theorem tiles71AAC_ok : tiles71AAC.ok sector71 32768 32768 32768 x71.left.left.right y71.left.left.right = true := by decide +kernel
theorem tiles39ABD_ok : tiles39ABD.ok sector39 98304 32768 32768 x39.left.right.right y39.left.left.right = true := by decide +kernel
theorem tiles151AACBC_ok : tiles151AACBC.ok sector151 57344 32768 8192 x151.left.left.right.right.right y151.left.left.right.left.left = true := by decide +kernel
theorem tiles135AACBB_ok : tiles135AACBB.ok sector135 49152 40960 8192 x135.left.left.right.right.left y135.left.left.right.left.right = true := by decide +kernel
theorem tiles119ABA_ok : tiles119ABA.ok sector119 65536 0 32768 x119.left.right.left y119.left.left.left = true := by decide +kernel
theorem tiles103C_ok : tiles103C.ok sector103 131072 131072 131072 x103.right y103.right = true := by decide +kernel
theorem tiles103ABAC_ok : tiles103ABAC.ok sector103 81920 0 16384 x103.left.right.left.right y103.left.left.left.left = true := by decide +kernel
theorem y87R_ok : y87.right.ok sub120Knots samples sector87.right 131072 131072 = true := by decide +kernel
theorem y55R_ok : y55.right.ok sub120Knots samples sector55.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
