import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y151LLLLL_ok : y151.left.left.left.left.left.ok sub120Knots samples sector151.right 0 8192 = true := by decide +kernel
theorem x151LLLLL_ok : x151.left.left.left.left.left.ok sub120Knots samples sector151.left 0 8192 = true := by decide +kernel
theorem y151LLLLRLRR_ok : y151.left.left.left.left.right.left.right.right.ok sub120Knots samples sector151.right 11264 1024 = true := by decide +kernel
theorem x119LLLRLLR_ok : x119.left.left.left.right.left.left.right.ok sub120Knots samples sector119.left 18432 2048 = true := by decide +kernel
theorem y87LLR_ok : y87.left.left.right.ok sub120Knots samples sector87.right 32768 32768 = true := by decide +kernel
theorem y119LLRR_ok : y119.left.left.right.right.ok sub120Knots samples sector119.right 49152 16384 = true := by decide +kernel
theorem x135LRLLR_ok : x135.left.right.left.left.right.ok sub120Knots samples sector135.left 73728 8192 = true := by decide +kernel
theorem x119LLRLR_ok : x119.left.left.right.left.right.ok sub120Knots samples sector119.left 40960 8192 = true := by decide +kernel
theorem x87LLLRRR_ok : x87.left.left.left.right.right.right.ok sub120Knots samples sector87.left 28672 4096 = true := by decide +kernel
theorem x119LRR_ok : x119.left.right.right.ok sub120Knots samples sector119.left 98304 32768 = true := by decide +kernel
theorem x103LRLLR_ok : x103.left.right.left.left.right.ok sub120Knots samples sector103.left 73728 8192 = true := by decide +kernel
theorem x135LRR_ok : x135.left.right.right.ok sub120Knots samples sector135.left 98304 32768 = true := by decide +kernel
theorem y119LLLLRR_ok : y119.left.left.left.left.right.right.ok sub120Knots samples sector119.right 12288 4096 = true := by decide +kernel
theorem sector55_ok : sector55.ok ends = true := by decide +kernel
theorem x71LRLR_ok : x71.left.right.left.right.ok sub120Knots samples sector71.left 81920 16384 = true := by decide +kernel
theorem x87LLLRRL_ok : x87.left.left.left.right.right.left.ok sub120Knots samples sector87.left 24576 4096 = true := by decide +kernel
theorem x103LLLRRLR_ok : x103.left.left.left.right.right.left.right.ok sub120Knots samples sector103.left 26624 2048 = true := by decide +kernel
theorem x39LRRR_ok : x39.left.right.right.right.ok sub120Knots samples sector39.left 114688 16384 = true := by decide +kernel
theorem tiles103AAABD_ok : tiles103AAABD.ok sector103 24576 8192 8192 x103.left.left.left.right.right y103.left.left.left.left.right = true := by decide +kernel
theorem x23LRL_ok : x23.left.right.left.ok sub120Knots samples sector23.left 65536 32768 = true := by decide +kernel
theorem tiles135AAAC_ok : tiles135AAAC.ok sector135 16384 16384 16384 x135.left.left.left.right y135.left.left.left.right = true := by decide +kernel
theorem tiles119AAABBC_ok : tiles119AAABBC.ok sector119 20480 8192 4096 x119.left.left.left.right.left.right y119.left.left.left.left.right.left = true := by decide +kernel
theorem tiles103ABBCC_ok : tiles103ABBCC.ok sector103 90112 32768 8192 x103.left.right.left.right.right y103.left.left.right.left.left = true := by decide +kernel
theorem tiles7_ok : tiles7.ok sector7 0 0 262144 x7 y7 = true := by decide +kernel
theorem tiles87ABADB_ok : tiles87ABADB.ok sector87 81920 24576 8192 x87.left.right.left.right.left y87.left.left.left.right.right = true := by decide +kernel
theorem tiles39B_ok : tiles39B.ok sector39 131072 0 131072 x39.right y39.left = true := by decide +kernel
theorem tiles103ABABD_ok : tiles103ABABD.ok sector103 73728 24576 8192 x103.left.right.left.left.right y103.left.left.left.right.right = true := by decide +kernel
theorem y151LLL_head : rootCheck sector151.right 0 32768 y151.left.left.left = true := by decide +kernel
theorem y135LL_head : rootCheck sector135.right 0 65536 y135.left.left = true := by decide +kernel
theorem tiles103AABDD_ok : tiles103AABDD.ok sector103 57344 24576 8192 x103.left.left.right.right.right y103.left.left.left.right.right = true := by decide +kernel
theorem x23LL_ok : x23.left.left.ok sub120Knots samples sector23.left 0 65536 = true := by decide +kernel
theorem x151LLRR_head : rootCheck sector151.left 49152 16384 x151.left.left.right.right = true := by decide +kernel
theorem x151LLLLRR_head : rootCheck sector151.left 12288 4096 x151.left.left.left.left.right.right = true := by decide +kernel
theorem y103LLL_head : rootCheck sector103.right 0 32768 y103.left.left.left = true := by decide +kernel
theorem x135LR_head : rootCheck sector135.left 65536 65536 x135.left.right = true := by decide +kernel
theorem x135LLLRL_head : rootCheck sector135.left 16384 8192 x135.left.left.left.right.left = true := by decide +kernel
theorem tiles23B_ok : tiles23B.ok sector23 131072 0 131072 x23.right y23.left = true := by decide +kernel
theorem y87LLLL_head : rootCheck sector87.right 0 16384 y87.left.left.left.left = true := by decide +kernel
theorem x119LLR_head : rootCheck sector119.left 32768 32768 x119.left.left.right = true := by decide +kernel
theorem y71_head : rootCheck sector71.right 0 262144 y71 = true := by decide +kernel
theorem tiles87B_ok : tiles87B.ok sector87 131072 0 131072 x87.right y87.left = true := by decide +kernel
theorem x103LLRR_head : rootCheck sector103.left 49152 16384 x103.left.left.right.right = true := by decide +kernel
theorem tiles119AABBD_ok : tiles119AABBD.ok sector119 40960 24576 8192 x119.left.left.right.left.right y119.left.left.left.right.right = true := by decide +kernel
theorem x87LRRL_head : rootCheck sector87.left 98304 16384 x87.left.right.right.left = true := by decide +kernel
theorem x87LLRL_head : rootCheck sector87.left 32768 16384 x87.left.left.right.left = true := by decide +kernel
theorem x71LR_head : rootCheck sector71.left 65536 65536 x71.left.right = true := by decide +kernel
theorem tiles135AACBD_ok : tiles135AACBD.ok sector135 57344 40960 8192 x135.left.left.right.right.right y135.left.left.right.left.right = true := by decide +kernel
theorem tiles103AAAA_ok : tiles103AAAA.ok sector103 0 0 16384 x103.left.left.left.left y103.left.left.left.left = true := by decide +kernel
theorem tiles151AAAAB_ok : tiles151AAAAB.ok sector151 8192 0 8192 x151.left.left.left.left.right y151.left.left.left.left.left = true := by decide +kernel
theorem tiles151C_ok : tiles151C.ok sector151 131072 131072 131072 x151.right y151.right = true := by decide +kernel
theorem tiles71ABB_ok : tiles71ABB.ok sector71 65536 32768 32768 x71.left.right.left y71.left.left.right = true := by decide +kernel
theorem tiles39AC_ok : tiles39AC.ok sector39 65536 65536 65536 x39.left.right y39.left.right = true := by decide +kernel
theorem tiles151ABA_ok : tiles151ABA.ok sector151 65536 0 32768 x151.left.right.left y151.left.left.left = true := by decide +kernel
theorem tiles135AACC_ok : tiles135AACC.ok sector135 49152 49152 16384 x135.left.left.right.right y135.left.left.right.right = true := by decide +kernel
theorem tiles119ABBAB_ok : tiles119ABBAB.ok sector119 65536 40960 8192 x119.left.right.left.left.left y119.left.left.right.left.right = true := by decide +kernel
theorem tiles119AAABA_ok : tiles119AAABA.ok sector119 16384 0 8192 x119.left.left.left.right.left y119.left.left.left.left.left = true := by decide +kernel
theorem tiles103ABAD_ok : tiles103ABAD.ok sector103 81920 16384 16384 x103.left.right.left.right y103.left.left.left.right = true := by decide +kernel
theorem tiles103AAABC_ok : tiles103AAABC.ok sector103 24576 0 8192 x103.left.left.left.right.right y103.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
