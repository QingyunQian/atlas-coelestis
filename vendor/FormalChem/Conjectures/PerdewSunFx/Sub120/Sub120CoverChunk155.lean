import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x151LLLLRRLR_ok : x151.left.left.left.left.right.right.left.right.ok sub120Knots samples sector151.left 13312 1024 = true := by decide +kernel
theorem y135LLRR_ok : y135.left.left.right.right.ok sub120Knots samples sector135.right 49152 16384 = true := by decide +kernel
theorem y103LLLLRLL_ok : y103.left.left.left.left.right.left.left.ok sub120Knots samples sector103.right 8192 2048 = true := by decide +kernel
theorem x151LLRLRL_ok : x151.left.left.right.left.right.left.ok sub120Knots samples sector151.left 40960 4096 = true := by decide +kernel
theorem y135LLLRL_ok : y135.left.left.left.right.left.ok sub120Knots samples sector135.right 16384 8192 = true := by decide +kernel
theorem y103LLRLL_ok : y103.left.left.right.left.left.ok sub120Knots samples sector103.right 32768 8192 = true := by decide +kernel
theorem y103LLLRR_ok : y103.left.left.left.right.right.ok sub120Knots samples sector103.right 24576 8192 = true := by decide +kernel
theorem x103LLLRRLL_ok : x103.left.left.left.right.right.left.left.ok sub120Knots samples sector103.left 24576 2048 = true := by decide +kernel
theorem x151LLLRLL_ok : x151.left.left.left.right.left.left.ok sub120Knots samples sector151.left 16384 4096 = true := by decide +kernel
theorem x87LLRLR_ok : x87.left.left.right.left.right.ok sub120Knots samples sector87.left 40960 8192 = true := by decide +kernel
theorem y119LLLLL_ok : y119.left.left.left.left.left.ok sub120Knots samples sector119.right 0 8192 = true := by decide +kernel
theorem x87LRLRR_ok : x87.left.right.left.right.right.ok sub120Knots samples sector87.left 90112 8192 = true := by decide +kernel
theorem x151LLRRLL_ok : x151.left.left.right.right.left.left.ok sub120Knots samples sector151.left 49152 4096 = true := by decide +kernel
theorem sector119_ok : sector119.ok ends = true := by decide +kernel
theorem x39R_ok : x39.right.ok sub120Knots samples sector39.left 131072 131072 = true := by decide +kernel
theorem tiles151AAAACBB_ok : tiles151AAAACBB.ok sector151 12288 10240 2048 x151.left.left.left.left.right.right.left y151.left.left.left.left.right.left.right = true := by decide +kernel
theorem x151R_ok : x151.right.ok sub120Knots samples sector151.left 131072 131072 = true := by decide +kernel
theorem x151LRR_ok : x151.left.right.right.ok sub120Knots samples sector151.left 98304 32768 = true := by decide +kernel
theorem tiles119AAABBA_ok : tiles119AAABBA.ok sector119 16384 8192 4096 x119.left.left.left.right.left.left y119.left.left.left.left.right.left = true := by decide +kernel
theorem tiles151AAACB_ok : tiles151AAACB.ok sector151 24576 16384 8192 x151.left.left.left.right.right y151.left.left.left.right.left = true := by decide +kernel
theorem x87LLLRL_ok : x87.left.left.left.right.left.ok sub120Knots samples sector87.left 16384 8192 = true := by decide +kernel
theorem x135LLLLRL_ok : x135.left.left.left.left.right.left.ok sub120Knots samples sector135.left 8192 4096 = true := by decide +kernel
theorem tiles135AABBA_ok : tiles135AABBA.ok sector135 32768 16384 8192 x135.left.left.right.left.left y135.left.left.left.right.left = true := by decide +kernel
theorem tiles55ABA_ok : tiles55ABA.ok sector55 65536 0 32768 x55.left.right.left y55.left.left.left = true := by decide +kernel
theorem tiles23A_ok : tiles23A.ok sector23 0 0 131072 x23.left y23.left = true := by decide +kernel
theorem tiles135AABBD_ok : tiles135AABBD.ok sector135 40960 24576 8192 x135.left.left.right.left.right y135.left.left.left.right.right = true := by decide +kernel
theorem y151L_head : rootCheck sector151.right 0 131072 y151.left = true := by decide +kernel
theorem y151LLRR_head : rootCheck sector151.right 49152 16384 y151.left.left.right.right = true := by decide +kernel
theorem y151LLLLRL_head : rootCheck sector151.right 8192 4096 y151.left.left.left.left.right.left = true := by decide +kernel
theorem y135LLLL_head : rootCheck sector135.right 0 16384 y135.left.left.left.left = true := by decide +kernel
theorem y119LLRL_head : rootCheck sector119.right 32768 16384 y119.left.left.right.left = true := by decide +kernel
theorem x151LR_head : rootCheck sector151.left 65536 65536 x151.left.right = true := by decide +kernel
theorem x151LLRLR_head : rootCheck sector151.left 40960 8192 x151.left.left.right.left.right = true := by decide +kernel
theorem tiles119ABBAD_ok : tiles119ABBAD.ok sector119 73728 40960 8192 x119.left.right.left.left.right y119.left.left.right.left.right = true := by decide +kernel
theorem x135LRLL_head : rootCheck sector135.left 65536 16384 x135.left.right.left.left = true := by decide +kernel
theorem x135LLLLR_head : rootCheck sector135.left 8192 8192 x135.left.left.left.left.right = true := by decide +kernel
theorem tiles119AABBC_ok : tiles119AABBC.ok sector119 40960 16384 8192 x119.left.left.right.left.right y119.left.left.left.right.left = true := by decide +kernel
theorem tiles151ABBBB_ok : tiles151ABBBB.ok sector151 65536 57344 8192 x151.left.right.left.left.left y151.left.left.right.right.right = true := by decide +kernel
theorem x119LLRL_head : rootCheck sector119.left 32768 16384 x119.left.left.right.left = true := by decide +kernel
theorem y71LL_head : rootCheck sector71.right 0 65536 y71.left.left = true := by decide +kernel
theorem tiles151AAAACC_ok : tiles151AAAACC.ok sector151 12288 12288 4096 x151.left.left.left.left.right.right y151.left.left.left.left.right.right = true := by decide +kernel
theorem x103LLL_head : rootCheck sector103.left 0 32768 x103.left.left.left = true := by decide +kernel
theorem y55L_head : rootCheck sector55.right 0 131072 y55.left = true := by decide +kernel
theorem x87L_head : rootCheck sector87.left 0 131072 x87.left = true := by decide +kernel
theorem x87LRLR_head : rootCheck sector87.left 81920 16384 x87.left.right.left.right = true := by decide +kernel
theorem tiles151AACBA_ok : tiles151AACBA.ok sector151 49152 32768 8192 x151.left.left.right.right.left y151.left.left.right.left.left = true := by decide +kernel
theorem x55LRR_head : rootCheck sector55.left 98304 32768 x55.left.right.right = true := by decide +kernel
theorem tiles103AABDC_ok : tiles103AABDC.ok sector103 57344 16384 8192 x103.left.left.right.right.right y103.left.left.left.right.left = true := by decide +kernel
theorem tiles87AABC_ok : tiles87AABC.ok sector87 49152 0 16384 x87.left.left.right.right y87.left.left.left.left = true := by decide +kernel
theorem tiles87AC_ok : tiles87AC.ok sector87 65536 65536 65536 x87.left.right y87.left.right = true := by decide +kernel
theorem tiles87ABDB_ok : tiles87ABDB.ok sector87 98304 49152 16384 x87.left.right.right.left y87.left.left.right.right = true := by decide +kernel
theorem tiles87ABAA_ok : tiles87ABAA.ok sector87 65536 0 16384 x87.left.right.left.left y87.left.left.left.left = true := by decide +kernel
theorem tiles71AABB_ok : tiles71AABB.ok sector71 32768 16384 16384 x71.left.left.right.left y71.left.left.left.right = true := by decide +kernel
theorem tiles23C_ok : tiles23C.ok sector23 131072 131072 131072 x23.right y23.right = true := by decide +kernel
theorem tiles151AACAA_ok : tiles151AACAA.ok sector151 32768 32768 8192 x151.left.left.right.left.left y151.left.left.right.left.left = true := by decide +kernel
theorem tiles135AABC_ok : tiles135AABC.ok sector135 49152 0 16384 x135.left.left.right.right y135.left.left.left.left = true := by decide +kernel
theorem tiles119AABDA_ok : tiles119AABDA.ok sector119 49152 16384 8192 x119.left.left.right.right.left y119.left.left.left.right.left = true := by decide +kernel
theorem tiles103ABDB_ok : tiles103ABDB.ok sector103 98304 49152 16384 x103.left.right.right.left y103.left.left.right.right = true := by decide +kernel
theorem tiles103ABABA_ok : tiles103ABABA.ok sector103 65536 16384 8192 x103.left.right.left.left.left y103.left.left.left.right.left = true := by decide +kernel
theorem y71LR_ok : y71.left.right.ok sub120Knots samples sector71.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
