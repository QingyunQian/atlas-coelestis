import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x151LLLRR_ok : x151.left.left.left.right.right.ok sub120Knots samples sector151.left 24576 8192 = true := by decide +kernel
theorem x151LLRRLR_ok : x151.left.left.right.right.left.right.ok sub120Knots samples sector151.left 53248 4096 = true := by decide +kernel
theorem x151LRLLLR_ok : x151.left.right.left.left.left.right.ok sub120Knots samples sector151.left 69632 4096 = true := by decide +kernel
theorem y119LLLRR_ok : y119.left.left.left.right.right.ok sub120Knots samples sector119.right 24576 8192 = true := by decide +kernel
theorem y135LLLRR_ok : y135.left.left.left.right.right.ok sub120Knots samples sector135.right 24576 8192 = true := by decide +kernel
theorem x151LLLRLR_ok : x151.left.left.left.right.left.right.ok sub120Knots samples sector151.left 20480 4096 = true := by decide +kernel
theorem x135LLRLR_ok : x135.left.left.right.left.right.ok sub120Knots samples sector135.left 40960 8192 = true := by decide +kernel
theorem y135LLLLL_ok : y135.left.left.left.left.left.ok sub120Knots samples sector135.right 0 8192 = true := by decide +kernel
theorem x119LLRRR_ok : x119.left.left.right.right.right.ok sub120Knots samples sector119.left 57344 8192 = true := by decide +kernel
theorem y103LLLLRLR_ok : y103.left.left.left.left.right.left.right.ok sub120Knots samples sector103.right 10240 2048 = true := by decide +kernel
theorem x103LLRLL_ok : x103.left.left.right.left.left.ok sub120Knots samples sector103.left 32768 8192 = true := by decide +kernel
theorem x119R_ok : x119.right.ok sub120Knots samples sector119.left 131072 131072 = true := by decide +kernel
theorem x151LLLLRL_ok : x151.left.left.left.left.right.left.ok sub120Knots samples sector151.left 8192 4096 = true := by decide +kernel
theorem sector87_ok : sector87.ok ends = true := by decide +kernel
theorem sector103_ok : sector103.ok ends = true := by decide +kernel
theorem x135R_ok : x135.right.ok sub120Knots samples sector135.left 131072 131072 = true := by decide +kernel
theorem x55LRRR_ok : x55.left.right.right.right.ok sub120Knots samples sector55.left 114688 16384 = true := by decide +kernel
theorem x135LLLLRRL_ok : x135.left.left.left.left.right.right.left.ok sub120Knots samples sector135.left 12288 2048 = true := by decide +kernel
theorem tiles103AAABB_ok : tiles103AAABB.ok sector103 16384 8192 8192 x103.left.left.left.right.left y103.left.left.left.left.right = true := by decide +kernel
theorem x103LLLRLL_ok : x103.left.left.left.right.left.left.ok sub120Knots samples sector103.left 16384 4096 = true := by decide +kernel
theorem tiles151AAAB_ok : tiles151AAAB.ok sector151 16384 0 16384 x151.left.left.left.right y151.left.left.left.left = true := by decide +kernel
theorem tiles119ABBC_ok : tiles119ABBC.ok sector119 81920 32768 16384 x119.left.right.left.right y119.left.left.right.left = true := by decide +kernel
theorem x55LLL_ok : x55.left.left.left.ok sub120Knots samples sector55.left 0 32768 = true := by decide +kernel
theorem tiles119AABBA_ok : tiles119AABBA.ok sector119 32768 16384 8192 x119.left.left.right.left.left y119.left.left.left.right.left = true := by decide +kernel
theorem tiles151AAAAA_ok : tiles151AAAAA.ok sector151 0 0 8192 x151.left.left.left.left.left y151.left.left.left.left.left = true := by decide +kernel
theorem tiles55AA_ok : tiles55AA.ok sector55 0 0 65536 x55.left.left y55.left.left = true := by decide +kernel
theorem tiles55B_ok : tiles55B.ok sector55 131072 0 131072 x55.right y55.left = true := by decide +kernel
theorem y151LLLR_head : rootCheck sector151.right 16384 16384 y151.left.left.left.right = true := by decide +kernel
theorem y135LLR_head : rootCheck sector135.right 32768 32768 y135.left.left.right = true := by decide +kernel
theorem y119_head : rootCheck sector119.right 0 262144 y119 = true := by decide +kernel
theorem y119LLLR_head : rootCheck sector119.right 16384 16384 y119.left.left.left.right = true := by decide +kernel
theorem x151LRLL_head : rootCheck sector151.left 65536 16384 x151.left.right.left.left = true := by decide +kernel
theorem x151LLLR_head : rootCheck sector151.left 16384 16384 x151.left.left.left.right = true := by decide +kernel
theorem y103L_head : rootCheck sector103.right 0 131072 y103.left = true := by decide +kernel
theorem y103LLLLR_head : rootCheck sector103.right 8192 8192 y103.left.left.left.left.right = true := by decide +kernel
theorem x135LLRR_head : rootCheck sector135.left 49152 16384 x135.left.left.right.right = true := by decide +kernel
theorem tiles151AAACC_ok : tiles151AAACC.ok sector151 24576 24576 8192 x151.left.left.left.right.right y151.left.left.left.right.right = true := by decide +kernel
theorem x119_head : rootCheck sector119.left 0 262144 x119 = true := by decide +kernel
theorem x119LR_head : rootCheck sector119.left 65536 65536 x119.left.right = true := by decide +kernel
theorem x119LLLR_head : rootCheck sector119.left 16384 16384 x119.left.left.left.right = true := by decide +kernel
theorem tiles71AABC_ok : tiles71AABC.ok sector71 49152 0 16384 x71.left.left.right.right y71.left.left.left.left = true := by decide +kernel
theorem x103LLR_head : rootCheck sector103.left 32768 32768 x103.left.left.right = true := by decide +kernel
theorem tiles119ABBAC_ok : tiles119ABBAC.ok sector119 73728 32768 8192 x119.left.right.left.left.right y119.left.left.right.left.left = true := by decide +kernel
theorem x87LRR_head : rootCheck sector87.left 98304 32768 x87.left.right.right = true := by decide +kernel
theorem x87LLR_head : rootCheck sector87.left 32768 32768 x87.left.left.right = true := by decide +kernel
theorem x71L_head : rootCheck sector71.left 0 131072 x71.left = true := by decide +kernel
theorem tiles135B_ok : tiles135B.ok sector135 131072 0 131072 x135.right y135.left = true := by decide +kernel
theorem tiles151B_ok : tiles151B.ok sector151 131072 0 131072 x151.right y151.left = true := by decide +kernel
theorem x39LR_head : rootCheck sector39.left 65536 65536 x39.left.right = true := by decide +kernel
theorem tiles135AABD_ok : tiles135AABD.ok sector135 49152 16384 16384 x135.left.left.right.right y135.left.left.left.right = true := by decide +kernel
theorem tiles87AAC_ok : tiles87AAC.ok sector87 32768 32768 32768 x87.left.left.right y87.left.left.right = true := by decide +kernel
theorem tiles55C_ok : tiles55C.ok sector55 131072 131072 131072 x55.right y55.right = true := by decide +kernel
theorem tiles151ABD_ok : tiles151ABD.ok sector151 98304 32768 32768 x151.left.right.right y151.left.left.right = true := by decide +kernel
theorem tiles151AAAACBC_ok : tiles151AAAACBC.ok sector151 14336 8192 2048 x151.left.left.left.left.right.right.right y151.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles135AABBC_ok : tiles135AABBC.ok sector135 40960 16384 8192 x135.left.left.right.left.right y135.left.left.left.right.left = true := by decide +kernel
theorem tiles119AABC_ok : tiles119AABC.ok sector119 49152 0 16384 x119.left.left.right.right y119.left.left.left.left = true := by decide +kernel
theorem tiles103ABC_ok : tiles103ABC.ok sector103 98304 0 32768 x103.left.right.right y103.left.left.left = true := by decide +kernel
theorem tiles103ABAA_ok : tiles103ABAA.ok sector103 65536 0 16384 x103.left.right.left.left y103.left.left.left.left = true := by decide +kernel
theorem y55LR_ok : y55.left.right.ok sub120Knots samples sector55.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
