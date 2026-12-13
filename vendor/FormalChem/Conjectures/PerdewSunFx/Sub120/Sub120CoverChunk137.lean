import Conjectures.PerdewSunFx.Sub120.Sub120CoverData7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y151LLLRR_ok : y151.left.left.left.right.right.ok sub120Knots samples sector151.right 24576 8192 = true := by decide +kernel
theorem x151LLRLRR_ok : x151.left.left.right.left.right.right.ok sub120Knots samples sector151.left 45056 4096 = true := by decide +kernel
theorem x135LLLRLL_ok : x135.left.left.left.right.left.left.ok sub120Knots samples sector135.left 16384 4096 = true := by decide +kernel
theorem x119LLLRLR_ok : x119.left.left.left.right.left.right.ok sub120Knots samples sector119.left 20480 4096 = true := by decide +kernel
theorem x151LLLLRRLL_ok : x151.left.left.left.left.right.right.left.left.ok sub120Knots samples sector151.left 12288 1024 = true := by decide +kernel
theorem y71LLLL_ok : y71.left.left.left.left.ok sub120Knots samples sector71.right 0 16384 = true := by decide +kernel
theorem x135LRLLL_ok : x135.left.right.left.left.left.ok sub120Knots samples sector135.left 65536 8192 = true := by decide +kernel
theorem x119LLLRR_ok : x119.left.left.left.right.right.ok sub120Knots samples sector119.left 24576 8192 = true := by decide +kernel
theorem x103LLRLR_ok : x103.left.left.right.left.right.ok sub120Knots samples sector103.left 40960 8192 = true := by decide +kernel
theorem x103LRLRR_ok : x103.left.right.left.right.right.ok sub120Knots samples sector103.left 90112 8192 = true := by decide +kernel
theorem x103LRLLL_ok : x103.left.right.left.left.left.ok sub120Knots samples sector103.left 65536 8192 = true := by decide +kernel
theorem x87LRRLR_ok : x87.left.right.right.left.right.ok sub120Knots samples sector87.left 106496 8192 = true := by decide +kernel
theorem y55LLLR_ok : y55.left.left.left.right.ok sub120Knots samples sector55.right 16384 16384 = true := by decide +kernel
theorem sector151_ok : sector151.ok ends = true := by decide +kernel
theorem x119LLLRLLL_ok : x119.left.left.left.right.left.left.left.ok sub120Knots samples sector119.left 16384 2048 = true := by decide +kernel
theorem x71LLRLR_ok : x71.left.left.right.left.right.ok sub120Knots samples sector71.left 40960 8192 = true := by decide +kernel
theorem y119LR_ok : y119.left.right.ok sub120Knots samples sector119.right 65536 65536 = true := by decide +kernel
theorem y103LLRR_ok : y103.left.left.right.right.ok sub120Knots samples sector103.right 49152 16384 = true := by decide +kernel
theorem x103LLLL_ok : x103.left.left.left.left.ok sub120Knots samples sector103.left 0 16384 = true := by decide +kernel
theorem x23LRR_ok : x23.left.right.right.ok sub120Knots samples sector23.left 98304 32768 = true := by decide +kernel
theorem x7R_ok : x7.right.ok sub120Knots samples sector7.left 131072 131072 = true := by decide +kernel
theorem tiles87ABDA_ok : tiles87ABDA.ok sector87 98304 32768 16384 x87.left.right.right.left y87.left.left.right.left = true := by decide +kernel
theorem tiles151ABBBD_ok : tiles151ABBBD.ok sector151 73728 57344 8192 x151.left.right.left.left.right y151.left.left.right.right.right = true := by decide +kernel
theorem tiles55ABC_ok : tiles55ABC.ok sector55 98304 0 32768 x55.left.right.right y55.left.left.left = true := by decide +kernel
theorem tiles39ABA_ok : tiles39ABA.ok sector39 65536 0 32768 x39.left.right.left y39.left.left.left = true := by decide +kernel
theorem tiles119AABDB_ok : tiles119AABDB.ok sector119 49152 24576 8192 x119.left.left.right.right.left y119.left.left.left.right.right = true := by decide +kernel
theorem y151_head : rootCheck sector151.right 0 262144 y151 = true := by decide +kernel
theorem y151LLR_head : rootCheck sector151.right 32768 32768 y151.left.left.right = true := by decide +kernel
theorem y151LLLLR_head : rootCheck sector151.right 8192 8192 y151.left.left.left.left.right = true := by decide +kernel
theorem y135LLLR_head : rootCheck sector135.right 16384 16384 y135.left.left.left.right = true := by decide +kernel
theorem y119LLR_head : rootCheck sector119.right 32768 32768 y119.left.left.right = true := by decide +kernel
theorem x151L_head : rootCheck sector151.left 0 131072 x151.left = true := by decide +kernel
theorem x151LLRL_head : rootCheck sector151.left 32768 16384 x151.left.left.right.left = true := by decide +kernel
theorem tiles119ABD_ok : tiles119ABD.ok sector119 98304 32768 32768 x119.left.right.right y119.left.left.right = true := by decide +kernel
theorem x135LRL_head : rootCheck sector135.left 65536 32768 x135.left.right.left = true := by decide +kernel
theorem x135LLLL_head : rootCheck sector135.left 0 16384 x135.left.left.left.left = true := by decide +kernel
theorem tiles135AACBC_ok : tiles135AACBC.ok sector135 57344 32768 8192 x135.left.left.right.right.right y135.left.left.right.left.left = true := by decide +kernel
theorem y87LLLLR_head : rootCheck sector87.right 8192 8192 y87.left.left.left.left.right = true := by decide +kernel
theorem x119LLRR_head : rootCheck sector119.left 49152 16384 x119.left.left.right.right = true := by decide +kernel
theorem y71L_head : rootCheck sector71.right 0 131072 y71.left = true := by decide +kernel
theorem tiles151AACC_ok : tiles151AACC.ok sector151 49152 49152 16384 x151.left.left.right.right y151.left.left.right.right = true := by decide +kernel
theorem x103LLRL_head : rootCheck sector103.left 32768 16384 x103.left.left.right.left = true := by decide +kernel
theorem y55_head : rootCheck sector55.right 0 262144 y55 = true := by decide +kernel
theorem x87_head : rootCheck sector87.left 0 262144 x87 = true := by decide +kernel
theorem x87LRL_head : rootCheck sector87.left 65536 32768 x87.left.right.left = true := by decide +kernel
theorem tiles39AA_ok : tiles39AA.ok sector39 0 0 65536 x39.left.left y39.left.left = true := by decide +kernel
theorem x55LR_head : rootCheck sector55.left 65536 65536 x55.left.right = true := by decide +kernel
theorem tiles71AAA_ok : tiles71AAA.ok sector71 0 0 32768 x71.left.left.left y71.left.left.left = true := by decide +kernel
theorem x23LR_head : rootCheck sector23.left 65536 65536 x23.left.right = true := by decide +kernel
theorem tiles87C_ok : tiles87C.ok sector87 131072 131072 131072 x87.right y87.right = true := by decide +kernel
theorem tiles87ABDD_ok : tiles87ABDD.ok sector87 114688 49152 16384 x87.left.right.right.right y87.left.left.right.right = true := by decide +kernel
theorem tiles87ABAC_ok : tiles87ABAC.ok sector87 81920 0 16384 x87.left.right.left.right y87.left.left.left.left = true := by decide +kernel
theorem tiles71AABD_ok : tiles71AABD.ok sector71 49152 16384 16384 x71.left.left.right.right y71.left.left.left.right = true := by decide +kernel
theorem tiles39ABB_ok : tiles39ABB.ok sector39 65536 32768 32768 x39.left.right.left y39.left.left.right = true := by decide +kernel
theorem tiles151AACAC_ok : tiles151AACAC.ok sector151 40960 40960 8192 x151.left.left.right.left.right y151.left.left.right.left.right = true := by decide +kernel
theorem tiles135AACA_ok : tiles135AACA.ok sector135 32768 32768 16384 x135.left.left.right.left y135.left.left.right.left = true := by decide +kernel
theorem tiles119AABDC_ok : tiles119AABDC.ok sector119 57344 16384 8192 x119.left.left.right.right.right y119.left.left.left.right.left = true := by decide +kernel
theorem tiles103AC_ok : tiles103AC.ok sector103 65536 65536 65536 x103.left.right y103.left.right = true := by decide +kernel
theorem tiles103ABABC_ok : tiles103ABABC.ok sector103 73728 16384 8192 x103.left.right.left.left.right y103.left.left.left.right.left = true := by decide +kernel
theorem y71R_ok : y71.right.ok sub120Knots samples sector71.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
