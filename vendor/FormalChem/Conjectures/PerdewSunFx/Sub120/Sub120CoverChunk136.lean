import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y152LLRRR_ok : y152.left.left.right.right.right.ok sub120Knots samples sector152.right 57344 8192 = true := by decide +kernel
theorem y152LLLRLR_ok : y152.left.left.left.right.left.right.ok sub120Knots samples sector152.right 20480 4096 = true := by decide +kernel
theorem x120LLLRLLR_ok : x120.left.left.left.right.left.left.right.ok sub120Knots samples sector120.left 18432 2048 = true := by decide +kernel
theorem y152LLRRL_ok : y152.left.left.right.right.left.ok sub120Knots samples sector152.right 49152 8192 = true := by decide +kernel
theorem y152LLLLRLL_ok : y152.left.left.left.left.right.left.left.ok sub120Knots samples sector152.right 8192 2048 = true := by decide +kernel
theorem x120LLLRLR_ok : x120.left.left.left.right.left.right.ok sub120Knots samples sector120.left 20480 4096 = true := by decide +kernel
theorem y120LLLLRLL_ok : y120.left.left.left.left.right.left.left.ok sub120Knots samples sector120.right 8192 2048 = true := by decide +kernel
theorem x120LRLLR_ok : x120.left.right.left.left.right.ok sub120Knots samples sector120.left 73728 8192 = true := by decide +kernel
theorem x88LLRLR_ok : x88.left.left.right.left.right.ok sub120Knots samples sector88.left 40960 8192 = true := by decide +kernel
theorem x152LLLRRR_ok : x152.left.left.left.right.right.right.ok sub120Knots samples sector152.left 28672 4096 = true := by decide +kernel
theorem y104LLLLRLR_ok : y104.left.left.left.left.right.left.right.ok sub120Knots samples sector104.right 10240 2048 = true := by decide +kernel
theorem x56R_ok : x56.right.ok sub120Knots samples sector56.left 131072 131072 = true := by decide +kernel
theorem y104LLLLRR_ok : y104.left.left.left.left.right.right.ok sub120Knots samples sector104.right 12288 4096 = true := by decide +kernel
theorem y120LLLLRR_ok : y120.left.left.left.left.right.right.ok sub120Knots samples sector120.right 12288 4096 = true := by decide +kernel
theorem sector40_ok : sector40.ok ends = true := by decide +kernel
theorem x72LRRR_ok : x72.left.right.right.right.ok sub120Knots samples sector72.left 114688 16384 = true := by decide +kernel
theorem x56LRRR_ok : x56.left.right.right.right.ok sub120Knots samples sector56.left 114688 16384 = true := by decide +kernel
theorem x152LRR_ok : x152.left.right.right.ok sub120Knots samples sector152.left 98304 32768 = true := by decide +kernel
theorem y88LLLLL_ok : y88.left.left.left.left.left.ok sub120Knots samples sector88.right 0 8192 = true := by decide +kernel
theorem tiles136AAAC_ok : tiles136AAAC.ok sector136 16384 16384 16384 x136.left.left.left.right y136.left.left.left.right = true := by decide +kernel
theorem x24LRL_ok : x24.left.right.left.ok sub120Knots samples sector24.left 65536 32768 = true := by decide +kernel
theorem tiles136AABBA_ok : tiles136AABBA.ok sector136 32768 16384 8192 x136.left.left.right.left.left y136.left.left.left.right.left = true := by decide +kernel
theorem tiles72ABC_ok : tiles72ABC.ok sector72 98304 0 32768 x72.left.right.right y72.left.left.left = true := by decide +kernel
theorem tiles104ABA_ok : tiles104ABA.ok sector104 65536 0 32768 x104.left.right.left y104.left.left.left = true := by decide +kernel
theorem tiles8_ok : tiles8.ok sector8 0 0 262144 x8 y8 = true := by decide +kernel
theorem tiles120ABBAA_ok : tiles120ABBAA.ok sector120 65536 32768 8192 x120.left.right.left.left.left y120.left.left.right.left.left = true := by decide +kernel
theorem tiles40B_ok : tiles40B.ok sector40 131072 0 131072 x40.right y40.left = true := by decide +kernel
theorem tiles40ABA_ok : tiles40ABA.ok sector40 65536 0 32768 x40.left.right.left y40.left.left.left = true := by decide +kernel
theorem y152LLL_head : rootCheck sector152.right 0 32768 y152.left.left.left = true := by decide +kernel
theorem y136LL_head : rootCheck sector136.right 0 65536 y136.left.left = true := by decide +kernel
theorem y136LLLLRL_head : rootCheck sector136.right 8192 4096 y136.left.left.left.left.right.left = true := by decide +kernel
theorem y120LLLL_head : rootCheck sector120.right 0 16384 y120.left.left.left.left = true := by decide +kernel
theorem x152LR_head : rootCheck sector152.left 65536 65536 x152.left.right = true := by decide +kernel
theorem x152LLLR_head : rootCheck sector152.left 16384 16384 x152.left.left.left.right = true := by decide +kernel
theorem y104_head : rootCheck sector104.right 0 262144 y104 = true := by decide +kernel
theorem y104LLLL_head : rootCheck sector104.right 0 16384 y104.left.left.left.left = true := by decide +kernel
theorem x136LLR_head : rootCheck sector136.left 32768 32768 x136.left.left.right = true := by decide +kernel
theorem x136LLLL_head : rootCheck sector136.left 0 16384 x136.left.left.left.left = true := by decide +kernel
theorem y88LLLL_head : rootCheck sector88.right 0 16384 y88.left.left.left.left = true := by decide +kernel
theorem x120LRLL_head : rootCheck sector120.left 65536 16384 x120.left.right.left.left = true := by decide +kernel
theorem tiles72ABAB_ok : tiles72ABAB.ok sector72 65536 16384 16384 x72.left.right.left.left y72.left.left.left.right = true := by decide +kernel
theorem x104L_head : rootCheck sector104.left 0 131072 x104.left = true := by decide +kernel
theorem x104LRL_head : rootCheck sector104.left 65536 32768 x104.left.right.left = true := by decide +kernel
theorem x104LLLRR_head : rootCheck sector104.left 24576 8192 x104.left.left.left.right.right = true := by decide +kernel
theorem x88L_head : rootCheck sector88.left 0 131072 x88.left = true := by decide +kernel
theorem x88LLRL_head : rootCheck sector88.left 32768 16384 x88.left.left.right.left = true := by decide +kernel
theorem x72LR_head : rootCheck sector72.left 65536 65536 x72.left.right = true := by decide +kernel
theorem tiles120AAABBD_ok : tiles120AAABBD.ok sector120 20480 12288 4096 x120.left.left.left.right.left.right y120.left.left.left.left.right.right = true := by decide +kernel
theorem tiles152AACABC_ok : tiles152AACABC.ok sector152 45056 32768 4096 x152.left.left.right.left.right.right y152.left.left.right.left.left.left = true := by decide +kernel
theorem x24_head : rootCheck sector24.left 0 262144 x24 = true := by decide +kernel
theorem x24LR_head : rootCheck sector24.left 65536 65536 x24.left.right = true := by decide +kernel
theorem tiles88ABDAD_ok : tiles88ABDAD.ok sector88 106496 40960 8192 x88.left.right.right.left.right y88.left.left.right.left.right = true := by decide +kernel
theorem tiles72C_ok : tiles72C.ok sector72 131072 131072 131072 x72.right y72.right = true := by decide +kernel
theorem tiles56AC_ok : tiles56AC.ok sector56 65536 65536 65536 x56.left.right y56.left.right = true := by decide +kernel
theorem tiles152ABC_ok : tiles152ABC.ok sector152 98304 0 32768 x152.left.right.right y152.left.left.left = true := by decide +kernel
theorem tiles152AAAACBC_ok : tiles152AAAACBC.ok sector152 14336 8192 2048 x152.left.left.left.left.right.right.right y152.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles136AABC_ok : tiles136AABC.ok sector136 49152 0 16384 x136.left.left.right.right y136.left.left.left.left = true := by decide +kernel
theorem tiles120ABC_ok : tiles120ABC.ok sector120 98304 0 32768 x120.left.right.right y120.left.left.left = true := by decide +kernel
theorem tiles120AAABA_ok : tiles120AAABA.ok sector120 16384 0 8192 x120.left.left.left.right.left y120.left.left.left.left.left = true := by decide +kernel
theorem tiles104AABC_ok : tiles104AABC.ok sector104 49152 0 16384 x104.left.left.right.right y104.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
