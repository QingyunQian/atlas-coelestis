import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x152LLLLRRR_ok : x152.left.left.left.left.right.right.right.ok sub120Knots samples sector152.left 14336 2048 = true := by decide +kernel
theorem x136LLLLRRRR_ok : x136.left.left.left.left.right.right.right.right.ok sub120Knots samples sector136.left 15360 1024 = true := by decide +kernel
theorem x136LLLRLLL_ok : x136.left.left.left.right.left.left.left.ok sub120Knots samples sector136.left 16384 2048 = true := by decide +kernel
theorem y152LLLRR_ok : y152.left.left.left.right.right.ok sub120Knots samples sector152.right 24576 8192 = true := by decide +kernel
theorem y120LLLRR_ok : y120.left.left.left.right.right.ok sub120Knots samples sector120.right 24576 8192 = true := by decide +kernel
theorem x152LLRLL_ok : x152.left.left.right.left.left.ok sub120Knots samples sector152.left 32768 8192 = true := by decide +kernel
theorem x152LRLLR_ok : x152.left.right.left.left.right.ok sub120Knots samples sector152.left 73728 8192 = true := by decide +kernel
theorem x120LLRRR_ok : x120.left.left.right.right.right.ok sub120Knots samples sector120.left 57344 8192 = true := by decide +kernel
theorem x120LRR_ok : x120.left.right.right.ok sub120Knots samples sector120.left 98304 32768 = true := by decide +kernel
theorem x104LLRRR_ok : x104.left.left.right.right.right.ok sub120Knots samples sector104.left 57344 8192 = true := by decide +kernel
theorem x88LRRLR_ok : x88.left.right.right.left.right.ok sub120Knots samples sector88.left 106496 8192 = true := by decide +kernel
theorem x88LRLRL_ok : x88.left.right.left.right.left.ok sub120Knots samples sector88.left 81920 8192 = true := by decide +kernel
theorem x88LLRLL_ok : x88.left.left.right.left.left.ok sub120Knots samples sector88.left 32768 8192 = true := by decide +kernel
theorem x152LRLR_ok : x152.left.right.left.right.ok sub120Knots samples sector152.left 81920 16384 = true := by decide +kernel
theorem sector56_ok : sector56.ok ends = true := by decide +kernel
theorem y136LLRLRR_ok : y136.left.left.right.left.right.right.ok sub120Knots samples sector136.right 45056 4096 = true := by decide +kernel
theorem x104LLLRRR_ok : x104.left.left.left.right.right.right.ok sub120Knots samples sector104.left 28672 4096 = true := by decide +kernel
theorem y104LLLLL_ok : y104.left.left.left.left.left.ok sub120Knots samples sector104.right 0 8192 = true := by decide +kernel
theorem tiles152AAACA_ok : tiles152AAACA.ok sector152 16384 16384 8192 x152.left.left.left.right.left y152.left.left.left.right.left = true := by decide +kernel
theorem tiles152AAAACBBC_ok : tiles152AAAACBBC.ok sector152 13312 10240 1024 x152.left.left.left.left.right.right.left.right y152.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles152AAAACBBA_ok : tiles152AAAACBBA.ok sector152 12288 10240 1024 x152.left.left.left.left.right.right.left.left y152.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles136ABBA_ok : tiles136ABBA.ok sector136 65536 32768 16384 x136.left.right.left.left y136.left.left.right.left = true := by decide +kernel
theorem tiles120AABD_ok : tiles120AABD.ok sector120 49152 16384 16384 x120.left.left.right.right y120.left.left.left.right = true := by decide +kernel
theorem tiles24A_ok : tiles24A.ok sector24 0 0 131072 x24.left y24.left = true := by decide +kernel
theorem tiles136ABBD_ok : tiles136ABBD.ok sector136 81920 49152 16384 x136.left.right.left.right y136.left.left.right.right = true := by decide +kernel
theorem tiles152AAAACA_ok : tiles152AAAACA.ok sector152 8192 8192 4096 x152.left.left.left.left.right.left y152.left.left.left.left.right.left = true := by decide +kernel
theorem tiles152ABBBD_ok : tiles152ABBBD.ok sector152 73728 57344 8192 x152.left.right.left.left.right y152.left.left.right.right.right = true := by decide +kernel
theorem y152LL_head : rootCheck sector152.right 0 65536 y152.left.left = true := by decide +kernel
theorem y152LLLLR_head : rootCheck sector152.right 8192 8192 y152.left.left.left.left.right = true := by decide +kernel
theorem y136LLRLL_head : rootCheck sector136.right 32768 8192 y136.left.left.right.left.left = true := by decide +kernel
theorem y120L_head : rootCheck sector120.right 0 131072 y120.left = true := by decide +kernel
theorem x24LL_ok : x24.left.left.ok sub120Knots samples sector24.left 0 65536 = true := by decide +kernel
theorem x152LL_head : rootCheck sector152.left 0 65536 x152.left.left = true := by decide +kernel
theorem x152LLLLR_head : rootCheck sector152.left 8192 8192 x152.left.left.left.left.right = true := by decide +kernel
theorem y104LLR_head : rootCheck sector104.right 32768 32768 y104.left.left.right = true := by decide +kernel
theorem x136L_head : rootCheck sector136.left 0 131072 x136.left = true := by decide +kernel
theorem x136LLRL_head : rootCheck sector136.left 32768 16384 x136.left.left.right.left = true := by decide +kernel
theorem tiles88ABDAA_ok : tiles88ABDAA.ok sector88 98304 32768 8192 x88.left.right.right.left.left y88.left.left.right.left.left = true := by decide +kernel
theorem x120_head : rootCheck sector120.left 0 262144 x120 = true := by decide +kernel
theorem x120L_head : rootCheck sector120.left 0 131072 x120.left = true := by decide +kernel
theorem x120LLL_head : rootCheck sector120.left 0 32768 x120.left.left.left = true := by decide +kernel
theorem tiles88B_ok : tiles88B.ok sector88 131072 0 131072 x88.right y88.left = true := by decide +kernel
theorem x104LRLL_head : rootCheck sector104.left 65536 16384 x104.left.right.left.left = true := by decide +kernel
theorem x104LLLRLR_head : rootCheck sector104.left 20480 4096 x104.left.left.left.right.left.right = true := by decide +kernel
theorem x88LRLR_head : rootCheck sector88.left 81920 16384 x88.left.right.left.right = true := by decide +kernel
theorem tiles120AABBD_ok : tiles120AABBD.ok sector120 40960 24576 8192 x120.left.left.right.left.right y120.left.left.left.right.right = true := by decide +kernel
theorem x72_head : rootCheck sector72.left 0 262144 x72 = true := by decide +kernel
theorem x72LLRL_head : rootCheck sector72.left 32768 16384 x72.left.left.right.left = true := by decide +kernel
theorem tiles152AAAAB_ok : tiles152AAAAB.ok sector152 8192 0 8192 x152.left.left.left.left.right y152.left.left.left.left.left = true := by decide +kernel
theorem tiles152C_ok : tiles152C.ok sector152 131072 131072 131072 x152.right y152.right = true := by decide +kernel
theorem tiles104AAABA_ok : tiles104AAABA.ok sector104 16384 0 8192 x104.left.left.left.right.left y104.left.left.left.left.left = true := by decide +kernel
theorem tiles88ABADC_ok : tiles88ABADC.ok sector88 90112 16384 8192 x88.left.right.left.right.right y88.left.left.left.right.left = true := by decide +kernel
theorem tiles72ABB_ok : tiles72ABB.ok sector72 65536 32768 32768 x72.left.right.left y72.left.left.right = true := by decide +kernel
theorem tiles40C_ok : tiles40C.ok sector40 131072 131072 131072 x40.right y40.right = true := by decide +kernel
theorem tiles152ABBBC_ok : tiles152ABBBC.ok sector152 73728 49152 8192 x152.left.right.left.left.right y152.left.left.right.right.left = true := by decide +kernel
theorem tiles136ABC_ok : tiles136ABC.ok sector136 98304 0 32768 x136.left.right.right y136.left.left.left = true := by decide +kernel
theorem tiles136AAABC_ok : tiles136AAABC.ok sector136 24576 0 8192 x136.left.left.left.right.right y136.left.left.left.left.left = true := by decide +kernel
theorem tiles120ABA_ok : tiles120ABA.ok sector120 65536 0 32768 x120.left.right.left y120.left.left.left = true := by decide +kernel
theorem tiles104ABC_ok : tiles104ABC.ok sector104 98304 0 32768 x104.left.right.right y104.left.left.left = true := by decide +kernel
theorem y88R_ok : y88.right.ok sub120Knots samples sector88.right 131072 131072 = true := by decide +kernel
theorem y136R_ok : y136.right.ok sub120Knots samples sector136.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
