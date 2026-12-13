import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y152LLLLRLRL_ok : y152.left.left.left.left.right.left.right.left.ok sub120Knots samples sector152.right 10240 1024 = true := by decide +kernel
theorem x152LRLLL_ok : x152.left.right.left.left.left.ok sub120Knots samples sector152.left 65536 8192 = true := by decide +kernel
theorem x136LLRRLR_ok : x136.left.left.right.right.left.right.ok sub120Knots samples sector136.left 53248 4096 = true := by decide +kernel
theorem x136LRLLL_ok : x136.left.right.left.left.left.ok sub120Knots samples sector136.left 65536 8192 = true := by decide +kernel
theorem x152LLRRR_ok : x152.left.left.right.right.right.ok sub120Knots samples sector152.left 57344 8192 = true := by decide +kernel
theorem y104LLLRR_ok : y104.left.left.left.right.right.ok sub120Knots samples sector104.right 24576 8192 = true := by decide +kernel
theorem x136LLRLR_ok : x136.left.left.right.left.right.ok sub120Knots samples sector136.left 40960 8192 = true := by decide +kernel
theorem x120LLRRL_ok : x120.left.left.right.right.left.ok sub120Knots samples sector120.left 49152 8192 = true := by decide +kernel
theorem y40_ok : y40.ok sub120Knots samples sector40.right 0 262144 = true := by decide +kernel
theorem x104LRLRR_ok : x104.left.right.left.right.right.ok sub120Knots samples sector104.left 90112 8192 = true := by decide +kernel
theorem x88LRLL_ok : x88.left.right.left.left.ok sub120Knots samples sector88.left 65536 16384 = true := by decide +kernel
theorem x136LRR_ok : x136.left.right.right.ok sub120Knots samples sector136.left 98304 32768 = true := by decide +kernel
theorem x72LLRR_ok : x72.left.left.right.right.ok sub120Knots samples sector72.left 49152 16384 = true := by decide +kernel
theorem x72LRRL_ok : x72.left.right.right.left.ok sub120Knots samples sector72.left 98304 16384 = true := by decide +kernel
theorem sector8_ok : sector8.ok ends = true := by decide +kernel
theorem sector104_ok : sector104.ok ends = true := by decide +kernel
theorem y120LR_ok : y120.left.right.ok sub120Knots samples sector120.right 65536 65536 = true := by decide +kernel
theorem x56LLRR_ok : x56.left.left.right.right.ok sub120Knots samples sector56.left 49152 16384 = true := by decide +kernel
theorem x104LLLL_ok : x104.left.left.left.left.ok sub120Knots samples sector104.left 0 16384 = true := by decide +kernel
theorem tiles152AAACB_ok : tiles152AAACB.ok sector152 24576 16384 8192 x152.left.left.left.right.right y152.left.left.left.right.left = true := by decide +kernel
theorem tiles152AAAACBD_ok : tiles152AAAACBD.ok sector152 14336 10240 2048 x152.left.left.left.left.right.right.right y152.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles136AACBA_ok : tiles136AACBA.ok sector136 49152 32768 8192 x136.left.left.right.right.left y136.left.left.right.left.left = true := by decide +kernel
theorem tiles56ABC_ok : tiles56ABC.ok sector56 98304 0 32768 x56.left.right.right y56.left.left.left = true := by decide +kernel
theorem tiles88ABADD_ok : tiles88ABADD.ok sector88 90112 24576 8192 x88.left.right.left.right.right y88.left.left.left.right.right = true := by decide +kernel
theorem tiles152AAB_ok : tiles152AAB.ok sector152 32768 0 32768 x152.left.left.right y152.left.left.left = true := by decide +kernel
theorem tiles136AACBC_ok : tiles136AACBC.ok sector136 57344 32768 8192 x136.left.left.right.right.right y136.left.left.right.left.left = true := by decide +kernel
theorem tiles152AC_ok : tiles152AC.ok sector152 65536 65536 65536 x152.left.right y152.left.right = true := by decide +kernel
theorem tiles136AABBB_ok : tiles136AABBB.ok sector136 32768 24576 8192 x136.left.left.right.left.left y136.left.left.left.right.right = true := by decide +kernel
theorem y152LLLL_head : rootCheck sector152.right 0 16384 y152.left.left.left.left = true := by decide +kernel
theorem y136LLRLR_head : rootCheck sector136.right 40960 8192 y136.left.left.right.left.right = true := by decide +kernel
theorem y120_head : rootCheck sector120.right 0 262144 y120 = true := by decide +kernel
theorem y120LLL_head : rootCheck sector120.right 0 32768 y120.left.left.left = true := by decide +kernel
theorem x152_head : rootCheck sector152.left 0 262144 x152 = true := by decide +kernel
theorem x152LLRLR_head : rootCheck sector152.left 40960 8192 x152.left.left.right.left.right = true := by decide +kernel
theorem tiles72B_ok : tiles72B.ok sector72 131072 0 131072 x72.right y72.left = true := by decide +kernel
theorem x136_head : rootCheck sector136.left 0 262144 x136 = true := by decide +kernel
theorem x136LLRRL_head : rootCheck sector136.left 49152 8192 x136.left.left.right.right.left = true := by decide +kernel
theorem x136LLLLRRR_head : rootCheck sector136.left 14336 2048 x136.left.left.left.left.right.right.right = true := by decide +kernel
theorem tiles120ABD_ok : tiles120ABD.ok sector120 98304 32768 32768 x120.left.right.right y120.left.left.right = true := by decide +kernel
theorem x120LLRR_head : rootCheck sector120.left 49152 16384 x120.left.left.right.right = true := by decide +kernel
theorem y72L_head : rootCheck sector72.right 0 131072 y72.left = true := by decide +kernel
theorem tiles24B_ok : tiles24B.ok sector24 131072 0 131072 x24.right y24.left = true := by decide +kernel
theorem x104LLRL_head : rootCheck sector104.left 32768 16384 x104.left.left.right.left = true := by decide +kernel
theorem y56LL_head : rootCheck sector56.right 0 65536 y56.left.left = true := by decide +kernel
theorem x88LRRL_head : rootCheck sector88.left 98304 16384 x88.left.right.right.left = true := by decide +kernel
theorem x88LLLRR_head : rootCheck sector88.left 24576 8192 x88.left.left.left.right.right = true := by decide +kernel
theorem x72LL_head : rootCheck sector72.left 0 65536 x72.left.left = true := by decide +kernel
theorem x56L_head : rootCheck sector56.left 0 131072 x56.left = true := by decide +kernel
theorem x56LRL_head : rootCheck sector56.left 65536 32768 x56.left.right.left = true := by decide +kernel
theorem tiles152B_ok : tiles152B.ok sector152 131072 0 131072 x152.right y152.left = true := by decide +kernel
theorem tiles104ABBCD_ok : tiles104ABBCD.ok sector104 90112 40960 8192 x104.left.right.left.right.right y104.left.left.right.left.right = true := by decide +kernel
theorem tiles88C_ok : tiles88C.ok sector88 131072 131072 131072 x88.right y88.right = true := by decide +kernel
theorem tiles88ABDAB_ok : tiles88ABDAB.ok sector88 98304 40960 8192 x88.left.right.right.left.left y88.left.left.right.left.right = true := by decide +kernel
theorem tiles72AC_ok : tiles72AC.ok sector72 65536 65536 65536 x72.left.right y72.left.right = true := by decide +kernel
theorem tiles56ABD_ok : tiles56ABD.ok sector56 98304 32768 32768 x56.left.right.right y56.left.left.right = true := by decide +kernel
theorem tiles152ABBD_ok : tiles152ABBD.ok sector152 81920 49152 16384 x152.left.right.left.right y152.left.left.right.right = true := by decide +kernel
theorem tiles152AAAACBBB_ok : tiles152AAAACBBB.ok sector152 12288 11264 1024 x152.left.left.left.left.right.right.left.left y152.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles136AABBC_ok : tiles136AABBC.ok sector136 40960 16384 8192 x136.left.left.right.left.right y136.left.left.left.right.left = true := by decide +kernel
theorem tiles120ABBB_ok : tiles120ABBB.ok sector120 65536 49152 16384 x120.left.right.left.left y120.left.left.right.right = true := by decide +kernel
theorem tiles104C_ok : tiles104C.ok sector104 131072 131072 131072 x104.right y104.right = true := by decide +kernel
theorem tiles104AAAC_ok : tiles104AAAC.ok sector104 16384 16384 16384 x104.left.left.left.right y104.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
