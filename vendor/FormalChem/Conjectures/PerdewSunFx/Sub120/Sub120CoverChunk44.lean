import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x152LLLRL_ok : x152.left.left.left.right.left.ok sub120Knots samples sector152.left 16384 8192 = true := by decide +kernel
theorem y136LLLLRLL_ok : y136.left.left.left.left.right.left.left.ok sub120Knots samples sector136.right 8192 2048 = true := by decide +kernel
theorem x152LLLLRRLL_ok : x152.left.left.left.left.right.right.left.left.ok sub120Knots samples sector152.left 12288 1024 = true := by decide +kernel
theorem y72LLLL_ok : y72.left.left.left.left.ok sub120Knots samples sector72.right 0 16384 = true := by decide +kernel
theorem y120LLLRL_ok : y120.left.left.left.right.left.ok sub120Knots samples sector120.right 16384 8192 = true := by decide +kernel
theorem y104LLRLL_ok : y104.left.left.right.left.left.ok sub120Knots samples sector104.right 32768 8192 = true := by decide +kernel
theorem x136LRLLR_ok : x136.left.right.left.left.right.ok sub120Knots samples sector136.left 73728 8192 = true := by decide +kernel
theorem x120LRLLL_ok : x120.left.right.left.left.left.ok sub120Knots samples sector120.left 65536 8192 = true := by decide +kernel
theorem y152LLLLRR_ok : y152.left.left.left.left.right.right.ok sub120Knots samples sector152.right 12288 4096 = true := by decide +kernel
theorem x104LRLLR_ok : x104.left.right.left.left.right.ok sub120Knots samples sector104.left 73728 8192 = true := by decide +kernel
theorem y56LLLL_ok : y56.left.left.left.left.ok sub120Knots samples sector56.right 0 16384 = true := by decide +kernel
theorem x136LLRRRL_ok : x136.left.left.right.right.right.left.ok sub120Knots samples sector136.left 57344 4096 = true := by decide +kernel
theorem y136LLLLRLRR_ok : y136.left.left.left.left.right.left.right.right.ok sub120Knots samples sector136.right 11264 1024 = true := by decide +kernel
theorem x120LLLRLLL_ok : x120.left.left.left.right.left.left.left.ok sub120Knots samples sector120.left 16384 2048 = true := by decide +kernel
theorem sector120_ok : sector120.ok ends = true := by decide +kernel
theorem x40LRR_ok : x40.left.right.right.ok sub120Knots samples sector40.left 98304 32768 = true := by decide +kernel
theorem x136R_ok : x136.right.ok sub120Knots samples sector136.left 131072 131072 = true := by decide +kernel
theorem x152R_ok : x152.right.ok sub120Knots samples sector152.left 131072 131072 = true := by decide +kernel
theorem tiles120AAABBA_ok : tiles120AAABBA.ok sector120 16384 8192 4096 x120.left.left.left.right.left.left y120.left.left.left.left.right.left = true := by decide +kernel
theorem x88LLLRL_ok : x88.left.left.left.right.left.ok sub120Knots samples sector88.left 16384 8192 = true := by decide +kernel
theorem x8R_ok : x8.right.ok sub120Knots samples sector8.left 131072 131072 = true := by decide +kernel
theorem x8L_ok : x8.left.ok sub120Knots samples sector8.left 0 131072 = true := by decide +kernel
theorem tiles136AACBD_ok : tiles136AACBD.ok sector136 57344 40960 8192 x136.left.left.right.right.right y136.left.left.right.left.right = true := by decide +kernel
theorem tiles88ABAB_ok : tiles88ABAB.ok sector88 65536 16384 16384 x88.left.right.left.left y88.left.left.left.right = true := by decide +kernel
theorem tiles152AAAAA_ok : tiles152AAAAA.ok sector152 0 0 8192 x152.left.left.left.left.left y152.left.left.left.left.left = true := by decide +kernel
theorem tiles152ABBBB_ok : tiles152ABBBB.ok sector152 65536 57344 8192 x152.left.right.left.left.left y152.left.left.right.right.right = true := by decide +kernel
theorem tiles152AACBB_ok : tiles152AACBB.ok sector152 49152 40960 8192 x152.left.left.right.right.left y152.left.left.right.left.right = true := by decide +kernel
theorem y152LLRL_head : rootCheck sector152.right 32768 16384 y152.left.left.right.left = true := by decide +kernel
theorem y136_head : rootCheck sector136.right 0 262144 y136 = true := by decide +kernel
theorem y136LLLL_head : rootCheck sector136.right 0 16384 y136.left.left.left.left = true := by decide +kernel
theorem y120LLRL_head : rootCheck sector120.right 32768 16384 y120.left.left.right.left = true := by decide +kernel
theorem tiles104AABDA_ok : tiles104AABDA.ok sector104 49152 16384 8192 x104.left.left.right.right.left y104.left.left.left.right.left = true := by decide +kernel
theorem x152LLRL_head : rootCheck sector152.left 32768 16384 x152.left.left.right.left = true := by decide +kernel
theorem tiles88ABDC_ok : tiles88ABDC.ok sector88 114688 32768 16384 x88.left.right.right.right y88.left.left.right.left = true := by decide +kernel
theorem y104LLLR_head : rootCheck sector104.right 16384 16384 y104.left.left.left.right = true := by decide +kernel
theorem x136LL_head : rootCheck sector136.left 0 65536 x136.left.left = true := by decide +kernel
theorem x136LLLRLL_head : rootCheck sector136.left 16384 4096 x136.left.left.left.right.left.left = true := by decide +kernel
theorem y88_head : rootCheck sector88.right 0 262144 y88 = true := by decide +kernel
theorem tiles104AABDD_ok : tiles104AABDD.ok sector104 57344 24576 8192 x104.left.left.right.right.right y104.left.left.left.right.right = true := by decide +kernel
theorem x120LLRL_head : rootCheck sector120.left 32768 16384 x120.left.left.right.left = true := by decide +kernel
theorem y72LL_head : rootCheck sector72.right 0 65536 y72.left.left = true := by decide +kernel
theorem tiles152AACABD_ok : tiles152AACABD.ok sector152 45056 36864 4096 x152.left.left.right.left.right.right y152.left.left.right.left.left.right = true := by decide +kernel
theorem x104LLL_head : rootCheck sector104.left 0 32768 x104.left.left.left = true := by decide +kernel
theorem y56LLL_head : rootCheck sector56.right 0 32768 y56.left.left.left = true := by decide +kernel
theorem x88LRL_head : rootCheck sector88.left 65536 32768 x88.left.right.left = true := by decide +kernel
theorem tiles104B_ok : tiles104B.ok sector104 131072 0 131072 x104.right y104.left = true := by decide +kernel
theorem x72LLR_head : rootCheck sector72.left 32768 32768 x72.left.left.right = true := by decide +kernel
theorem x56LR_head : rootCheck sector56.left 65536 65536 x56.left.right = true := by decide +kernel
theorem x56LL_head : rootCheck sector56.left 0 65536 x56.left.left = true := by decide +kernel
theorem tiles88AABC_ok : tiles88AABC.ok sector88 49152 0 16384 x88.left.left.right.right y88.left.left.left.left = true := by decide +kernel
theorem tiles104AABDC_ok : tiles104AABDC.ok sector104 57344 16384 8192 x104.left.left.right.right.right y104.left.left.left.right.left = true := by decide +kernel
theorem tiles88ABB_ok : tiles88ABB.ok sector88 65536 32768 32768 x88.left.right.left y88.left.left.right = true := by decide +kernel
theorem tiles72ABD_ok : tiles72ABD.ok sector72 98304 32768 32768 x72.left.right.right y72.left.left.right = true := by decide +kernel
theorem tiles56ABB_ok : tiles56ABB.ok sector56 65536 32768 32768 x56.left.right.left y56.left.left.right = true := by decide +kernel
theorem tiles152ABBC_ok : tiles152ABBC.ok sector152 81920 32768 16384 x152.left.right.left.right y152.left.left.right.left = true := by decide +kernel
theorem tiles136C_ok : tiles136C.ok sector136 131072 131072 131072 x136.right y136.right = true := by decide +kernel
theorem tiles136AABA_ok : tiles136AABA.ok sector136 32768 0 16384 x136.left.left.right.left y136.left.left.left.left = true := by decide +kernel
theorem tiles120ABBAB_ok : tiles120ABBAB.ok sector120 65536 40960 8192 x120.left.right.left.left.left y120.left.left.right.left.right = true := by decide +kernel
theorem tiles104AC_ok : tiles104AC.ok sector104 65536 65536 65536 x104.left.right y104.left.right = true := by decide +kernel
theorem tiles104AAABC_ok : tiles104AAABC.ok sector104 24576 0 8192 x104.left.left.left.right.right y104.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
