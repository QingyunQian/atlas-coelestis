import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y136LLRR_ok : y136.left.left.right.right.ok sub120Knots samples sector136.right 49152 16384 = true := by decide +kernel
theorem y152LLLLRLRR_ok : y152.left.left.left.left.right.left.right.right.ok sub120Knots samples sector152.right 11264 1024 = true := by decide +kernel
theorem x104LRRL_ok : x104.left.right.right.left.ok sub120Knots samples sector104.left 98304 16384 = true := by decide +kernel
theorem y88LLR_ok : y88.left.left.right.ok sub120Knots samples sector88.right 32768 32768 = true := by decide +kernel
theorem y120LLRLR_ok : y120.left.left.right.left.right.ok sub120Knots samples sector120.right 40960 8192 = true := by decide +kernel
theorem x136LLLLRRRL_ok : x136.left.left.left.left.right.right.right.left.ok sub120Knots samples sector136.left 14336 1024 = true := by decide +kernel
theorem x104LLLRRL_ok : x104.left.left.left.right.right.left.ok sub120Knots samples sector104.left 24576 4096 = true := by decide +kernel
theorem y136LLLLL_ok : y136.left.left.left.left.left.ok sub120Knots samples sector136.right 0 8192 = true := by decide +kernel
theorem y72LLLR_ok : y72.left.left.left.right.ok sub120Knots samples sector72.right 16384 16384 = true := by decide +kernel
theorem x104LRLLL_ok : x104.left.right.left.left.left.ok sub120Knots samples sector104.left 65536 8192 = true := by decide +kernel
theorem x152LLLLRL_ok : x152.left.left.left.left.right.left.ok sub120Knots samples sector152.left 8192 4096 = true := by decide +kernel
theorem y152LLRLLR_ok : y152.left.left.right.left.left.right.ok sub120Knots samples sector152.right 36864 4096 = true := by decide +kernel
theorem x88LRRR_ok : x88.left.right.right.right.ok sub120Knots samples sector88.left 114688 16384 = true := by decide +kernel
theorem x72LLRLR_ok : x72.left.left.right.left.right.ok sub120Knots samples sector72.left 40960 8192 = true := by decide +kernel
theorem sector136_ok : sector136.ok ends = true := by decide +kernel
theorem x40LRL_ok : x40.left.right.left.ok sub120Knots samples sector40.left 65536 32768 = true := by decide +kernel
theorem x120LLLL_ok : x120.left.left.left.left.ok sub120Knots samples sector120.left 0 16384 = true := by decide +kernel
theorem x56LLRL_ok : x56.left.left.right.left.ok sub120Knots samples sector56.left 32768 16384 = true := by decide +kernel
theorem y72LLR_ok : y72.left.left.right.ok sub120Knots samples sector72.right 32768 32768 = true := by decide +kernel
theorem x24LRR_ok : x24.left.right.right.ok sub120Knots samples sector24.left 98304 32768 = true := by decide +kernel
theorem x104LLLRLL_ok : x104.left.left.left.right.left.left.ok sub120Knots samples sector104.left 16384 4096 = true := by decide +kernel
theorem y56LLR_ok : y56.left.left.right.ok sub120Knots samples sector56.right 32768 32768 = true := by decide +kernel
theorem tiles152AAAACBBD_ok : tiles152AAAACBBD.ok sector152 13312 11264 1024 x152.left.left.left.left.right.right.left.right y152.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles136ABBB_ok : tiles136ABBB.ok sector136 65536 49152 16384 x136.left.right.left.left y136.left.left.right.right = true := by decide +kernel
theorem tiles120AABBA_ok : tiles120AABBA.ok sector120 32768 16384 8192 x120.left.left.right.left.left y120.left.left.left.right.left = true := by decide +kernel
theorem tiles104AABA_ok : tiles104AABA.ok sector104 32768 0 16384 x104.left.left.right.left y104.left.left.left.left = true := by decide +kernel
theorem tiles152AAACC_ok : tiles152AAACC.ok sector152 24576 24576 8192 x152.left.left.left.right.right y152.left.left.left.right.right = true := by decide +kernel
theorem y152LLRR_head : rootCheck sector152.right 49152 16384 y152.left.left.right.right = true := by decide +kernel
theorem y152LLLLRLR_head : rootCheck sector152.right 10240 2048 y152.left.left.left.left.right.left.right = true := by decide +kernel
theorem y136LLLR_head : rootCheck sector136.right 16384 16384 y136.left.left.left.right = true := by decide +kernel
theorem y120LLR_head : rootCheck sector120.right 32768 32768 y120.left.left.right = true := by decide +kernel
theorem tiles120ABBAD_ok : tiles120ABBAD.ok sector120 73728 40960 8192 x120.left.right.left.left.right y120.left.left.right.left.right = true := by decide +kernel
theorem x152LLRR_head : rootCheck sector152.left 49152 16384 x152.left.left.right.right = true := by decide +kernel
theorem x152LLLLRRL_head : rootCheck sector152.left 12288 2048 x152.left.left.left.left.right.right.left = true := by decide +kernel
theorem y104LLL_head : rootCheck sector104.right 0 32768 y104.left.left.left = true := by decide +kernel
theorem x136LRLL_head : rootCheck sector136.left 65536 16384 x136.left.right.left.left = true := by decide +kernel
theorem x136LLLRL_head : rootCheck sector136.left 16384 8192 x136.left.left.left.right.left = true := by decide +kernel
theorem tiles120AAAC_ok : tiles120AAAC.ok sector120 16384 16384 16384 x120.left.left.left.right y120.left.left.left.right = true := by decide +kernel
theorem y88LLL_head : rootCheck sector88.right 0 32768 y88.left.left.left = true := by decide +kernel
theorem x120LRLR_head : rootCheck sector120.left 81920 16384 x120.left.right.left.right = true := by decide +kernel
theorem x120LLLRLL_head : rootCheck sector120.left 16384 4096 x120.left.left.left.right.left.left = true := by decide +kernel
theorem x104_head : rootCheck sector104.left 0 262144 x104 = true := by decide +kernel
theorem x104LRR_head : rootCheck sector104.left 98304 32768 x104.left.right.right = true := by decide +kernel
theorem x104LLLR_head : rootCheck sector104.left 16384 16384 x104.left.left.left.right = true := by decide +kernel
theorem x88_head : rootCheck sector88.left 0 262144 x88 = true := by decide +kernel
theorem x88LLR_head : rootCheck sector88.left 32768 32768 x88.left.left.right = true := by decide +kernel
theorem x72L_head : rootCheck sector72.left 0 131072 x72.left = true := by decide +kernel
theorem tiles120ABBAC_ok : tiles120ABBAC.ok sector120 73728 32768 8192 x120.left.right.left.left.right y120.left.left.right.left.left = true := by decide +kernel
theorem tiles72AAA_ok : tiles72AAA.ok sector72 0 0 32768 x72.left.left.left y72.left.left.left = true := by decide +kernel
theorem tiles136AAAAB_ok : tiles136AAAAB.ok sector136 8192 0 8192 x136.left.left.left.left.right y136.left.left.left.left.left = true := by decide +kernel
theorem tiles136AAABD_ok : tiles136AAABD.ok sector136 24576 8192 8192 x136.left.left.left.right.right y136.left.left.left.left.right = true := by decide +kernel
theorem tiles88ABDD_ok : tiles88ABDD.ok sector88 114688 49152 16384 x88.left.right.right.right y88.left.left.right.right = true := by decide +kernel
theorem tiles88ABAC_ok : tiles88ABAC.ok sector88 81920 0 16384 x88.left.right.left.right y88.left.left.left.left = true := by decide +kernel
theorem tiles72AAC_ok : tiles72AAC.ok sector72 32768 32768 32768 x72.left.left.right y72.left.left.right = true := by decide +kernel
theorem tiles40ABD_ok : tiles40ABD.ok sector40 98304 32768 32768 x40.left.right.right y40.left.left.right = true := by decide +kernel
theorem tiles152ABA_ok : tiles152ABA.ok sector152 65536 0 32768 x152.left.right.left y152.left.left.left = true := by decide +kernel
theorem tiles136ABA_ok : tiles136ABA.ok sector136 65536 0 32768 x136.left.right.left y136.left.left.left = true := by decide +kernel
theorem tiles136AAAACC_ok : tiles136AAAACC.ok sector136 12288 12288 4096 x136.left.left.left.left.right.right y136.left.left.left.left.right.right = true := by decide +kernel
theorem tiles120AABBB_ok : tiles120AABBB.ok sector120 32768 24576 8192 x120.left.left.right.left.left y120.left.left.left.right.right = true := by decide +kernel
theorem tiles104ABBCB_ok : tiles104ABBCB.ok sector104 81920 40960 8192 x104.left.right.left.right.left y104.left.left.right.left.right = true := by decide +kernel
theorem y72LR_ok : y72.left.right.ok sub120Knots samples sector72.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
