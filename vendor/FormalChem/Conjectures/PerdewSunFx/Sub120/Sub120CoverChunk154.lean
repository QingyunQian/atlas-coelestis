import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y88LLLR_ok : y88.left.left.left.right.ok sub120Knots samples sector88.right 16384 16384 = true := by decide +kernel
theorem x136LLRRRR_ok : x136.left.left.right.right.right.right.ok sub120Knots samples sector136.left 61440 4096 = true := by decide +kernel
theorem x152LLLRRL_ok : x152.left.left.left.right.right.left.ok sub120Knots samples sector152.left 24576 4096 = true := by decide +kernel
theorem y152LR_ok : y152.left.right.ok sub120Knots samples sector152.right 65536 65536 = true := by decide +kernel
theorem y152LLLRLL_ok : y152.left.left.left.right.left.left.ok sub120Knots samples sector152.right 16384 4096 = true := by decide +kernel
theorem y104LLLLRLL_ok : y104.left.left.left.left.right.left.left.ok sub120Knots samples sector104.right 8192 2048 = true := by decide +kernel
theorem y120LLRR_ok : y120.left.left.right.right.ok sub120Knots samples sector120.right 49152 16384 = true := by decide +kernel
theorem x120LRLRR_ok : x120.left.right.left.right.right.ok sub120Knots samples sector120.left 90112 8192 = true := by decide +kernel
theorem x88LLRR_ok : x88.left.left.right.right.ok sub120Knots samples sector88.left 49152 16384 = true := by decide +kernel
theorem x104LLRLL_ok : x104.left.left.right.left.left.ok sub120Knots samples sector104.left 32768 8192 = true := by decide +kernel
theorem x88LRLRR_ok : x88.left.right.left.right.right.ok sub120Knots samples sector88.left 90112 8192 = true := by decide +kernel
theorem y136LLLLRR_ok : y136.left.left.left.left.right.right.ok sub120Knots samples sector136.right 12288 4096 = true := by decide +kernel
theorem y88LLLLRR_ok : y88.left.left.left.left.right.right.ok sub120Knots samples sector88.right 12288 4096 = true := by decide +kernel
theorem x72LRLR_ok : x72.left.right.left.right.ok sub120Knots samples sector72.left 81920 16384 = true := by decide +kernel
theorem sector88_ok : sector88.ok ends = true := by decide +kernel
theorem x136LLLRLLR_ok : x136.left.left.left.right.left.left.right.ok sub120Knots samples sector136.left 18432 2048 = true := by decide +kernel
theorem x56LRRL_ok : x56.left.right.right.left.ok sub120Knots samples sector56.left 98304 16384 = true := by decide +kernel
theorem y24_ok : y24.ok sub120Knots samples sector24.right 0 262144 = true := by decide +kernel
theorem x104LRRR_ok : x104.left.right.right.right.ok sub120Knots samples sector104.left 114688 16384 = true := by decide +kernel
theorem y152R_ok : y152.right.ok sub120Knots samples sector152.right 131072 131072 = true := by decide +kernel
theorem tiles88AAA_ok : tiles88AAA.ok sector88 0 0 32768 x88.left.left.left y88.left.left.left = true := by decide +kernel
theorem tiles88AABA_ok : tiles88AABA.ok sector88 32768 0 16384 x88.left.left.right.left y88.left.left.left.left = true := by decide +kernel
theorem tiles152AACABA_ok : tiles152AACABA.ok sector152 40960 32768 4096 x152.left.left.right.left.right.left y152.left.left.right.left.left.left = true := by decide +kernel
theorem tiles88ABDAC_ok : tiles88ABDAC.ok sector88 106496 32768 8192 x88.left.right.right.left.right y88.left.left.right.left.left = true := by decide +kernel
theorem tiles56AA_ok : tiles56AA.ok sector56 0 0 65536 x56.left.left y56.left.left = true := by decide +kernel
theorem x88LLLL_ok : x88.left.left.left.left.ok sub120Knots samples sector88.left 0 16384 = true := by decide +kernel
theorem tiles104ABBCA_ok : tiles104ABBCA.ok sector104 81920 32768 8192 x104.left.right.left.right.left y104.left.left.right.left.left = true := by decide +kernel
theorem y152L_head : rootCheck sector152.right 0 131072 y152.left = true := by decide +kernel
theorem y152LLLR_head : rootCheck sector152.right 16384 16384 y152.left.left.left.right = true := by decide +kernel
theorem y136LLR_head : rootCheck sector136.right 32768 32768 y136.left.left.right = true := by decide +kernel
theorem y136LLLLRLR_head : rootCheck sector136.right 10240 2048 y136.left.left.left.left.right.left.right = true := by decide +kernel
theorem y120LLLLR_head : rootCheck sector120.right 8192 8192 y120.left.left.left.left.right = true := by decide +kernel
theorem x152LRL_head : rootCheck sector152.left 65536 32768 x152.left.right.left = true := by decide +kernel
theorem x152LLLRR_head : rootCheck sector152.left 24576 8192 x152.left.left.left.right.right = true := by decide +kernel
theorem y104L_head : rootCheck sector104.right 0 131072 y104.left = true := by decide +kernel
theorem y104LLLLR_head : rootCheck sector104.right 8192 8192 y104.left.left.left.left.right = true := by decide +kernel
theorem x136LLRR_head : rootCheck sector136.left 49152 16384 x136.left.left.right.right = true := by decide +kernel
theorem x136LLLLR_head : rootCheck sector136.left 8192 8192 x136.left.left.left.left.right = true := by decide +kernel
theorem y88LLLLR_head : rootCheck sector88.right 8192 8192 y88.left.left.left.left.right = true := by decide +kernel
theorem x120LL_head : rootCheck sector120.left 0 65536 x120.left.left = true := by decide +kernel
theorem tiles120AAAA_ok : tiles120AAAA.ok sector120 0 0 16384 x120.left.left.left.left y120.left.left.left.left = true := by decide +kernel
theorem x104LR_head : rootCheck sector104.left 65536 65536 x104.left.right = true := by decide +kernel
theorem x104LRLR_head : rootCheck sector104.left 81920 16384 x104.left.right.left.right = true := by decide +kernel
theorem x104LLLRL_head : rootCheck sector104.left 16384 8192 x104.left.left.left.right.left = true := by decide +kernel
theorem x88LR_head : rootCheck sector88.left 65536 65536 x88.left.right = true := by decide +kernel
theorem x88LLL_head : rootCheck sector88.left 0 32768 x88.left.left.left = true := by decide +kernel
theorem x72LRR_head : rootCheck sector72.left 98304 32768 x72.left.right.right = true := by decide +kernel
theorem tiles104ABBA_ok : tiles104ABBA.ok sector104 65536 32768 16384 x104.left.right.left.left y104.left.left.right.left = true := by decide +kernel
theorem tiles152AACBA_ok : tiles152AACBA.ok sector152 49152 32768 8192 x152.left.left.right.right.left y152.left.left.right.left.left = true := by decide +kernel
theorem x40L_head : rootCheck sector40.left 0 131072 x40.left = true := by decide +kernel
theorem x8_head : rootCheck sector8.left 0 262144 x8 = true := by decide +kernel
theorem tiles152AACAA_ok : tiles152AACAA.ok sector152 32768 32768 8192 x152.left.left.right.left.left y152.left.left.right.left.left = true := by decide +kernel
theorem tiles88ABAA_ok : tiles88ABAA.ok sector88 65536 0 16384 x88.left.right.left.left y88.left.left.left.left = true := by decide +kernel
theorem tiles72AABD_ok : tiles72AABD.ok sector72 49152 16384 16384 x72.left.left.right.right y72.left.left.left.right = true := by decide +kernel
theorem tiles40ABB_ok : tiles40ABB.ok sector40 65536 32768 32768 x40.left.right.left y40.left.left.right = true := by decide +kernel
theorem tiles152AACBC_ok : tiles152AACBC.ok sector152 57344 32768 8192 x152.left.left.right.right.right y152.left.left.right.left.left = true := by decide +kernel
theorem tiles136AACC_ok : tiles136AACC.ok sector136 49152 49152 16384 x136.left.left.right.right y136.left.left.right.right = true := by decide +kernel
theorem tiles136AAAACBB_ok : tiles136AAAACBB.ok sector136 12288 10240 2048 x136.left.left.left.left.right.right.left y136.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles120AABA_ok : tiles120AABA.ok sector120 32768 0 16384 x120.left.left.right.left y120.left.left.left.left = true := by decide +kernel
theorem tiles104ABBB_ok : tiles104ABBB.ok sector104 65536 49152 16384 x104.left.right.left.left y104.left.left.right.right = true := by decide +kernel
theorem y56R_ok : y56.right.ok sub120Knots samples sector56.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
