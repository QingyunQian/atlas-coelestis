import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x152LLLLRRLR_ok : x152.left.left.left.left.right.right.left.right.ok sub120Knots samples sector152.left 13312 1024 = true := by decide +kernel
theorem y136LLRLRL_ok : y136.left.left.right.left.right.left.ok sub120Knots samples sector136.right 40960 4096 = true := by decide +kernel
theorem y136LLLLRLRL_ok : y136.left.left.left.left.right.left.right.left.ok sub120Knots samples sector136.right 10240 1024 = true := by decide +kernel
theorem x136LRLR_ok : x136.left.right.left.right.ok sub120Knots samples sector136.left 81920 16384 = true := by decide +kernel
theorem y136LLLRL_ok : y136.left.left.left.right.left.ok sub120Knots samples sector136.right 16384 8192 = true := by decide +kernel
theorem x104LLLRLRR_ok : x104.left.left.left.right.left.right.right.ok sub120Knots samples sector104.left 22528 2048 = true := by decide +kernel
theorem x136LLRLL_ok : x136.left.left.right.left.left.ok sub120Knots samples sector136.left 32768 8192 = true := by decide +kernel
theorem x120LLRLR_ok : x120.left.left.right.left.right.ok sub120Knots samples sector120.left 40960 8192 = true := by decide +kernel
theorem y104LLRLR_ok : y104.left.left.right.left.right.ok sub120Knots samples sector104.right 40960 8192 = true := by decide +kernel
theorem x104LRLRL_ok : x104.left.right.left.right.left.ok sub120Knots samples sector104.left 81920 8192 = true := by decide +kernel
theorem x88LLLRRR_ok : x88.left.left.left.right.right.right.ok sub120Knots samples sector88.left 28672 4096 = true := by decide +kernel
theorem y120LLLLL_ok : y120.left.left.left.left.left.ok sub120Knots samples sector120.right 0 8192 = true := by decide +kernel
theorem x88LLLRRL_ok : x88.left.left.left.right.right.left.ok sub120Knots samples sector88.left 24576 4096 = true := by decide +kernel
theorem x104R_ok : x104.right.ok sub120Knots samples sector104.left 131072 131072 = true := by decide +kernel
theorem sector152_ok : sector152.ok ends = true := by decide +kernel
theorem x40R_ok : x40.right.ok sub120Knots samples sector40.left 131072 131072 = true := by decide +kernel
theorem x136LLLRLR_ok : x136.left.left.left.right.left.right.ok sub120Knots samples sector136.left 20480 4096 = true := by decide +kernel
theorem x104LLLRLRL_ok : x104.left.left.left.right.left.right.left.ok sub120Knots samples sector104.left 20480 2048 = true := by decide +kernel
theorem x136LLLLRRL_ok : x136.left.left.left.left.right.right.left.ok sub120Knots samples sector136.left 12288 2048 = true := by decide +kernel
theorem x40LL_ok : x40.left.left.ok sub120Knots samples sector40.left 0 65536 = true := by decide +kernel
theorem tiles104AAABB_ok : tiles104AAABB.ok sector104 16384 8192 8192 x104.left.left.left.right.left y104.left.left.left.left.right = true := by decide +kernel
theorem x136LLLLRL_ok : x136.left.left.left.left.right.left.ok sub120Knots samples sector136.left 8192 4096 = true := by decide +kernel
theorem tiles72AABA_ok : tiles72AABA.ok sector72 32768 0 16384 x72.left.left.right.left y72.left.left.left.left = true := by decide +kernel
theorem tiles120AAABD_ok : tiles120AAABD.ok sector120 24576 8192 8192 x120.left.left.left.right.right y120.left.left.left.left.right = true := by decide +kernel
theorem tiles40ABC_ok : tiles40ABC.ok sector40 98304 0 32768 x40.left.right.right y40.left.left.left = true := by decide +kernel
theorem tiles88AABD_ok : tiles88AABD.ok sector88 49152 16384 16384 x88.left.left.right.right y88.left.left.left.right = true := by decide +kernel
theorem tiles104ABBCC_ok : tiles104ABBCC.ok sector104 90112 32768 8192 x104.left.right.left.right.right y104.left.left.right.left.left = true := by decide +kernel
theorem y152_head : rootCheck sector152.right 0 262144 y152 = true := by decide +kernel
theorem y152LLRLL_head : rootCheck sector152.right 32768 8192 y152.left.left.right.left.left = true := by decide +kernel
theorem y136L_head : rootCheck sector136.right 0 131072 y136.left = true := by decide +kernel
theorem y136LLLLR_head : rootCheck sector136.right 8192 8192 y136.left.left.left.left.right = true := by decide +kernel
theorem y120LLLR_head : rootCheck sector120.right 16384 16384 y120.left.left.left.right = true := by decide +kernel
theorem x152L_head : rootCheck sector152.left 0 131072 x152.left = true := by decide +kernel
theorem x152LLL_head : rootCheck sector152.left 0 32768 x152.left.left.left = true := by decide +kernel
theorem tiles120ABBD_ok : tiles120ABBD.ok sector120 81920 49152 16384 x120.left.right.left.right y120.left.left.right.right = true := by decide +kernel
theorem x136LRL_head : rootCheck sector136.left 65536 32768 x136.left.right.left = true := by decide +kernel
theorem x136LLLR_head : rootCheck sector136.left 16384 16384 x136.left.left.left.right = true := by decide +kernel
theorem tiles152AAAACC_ok : tiles152AAAACC.ok sector152 12288 12288 4096 x152.left.left.left.left.right.right y152.left.left.left.left.right.right = true := by decide +kernel
theorem y88LL_head : rootCheck sector88.right 0 65536 y88.left.left = true := by decide +kernel
theorem x120LRL_head : rootCheck sector120.left 65536 32768 x120.left.right.left = true := by decide +kernel
theorem x120LLLRL_head : rootCheck sector120.left 16384 8192 x120.left.left.left.right.left = true := by decide +kernel
theorem tiles120AAC_ok : tiles120AAC.ok sector120 32768 32768 32768 x120.left.left.right y120.left.left.right = true := by decide +kernel
theorem x104LLR_head : rootCheck sector104.left 32768 32768 x104.left.left.right = true := by decide +kernel
theorem y56_head : rootCheck sector56.right 0 262144 y56 = true := by decide +kernel
theorem tiles136AAAACBA_ok : tiles136AAAACBA.ok sector136 12288 8192 2048 x136.left.left.left.left.right.right.left y136.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles136AC_ok : tiles136AC.ok sector136 65536 65536 65536 x136.left.right y136.left.right = true := by decide +kernel
theorem tiles120B_ok : tiles120B.ok sector120 131072 0 131072 x120.right y120.left = true := by decide +kernel
theorem tiles136B_ok : tiles136B.ok sector136 131072 0 131072 x136.right y136.left = true := by decide +kernel
theorem x56LLR_head : rootCheck sector56.left 32768 32768 x56.left.left.right = true := by decide +kernel
theorem x24L_head : rootCheck sector24.left 0 131072 x24.left = true := by decide +kernel
theorem tiles72ABAA_ok : tiles72ABAA.ok sector72 65536 0 16384 x72.left.right.left.left y72.left.left.left.left = true := by decide +kernel
theorem tiles88AC_ok : tiles88AC.ok sector88 65536 65536 65536 x88.left.right y88.left.right = true := by decide +kernel
theorem tiles88ABADA_ok : tiles88ABADA.ok sector88 81920 16384 8192 x88.left.right.left.right.left y88.left.left.left.right.left = true := by decide +kernel
theorem tiles72ABAC_ok : tiles72ABAC.ok sector72 81920 0 16384 x72.left.right.left.right y72.left.left.left.left = true := by decide +kernel
theorem tiles40AC_ok : tiles40AC.ok sector40 65536 65536 65536 x40.left.right y40.left.right = true := by decide +kernel
theorem tiles152ABBA_ok : tiles152ABBA.ok sector152 65536 32768 16384 x152.left.right.left.left y152.left.left.right.left = true := by decide +kernel
theorem tiles136ABBC_ok : tiles136ABBC.ok sector136 81920 32768 16384 x136.left.right.left.right y136.left.left.right.left = true := by decide +kernel
theorem tiles136AAABA_ok : tiles136AAABA.ok sector136 16384 0 8192 x136.left.left.left.right.left y136.left.left.left.left.left = true := by decide +kernel
theorem tiles120AABC_ok : tiles120AABC.ok sector120 49152 0 16384 x120.left.left.right.right y120.left.left.left.left = true := by decide +kernel
theorem tiles104ABBD_ok : tiles104ABBD.ok sector104 81920 49152 16384 x104.left.right.left.right y104.left.left.right.right = true := by decide +kernel
theorem y72R_ok : y72.right.ok sub120Knots samples sector72.right 131072 131072 = true := by decide +kernel
theorem y104R_ok : y104.right.ok sub120Knots samples sector104.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
