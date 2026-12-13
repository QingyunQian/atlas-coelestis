import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x152LLLLL_ok : x152.left.left.left.left.left.ok sub120Knots samples sector152.left 0 8192 = true := by decide +kernel
theorem y152LLRLLL_ok : y152.left.left.right.left.left.left.ok sub120Knots samples sector152.right 32768 4096 = true := by decide +kernel
theorem y136LLRLLL_ok : y136.left.left.right.left.left.left.ok sub120Knots samples sector136.right 32768 4096 = true := by decide +kernel
theorem y104LLLRL_ok : y104.left.left.left.right.left.ok sub120Knots samples sector104.right 16384 8192 = true := by decide +kernel
theorem y136LLLRR_ok : y136.left.left.left.right.right.ok sub120Knots samples sector136.right 24576 8192 = true := by decide +kernel
theorem y88LLLLRL_ok : y88.left.left.left.left.right.left.ok sub120Knots samples sector88.right 8192 4096 = true := by decide +kernel
theorem x120LLLRR_ok : x120.left.left.left.right.right.ok sub120Knots samples sector120.left 24576 8192 = true := by decide +kernel
theorem x120LRLRL_ok : x120.left.right.left.right.left.ok sub120Knots samples sector120.left 81920 8192 = true := by decide +kernel
theorem x104LLRLR_ok : x104.left.left.right.left.right.ok sub120Knots samples sector104.left 40960 8192 = true := by decide +kernel
theorem x104LLRRL_ok : x104.left.left.right.right.left.ok sub120Knots samples sector104.left 49152 8192 = true := by decide +kernel
theorem x88LRRLL_ok : x88.left.right.right.left.left.ok sub120Knots samples sector88.left 98304 8192 = true := by decide +kernel
theorem y136LLRLLR_ok : y136.left.left.right.left.left.right.ok sub120Knots samples sector136.right 36864 4096 = true := by decide +kernel
theorem y56LLLR_ok : y56.left.left.left.right.ok sub120Knots samples sector56.right 16384 16384 = true := by decide +kernel
theorem x72LRLL_ok : x72.left.right.left.left.ok sub120Knots samples sector72.left 65536 16384 = true := by decide +kernel
theorem sector24_ok : sector24.ok ends = true := by decide +kernel
theorem x72LLRLL_ok : x72.left.left.right.left.left.ok sub120Knots samples sector72.left 32768 8192 = true := by decide +kernel
theorem x56LRLR_ok : x56.left.right.left.right.ok sub120Knots samples sector56.left 81920 16384 = true := by decide +kernel
theorem y104LLRR_ok : y104.left.left.right.right.ok sub120Knots samples sector104.right 49152 16384 = true := by decide +kernel
theorem x72LLL_ok : x72.left.left.left.ok sub120Knots samples sector72.left 0 32768 = true := by decide +kernel
theorem tiles136AAAACBC_ok : tiles136AAAACBC.ok sector136 14336 8192 2048 x136.left.left.left.left.right.right.right y136.left.left.left.left.right.left.left = true := by decide +kernel
theorem y104LR_ok : y104.left.right.ok sub120Knots samples sector104.right 65536 65536 = true := by decide +kernel
theorem y8_ok : y8.ok sub120Knots samples sector8.right 0 262144 = true := by decide +kernel
theorem x56LLL_ok : x56.left.left.left.ok sub120Knots samples sector56.left 0 32768 = true := by decide +kernel
theorem tiles120AAABBC_ok : tiles120AAABBC.ok sector120 20480 8192 4096 x120.left.left.left.right.left.right y120.left.left.left.left.right.left = true := by decide +kernel
theorem tiles136AABBD_ok : tiles136AABBD.ok sector136 40960 24576 8192 x136.left.left.right.left.right y136.left.left.left.right.right = true := by decide +kernel
theorem tiles104AABB_ok : tiles104AABB.ok sector104 32768 16384 16384 x104.left.left.right.left y104.left.left.left.right = true := by decide +kernel
theorem tiles152ABBBA_ok : tiles152ABBBA.ok sector152 65536 49152 8192 x152.left.right.left.left.left y152.left.left.right.right.left = true := by decide +kernel
theorem y152LLR_head : rootCheck sector152.right 32768 32768 y152.left.left.right = true := by decide +kernel
theorem y152LLLLRL_head : rootCheck sector152.right 8192 4096 y152.left.left.left.left.right.left = true := by decide +kernel
theorem y136LLL_head : rootCheck sector136.right 0 32768 y136.left.left.left = true := by decide +kernel
theorem y120LL_head : rootCheck sector120.right 0 65536 y120.left.left = true := by decide +kernel
theorem tiles152AAAACBA_ok : tiles152AAAACBA.ok sector152 12288 8192 2048 x152.left.left.left.left.right.right.left y152.left.left.left.left.right.left.left = true := by decide +kernel
theorem x152LLR_head : rootCheck sector152.left 32768 32768 x152.left.left.right = true := by decide +kernel
theorem x152LLLLRR_head : rootCheck sector152.left 12288 4096 x152.left.left.left.left.right.right = true := by decide +kernel
theorem y104LLRL_head : rootCheck sector104.right 32768 16384 y104.left.left.right.left = true := by decide +kernel
theorem x136LR_head : rootCheck sector136.left 65536 65536 x136.left.right = true := by decide +kernel
theorem x136LLL_head : rootCheck sector136.left 0 32768 x136.left.left.left = true := by decide +kernel
theorem y88LR_ok : y88.left.right.ok sub120Knots samples sector88.right 65536 65536 = true := by decide +kernel
theorem y88L_head : rootCheck sector88.right 0 131072 y88.left = true := by decide +kernel
theorem x120LR_head : rootCheck sector120.left 65536 65536 x120.left.right = true := by decide +kernel
theorem x120LLLR_head : rootCheck sector120.left 16384 16384 x120.left.left.left.right = true := by decide +kernel
theorem tiles152AACBD_ok : tiles152AACBD.ok sector152 57344 40960 8192 x152.left.left.right.right.right y152.left.left.right.left.right = true := by decide +kernel
theorem x104LL_head : rootCheck sector104.left 0 65536 x104.left.left = true := by decide +kernel
theorem tiles120AABBC_ok : tiles120AABBC.ok sector120 40960 16384 8192 x120.left.left.right.left.right y120.left.left.left.right.left = true := by decide +kernel
theorem x88LL_head : rootCheck sector88.left 0 65536 x88.left.left = true := by decide +kernel
theorem tiles88ABC_ok : tiles88ABC.ok sector88 98304 0 32768 x88.left.right.right y88.left.left.left = true := by decide +kernel
theorem tiles136AAAAA_ok : tiles136AAAAA.ok sector136 0 0 8192 x136.left.left.left.left.left y136.left.left.left.left.left = true := by decide +kernel
theorem tiles40AA_ok : tiles40AA.ok sector40 0 0 65536 x40.left.left y40.left.left = true := by decide +kernel
theorem tiles104AAAA_ok : tiles104AAAA.ok sector104 0 0 16384 x104.left.left.left.left y104.left.left.left.left = true := by decide +kernel
theorem x40_head : rootCheck sector40.left 0 262144 x40 = true := by decide +kernel
theorem tiles120AC_ok : tiles120AC.ok sector120 65536 65536 65536 x120.left.right y120.left.right = true := by decide +kernel
theorem tiles88ABDB_ok : tiles88ABDB.ok sector88 98304 49152 16384 x88.left.right.right.left y88.left.left.right.right = true := by decide +kernel
theorem tiles88AABB_ok : tiles88AABB.ok sector88 32768 16384 16384 x88.left.left.right.left y88.left.left.left.right = true := by decide +kernel
theorem tiles56C_ok : tiles56C.ok sector56 131072 131072 131072 x56.right y56.right = true := by decide +kernel
theorem tiles152ABD_ok : tiles152ABD.ok sector152 98304 32768 32768 x152.left.right.right y152.left.left.right = true := by decide +kernel
theorem tiles152AACABB_ok : tiles152AACABB.ok sector152 40960 36864 4096 x152.left.left.right.left.right.left y152.left.left.right.left.left.right = true := by decide +kernel
theorem tiles136AACA_ok : tiles136AACA.ok sector136 32768 32768 16384 x136.left.left.right.left y136.left.left.right.left = true := by decide +kernel
theorem tiles120C_ok : tiles120C.ok sector120 131072 131072 131072 x120.right y120.right = true := by decide +kernel
theorem tiles120AAABBB_ok : tiles120AAABBB.ok sector120 16384 12288 4096 x120.left.left.left.right.left.left y120.left.left.left.left.right.right = true := by decide +kernel
theorem tiles104AABDB_ok : tiles104AABDB.ok sector104 49152 24576 8192 x104.left.left.right.right.left y104.left.left.left.right.right = true := by decide +kernel
theorem y120R_ok : y120.right.ok sub120Knots samples sector120.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
