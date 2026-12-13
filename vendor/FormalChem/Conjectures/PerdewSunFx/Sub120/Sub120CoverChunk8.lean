import Conjectures.PerdewSunFx.Sub120.Sub120CoverData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y152LLLLL_ok : y152.left.left.left.left.left.ok sub120Knots samples sector152.right 0 8192 = true := by decide +kernel
theorem x152LLRLRL_ok : x152.left.left.right.left.right.left.ok sub120Knots samples sector152.left 40960 4096 = true := by decide +kernel
theorem y120LLLLRLR_ok : y120.left.left.left.left.right.left.right.ok sub120Knots samples sector120.right 10240 2048 = true := by decide +kernel
theorem y152LLRLR_ok : y152.left.left.right.left.right.ok sub120Knots samples sector152.right 40960 8192 = true := by decide +kernel
theorem y120LLRLL_ok : y120.left.left.right.left.left.ok sub120Knots samples sector120.right 32768 8192 = true := by decide +kernel
theorem x152LLRRL_ok : x152.left.left.right.right.left.ok sub120Knots samples sector152.left 49152 8192 = true := by decide +kernel
theorem x136LLLRR_ok : x136.left.left.left.right.right.ok sub120Knots samples sector136.left 24576 8192 = true := by decide +kernel
theorem x120LLRLL_ok : x120.left.left.right.left.left.ok sub120Knots samples sector120.left 32768 8192 = true := by decide +kernel
theorem x72R_ok : x72.right.ok sub120Knots samples sector72.left 131072 131072 = true := by decide +kernel
theorem x152LLRLRR_ok : x152.left.left.right.left.right.right.ok sub120Knots samples sector152.left 45056 4096 = true := by decide +kernel
theorem y136LR_ok : y136.left.right.ok sub120Knots samples sector136.right 65536 65536 = true := by decide +kernel
theorem x136LLRRLL_ok : x136.left.left.right.right.left.left.ok sub120Knots samples sector136.left 49152 4096 = true := by decide +kernel
theorem x88R_ok : x88.right.ok sub120Knots samples sector88.left 131072 131072 = true := by decide +kernel
theorem x120R_ok : x120.right.ok sub120Knots samples sector120.left 131072 131072 = true := by decide +kernel
theorem sector72_ok : sector72.ok ends = true := by decide +kernel
theorem x136LLLLL_ok : x136.left.left.left.left.left.ok sub120Knots samples sector136.left 0 8192 = true := by decide +kernel
theorem x56LRLL_ok : x56.left.right.left.left.ok sub120Knots samples sector56.left 65536 16384 = true := by decide +kernel
theorem tiles136AAABB_ok : tiles136AAABB.ok sector136 16384 8192 8192 x136.left.left.left.right.left y136.left.left.left.left.right = true := by decide +kernel
theorem x24R_ok : x24.right.ok sub120Knots samples sector24.left 131072 131072 = true := by decide +kernel
theorem tiles136AAAACBD_ok : tiles136AAAACBD.ok sector136 14336 10240 2048 x136.left.left.left.left.right.right.right y136.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles104AAABD_ok : tiles104AAABD.ok sector104 24576 8192 8192 x104.left.left.left.right.right y104.left.left.left.left.right = true := by decide +kernel
theorem tiles104ABD_ok : tiles104ABD.ok sector104 98304 32768 32768 x104.left.right.right y104.left.left.right = true := by decide +kernel
theorem tiles120ABBC_ok : tiles120ABBC.ok sector120 81920 32768 16384 x120.left.right.left.right y120.left.left.right.left = true := by decide +kernel
theorem tiles152AAAB_ok : tiles152AAAB.ok sector152 16384 0 16384 x152.left.left.left.right y152.left.left.left.left = true := by decide +kernel
theorem tiles56ABA_ok : tiles56ABA.ok sector56 65536 0 32768 x56.left.right.left y56.left.left.left = true := by decide +kernel
theorem tiles88ABADB_ok : tiles88ABADB.ok sector88 81920 24576 8192 x88.left.right.left.right.left y88.left.left.left.right.right = true := by decide +kernel
theorem tiles56B_ok : tiles56B.ok sector56 131072 0 131072 x56.right y56.left = true := by decide +kernel
theorem tiles152AACC_ok : tiles152AACC.ok sector152 49152 49152 16384 x152.left.left.right.right y152.left.left.right.right = true := by decide +kernel
theorem y152LLLRL_head : rootCheck sector152.right 16384 8192 y152.left.left.left.right.left = true := by decide +kernel
theorem y136LLRL_head : rootCheck sector136.right 32768 16384 y136.left.left.right.left = true := by decide +kernel
theorem tiles72ABAD_ok : tiles72ABAD.ok sector72 81920 16384 16384 x72.left.right.left.right y72.left.left.left.right = true := by decide +kernel
theorem y120LLLLRL_head : rootCheck sector120.right 8192 4096 y120.left.left.left.left.right.left = true := by decide +kernel
theorem x152LRLL_head : rootCheck sector152.left 65536 16384 x152.left.right.left.left = true := by decide +kernel
theorem x152LLLL_head : rootCheck sector152.left 0 16384 x152.left.left.left.left = true := by decide +kernel
theorem y104LL_head : rootCheck sector104.right 0 65536 y104.left.left = true := by decide +kernel
theorem y104LLLLRL_head : rootCheck sector104.right 8192 4096 y104.left.left.left.left.right.left = true := by decide +kernel
theorem x136LLRRR_head : rootCheck sector136.left 57344 8192 x136.left.left.right.right.right = true := by decide +kernel
theorem x136LLLLRR_head : rootCheck sector136.left 12288 4096 x136.left.left.left.left.right.right = true := by decide +kernel
theorem tiles72AABC_ok : tiles72AABC.ok sector72 49152 0 16384 x72.left.left.right.right y72.left.left.left.left = true := by decide +kernel
theorem x120LLR_head : rootCheck sector120.left 32768 32768 x120.left.left.right = true := by decide +kernel
theorem y72_head : rootCheck sector72.right 0 262144 y72 = true := by decide +kernel
theorem y72LLL_head : rootCheck sector72.right 0 32768 y72.left.left.left = true := by decide +kernel
theorem x104LLRR_head : rootCheck sector104.left 49152 16384 x104.left.left.right.right = true := by decide +kernel
theorem y56L_head : rootCheck sector56.right 0 131072 y56.left = true := by decide +kernel
theorem x88LRR_head : rootCheck sector88.left 98304 32768 x88.left.right.right = true := by decide +kernel
theorem x88LLLR_head : rootCheck sector88.left 16384 16384 x88.left.left.left.right = true := by decide +kernel
theorem x72LRL_head : rootCheck sector72.left 65536 32768 x72.left.right.left = true := by decide +kernel
theorem x56_head : rootCheck sector56.left 0 262144 x56 = true := by decide +kernel
theorem x56LRR_head : rootCheck sector56.left 98304 32768 x56.left.right.right = true := by decide +kernel
theorem x40LR_head : rootCheck sector40.left 65536 65536 x40.left.right = true := by decide +kernel
theorem tiles136AABD_ok : tiles136AABD.ok sector136 49152 16384 16384 x136.left.left.right.right y136.left.left.left.right = true := by decide +kernel
theorem tiles136ABD_ok : tiles136ABD.ok sector136 98304 32768 32768 x136.left.right.right y136.left.left.right = true := by decide +kernel
theorem tiles88AAC_ok : tiles88AAC.ok sector88 32768 32768 32768 x88.left.left.right y88.left.left.right = true := by decide +kernel
theorem tiles72AABB_ok : tiles72AABB.ok sector72 32768 16384 16384 x72.left.left.right.left y72.left.left.left.right = true := by decide +kernel
theorem tiles24C_ok : tiles24C.ok sector24 131072 131072 131072 x24.right y24.right = true := by decide +kernel
theorem tiles152AACAC_ok : tiles152AACAC.ok sector152 40960 40960 8192 x152.left.left.right.left.right y152.left.left.right.left.right = true := by decide +kernel
theorem tiles136AACBB_ok : tiles136AACBB.ok sector136 49152 40960 8192 x136.left.left.right.right.left y136.left.left.right.left.right = true := by decide +kernel
theorem tiles136AAAACA_ok : tiles136AAAACA.ok sector136 8192 8192 4096 x136.left.left.left.left.right.left y136.left.left.left.left.right.left = true := by decide +kernel
theorem tiles120AAABC_ok : tiles120AAABC.ok sector120 24576 0 8192 x120.left.left.left.right.right y120.left.left.left.left.left = true := by decide +kernel
theorem tiles104AAC_ok : tiles104AAC.ok sector104 32768 32768 32768 x104.left.left.right y104.left.left.right = true := by decide +kernel
theorem y56LR_ok : y56.left.right.ok sub120Knots samples sector56.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
