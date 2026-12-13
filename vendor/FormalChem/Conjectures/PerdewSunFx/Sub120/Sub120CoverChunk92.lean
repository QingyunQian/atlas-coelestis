import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x159LRLLL_ok : x159.left.right.left.left.left.ok sub120Knots samples sector159.left 65536 8192 = true := by decide +kernel
theorem x143LRLLL_ok : x143.left.right.left.left.left.ok sub120Knots samples sector143.left 65536 8192 = true := by decide +kernel
theorem x159LLLRLR_ok : x159.left.left.left.right.left.right.ok sub120Knots samples sector159.left 20480 4096 = true := by decide +kernel
theorem y127LLLRR_ok : y127.left.left.left.right.right.ok sub120Knots samples sector127.right 24576 8192 = true := by decide +kernel
theorem y127LLLLRLL_ok : y127.left.left.left.left.right.left.left.ok sub120Knots samples sector127.right 8192 2048 = true := by decide +kernel
theorem x159LLLRLL_ok : x159.left.left.left.right.left.left.ok sub120Knots samples sector159.left 16384 4096 = true := by decide +kernel
theorem x127LLRLR_ok : x127.left.left.right.left.right.ok sub120Knots samples sector127.left 40960 8192 = true := by decide +kernel
theorem x143LLLLRRL_ok : x143.left.left.left.left.right.right.left.ok sub120Knots samples sector143.left 12288 2048 = true := by decide +kernel
theorem x143LLLRLR_ok : x143.left.left.left.right.left.right.ok sub120Knots samples sector143.left 20480 4096 = true := by decide +kernel
theorem x111LLRRL_ok : x111.left.left.right.right.left.ok sub120Knots samples sector111.left 49152 8192 = true := by decide +kernel
theorem x95LLLRRR_ok : x95.left.left.left.right.right.right.ok sub120Knots samples sector95.left 28672 4096 = true := by decide +kernel
theorem x127LLLRLR_ok : x127.left.left.left.right.left.right.ok sub120Knots samples sector127.left 20480 4096 = true := by decide +kernel
theorem x79LRLL_ok : x79.left.right.left.left.ok sub120Knots samples sector79.left 65536 16384 = true := by decide +kernel
theorem x127R_ok : x127.right.ok sub120Knots samples sector127.left 131072 131072 = true := by decide +kernel
theorem sector31_ok : sector31.ok ends = true := by decide +kernel
theorem x159LLLLRRR_ok : x159.left.left.left.left.right.right.right.ok sub120Knots samples sector159.left 14336 2048 = true := by decide +kernel
theorem x31LRR_ok : x31.left.right.right.ok sub120Knots samples sector31.left 98304 32768 = true := by decide +kernel
theorem x47LRRL_ok : x47.left.right.right.left.ok sub120Knots samples sector47.left 98304 16384 = true := by decide +kernel
theorem x79LLRLR_ok : x79.left.left.right.left.right.ok sub120Knots samples sector79.left 40960 8192 = true := by decide +kernel
theorem tiles95AAABDA_ok : tiles95AAABDA.ok sector95 24576 8192 4096 x95.left.left.left.right.right.left y95.left.left.left.left.right.left = true := by decide +kernel
theorem x31LL_ok : x31.left.left.ok sub120Knots samples sector31.left 0 65536 = true := by decide +kernel
theorem tiles159AAAACC_ok : tiles159AAAACC.ok sector159 12288 12288 4096 x159.left.left.left.left.right.right y159.left.left.left.left.right.right = true := by decide +kernel
theorem tiles15_ok : tiles15.ok sector15 0 0 262144 x15 y15 = true := by decide +kernel
theorem tiles111ABBA_ok : tiles111ABBA.ok sector111 65536 32768 16384 x111.left.right.left.left y111.left.left.right.left = true := by decide +kernel
theorem tiles127AAABD_ok : tiles127AAABD.ok sector127 24576 8192 8192 x127.left.left.left.right.right y127.left.left.left.left.right = true := by decide +kernel
theorem tiles159ABBBBD_ok : tiles159ABBBBD.ok sector159 69632 61440 4096 x159.left.right.left.left.left.right y159.left.left.right.right.right.right = true := by decide +kernel
theorem tiles47B_ok : tiles47B.ok sector47 131072 0 131072 x47.right y47.left = true := by decide +kernel
theorem y159LLL_head : rootCheck sector159.right 0 32768 y159.left.left.left = true := by decide +kernel
theorem y143L_head : rootCheck sector143.right 0 131072 y143.left = true := by decide +kernel
theorem y143LLLLRLR_head : rootCheck sector143.right 10240 2048 y143.left.left.left.left.right.left.right = true := by decide +kernel
theorem y127LLRL_head : rootCheck sector127.right 32768 16384 y127.left.left.right.left = true := by decide +kernel
theorem x159LRLL_head : rootCheck sector159.left 65536 16384 x159.left.right.left.left = true := by decide +kernel
theorem x159LLLL_head : rootCheck sector159.left 0 16384 x159.left.left.left.left = true := by decide +kernel
theorem y111LL_head : rootCheck sector111.right 0 65536 y111.left.left = true := by decide +kernel
theorem tiles143ABBD_ok : tiles143ABBD.ok sector143 81920 49152 16384 x143.left.right.left.right y143.left.left.right.right = true := by decide +kernel
theorem x143LLRLR_head : rootCheck sector143.left 40960 8192 x143.left.left.right.left.right = true := by decide +kernel
theorem y95L_head : rootCheck sector95.right 0 131072 y95.left = true := by decide +kernel
theorem x127LR_head : rootCheck sector127.left 65536 65536 x127.left.right = true := by decide +kernel
theorem x127LLLRL_head : rootCheck sector127.left 16384 8192 x127.left.left.left.right.left = true := by decide +kernel
theorem x111_head : rootCheck sector111.left 0 262144 x111 = true := by decide +kernel
theorem x111LLRL_head : rootCheck sector111.left 32768 16384 x111.left.left.right.left = true := by decide +kernel
theorem tiles95AABB_ok : tiles95AABB.ok sector95 32768 16384 16384 x95.left.left.right.left y95.left.left.left.right = true := by decide +kernel
theorem x95LLL_head : rootCheck sector95.left 0 32768 x95.left.left.left = true := by decide +kernel
theorem tiles111AABA_ok : tiles111AABA.ok sector111 32768 0 16384 x111.left.left.right.left y111.left.left.left.left = true := by decide +kernel
theorem tiles143ABBA_ok : tiles143ABBA.ok sector143 65536 32768 16384 x143.left.right.left.left y143.left.left.right.left = true := by decide +kernel
theorem tiles79AABC_ok : tiles79AABC.ok sector79 49152 0 16384 x79.left.left.right.right y79.left.left.left.left = true := by decide +kernel
theorem tiles79AABD_ok : tiles79AABD.ok sector79 49152 16384 16384 x79.left.left.right.right y79.left.left.left.right = true := by decide +kernel
theorem tiles111AABDA_ok : tiles111AABDA.ok sector111 49152 16384 8192 x111.left.left.right.right.left y111.left.left.left.right.left = true := by decide +kernel
theorem tiles79ABCD_ok : tiles79ABCD.ok sector79 114688 16384 16384 x79.left.right.right.right y79.left.left.left.right = true := by decide +kernel
theorem tiles143AAAACBB_ok : tiles143AAAACBB.ok sector143 12288 10240 2048 x143.left.left.left.left.right.right.left y143.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles95AABC_ok : tiles95AABC.ok sector95 49152 0 16384 x95.left.left.right.right y95.left.left.left.left = true := by decide +kernel
theorem tiles79ABAC_ok : tiles79ABAC.ok sector79 81920 0 16384 x79.left.right.left.right y79.left.left.left.left = true := by decide +kernel
theorem tiles47ABD_ok : tiles47ABD.ok sector47 98304 32768 32768 x47.left.right.right y47.left.left.right = true := by decide +kernel
theorem tiles159ABBBC_ok : tiles159ABBBC.ok sector159 73728 49152 8192 x159.left.right.left.left.right y159.left.left.right.right.left = true := by decide +kernel
theorem tiles143ABBC_ok : tiles143ABBC.ok sector143 81920 32768 16384 x143.left.right.left.right y143.left.left.right.left = true := by decide +kernel
theorem tiles143AAAACC_ok : tiles143AAAACC.ok sector143 12288 12288 4096 x143.left.left.left.left.right.right y143.left.left.left.left.right.right = true := by decide +kernel
theorem tiles127AAABC_ok : tiles127AAABC.ok sector127 24576 0 8192 x127.left.left.left.right.right y127.left.left.left.left.left = true := by decide +kernel
theorem tiles111AABDC_ok : tiles111AABDC.ok sector111 57344 16384 8192 x111.left.left.right.right.right y111.left.left.left.right.left = true := by decide +kernel
theorem y47LR_ok : y47.left.right.ok sub120Knots samples sector47.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
