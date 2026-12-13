import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y159LLLLLLL_ok : y159.left.left.left.left.left.left.left.ok sub120Knots samples sector159.right 0 2048 = true := by decide +kernel
theorem y79LLLR_ok : y79.left.left.left.right.ok sub120Knots samples sector79.right 16384 16384 = true := by decide +kernel
theorem y159LLRLRL_ok : y159.left.left.right.left.right.left.ok sub120Knots samples sector159.right 40960 4096 = true := by decide +kernel
theorem y143LLLLL_ok : y143.left.left.left.left.left.ok sub120Knots samples sector143.right 0 8192 = true := by decide +kernel
theorem x127LLLRLLR_ok : x127.left.left.left.right.left.left.right.ok sub120Knots samples sector127.left 18432 2048 = true := by decide +kernel
theorem x143LRLR_ok : x143.left.right.left.right.ok sub120Knots samples sector143.left 81920 16384 = true := by decide +kernel
theorem x111LRLLR_ok : x111.left.right.left.left.right.ok sub120Knots samples sector111.left 73728 8192 = true := by decide +kernel
theorem x127LLRLL_ok : x127.left.left.right.left.left.ok sub120Knots samples sector127.left 32768 8192 = true := by decide +kernel
theorem y63LLLL_ok : y63.left.left.left.left.ok sub120Knots samples sector63.right 0 16384 = true := by decide +kernel
theorem x111LRLLL_ok : x111.left.right.left.left.left.ok sub120Knots samples sector111.left 65536 8192 = true := by decide +kernel
theorem x79LLRLL_ok : x79.left.left.right.left.left.ok sub120Knots samples sector79.left 32768 8192 = true := by decide +kernel
theorem x63LLRL_ok : x63.left.left.right.left.ok sub120Knots samples sector63.left 32768 16384 = true := by decide +kernel
theorem y127LLLLRR_ok : y127.left.left.left.left.right.right.ok sub120Knots samples sector127.right 12288 4096 = true := by decide +kernel
theorem y111LLRR_ok : y111.left.left.right.right.ok sub120Knots samples sector111.right 49152 16384 = true := by decide +kernel
theorem sector15_ok : sector15.ok ends = true := by decide +kernel
theorem x159LLLLLLR_ok : x159.left.left.left.left.left.left.right.ok sub120Knots samples sector159.left 2048 2048 = true := by decide +kernel
theorem x143LRR_ok : x143.left.right.right.ok sub120Knots samples sector143.left 98304 32768 = true := by decide +kernel
theorem x47LRRR_ok : x47.left.right.right.right.ok sub120Knots samples sector47.left 114688 16384 = true := by decide +kernel
theorem y95LLLLL_ok : y95.left.left.left.left.left.ok sub120Knots samples sector95.right 0 8192 = true := by decide +kernel
theorem tiles159AAAACBBB_ok : tiles159AAAACBBB.ok sector159 12288 11264 1024 x159.left.left.left.left.right.right.left.left y159.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles79ABCB_ok : tiles79ABCB.ok sector79 98304 16384 16384 x79.left.right.right.left y79.left.left.left.right = true := by decide +kernel
theorem tiles95AABD_ok : tiles95AABD.ok sector95 49152 16384 16384 x95.left.left.right.right y95.left.left.left.right = true := by decide +kernel
theorem tiles143ABBBA_ok : tiles143ABBBA.ok sector143 65536 49152 8192 x143.left.right.left.left.left y143.left.left.right.right.left = true := by decide +kernel
theorem tiles95ABDAA_ok : tiles95ABDAA.ok sector95 98304 32768 8192 x95.left.right.right.left.left y95.left.left.right.left.left = true := by decide +kernel
theorem tiles95ABABD_ok : tiles95ABABD.ok sector95 73728 24576 8192 x95.left.right.left.left.right y95.left.left.left.right.right = true := by decide +kernel
theorem tiles111ABD_ok : tiles111ABD.ok sector111 98304 32768 32768 x111.left.right.right y111.left.left.right = true := by decide +kernel
theorem y159LLR_head : rootCheck sector159.right 32768 32768 y159.left.left.right = true := by decide +kernel
theorem y159LLLLRL_head : rootCheck sector159.right 8192 4096 y159.left.left.left.left.right.left = true := by decide +kernel
theorem y143LLL_head : rootCheck sector143.right 0 32768 y143.left.left.left = true := by decide +kernel
theorem tiles111ABBCD_ok : tiles111ABBCD.ok sector111 90112 40960 8192 x111.left.right.left.right.right y111.left.left.right.left.right = true := by decide +kernel
theorem y127LLLLRL_head : rootCheck sector127.right 8192 4096 y127.left.left.left.left.right.left = true := by decide +kernel
theorem x159LLRLR_head : rootCheck sector159.left 40960 8192 x159.left.left.right.left.right = true := by decide +kernel
theorem x159LLLLL_head : rootCheck sector159.left 0 8192 x159.left.left.left.left.left = true := by decide +kernel
theorem y111LLLL_head : rootCheck sector111.right 0 16384 y111.left.left.left.left = true := by decide +kernel
theorem x143LRL_head : rootCheck sector143.left 65536 32768 x143.left.right.left = true := by decide +kernel
theorem x143LLLL_head : rootCheck sector143.left 0 16384 x143.left.left.left.left = true := by decide +kernel
theorem y95LLLL_head : rootCheck sector95.right 0 16384 y95.left.left.left.left = true := by decide +kernel
theorem x127LL_head : rootCheck sector127.left 0 65536 x127.left.left = true := by decide +kernel
theorem y79_head : rootCheck sector79.right 0 262144 y79 = true := by decide +kernel
theorem x111LR_head : rootCheck sector111.left 65536 65536 x111.left.right = true := by decide +kernel
theorem x111LLLR_head : rootCheck sector111.left 16384 16384 x111.left.left.left.right = true := by decide +kernel
theorem x95_head : rootCheck sector95.left 0 262144 x95 = true := by decide +kernel
theorem x95LL_head : rootCheck sector95.left 0 65536 x95.left.left = true := by decide +kernel
theorem y47LLR_ok : y47.left.left.right.ok sub120Knots samples sector47.right 32768 32768 = true := by decide +kernel
theorem x79LRL_head : rootCheck sector79.left 65536 32768 x79.left.right.left = true := by decide +kernel
theorem x63LRR_head : rootCheck sector63.left 98304 32768 x63.left.right.right = true := by decide +kernel
theorem tiles143B_ok : tiles143B.ok sector143 131072 0 131072 x143.right y143.left = true := by decide +kernel
theorem x47L_head : rootCheck sector47.left 0 131072 x47.left = true := by decide +kernel
theorem x31LRL_head : rootCheck sector31.left 65536 32768 x31.left.right.left = true := by decide +kernel
theorem tiles95C_ok : tiles95C.ok sector95 131072 131072 131072 x95.right y95.right = true := by decide +kernel
theorem tiles95ABDD_ok : tiles95ABDD.ok sector95 114688 49152 16384 x95.left.right.right.right y95.left.left.right.right = true := by decide +kernel
theorem tiles95AAABDD_ok : tiles95AAABDD.ok sector95 28672 12288 4096 x95.left.left.left.right.right.right y95.left.left.left.left.right.right = true := by decide +kernel
theorem tiles79AAC_ok : tiles79AAC.ok sector79 32768 32768 32768 x79.left.left.right y79.left.left.right = true := by decide +kernel
theorem tiles31C_ok : tiles31C.ok sector31 131072 131072 131072 x31.right y31.right = true := by decide +kernel
theorem tiles159ABBA_ok : tiles159ABBA.ok sector159 65536 32768 16384 x159.left.right.left.left y159.left.left.right.left = true := by decide +kernel
theorem tiles143ABA_ok : tiles143ABA.ok sector143 65536 0 32768 x143.left.right.left y143.left.left.left = true := by decide +kernel
theorem tiles127C_ok : tiles127C.ok sector127 131072 131072 131072 x127.right y127.right = true := by decide +kernel
theorem tiles127AAABA_ok : tiles127AAABA.ok sector127 16384 0 8192 x127.left.left.left.right.left y127.left.left.left.left.left = true := by decide +kernel
theorem tiles111AAAC_ok : tiles111AAAC.ok sector111 16384 16384 16384 x111.left.left.left.right y111.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
