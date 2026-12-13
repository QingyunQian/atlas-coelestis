import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x159LLLLRRLL_ok : x159.left.left.left.left.right.right.left.left.ok sub120Knots samples sector159.left 12288 1024 = true := by decide +kernel
theorem y143LLRRL_ok : y143.left.left.right.right.left.ok sub120Knots samples sector143.right 49152 8192 = true := by decide +kernel
theorem y127LLLLRLR_ok : y127.left.left.left.left.right.left.right.ok sub120Knots samples sector127.right 10240 2048 = true := by decide +kernel
theorem y127LLRR_ok : y127.left.left.right.right.ok sub120Knots samples sector127.right 49152 16384 = true := by decide +kernel
theorem y111LLRLL_ok : y111.left.left.right.left.left.ok sub120Knots samples sector111.right 32768 8192 = true := by decide +kernel
theorem x143LRLLR_ok : x143.left.right.left.left.right.ok sub120Knots samples sector143.left 73728 8192 = true := by decide +kernel
theorem x79LRLR_ok : x79.left.right.left.right.ok sub120Knots samples sector79.left 81920 16384 = true := by decide +kernel
theorem x127LRLLR_ok : x127.left.right.left.left.right.ok sub120Knots samples sector127.left 73728 8192 = true := by decide +kernel
theorem y143LLLLRLRLR_ok : y143.left.left.left.left.right.left.right.left.right.ok sub120Knots samples sector143.right 10752 512 = true := by decide +kernel
theorem x95LLRLR_ok : x95.left.left.right.left.right.ok sub120Knots samples sector95.left 40960 8192 = true := by decide +kernel
theorem x95LRLLR_ok : x95.left.right.left.left.right.ok sub120Knots samples sector95.left 73728 8192 = true := by decide +kernel
theorem y47LLLL_ok : y47.left.left.left.left.ok sub120Knots samples sector47.right 0 16384 = true := by decide +kernel
theorem x79LLRR_ok : x79.left.left.right.right.ok sub120Knots samples sector79.left 49152 16384 = true := by decide +kernel
theorem sector79_ok : sector79.ok ends = true := by decide +kernel
theorem sector111_ok : sector111.ok ends = true := by decide +kernel
theorem x63LRLR_ok : x63.left.right.left.right.ok sub120Knots samples sector63.left 81920 16384 = true := by decide +kernel
theorem y159LLLLLR_ok : y159.left.left.left.left.left.right.ok sub120Knots samples sector159.right 4096 4096 = true := by decide +kernel
theorem tiles159AAACA_ok : tiles159AAACA.ok sector159 16384 16384 8192 x159.left.left.left.right.left y159.left.left.left.right.left = true := by decide +kernel
theorem x31LRLR_ok : x31.left.right.left.right.ok sub120Knots samples sector31.left 81920 16384 = true := by decide +kernel
theorem tiles159AAAACBBA_ok : tiles159AAAACBBA.ok sector159 12288 10240 1024 x159.left.left.left.left.right.right.left.left y159.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem y63LLR_ok : y63.left.left.right.ok sub120Knots samples sector63.right 32768 32768 = true := by decide +kernel
theorem tiles127AABBA_ok : tiles127AABBA.ok sector127 32768 16384 8192 x127.left.left.right.left.left y127.left.left.left.right.left = true := by decide +kernel
theorem tiles159AACAA_ok : tiles159AACAA.ok sector159 32768 32768 8192 x159.left.left.right.left.left y159.left.left.right.left.left = true := by decide +kernel
theorem tiles143AAACA_ok : tiles143AAACA.ok sector143 16384 16384 8192 x143.left.left.left.right.left y143.left.left.left.right.left = true := by decide +kernel
theorem tiles159AACAC_ok : tiles159AACAC.ok sector159 40960 40960 8192 x159.left.left.right.left.right y159.left.left.right.left.right = true := by decide +kernel
theorem y143R_ok : y143.right.ok sub120Knots samples sector143.right 131072 131072 = true := by decide +kernel
theorem y159LLRR_head : rootCheck sector159.right 49152 16384 y159.left.left.right.right = true := by decide +kernel
theorem y159LLLLRLR_head : rootCheck sector159.right 10240 2048 y159.left.left.left.left.right.left.right = true := by decide +kernel
theorem y143LLLR_head : rootCheck sector143.right 16384 16384 y143.left.left.left.right = true := by decide +kernel
theorem y127_head : rootCheck sector127.right 0 262144 y127 = true := by decide +kernel
theorem x159_head : rootCheck sector159.left 0 262144 x159 = true := by decide +kernel
theorem x159LLRLL_head : rootCheck sector159.left 32768 8192 x159.left.left.right.left.left = true := by decide +kernel
theorem x159LLLLLL_head : rootCheck sector159.left 0 4096 x159.left.left.left.left.left.left = true := by decide +kernel
theorem y111LLLLR_head : rootCheck sector111.right 8192 8192 y111.left.left.left.left.right = true := by decide +kernel
theorem x143LRLL_head : rootCheck sector143.left 65536 16384 x143.left.right.left.left = true := by decide +kernel
theorem x143LLLLR_head : rootCheck sector143.left 8192 8192 x143.left.left.left.left.right = true := by decide +kernel
theorem y95LLLLR_head : rootCheck sector95.right 8192 8192 y95.left.left.left.left.right = true := by decide +kernel
theorem x127LLR_head : rootCheck sector127.left 32768 32768 x127.left.left.right = true := by decide +kernel
theorem y79L_head : rootCheck sector79.right 0 131072 y79.left = true := by decide +kernel
theorem x111LRLL_head : rootCheck sector111.left 65536 16384 x111.left.right.left.left = true := by decide +kernel
theorem y63L_head : rootCheck sector63.right 0 131072 y63.left = true := by decide +kernel
theorem x95LRR_head : rootCheck sector95.left 98304 32768 x95.left.right.right = true := by decide +kernel
theorem x95LLLRRL_head : rootCheck sector95.left 24576 4096 x95.left.left.left.right.right.left = true := by decide +kernel
theorem y47LL_head : rootCheck sector47.right 0 65536 y47.left.left = true := by decide +kernel
theorem x79LRRL_head : rootCheck sector79.left 98304 16384 x79.left.right.right.left = true := by decide +kernel
theorem x63LR_head : rootCheck sector63.left 65536 65536 x63.left.right = true := by decide +kernel
theorem tiles127AAABBC_ok : tiles127AAABBC.ok sector127 20480 8192 4096 x127.left.left.left.right.left.right y127.left.left.left.left.right.left = true := by decide +kernel
theorem tiles95AAAA_ok : tiles95AAAA.ok sector95 0 0 16384 x95.left.left.left.left y95.left.left.left.left = true := by decide +kernel
theorem x31_head : rootCheck sector31.left 0 262144 x31 = true := by decide +kernel
theorem tiles143AAAACA_ok : tiles143AAAACA.ok sector143 8192 8192 4096 x143.left.left.left.left.right.left y143.left.left.left.left.right.left = true := by decide +kernel
theorem tiles95AAAC_ok : tiles95AAAC.ok sector95 16384 16384 16384 x95.left.left.left.right y95.left.left.left.right = true := by decide +kernel
theorem tiles79ABAA_ok : tiles79ABAA.ok sector79 65536 0 16384 x79.left.right.left.left y79.left.left.left.left = true := by decide +kernel
theorem tiles47ABB_ok : tiles47ABB.ok sector47 65536 32768 32768 x47.left.right.left y47.left.left.right = true := by decide +kernel
theorem tiles159ABBBA_ok : tiles159ABBBA.ok sector159 65536 49152 8192 x159.left.right.left.left.left y159.left.left.right.right.left = true := by decide +kernel
theorem tiles143ABBBB_ok : tiles143ABBBB.ok sector143 65536 57344 8192 x143.left.right.left.left.left y143.left.left.right.right.right = true := by decide +kernel
theorem tiles143AAAACBC_ok : tiles143AAAACBC.ok sector143 14336 8192 2048 x143.left.left.left.left.right.right.right y143.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles127AAABBB_ok : tiles127AAABBB.ok sector127 16384 12288 4096 x127.left.left.left.right.left.left y127.left.left.left.left.right.right = true := by decide +kernel
theorem tiles111AABC_ok : tiles111AABC.ok sector111 49152 0 16384 x111.left.left.right.right y111.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
