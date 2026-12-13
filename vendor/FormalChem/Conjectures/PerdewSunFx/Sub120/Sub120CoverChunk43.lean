import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x159LLLLLLL_ok : x159.left.left.left.left.left.left.left.ok sub120Knots samples sector159.left 0 2048 = true := by decide +kernel
theorem x159LLRLLR_ok : x159.left.left.right.left.left.right.ok sub120Knots samples sector159.left 36864 4096 = true := by decide +kernel
theorem x159LLLRR_ok : x159.left.left.left.right.right.ok sub120Knots samples sector159.left 24576 8192 = true := by decide +kernel
theorem x159LLLLRRLR_ok : x159.left.left.left.left.right.right.left.right.ok sub120Knots samples sector159.left 13312 1024 = true := by decide +kernel
theorem x127LLLL_ok : x127.left.left.left.left.ok sub120Knots samples sector127.left 0 16384 = true := by decide +kernel
theorem x143LLRRR_ok : x143.left.left.right.right.right.ok sub120Knots samples sector143.left 57344 8192 = true := by decide +kernel
theorem x143LLRLL_ok : x143.left.left.right.left.left.ok sub120Knots samples sector143.left 32768 8192 = true := by decide +kernel
theorem x127LRLLL_ok : x127.left.right.left.left.left.ok sub120Knots samples sector127.left 65536 8192 = true := by decide +kernel
theorem x143LLRLRR_ok : x143.left.left.right.left.right.right.ok sub120Knots samples sector143.left 45056 4096 = true := by decide +kernel
theorem x111LLRRR_ok : x111.left.left.right.right.right.ok sub120Knots samples sector111.left 57344 8192 = true := by decide +kernel
theorem x95LRLLL_ok : x95.left.right.left.left.left.ok sub120Knots samples sector95.left 65536 8192 = true := by decide +kernel
theorem x127LRLRR_ok : x127.left.right.left.right.right.ok sub120Knots samples sector127.left 90112 8192 = true := by decide +kernel
theorem x127LRR_ok : x127.left.right.right.ok sub120Knots samples sector127.left 98304 32768 = true := by decide +kernel
theorem sector95_ok : sector95.ok ends = true := by decide +kernel
theorem sector159_ok : sector159.ok ends = true := by decide +kernel
theorem y111LLLLL_ok : y111.left.left.left.left.left.ok sub120Knots samples sector111.right 0 8192 = true := by decide +kernel
theorem x63LRLL_ok : x63.left.right.left.left.ok sub120Knots samples sector63.left 65536 16384 = true := by decide +kernel
theorem x47LRLL_ok : x47.left.right.left.left.ok sub120Knots samples sector47.left 65536 16384 = true := by decide +kernel
theorem x159LLLLRLL_ok : x159.left.left.left.left.right.left.left.ok sub120Knots samples sector159.left 8192 2048 = true := by decide +kernel
theorem y111LR_ok : y111.left.right.ok sub120Knots samples sector111.right 65536 65536 = true := by decide +kernel
theorem tiles159AAAACBBD_ok : tiles159AAAACBBD.ok sector159 13312 11264 1024 x159.left.left.left.left.right.right.left.right y159.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles127AAAC_ok : tiles127AAAC.ok sector127 16384 16384 16384 x127.left.left.left.right y127.left.left.left.right = true := by decide +kernel
theorem tiles127ABBAD_ok : tiles127ABBAD.ok sector127 73728 40960 8192 x127.left.right.left.left.right y127.left.left.right.left.right = true := by decide +kernel
theorem tiles47ABA_ok : tiles47ABA.ok sector47 65536 0 32768 x47.left.right.left y47.left.left.left = true := by decide +kernel
theorem tiles143AACBD_ok : tiles143AACBD.ok sector143 57344 40960 8192 x143.left.left.right.right.right y143.left.left.right.left.right = true := by decide +kernel
theorem tiles143ABBBC_ok : tiles143ABBBC.ok sector143 73728 49152 8192 x143.left.right.left.left.right y143.left.left.right.right.left = true := by decide +kernel
theorem y159LLRL_head : rootCheck sector159.right 32768 16384 y159.left.left.right.left = true := by decide +kernel
theorem y159LLLLL_head : rootCheck sector159.right 0 8192 y159.left.left.left.left.left = true := by decide +kernel
theorem y143LLLL_head : rootCheck sector143.right 0 16384 y143.left.left.left.left = true := by decide +kernel
theorem y127L_head : rootCheck sector127.right 0 131072 y127.left = true := by decide +kernel
theorem x159L_head : rootCheck sector159.left 0 131072 x159.left = true := by decide +kernel
theorem x159LLL_head : rootCheck sector159.left 0 32768 x159.left.left.left = true := by decide +kernel
theorem tiles143AACA_ok : tiles143AACA.ok sector143 32768 32768 16384 x143.left.left.right.left y143.left.left.right.left = true := by decide +kernel
theorem tiles31B_ok : tiles31B.ok sector31 131072 0 131072 x31.right y31.left = true := by decide +kernel
theorem x143LLR_head : rootCheck sector143.left 32768 32768 x143.left.left.right = true := by decide +kernel
theorem x143LLLLRRR_head : rootCheck sector143.left 14336 2048 x143.left.left.left.left.right.right.right = true := by decide +kernel
theorem tiles79ABAB_ok : tiles79ABAB.ok sector79 65536 16384 16384 x79.left.right.left.left y79.left.left.left.right = true := by decide +kernel
theorem x127LLRL_head : rootCheck sector127.left 32768 16384 x127.left.left.right.left = true := by decide +kernel
theorem y79LLL_head : rootCheck sector79.right 0 32768 y79.left.left.left = true := by decide +kernel
theorem x111LLR_head : rootCheck sector111.left 32768 32768 x111.left.left.right = true := by decide +kernel
theorem y63LLL_head : rootCheck sector63.right 0 32768 y63.left.left.left = true := by decide +kernel
theorem x95LRLR_head : rootCheck sector95.left 81920 16384 x95.left.right.left.right = true := by decide +kernel
theorem tiles79ABD_ok : tiles79ABD.ok sector79 98304 32768 32768 x79.left.right.right y79.left.left.right = true := by decide +kernel
theorem tiles111B_ok : tiles111B.ok sector111 131072 0 131072 x111.right y111.left = true := by decide +kernel
theorem x79LLR_head : rootCheck sector79.left 32768 32768 x79.left.left.right = true := by decide +kernel
theorem x63LL_head : rootCheck sector63.left 0 65536 x63.left.left = true := by decide +kernel
theorem tiles111AAAA_ok : tiles111AAAA.ok sector111 0 0 16384 x111.left.left.left.left y111.left.left.left.left = true := by decide +kernel
theorem x47LRR_head : rootCheck sector47.left 98304 32768 x47.left.right.right = true := by decide +kernel
theorem tiles95ABDAD_ok : tiles95ABDAD.ok sector95 106496 40960 8192 x95.left.right.right.left.right y95.left.left.right.left.right = true := by decide +kernel
theorem tiles159ABBBD_ok : tiles159ABBBD.ok sector159 73728 57344 8192 x159.left.right.left.left.right y159.left.left.right.right.right = true := by decide +kernel
theorem tiles95ABABC_ok : tiles95ABABC.ok sector95 73728 16384 8192 x95.left.right.left.left.right y95.left.left.left.right.left = true := by decide +kernel
theorem tiles79ABCC_ok : tiles79ABCC.ok sector79 114688 0 16384 x79.left.right.right.right y79.left.left.left.left = true := by decide +kernel
theorem tiles63ABB_ok : tiles63ABB.ok sector63 65536 32768 32768 x63.left.right.left y63.left.left.right = true := by decide +kernel
theorem tiles159ABC_ok : tiles159ABC.ok sector159 98304 0 32768 x159.left.right.right y159.left.left.left = true := by decide +kernel
theorem tiles159AAAACBA_ok : tiles159AAAACBA.ok sector159 12288 8192 2048 x159.left.left.left.left.right.right.left y159.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles143AABBC_ok : tiles143AABBC.ok sector143 40960 16384 8192 x143.left.left.right.left.right y143.left.left.left.right.left = true := by decide +kernel
theorem tiles127AABC_ok : tiles127AABC.ok sector127 49152 0 16384 x127.left.left.right.right y127.left.left.left.left = true := by decide +kernel
theorem tiles111ABBCC_ok : tiles111ABBCC.ok sector111 90112 32768 8192 x111.left.right.left.right.right y111.left.left.right.left.left = true := by decide +kernel
theorem y63R_ok : y63.right.ok sub120Knots samples sector63.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
