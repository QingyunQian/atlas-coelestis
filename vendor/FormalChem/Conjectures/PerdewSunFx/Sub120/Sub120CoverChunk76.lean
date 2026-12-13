import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y143LLRLL_ok : y143.left.left.right.left.left.ok sub120Knots samples sector143.right 32768 8192 = true := by decide +kernel
theorem x159LLRRL_ok : x159.left.left.right.right.left.ok sub120Knots samples sector159.left 49152 8192 = true := by decide +kernel
theorem x143LLLRR_ok : x143.left.left.left.right.right.ok sub120Knots samples sector143.left 24576 8192 = true := by decide +kernel
theorem y95LLLLRLL_ok : y95.left.left.left.left.right.left.left.ok sub120Knots samples sector95.right 8192 2048 = true := by decide +kernel
theorem y159LLRRL_ok : y159.left.left.right.right.left.ok sub120Knots samples sector159.right 49152 8192 = true := by decide +kernel
theorem x159LLRRR_ok : x159.left.left.right.right.right.ok sub120Knots samples sector159.left 57344 8192 = true := by decide +kernel
theorem y111LLLLRLL_ok : y111.left.left.left.left.right.left.left.ok sub120Knots samples sector111.right 8192 2048 = true := by decide +kernel
theorem x111LLLRLRL_ok : x111.left.left.left.right.left.right.left.ok sub120Knots samples sector111.left 20480 2048 = true := by decide +kernel
theorem y143LLLLRR_ok : y143.left.left.left.left.right.right.ok sub120Knots samples sector143.right 12288 4096 = true := by decide +kernel
theorem y143LLRRR_ok : y143.left.left.right.right.right.ok sub120Knots samples sector143.right 57344 8192 = true := by decide +kernel
theorem x95LRLRL_ok : x95.left.right.left.right.left.ok sub120Knots samples sector95.left 81920 8192 = true := by decide +kernel
theorem x63R_ok : x63.right.ok sub120Knots samples sector63.left 131072 131072 = true := by decide +kernel
theorem y111LLLLRR_ok : y111.left.left.left.left.right.right.ok sub120Knots samples sector111.right 12288 4096 = true := by decide +kernel
theorem y95LLLLRR_ok : y95.left.left.left.left.right.right.ok sub120Knots samples sector95.right 12288 4096 = true := by decide +kernel
theorem x79LRRR_ok : x79.left.right.right.right.ok sub120Knots samples sector79.left 114688 16384 = true := by decide +kernel
theorem x159LLRLRL_ok : x159.left.left.right.left.right.left.ok sub120Knots samples sector159.left 40960 4096 = true := by decide +kernel
theorem x159LRLR_ok : x159.left.right.left.right.ok sub120Knots samples sector159.left 81920 16384 = true := by decide +kernel
theorem x31R_ok : x31.right.ok sub120Knots samples sector31.left 131072 131072 = true := by decide +kernel
theorem x159LRR_ok : x159.left.right.right.ok sub120Knots samples sector159.left 98304 32768 = true := by decide +kernel
theorem x15R_ok : x15.right.ok sub120Knots samples sector15.left 131072 131072 = true := by decide +kernel
theorem x63LLL_ok : x63.left.left.left.ok sub120Knots samples sector63.left 0 32768 = true := by decide +kernel
theorem tiles159AACB_ok : tiles159AACB.ok sector159 49152 32768 16384 x159.left.left.right.right y159.left.left.right.left = true := by decide +kernel
theorem tiles79AABA_ok : tiles79AABA.ok sector79 32768 0 16384 x79.left.left.right.left y79.left.left.left.left = true := by decide +kernel
theorem tiles127AABBD_ok : tiles127AABBD.ok sector127 40960 24576 8192 x127.left.left.right.left.right y127.left.left.left.right.right = true := by decide +kernel
theorem tiles143AABBD_ok : tiles143AABBD.ok sector143 40960 24576 8192 x143.left.left.right.left.right y143.left.left.left.right.right = true := by decide +kernel
theorem tiles79ABAD_ok : tiles79ABAD.ok sector79 81920 16384 16384 x79.left.right.left.right y79.left.left.left.right = true := by decide +kernel
theorem tiles31ABA_ok : tiles31ABA.ok sector31 65536 0 32768 x31.left.right.left y31.left.left.left = true := by decide +kernel
theorem y159LLLRL_head : rootCheck sector159.right 16384 8192 y159.left.left.left.right.left = true := by decide +kernel
theorem y143LLR_head : rootCheck sector143.right 32768 32768 y143.left.left.right = true := by decide +kernel
theorem tiles95ABABB_ok : tiles95ABABB.ok sector95 65536 24576 8192 x95.left.right.left.left.left y95.left.left.left.right.right = true := by decide +kernel
theorem y127LLLR_head : rootCheck sector127.right 16384 16384 y127.left.left.left.right = true := by decide +kernel
theorem x159LLR_head : rootCheck sector159.left 32768 32768 x159.left.left.right = true := by decide +kernel
theorem x159LLLLRR_head : rootCheck sector159.left 12288 4096 x159.left.left.left.left.right.right = true := by decide +kernel
theorem y111LLRL_head : rootCheck sector111.right 32768 16384 y111.left.left.right.left = true := by decide +kernel
theorem x143_head : rootCheck sector143.left 0 262144 x143 = true := by decide +kernel
theorem x143LLRL_head : rootCheck sector143.left 32768 16384 x143.left.left.right.left = true := by decide +kernel
theorem y95_head : rootCheck sector95.right 0 262144 y95 = true := by decide +kernel
theorem x127L_head : rootCheck sector127.left 0 131072 x127.left = true := by decide +kernel
theorem x127LLLR_head : rootCheck sector127.left 16384 16384 x127.left.left.left.right = true := by decide +kernel
theorem tiles127ABBAB_ok : tiles127ABBAB.ok sector127 65536 40960 8192 x127.left.right.left.left.left y127.left.left.right.left.right = true := by decide +kernel
theorem x111LLLRLR_head : rootCheck sector111.left 20480 4096 x111.left.left.left.right.left.right = true := by decide +kernel
theorem x95LR_head : rootCheck sector95.left 65536 65536 x95.left.right = true := by decide +kernel
theorem x95LLRL_head : rootCheck sector95.left 32768 16384 x95.left.left.right.left = true := by decide +kernel
theorem tiles111AABDB_ok : tiles111AABDB.ok sector111 49152 24576 8192 x111.left.left.right.right.left y111.left.left.left.right.right = true := by decide +kernel
theorem tiles95AAABB_ok : tiles95AAABB.ok sector95 16384 8192 8192 x95.left.left.left.right.left y95.left.left.left.left.right = true := by decide +kernel
theorem tiles111ABA_ok : tiles111ABA.ok sector111 65536 0 32768 x111.left.right.left y111.left.left.left = true := by decide +kernel
theorem tiles127ABBC_ok : tiles127ABBC.ok sector127 81920 32768 16384 x127.left.right.left.right y127.left.left.right.left = true := by decide +kernel
theorem x47LRL_head : rootCheck sector47.left 65536 32768 x47.left.right.left = true := by decide +kernel
theorem tiles159B_ok : tiles159B.ok sector159 131072 0 131072 x159.right y159.left = true := by decide +kernel
theorem tiles111AAABA_ok : tiles111AAABA.ok sector111 16384 0 8192 x111.left.left.left.right.left y111.left.left.left.left.left = true := by decide +kernel
theorem tiles95AAC_ok : tiles95AAC.ok sector95 32768 32768 32768 x95.left.left.right y95.left.left.right = true := by decide +kernel
theorem tiles79ABB_ok : tiles79ABB.ok sector79 65536 32768 32768 x79.left.right.left y79.left.left.right = true := by decide +kernel
theorem tiles47AC_ok : tiles47AC.ok sector47 65536 65536 65536 x47.left.right y47.left.right = true := by decide +kernel
theorem tiles159ABBC_ok : tiles159ABBC.ok sector159 81920 32768 16384 x159.left.right.left.right y159.left.left.right.left = true := by decide +kernel
theorem tiles143ABC_ok : tiles143ABC.ok sector143 98304 0 32768 x143.left.right.right y143.left.left.left = true := by decide +kernel
theorem tiles143AAACC_ok : tiles143AAACC.ok sector143 24576 24576 8192 x143.left.left.left.right.right y143.left.left.left.right.right = true := by decide +kernel
theorem tiles127AABA_ok : tiles127AABA.ok sector127 32768 0 16384 x127.left.left.right.left y127.left.left.left.left = true := by decide +kernel
theorem tiles111AAC_ok : tiles111AAC.ok sector111 32768 32768 32768 x111.left.left.right y111.left.left.right = true := by decide +kernel
theorem y47R_ok : y47.right.ok sub120Knots samples sector47.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
