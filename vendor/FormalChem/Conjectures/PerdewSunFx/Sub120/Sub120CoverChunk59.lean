import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y159LLRRR_ok : y159.left.left.right.right.right.ok sub120Knots samples sector159.right 57344 8192 = true := by decide +kernel
theorem y159LLLRLL_ok : y159.left.left.left.right.left.left.ok sub120Knots samples sector159.right 16384 4096 = true := by decide +kernel
theorem y79LLLL_ok : y79.left.left.left.left.ok sub120Knots samples sector79.right 0 16384 = true := by decide +kernel
theorem y159LR_ok : y159.left.right.ok sub120Knots samples sector159.right 65536 65536 = true := by decide +kernel
theorem y127LLRLL_ok : y127.left.left.right.left.left.ok sub120Knots samples sector127.right 32768 8192 = true := by decide +kernel
theorem x143LLLLL_ok : x143.left.left.left.left.left.ok sub120Knots samples sector143.left 0 8192 = true := by decide +kernel
theorem x143LLLRLL_ok : x143.left.left.left.right.left.left.ok sub120Knots samples sector143.left 16384 4096 = true := by decide +kernel
theorem x95LLLRRLL_ok : x95.left.left.left.right.right.left.left.ok sub120Knots samples sector95.left 24576 2048 = true := by decide +kernel
theorem y95LLLRL_ok : y95.left.left.left.right.left.ok sub120Knots samples sector95.right 16384 8192 = true := by decide +kernel
theorem y111LLLLRLR_ok : y111.left.left.left.left.right.left.right.ok sub120Knots samples sector111.right 10240 2048 = true := by decide +kernel
theorem x95LLLRRLR_ok : x95.left.left.left.right.right.left.right.ok sub120Knots samples sector95.left 26624 2048 = true := by decide +kernel
theorem x79R_ok : x79.right.ok sub120Knots samples sector79.left 131072 131072 = true := by decide +kernel
theorem y79LLR_ok : y79.left.left.right.ok sub120Knots samples sector79.right 32768 32768 = true := by decide +kernel
theorem sector63_ok : sector63.ok ends = true := by decide +kernel
theorem y159LLRLRR_ok : y159.left.left.right.left.right.right.ok sub120Knots samples sector159.right 45056 4096 = true := by decide +kernel
theorem x79LRRLL_ok : x79.left.right.right.left.left.ok sub120Knots samples sector79.left 98304 8192 = true := by decide +kernel
theorem x95LRRR_ok : x95.left.right.right.right.ok sub120Knots samples sector95.left 114688 16384 = true := by decide +kernel
theorem tiles127AAABBA_ok : tiles127AAABBA.ok sector127 16384 8192 4096 x127.left.left.left.right.left.left y127.left.left.left.left.right.left = true := by decide +kernel
theorem x111LLLL_ok : x111.left.left.left.left.ok sub120Knots samples sector111.left 0 16384 = true := by decide +kernel
theorem tiles143AAAB_ok : tiles143AAAB.ok sector143 16384 0 16384 x143.left.left.left.right y143.left.left.left.left = true := by decide +kernel
theorem tiles127ABBD_ok : tiles127ABBD.ok sector127 81920 49152 16384 x127.left.right.left.right y127.left.left.right.right = true := by decide +kernel
theorem tiles63AA_ok : tiles63AA.ok sector63 0 0 65536 x63.left.left y63.left.left = true := by decide +kernel
theorem tiles127AAC_ok : tiles127AAC.ok sector127 32768 32768 32768 x127.left.left.right y127.left.left.right = true := by decide +kernel
theorem tiles95ABB_ok : tiles95ABB.ok sector95 65536 32768 32768 x95.left.right.left y95.left.left.right = true := by decide +kernel
theorem tiles159AC_ok : tiles159AC.ok sector159 65536 65536 65536 x159.left.right y159.left.right = true := by decide +kernel
theorem tiles95AAABDC_ok : tiles95AAABDC.ok sector95 28672 8192 4096 x95.left.left.left.right.right.right y95.left.left.left.left.right.left = true := by decide +kernel
theorem y159L_head : rootCheck sector159.right 0 131072 y159.left = true := by decide +kernel
theorem y159LLLL_head : rootCheck sector159.right 0 16384 y159.left.left.left.left = true := by decide +kernel
theorem y143LLRR_head : rootCheck sector143.right 49152 16384 y143.left.left.right.right = true := by decide +kernel
theorem tiles63B_ok : tiles63B.ok sector63 131072 0 131072 x63.right y63.left = true := by decide +kernel
theorem y127LLLL_head : rootCheck sector127.right 0 16384 y127.left.left.left.left = true := by decide +kernel
theorem x159LLRR_head : rootCheck sector159.left 49152 16384 x159.left.left.right.right = true := by decide +kernel
theorem x159LLLLRRL_head : rootCheck sector159.left 12288 2048 x159.left.left.left.left.right.right.left = true := by decide +kernel
theorem y111LLL_head : rootCheck sector111.right 0 32768 y111.left.left.left = true := by decide +kernel
theorem x143L_head : rootCheck sector143.left 0 131072 x143.left = true := by decide +kernel
theorem x143LLLR_head : rootCheck sector143.left 16384 16384 x143.left.left.left.right = true := by decide +kernel
theorem y95LLL_head : rootCheck sector95.right 0 32768 y95.left.left.left = true := by decide +kernel
theorem x127LRLR_head : rootCheck sector127.left 81920 16384 x127.left.right.left.right = true := by decide +kernel
theorem tiles95ABDAC_ok : tiles95ABDAC.ok sector95 106496 32768 8192 x95.left.right.right.left.right y95.left.left.right.left.left = true := by decide +kernel
theorem x111LRL_head : rootCheck sector111.left 65536 32768 x111.left.right.left = true := by decide +kernel
theorem x111LLLRL_head : rootCheck sector111.left 16384 8192 x111.left.left.left.right.left = true := by decide +kernel
theorem x95L_head : rootCheck sector95.left 0 131072 x95.left = true := by decide +kernel
theorem x95LLR_head : rootCheck sector95.left 32768 32768 x95.left.left.right = true := by decide +kernel
theorem tiles127B_ok : tiles127B.ok sector127 131072 0 131072 x127.right y127.left = true := by decide +kernel
theorem x79LLRL_head : rootCheck sector79.left 32768 16384 x79.left.left.right.left = true := by decide +kernel
theorem x63LLR_head : rootCheck sector63.left 32768 32768 x63.left.left.right = true := by decide +kernel
theorem tiles95AAABA_ok : tiles95AAABA.ok sector95 16384 0 8192 x95.left.left.left.right.left y95.left.left.left.left.left = true := by decide +kernel
theorem tiles111ABBCB_ok : tiles111ABBCB.ok sector111 81920 40960 8192 x111.left.right.left.right.left y111.left.left.right.left.right = true := by decide +kernel
theorem tiles159C_ok : tiles159C.ok sector159 131072 131072 131072 x159.right y159.right = true := by decide +kernel
theorem tiles159ABBBBC_ok : tiles159ABBBBC.ok sector159 69632 57344 4096 x159.left.right.left.left.left.right y159.left.left.right.right.right.left = true := by decide +kernel
theorem tiles95ABAA_ok : tiles95ABAA.ok sector95 65536 0 16384 x95.left.right.left.left y95.left.left.left.left = true := by decide +kernel
theorem tiles79ABCA_ok : tiles79ABCA.ok sector79 98304 0 16384 x79.left.right.right.left y79.left.left.left.left = true := by decide +kernel
theorem tiles47C_ok : tiles47C.ok sector47 131072 131072 131072 x47.right y47.right = true := by decide +kernel
theorem tiles159ABBD_ok : tiles159ABBD.ok sector159 81920 49152 16384 x159.left.right.left.right y159.left.left.right.right = true := by decide +kernel
theorem tiles143ABD_ok : tiles143ABD.ok sector143 98304 32768 32768 x143.left.right.right y143.left.left.right = true := by decide +kernel
theorem tiles143AABA_ok : tiles143AABA.ok sector143 32768 0 16384 x143.left.left.right.left y143.left.left.left.left = true := by decide +kernel
theorem tiles127AABBB_ok : tiles127AABBB.ok sector127 32768 24576 8192 x127.left.left.right.left.left y127.left.left.left.right.right = true := by decide +kernel
theorem tiles111ABBB_ok : tiles111ABBB.ok sector111 65536 49152 16384 x111.left.right.left.left y111.left.left.right.right = true := by decide +kernel
theorem y63LR_ok : y63.left.right.ok sub120Knots samples sector63.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
