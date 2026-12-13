import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y159LLLLRLRL_ok : y159.left.left.left.left.right.left.right.left.ok sub120Knots samples sector159.right 10240 1024 = true := by decide +kernel
theorem y95LLR_ok : y95.left.left.right.ok sub120Knots samples sector95.right 32768 32768 = true := by decide +kernel
theorem x159LLRLRR_ok : x159.left.left.right.left.right.right.ok sub120Knots samples sector159.left 45056 4096 = true := by decide +kernel
theorem y159LLLRR_ok : y159.left.left.left.right.right.ok sub120Knots samples sector159.right 24576 8192 = true := by decide +kernel
theorem y143LLRLR_ok : y143.left.left.right.left.right.ok sub120Knots samples sector143.right 40960 8192 = true := by decide +kernel
theorem y111LLLRL_ok : y111.left.left.left.right.left.ok sub120Knots samples sector111.right 16384 8192 = true := by decide +kernel
theorem y143LLLLRLL_ok : y143.left.left.left.left.right.left.left.ok sub120Knots samples sector143.right 8192 2048 = true := by decide +kernel
theorem x127LLRRL_ok : x127.left.left.right.right.left.ok sub120Knots samples sector127.left 49152 8192 = true := by decide +kernel
theorem y127LLLLL_ok : y127.left.left.left.left.left.ok sub120Knots samples sector127.right 0 8192 = true := by decide +kernel
theorem x111LLRLR_ok : x111.left.left.right.left.right.ok sub120Knots samples sector111.left 40960 8192 = true := by decide +kernel
theorem y159LLRLLR_ok : y159.left.left.right.left.left.right.ok sub120Knots samples sector159.right 36864 4096 = true := by decide +kernel
theorem x95R_ok : x95.right.ok sub120Knots samples sector95.left 131072 131072 = true := by decide +kernel
theorem x111R_ok : x111.right.ok sub120Knots samples sector111.left 131072 131072 = true := by decide +kernel
theorem x159LLRLLL_ok : x159.left.left.right.left.left.left.ok sub120Knots samples sector159.left 32768 4096 = true := by decide +kernel
theorem y159LLLLLLR_ok : y159.left.left.left.left.left.left.right.ok sub120Knots samples sector159.right 2048 2048 = true := by decide +kernel
theorem y95LLLLRLR_ok : y95.left.left.left.left.right.left.right.ok sub120Knots samples sector95.right 10240 2048 = true := by decide +kernel
theorem y47LLLR_ok : y47.left.left.left.right.ok sub120Knots samples sector47.right 16384 16384 = true := by decide +kernel
theorem x47LRLR_ok : x47.left.right.left.right.ok sub120Knots samples sector47.left 81920 16384 = true := by decide +kernel
theorem x159R_ok : x159.right.ok sub120Knots samples sector159.left 131072 131072 = true := by decide +kernel
theorem x31LRLL_ok : x31.left.right.left.left.ok sub120Knots samples sector31.left 65536 16384 = true := by decide +kernel
theorem tiles143AABBB_ok : tiles143AABBB.ok sector143 32768 24576 8192 x143.left.left.right.left.left y143.left.left.left.right.right = true := by decide +kernel
theorem tiles47ABC_ok : tiles47ABC.ok sector47 98304 0 32768 x47.left.right.right y47.left.left.left = true := by decide +kernel
theorem tiles95AABA_ok : tiles95AABA.ok sector95 32768 0 16384 x95.left.left.right.left y95.left.left.left.left = true := by decide +kernel
theorem tiles63ABA_ok : tiles63ABA.ok sector63 65536 0 32768 x63.left.right.left y63.left.left.left = true := by decide +kernel
theorem tiles95ABAD_ok : tiles95ABAD.ok sector95 81920 16384 16384 x95.left.right.left.right y95.left.left.left.right = true := by decide +kernel
theorem tiles127AABD_ok : tiles127AABD.ok sector127 49152 16384 16384 x127.left.left.right.right y127.left.left.left.right = true := by decide +kernel
theorem y159_head : rootCheck sector159.right 0 262144 y159 = true := by decide +kernel
theorem y159LLLR_head : rootCheck sector159.right 16384 16384 y159.left.left.left.right = true := by decide +kernel
theorem y143LL_head : rootCheck sector143.right 0 65536 y143.left.left = true := by decide +kernel
theorem y143LLLLRLRL_head : rootCheck sector143.right 10240 1024 y143.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem y127LLL_head : rootCheck sector127.right 0 32768 y127.left.left.left = true := by decide +kernel
theorem x159LL_head : rootCheck sector159.left 0 65536 x159.left.left = true := by decide +kernel
theorem x159LLLLR_head : rootCheck sector159.left 8192 8192 x159.left.left.left.left.right = true := by decide +kernel
theorem y111LLR_head : rootCheck sector111.right 32768 32768 y111.left.left.right = true := by decide +kernel
theorem tiles111AABDD_ok : tiles111AABDD.ok sector111 57344 24576 8192 x111.left.left.right.right.right y111.left.left.left.right.right = true := by decide +kernel
theorem x143LLL_head : rootCheck sector143.left 0 32768 x143.left.left.left = true := by decide +kernel
theorem y95LL_head : rootCheck sector95.right 0 65536 y95.left.left = true := by decide +kernel
theorem x127LRL_head : rootCheck sector127.left 65536 32768 x127.left.right.left = true := by decide +kernel
theorem x127LLLRLL_head : rootCheck sector127.left 16384 4096 x127.left.left.left.right.left.left = true := by decide +kernel
theorem x111L_head : rootCheck sector111.left 0 131072 x111.left = true := by decide +kernel
theorem x111LLL_head : rootCheck sector111.left 0 32768 x111.left.left.left = true := by decide +kernel
theorem tiles111ABBCA_ok : tiles111ABBCA.ok sector111 81920 32768 8192 x111.left.right.left.right.left y111.left.left.right.left.left = true := by decide +kernel
theorem x95LLLRR_head : rootCheck sector95.left 24576 8192 x95.left.left.left.right.right = true := by decide +kernel
theorem y47L_head : rootCheck sector47.right 0 131072 y47.left = true := by decide +kernel
theorem x79LR_head : rootCheck sector79.left 65536 65536 x79.left.right = true := by decide +kernel
theorem x63_head : rootCheck sector63.left 0 262144 x63 = true := by decide +kernel
theorem tiles143AAAAB_ok : tiles143AAAAB.ok sector143 8192 0 8192 x143.left.left.left.left.right y143.left.left.left.left.left = true := by decide +kernel
theorem tiles95ABABA_ok : tiles95ABABA.ok sector95 65536 16384 8192 x95.left.right.left.left.left y95.left.left.left.right.left = true := by decide +kernel
theorem x15_head : rootCheck sector15.left 0 262144 x15 = true := by decide +kernel
theorem tiles159ABBBBB_ok : tiles159ABBBBB.ok sector159 65536 61440 4096 x159.left.right.left.left.left.left y159.left.left.right.right.right.right = true := by decide +kernel
theorem tiles95ABC_ok : tiles95ABC.ok sector95 98304 0 32768 x95.left.right.right y95.left.left.left = true := by decide +kernel
theorem tiles79C_ok : tiles79C.ok sector79 131072 131072 131072 x79.right y79.right = true := by decide +kernel
theorem tiles63AC_ok : tiles63AC.ok sector63 65536 65536 65536 x63.left.right y63.left.right = true := by decide +kernel
theorem tiles31ABB_ok : tiles31ABB.ok sector31 65536 32768 32768 x31.left.right.left y31.left.left.right = true := by decide +kernel
theorem tiles159AAAACBC_ok : tiles159AAAACBC.ok sector159 14336 8192 2048 x159.left.left.left.left.right.right.right y159.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles143AABD_ok : tiles143AABD.ok sector143 49152 16384 16384 x143.left.left.right.right y143.left.left.left.right = true := by decide +kernel
theorem tiles127ABBAC_ok : tiles127ABBAC.ok sector127 73728 32768 8192 x127.left.right.left.left.right y127.left.left.right.left.left = true := by decide +kernel
theorem tiles111ABC_ok : tiles111ABC.ok sector111 98304 0 32768 x111.left.right.right y111.left.left.left = true := by decide +kernel
theorem y79R_ok : y79.right.ok sub120Knots samples sector79.right 131072 131072 = true := by decide +kernel
theorem y111R_ok : y111.right.ok sub120Knots samples sector111.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
