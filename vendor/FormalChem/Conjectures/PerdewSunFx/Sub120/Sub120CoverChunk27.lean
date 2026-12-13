import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y143LLLRR_ok : y143.left.left.left.right.right.ok sub120Knots samples sector143.right 24576 8192 = true := by decide +kernel
theorem y159LLRLLL_ok : y159.left.left.right.left.left.left.ok sub120Knots samples sector159.right 32768 4096 = true := by decide +kernel
theorem x143LLRLRL_ok : x143.left.left.right.left.right.left.ok sub120Knots samples sector143.left 40960 4096 = true := by decide +kernel
theorem x95LRRL_ok : x95.left.right.right.left.ok sub120Knots samples sector95.left 98304 16384 = true := by decide +kernel
theorem y127LLRLR_ok : y127.left.left.right.left.right.ok sub120Knots samples sector127.right 40960 8192 = true := by decide +kernel
theorem x111LLLRR_ok : x111.left.left.left.right.right.ok sub120Knots samples sector111.left 24576 8192 = true := by decide +kernel
theorem y111LLRLR_ok : y111.left.left.right.left.right.ok sub120Knots samples sector111.right 40960 8192 = true := by decide +kernel
theorem x127LLLRR_ok : x127.left.left.left.right.right.ok sub120Knots samples sector127.left 24576 8192 = true := by decide +kernel
theorem x111LRLRR_ok : x111.left.right.left.right.right.ok sub120Knots samples sector111.left 90112 8192 = true := by decide +kernel
theorem x111LRLRL_ok : x111.left.right.left.right.left.ok sub120Knots samples sector111.left 81920 8192 = true := by decide +kernel
theorem x95LLRLL_ok : x95.left.left.right.left.left.ok sub120Knots samples sector95.left 32768 8192 = true := by decide +kernel
theorem y127LR_ok : y127.left.right.ok sub120Knots samples sector127.right 65536 65536 = true := by decide +kernel
theorem x79LLL_ok : x79.left.left.left.ok sub120Knots samples sector79.left 0 32768 = true := by decide +kernel
theorem sector47_ok : sector47.ok ends = true := by decide +kernel
theorem y143LLLLRLRR_ok : y143.left.left.left.left.right.left.right.right.ok sub120Knots samples sector143.right 11264 1024 = true := by decide +kernel
theorem x159LRLLR_ok : x159.left.right.left.left.right.ok sub120Knots samples sector159.left 73728 8192 = true := by decide +kernel
theorem x63LLRR_ok : x63.left.left.right.right.ok sub120Knots samples sector63.left 49152 16384 = true := by decide +kernel
theorem tiles159AAAACA_ok : tiles159AAAACA.ok sector159 8192 8192 4096 x159.left.left.left.left.right.left y159.left.left.left.left.right.left = true := by decide +kernel
theorem y159R_ok : y159.right.ok sub120Knots samples sector159.right 131072 131072 = true := by decide +kernel
theorem tiles111AAABB_ok : tiles111AAABB.ok sector111 16384 8192 8192 x111.left.left.left.right.left y111.left.left.left.left.right = true := by decide +kernel
theorem x95LLLL_ok : x95.left.left.left.left.ok sub120Knots samples sector95.left 0 16384 = true := by decide +kernel
theorem tiles159AAACC_ok : tiles159AAACC.ok sector159 24576 24576 8192 x159.left.left.left.right.right y159.left.left.left.right.right = true := by decide +kernel
theorem tiles111AABB_ok : tiles111AABB.ok sector111 32768 16384 16384 x111.left.left.right.left y111.left.left.left.right = true := by decide +kernel
theorem tiles63ABC_ok : tiles63ABC.ok sector63 98304 0 32768 x63.left.right.right y63.left.left.left = true := by decide +kernel
theorem tiles159ABBBBA_ok : tiles159ABBBBA.ok sector159 65536 57344 4096 x159.left.right.left.left.left.left y159.left.left.right.right.right.left = true := by decide +kernel
theorem tiles31ABC_ok : tiles31ABC.ok sector31 98304 0 32768 x31.left.right.right y31.left.left.left = true := by decide +kernel
theorem y159LLRLR_head : rootCheck sector159.right 40960 8192 y159.left.left.right.left.right = true := by decide +kernel
theorem y159LLLLLL_head : rootCheck sector159.right 0 4096 y159.left.left.left.left.left.left = true := by decide +kernel
theorem y143LLLLR_head : rootCheck sector143.right 8192 8192 y143.left.left.left.left.right = true := by decide +kernel
theorem y127LL_head : rootCheck sector127.right 0 65536 y127.left.left = true := by decide +kernel
theorem x159LR_head : rootCheck sector159.left 65536 65536 x159.left.right = true := by decide +kernel
theorem x159LLLR_head : rootCheck sector159.left 16384 16384 x159.left.left.left.right = true := by decide +kernel
theorem y111_head : rootCheck sector111.right 0 262144 y111 = true := by decide +kernel
theorem y111LLLLRL_head : rootCheck sector111.right 8192 4096 y111.left.left.left.left.right.left = true := by decide +kernel
theorem x143LL_head : rootCheck sector143.left 0 65536 x143.left.left = true := by decide +kernel
theorem x143LLLLRR_head : rootCheck sector143.left 12288 4096 x143.left.left.left.left.right.right = true := by decide +kernel
theorem y95LLLLRL_head : rootCheck sector95.right 8192 4096 y95.left.left.left.left.right.left = true := by decide +kernel
theorem x127LLRR_head : rootCheck sector127.left 49152 16384 x127.left.left.right.right = true := by decide +kernel
theorem y79LL_head : rootCheck sector79.right 0 65536 y79.left.left = true := by decide +kernel
theorem x111LL_head : rootCheck sector111.left 0 65536 x111.left.left = true := by decide +kernel
theorem y63LL_head : rootCheck sector63.right 0 65536 y63.left.left = true := by decide +kernel
theorem x95LRL_head : rootCheck sector95.left 65536 32768 x95.left.right.left = true := by decide +kernel
theorem tiles95ABDC_ok : tiles95ABDC.ok sector95 114688 32768 16384 x95.left.right.right.right y95.left.left.right.left = true := by decide +kernel
theorem y47LLL_head : rootCheck sector47.right 0 32768 y47.left.left.left = true := by decide +kernel
theorem x79LL_head : rootCheck sector79.left 0 65536 x79.left.left = true := by decide +kernel
theorem x63LRL_head : rootCheck sector63.left 65536 32768 x63.left.right.left = true := by decide +kernel
theorem tiles143ABBBD_ok : tiles143ABBBD.ok sector143 73728 57344 8192 x143.left.right.left.left.right y143.left.left.right.right.right = true := by decide +kernel
theorem x47LR_head : rootCheck sector47.left 65536 65536 x47.left.right = true := by decide +kernel
theorem tiles159AAAAB_ok : tiles159AAAAB.ok sector159 8192 0 8192 x159.left.left.left.left.right y159.left.left.left.left.left = true := by decide +kernel
theorem tiles95AC_ok : tiles95AC.ok sector95 65536 65536 65536 x95.left.right y95.left.right = true := by decide +kernel
theorem tiles95ABDB_ok : tiles95ABDB.ok sector95 98304 49152 16384 x95.left.right.right.left y95.left.left.right.right = true := by decide +kernel
theorem tiles95AAABDB_ok : tiles95AAABDB.ok sector95 24576 12288 4096 x95.left.left.left.right.right.left y95.left.left.left.left.right.right = true := by decide +kernel
theorem tiles79AABB_ok : tiles79AABB.ok sector79 32768 16384 16384 x79.left.left.right.left y79.left.left.left.right = true := by decide +kernel
theorem tiles31AC_ok : tiles31AC.ok sector31 65536 65536 65536 x31.left.right y31.left.right = true := by decide +kernel
theorem tiles159ABA_ok : tiles159ABA.ok sector159 65536 0 32768 x159.left.right.left y159.left.left.left = true := by decide +kernel
theorem tiles143AACC_ok : tiles143AACC.ok sector143 49152 49152 16384 x143.left.left.right.right y143.left.left.right.right = true := by decide +kernel
theorem tiles127ABC_ok : tiles127ABC.ok sector127 98304 0 32768 x127.left.right.right y127.left.left.left = true := by decide +kernel
theorem tiles111C_ok : tiles111C.ok sector111 131072 131072 131072 x111.right y111.right = true := by decide +kernel
theorem tiles111AAABC_ok : tiles111AAABC.ok sector111 24576 0 8192 x111.left.left.left.right.right y111.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
