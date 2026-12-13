import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y143LLLRL_ok : y143.left.left.left.right.left.ok sub120Knots samples sector143.right 16384 8192 = true := by decide +kernel
theorem y159LLLLRLRR_ok : y159.left.left.left.left.right.left.right.right.ok sub120Knots samples sector159.right 11264 1024 = true := by decide +kernel
theorem x111LRR_ok : x111.left.right.right.ok sub120Knots samples sector111.left 98304 32768 = true := by decide +kernel
theorem x143LLRRL_ok : x143.left.left.right.right.left.ok sub120Knots samples sector143.left 49152 8192 = true := by decide +kernel
theorem y127LLLRL_ok : y127.left.left.left.right.left.ok sub120Knots samples sector127.right 16384 8192 = true := by decide +kernel
theorem y111LLLRR_ok : y111.left.left.left.right.right.ok sub120Knots samples sector111.right 24576 8192 = true := by decide +kernel
theorem y143LLLLRLRLL_ok : y143.left.left.left.left.right.left.right.left.left.ok sub120Knots samples sector143.right 10240 512 = true := by decide +kernel
theorem x127LLRRR_ok : x127.left.left.right.right.right.ok sub120Knots samples sector127.left 57344 8192 = true := by decide +kernel
theorem x143LLLLRRRR_ok : x143.left.left.left.left.right.right.right.right.ok sub120Knots samples sector143.left 15360 1024 = true := by decide +kernel
theorem x111LLRLL_ok : x111.left.left.right.left.left.ok sub120Knots samples sector111.left 32768 8192 = true := by decide +kernel
theorem x95LRLRR_ok : x95.left.right.left.right.right.ok sub120Knots samples sector95.left 90112 8192 = true := by decide +kernel
theorem y31_ok : y31.ok sub120Knots samples sector31.right 0 262144 = true := by decide +kernel
theorem x111LLLRLRR_ok : x111.left.left.left.right.left.right.right.ok sub120Knots samples sector111.left 22528 2048 = true := by decide +kernel
theorem x111LLLRLL_ok : x111.left.left.left.right.left.left.ok sub120Knots samples sector111.left 16384 4096 = true := by decide +kernel
theorem sector127_ok : sector127.ok ends = true := by decide +kernel
theorem x63LRRL_ok : x63.left.right.right.left.ok sub120Knots samples sector63.left 98304 16384 = true := by decide +kernel
theorem x143R_ok : x143.right.ok sub120Knots samples sector143.left 131072 131072 = true := by decide +kernel
theorem tiles143AAAACBD_ok : tiles143AAAACBD.ok sector143 14336 10240 2048 x143.left.left.left.left.right.right.right y143.left.left.left.left.right.left.right = true := by decide +kernel
theorem x15L_ok : x15.left.ok sub120Knots samples sector15.left 0 131072 = true := by decide +kernel
theorem y15_ok : y15.ok sub120Knots samples sector15.right 0 262144 = true := by decide +kernel
theorem tiles159AAAAA_ok : tiles159AAAAA.ok sector159 0 0 8192 x159.left.left.left.left.left y159.left.left.left.left.left = true := by decide +kernel
theorem y95LR_ok : y95.left.right.ok sub120Knots samples sector95.right 65536 65536 = true := by decide +kernel
theorem tiles159AAACB_ok : tiles159AAACB.ok sector159 24576 16384 8192 x159.left.left.left.right.right y159.left.left.left.right.left = true := by decide +kernel
theorem tiles127AAABBD_ok : tiles127AAABBD.ok sector127 20480 12288 4096 x127.left.left.left.right.left.right y127.left.left.left.left.right.right = true := by decide +kernel
theorem tiles159AACAB_ok : tiles159AACAB.ok sector159 40960 32768 8192 x159.left.left.right.left.right y159.left.left.right.left.left = true := by decide +kernel
theorem tiles79AAA_ok : tiles79AAA.ok sector79 0 0 32768 x79.left.left.left y79.left.left.left = true := by decide +kernel
theorem y159LLRLL_head : rootCheck sector159.right 32768 8192 y159.left.left.right.left.left = true := by decide +kernel
theorem y143_head : rootCheck sector143.right 0 262144 y143 = true := by decide +kernel
theorem y143LLLLRL_head : rootCheck sector143.right 8192 4096 y143.left.left.left.left.right.left = true := by decide +kernel
theorem y127LLR_head : rootCheck sector127.right 32768 32768 y127.left.left.right = true := by decide +kernel
theorem x159LRL_head : rootCheck sector159.left 65536 32768 x159.left.right.left = true := by decide +kernel
theorem x159LLLRL_head : rootCheck sector159.left 16384 8192 x159.left.left.left.right.left = true := by decide +kernel
theorem y111L_head : rootCheck sector111.right 0 131072 y111.left = true := by decide +kernel
theorem tiles159AAB_ok : tiles159AAB.ok sector159 32768 0 32768 x159.left.left.right y159.left.left.left = true := by decide +kernel
theorem x143LLRR_head : rootCheck sector143.left 49152 16384 x143.left.left.right.right = true := by decide +kernel
theorem tiles79B_ok : tiles79B.ok sector79 131072 0 131072 x79.right y79.left = true := by decide +kernel
theorem x127_head : rootCheck sector127.left 0 262144 x127 = true := by decide +kernel
theorem x127LLL_head : rootCheck sector127.left 0 32768 x127.left.left.left = true := by decide +kernel
theorem tiles95B_ok : tiles95B.ok sector95 131072 0 131072 x95.right y95.left = true := by decide +kernel
theorem x111LLRR_head : rootCheck sector111.left 49152 16384 x111.left.left.right.right = true := by decide +kernel
theorem tiles143AAAAA_ok : tiles143AAAAA.ok sector143 0 0 8192 x143.left.left.left.left.left y143.left.left.left.left.left = true := by decide +kernel
theorem x95LRLL_head : rootCheck sector95.left 65536 16384 x95.left.right.left.left = true := by decide +kernel
theorem tiles143AABBA_ok : tiles143AABBA.ok sector143 32768 16384 8192 x143.left.left.right.left.left y143.left.left.left.right.left = true := by decide +kernel
theorem x79_head : rootCheck sector79.left 0 262144 x79 = true := by decide +kernel
theorem x79LRR_head : rootCheck sector79.left 98304 32768 x79.left.right.right = true := by decide +kernel
theorem x63L_head : rootCheck sector63.left 0 131072 x63.left = true := by decide +kernel
theorem tiles127AABBC_ok : tiles127AABBC.ok sector127 40960 16384 8192 x127.left.left.right.left.right y127.left.left.left.right.left = true := by decide +kernel
theorem tiles127AC_ok : tiles127AC.ok sector127 65536 65536 65536 x127.left.right y127.left.right = true := by decide +kernel
theorem x31LR_head : rootCheck sector31.left 65536 65536 x31.left.right = true := by decide +kernel
theorem tiles143AACBB_ok : tiles143AACBB.ok sector143 49152 40960 8192 x143.left.left.right.right.left y143.left.left.right.left.right = true := by decide +kernel
theorem tiles95ABAC_ok : tiles95ABAC.ok sector95 81920 0 16384 x95.left.right.left.right y95.left.left.left.left = true := by decide +kernel
theorem tiles79AC_ok : tiles79AC.ok sector79 65536 65536 65536 x79.left.right y79.left.right = true := by decide +kernel
theorem tiles63ABD_ok : tiles63ABD.ok sector63 98304 32768 32768 x63.left.right.right y63.left.left.right = true := by decide +kernel
theorem tiles159ABD_ok : tiles159ABD.ok sector159 98304 32768 32768 x159.left.right.right y159.left.left.right = true := by decide +kernel
theorem tiles159AAAACBBC_ok : tiles159AAAACBBC.ok sector159 13312 10240 1024 x159.left.left.left.left.right.right.left.right y159.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles143AABC_ok : tiles143AABC.ok sector143 49152 0 16384 x143.left.left.right.right y143.left.left.left.left = true := by decide +kernel
theorem tiles127ABA_ok : tiles127ABA.ok sector127 65536 0 32768 x127.left.right.left y127.left.left.left = true := by decide +kernel
theorem tiles111ABBD_ok : tiles111ABBD.ok sector111 81920 49152 16384 x111.left.right.left.right y111.left.left.right.right = true := by decide +kernel
theorem y79LR_ok : y79.left.right.ok sub120Knots samples sector79.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
