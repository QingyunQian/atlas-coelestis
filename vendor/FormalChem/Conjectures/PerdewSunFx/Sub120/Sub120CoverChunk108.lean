import Conjectures.PerdewSunFx.Sub120.Sub120CoverData15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x159LLLLRLR_ok : x159.left.left.left.left.right.left.right.ok sub120Knots samples sector159.left 10240 2048 = true := by decide +kernel
theorem x143LLLLRRRL_ok : x143.left.left.left.left.right.right.right.left.ok sub120Knots samples sector143.left 14336 1024 = true := by decide +kernel
theorem x127LLLRLLL_ok : x127.left.left.left.right.left.left.left.ok sub120Knots samples sector127.left 16384 2048 = true := by decide +kernel
theorem y159LLLLRR_ok : y159.left.left.left.left.right.right.ok sub120Knots samples sector159.right 12288 4096 = true := by decide +kernel
theorem x95LLRR_ok : x95.left.left.right.right.ok sub120Knots samples sector95.left 49152 16384 = true := by decide +kernel
theorem y95LLLRR_ok : y95.left.left.left.right.right.ok sub120Knots samples sector95.right 24576 8192 = true := by decide +kernel
theorem y143LR_ok : y143.left.right.ok sub120Knots samples sector143.right 65536 65536 = true := by decide +kernel
theorem x127LRLRL_ok : x127.left.right.left.right.left.ok sub120Knots samples sector127.left 81920 8192 = true := by decide +kernel
theorem y159LLLLRLL_ok : y159.left.left.left.left.right.left.left.ok sub120Knots samples sector159.right 8192 2048 = true := by decide +kernel
theorem y159LLLRLR_ok : y159.left.left.left.right.left.right.ok sub120Knots samples sector159.right 20480 4096 = true := by decide +kernel
theorem y63LLLR_ok : y63.left.left.left.right.ok sub120Knots samples sector63.right 16384 16384 = true := by decide +kernel
theorem x79LRRLR_ok : x79.left.right.right.left.right.ok sub120Knots samples sector79.left 106496 8192 = true := by decide +kernel
theorem x47LL_ok : x47.left.left.ok sub120Knots samples sector47.left 0 65536 = true := by decide +kernel
theorem x47R_ok : x47.right.ok sub120Knots samples sector47.left 131072 131072 = true := by decide +kernel
theorem sector143_ok : sector143.ok ends = true := by decide +kernel
theorem x63LRRR_ok : x63.left.right.right.right.ok sub120Knots samples sector63.left 114688 16384 = true := by decide +kernel
theorem x95LLLRL_ok : x95.left.left.left.right.left.ok sub120Knots samples sector95.left 16384 8192 = true := by decide +kernel
theorem x159LLLLLR_ok : x159.left.left.left.left.left.right.ok sub120Knots samples sector159.left 4096 4096 = true := by decide +kernel
theorem tiles143AAACB_ok : tiles143AAACB.ok sector143 24576 16384 8192 x143.left.left.left.right.right y143.left.left.left.right.left = true := by decide +kernel
theorem x143LLLLRL_ok : x143.left.left.left.left.right.left.ok sub120Knots samples sector143.left 8192 4096 = true := by decide +kernel
theorem tiles159AACC_ok : tiles159AACC.ok sector159 49152 49152 16384 x159.left.left.right.right y159.left.left.right.right = true := by decide +kernel
theorem tiles143AAAACBA_ok : tiles143AAAACBA.ok sector143 12288 8192 2048 x143.left.left.left.left.right.right.left y143.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles127AAAA_ok : tiles127AAAA.ok sector127 0 0 16384 x127.left.left.left.left y127.left.left.left.left = true := by decide +kernel
theorem tiles111AAABD_ok : tiles111AAABD.ok sector111 24576 8192 8192 x111.left.left.left.right.right y111.left.left.left.left.right = true := by decide +kernel
theorem tiles143AACBA_ok : tiles143AACBA.ok sector143 49152 32768 8192 x143.left.left.right.right.left y143.left.left.right.left.left = true := by decide +kernel
theorem tiles159AAAB_ok : tiles159AAAB.ok sector159 16384 0 16384 x159.left.left.left.right y159.left.left.left.left = true := by decide +kernel
theorem y159LL_head : rootCheck sector159.right 0 65536 y159.left.left = true := by decide +kernel
theorem y159LLLLR_head : rootCheck sector159.right 8192 8192 y159.left.left.left.left.right = true := by decide +kernel
theorem y143LLRL_head : rootCheck sector143.right 32768 16384 y143.left.left.right.left = true := by decide +kernel
theorem tiles47AA_ok : tiles47AA.ok sector47 0 0 65536 x47.left.left y47.left.left = true := by decide +kernel
theorem y127LLLLR_head : rootCheck sector127.right 8192 8192 y127.left.left.left.left.right = true := by decide +kernel
theorem x159LLRL_head : rootCheck sector159.left 32768 16384 x159.left.left.right.left = true := by decide +kernel
theorem x159LLLLRL_head : rootCheck sector159.left 8192 4096 x159.left.left.left.left.right.left = true := by decide +kernel
theorem y111LLLR_head : rootCheck sector111.right 16384 16384 y111.left.left.left.right = true := by decide +kernel
theorem x143LR_head : rootCheck sector143.left 65536 65536 x143.left.right = true := by decide +kernel
theorem x143LLLRL_head : rootCheck sector143.left 16384 8192 x143.left.left.left.right.left = true := by decide +kernel
theorem y95LLLR_head : rootCheck sector95.right 16384 16384 y95.left.left.left.right = true := by decide +kernel
theorem x127LRLL_head : rootCheck sector127.left 65536 16384 x127.left.right.left.left = true := by decide +kernel
theorem tiles127ABBAA_ok : tiles127ABBAA.ok sector127 65536 32768 8192 x127.left.right.left.left.left y127.left.left.right.left.left = true := by decide +kernel
theorem x111LRLR_head : rootCheck sector111.left 81920 16384 x111.left.right.left.right = true := by decide +kernel
theorem y63_head : rootCheck sector63.right 0 262144 y63 = true := by decide +kernel
theorem tiles143AC_ok : tiles143AC.ok sector143 65536 65536 65536 x143.left.right y143.left.right = true := by decide +kernel
theorem x95LLLR_head : rootCheck sector95.left 16384 16384 x95.left.left.left.right = true := by decide +kernel
theorem y47_head : rootCheck sector47.right 0 262144 y47 = true := by decide +kernel
theorem x79L_head : rootCheck sector79.left 0 131072 x79.left = true := by decide +kernel
theorem tiles127ABD_ok : tiles127ABD.ok sector127 98304 32768 32768 x127.left.right.right y127.left.left.right = true := by decide +kernel
theorem tiles31AA_ok : tiles31AA.ok sector31 0 0 65536 x31.left.left y31.left.left = true := by decide +kernel
theorem x47_head : rootCheck sector47.left 0 262144 x47 = true := by decide +kernel
theorem x31L_head : rootCheck sector31.left 0 131072 x31.left = true := by decide +kernel
theorem tiles143C_ok : tiles143C.ok sector143 131072 131072 131072 x143.right y143.right = true := by decide +kernel
theorem tiles95ABDAB_ok : tiles95ABDAB.ok sector95 98304 40960 8192 x95.left.right.right.left.left y95.left.left.right.left.right = true := by decide +kernel
theorem tiles95AAABC_ok : tiles95AAABC.ok sector95 24576 0 8192 x95.left.left.left.right.right y95.left.left.left.left.left = true := by decide +kernel
theorem tiles63C_ok : tiles63C.ok sector63 131072 131072 131072 x63.right y63.right = true := by decide +kernel
theorem tiles31ABD_ok : tiles31ABD.ok sector31 98304 32768 32768 x31.left.right.right y31.left.left.right = true := by decide +kernel
theorem tiles159AAAACBD_ok : tiles159AAAACBD.ok sector159 14336 10240 2048 x159.left.left.left.left.right.right.right y159.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles143AACBC_ok : tiles143AACBC.ok sector143 57344 32768 8192 x143.left.left.right.right.right y143.left.left.right.left.left = true := by decide +kernel
theorem tiles127ABBB_ok : tiles127ABBB.ok sector127 65536 49152 16384 x127.left.right.left.left y127.left.left.right.right = true := by decide +kernel
theorem tiles111AC_ok : tiles111AC.ok sector111 65536 65536 65536 x111.left.right y111.left.right = true := by decide +kernel
theorem y95R_ok : y95.right.ok sub120Knots samples sector95.right 131072 131072 = true := by decide +kernel
theorem y127R_ok : y127.right.ok sub120Knots samples sector127.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
