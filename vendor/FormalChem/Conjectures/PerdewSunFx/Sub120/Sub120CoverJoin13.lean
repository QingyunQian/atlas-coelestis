import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk13
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk24
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk40
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk56
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk72
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk89
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk105
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk117
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk133
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk150

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x13_ok : x13.ok sub120Knots samples sector13.left 0 262144 = true := axisJoin x13 x13_head x13L_ok x13R_ok
theorem x29LRL_ok : x29.left.right.left.ok sub120Knots samples sector29.left 65536 32768 = true := axisJoin x29.left.right.left x29LRL_head x29LRLL_ok x29LRLR_ok
theorem x29LR_ok : x29.left.right.ok sub120Knots samples sector29.left 65536 65536 = true := axisJoin x29.left.right x29LR_head x29LRL_ok x29LRR_ok
theorem x29L_ok : x29.left.ok sub120Knots samples sector29.left 0 131072 = true := axisJoin x29.left x29L_head x29LL_ok x29LR_ok
theorem x29_ok : x29.ok sub120Knots samples sector29.left 0 262144 = true := axisJoin x29 x29_head x29L_ok x29R_ok
theorem tiles29AB_ok : tiles29AB.ok sector29 65536 0 65536 x29.left.right y29.left.left = true := fullJoin (by decide +kernel) tiles29ABA_ok tiles29ABB_ok tiles29ABC_ok tiles29ABD_ok
theorem tiles29A_ok : tiles29A.ok sector29 0 0 131072 x29.left y29.left = true := diagJoin (by decide +kernel) tiles29AA_ok tiles29AB_ok tiles29AC_ok
theorem tiles29_ok : tiles29.ok sector29 0 0 262144 x29 y29 = true := diagJoin (by decide +kernel) tiles29A_ok tiles29B_ok tiles29C_ok
theorem x45LRL_ok : x45.left.right.left.ok sub120Knots samples sector45.left 65536 32768 = true := axisJoin x45.left.right.left x45LRL_head x45LRLL_ok x45LRLR_ok
theorem x45LRR_ok : x45.left.right.right.ok sub120Knots samples sector45.left 98304 32768 = true := axisJoin x45.left.right.right x45LRR_head x45LRRL_ok x45LRRR_ok
theorem x45LR_ok : x45.left.right.ok sub120Knots samples sector45.left 65536 65536 = true := axisJoin x45.left.right x45LR_head x45LRL_ok x45LRR_ok
theorem x45L_ok : x45.left.ok sub120Knots samples sector45.left 0 131072 = true := axisJoin x45.left x45L_head x45LL_ok x45LR_ok
theorem x45_ok : x45.ok sub120Knots samples sector45.left 0 262144 = true := axisJoin x45 x45_head x45L_ok x45R_ok
theorem y45LLL_ok : y45.left.left.left.ok sub120Knots samples sector45.right 0 32768 = true := axisJoin y45.left.left.left y45LLL_head y45LLLL_ok y45LLLR_ok
theorem y45LL_ok : y45.left.left.ok sub120Knots samples sector45.right 0 65536 = true := axisJoin y45.left.left y45LL_head y45LLL_ok y45LLR_ok
theorem y45L_ok : y45.left.ok sub120Knots samples sector45.right 0 131072 = true := axisJoin y45.left y45L_head y45LL_ok y45LR_ok
theorem y45_ok : y45.ok sub120Knots samples sector45.right 0 262144 = true := axisJoin y45 y45_head y45L_ok y45R_ok
theorem tiles45AB_ok : tiles45AB.ok sector45 65536 0 65536 x45.left.right y45.left.left = true := fullJoin (by decide +kernel) tiles45ABA_ok tiles45ABB_ok tiles45ABC_ok tiles45ABD_ok
theorem tiles45A_ok : tiles45A.ok sector45 0 0 131072 x45.left y45.left = true := diagJoin (by decide +kernel) tiles45AA_ok tiles45AB_ok tiles45AC_ok
theorem tiles45_ok : tiles45.ok sector45 0 0 262144 x45 y45 = true := diagJoin (by decide +kernel) tiles45A_ok tiles45B_ok tiles45C_ok
theorem x61LLR_ok : x61.left.left.right.ok sub120Knots samples sector61.left 32768 32768 = true := axisJoin x61.left.left.right x61LLR_head x61LLRL_ok x61LLRR_ok
theorem x61LL_ok : x61.left.left.ok sub120Knots samples sector61.left 0 65536 = true := axisJoin x61.left.left x61LL_head x61LLL_ok x61LLR_ok
theorem x61LRL_ok : x61.left.right.left.ok sub120Knots samples sector61.left 65536 32768 = true := axisJoin x61.left.right.left x61LRL_head x61LRLL_ok x61LRLR_ok
theorem x61LRR_ok : x61.left.right.right.ok sub120Knots samples sector61.left 98304 32768 = true := axisJoin x61.left.right.right x61LRR_head x61LRRL_ok x61LRRR_ok
theorem x61LR_ok : x61.left.right.ok sub120Knots samples sector61.left 65536 65536 = true := axisJoin x61.left.right x61LR_head x61LRL_ok x61LRR_ok
theorem x61L_ok : x61.left.ok sub120Knots samples sector61.left 0 131072 = true := axisJoin x61.left x61L_head x61LL_ok x61LR_ok
theorem x61_ok : x61.ok sub120Knots samples sector61.left 0 262144 = true := axisJoin x61 x61_head x61L_ok x61R_ok
theorem y61LLL_ok : y61.left.left.left.ok sub120Knots samples sector61.right 0 32768 = true := axisJoin y61.left.left.left y61LLL_head y61LLLL_ok y61LLLR_ok
theorem y61LL_ok : y61.left.left.ok sub120Knots samples sector61.right 0 65536 = true := axisJoin y61.left.left y61LL_head y61LLL_ok y61LLR_ok
theorem y61L_ok : y61.left.ok sub120Knots samples sector61.right 0 131072 = true := axisJoin y61.left y61L_head y61LL_ok y61LR_ok
theorem y61_ok : y61.ok sub120Knots samples sector61.right 0 262144 = true := axisJoin y61 y61_head y61L_ok y61R_ok
theorem tiles61AB_ok : tiles61AB.ok sector61 65536 0 65536 x61.left.right y61.left.left = true := fullJoin (by decide +kernel) tiles61ABA_ok tiles61ABB_ok tiles61ABC_ok tiles61ABD_ok
theorem tiles61A_ok : tiles61A.ok sector61 0 0 131072 x61.left y61.left = true := diagJoin (by decide +kernel) tiles61AA_ok tiles61AB_ok tiles61AC_ok
theorem tiles61_ok : tiles61.ok sector61 0 0 262144 x61 y61 = true := diagJoin (by decide +kernel) tiles61A_ok tiles61B_ok tiles61C_ok
theorem x77LLRL_ok : x77.left.left.right.left.ok sub120Knots samples sector77.left 32768 16384 = true := axisJoin x77.left.left.right.left x77LLRL_head x77LLRLL_ok x77LLRLR_ok
theorem x77LLR_ok : x77.left.left.right.ok sub120Knots samples sector77.left 32768 32768 = true := axisJoin x77.left.left.right x77LLR_head x77LLRL_ok x77LLRR_ok
theorem x77LL_ok : x77.left.left.ok sub120Knots samples sector77.left 0 65536 = true := axisJoin x77.left.left x77LL_head x77LLL_ok x77LLR_ok
theorem x77LRL_ok : x77.left.right.left.ok sub120Knots samples sector77.left 65536 32768 = true := axisJoin x77.left.right.left x77LRL_head x77LRLL_ok x77LRLR_ok
theorem x77LRRL_ok : x77.left.right.right.left.ok sub120Knots samples sector77.left 98304 16384 = true := axisJoin x77.left.right.right.left x77LRRL_head x77LRRLL_ok x77LRRLR_ok
theorem x77LRR_ok : x77.left.right.right.ok sub120Knots samples sector77.left 98304 32768 = true := axisJoin x77.left.right.right x77LRR_head x77LRRL_ok x77LRRR_ok
theorem x77LR_ok : x77.left.right.ok sub120Knots samples sector77.left 65536 65536 = true := axisJoin x77.left.right x77LR_head x77LRL_ok x77LRR_ok
theorem x77L_ok : x77.left.ok sub120Knots samples sector77.left 0 131072 = true := axisJoin x77.left x77L_head x77LL_ok x77LR_ok
theorem x77_ok : x77.ok sub120Knots samples sector77.left 0 262144 = true := axisJoin x77 x77_head x77L_ok x77R_ok
theorem y77LLL_ok : y77.left.left.left.ok sub120Knots samples sector77.right 0 32768 = true := axisJoin y77.left.left.left y77LLL_head y77LLLL_ok y77LLLR_ok
theorem y77LL_ok : y77.left.left.ok sub120Knots samples sector77.right 0 65536 = true := axisJoin y77.left.left y77LL_head y77LLL_ok y77LLR_ok
theorem y77L_ok : y77.left.ok sub120Knots samples sector77.right 0 131072 = true := axisJoin y77.left y77L_head y77LL_ok y77LR_ok
theorem y77_ok : y77.ok sub120Knots samples sector77.right 0 262144 = true := axisJoin y77 y77_head y77L_ok y77R_ok
theorem tiles77AAB_ok : tiles77AAB.ok sector77 32768 0 32768 x77.left.left.right y77.left.left.left = true := fullJoin (by decide +kernel) tiles77AABA_ok tiles77AABB_ok tiles77AABC_ok tiles77AABD_ok
theorem tiles77AA_ok : tiles77AA.ok sector77 0 0 65536 x77.left.left y77.left.left = true := diagJoin (by decide +kernel) tiles77AAA_ok tiles77AAB_ok tiles77AAC_ok
theorem tiles77ABCB_ok : tiles77ABCB.ok sector77 98304 16384 16384 x77.left.right.right.left y77.left.left.left.right = true := fullJoin (by decide +kernel) tiles77ABCBA_ok tiles77ABCBB_ok tiles77ABCBC_ok tiles77ABCBD_ok
theorem tiles77ABC_ok : tiles77ABC.ok sector77 98304 0 32768 x77.left.right.right y77.left.left.left = true := fullJoin (by decide +kernel) tiles77ABCA_ok tiles77ABCB_ok tiles77ABCC_ok tiles77ABCD_ok
theorem tiles77AB_ok : tiles77AB.ok sector77 65536 0 65536 x77.left.right y77.left.left = true := fullJoin (by decide +kernel) tiles77ABA_ok tiles77ABB_ok tiles77ABC_ok tiles77ABD_ok
theorem tiles77A_ok : tiles77A.ok sector77 0 0 131072 x77.left y77.left = true := diagJoin (by decide +kernel) tiles77AA_ok tiles77AB_ok tiles77AC_ok
theorem tiles77_ok : tiles77.ok sector77 0 0 262144 x77 y77 = true := diagJoin (by decide +kernel) tiles77A_ok tiles77B_ok tiles77C_ok
theorem x93LLLRR_ok : x93.left.left.left.right.right.ok sub120Knots samples sector93.left 24576 8192 = true := axisJoin x93.left.left.left.right.right x93LLLRR_head x93LLLRRL_ok x93LLLRRR_ok
theorem x93LLLR_ok : x93.left.left.left.right.ok sub120Knots samples sector93.left 16384 16384 = true := axisJoin x93.left.left.left.right x93LLLR_head x93LLLRL_ok x93LLLRR_ok
theorem x93LLL_ok : x93.left.left.left.ok sub120Knots samples sector93.left 0 32768 = true := axisJoin x93.left.left.left x93LLL_head x93LLLL_ok x93LLLR_ok
theorem x93LLRL_ok : x93.left.left.right.left.ok sub120Knots samples sector93.left 32768 16384 = true := axisJoin x93.left.left.right.left x93LLRL_head x93LLRLL_ok x93LLRLR_ok
theorem x93LLRR_ok : x93.left.left.right.right.ok sub120Knots samples sector93.left 49152 16384 = true := axisJoin x93.left.left.right.right x93LLRR_head x93LLRRL_ok x93LLRRR_ok
theorem x93LLR_ok : x93.left.left.right.ok sub120Knots samples sector93.left 32768 32768 = true := axisJoin x93.left.left.right x93LLR_head x93LLRL_ok x93LLRR_ok
theorem x93LL_ok : x93.left.left.ok sub120Knots samples sector93.left 0 65536 = true := axisJoin x93.left.left x93LL_head x93LLL_ok x93LLR_ok
theorem x93LRLL_ok : x93.left.right.left.left.ok sub120Knots samples sector93.left 65536 16384 = true := axisJoin x93.left.right.left.left x93LRLL_head x93LRLLL_ok x93LRLLR_ok
theorem x93LRLR_ok : x93.left.right.left.right.ok sub120Knots samples sector93.left 81920 16384 = true := axisJoin x93.left.right.left.right x93LRLR_head x93LRLRL_ok x93LRLRR_ok
theorem x93LRL_ok : x93.left.right.left.ok sub120Knots samples sector93.left 65536 32768 = true := axisJoin x93.left.right.left x93LRL_head x93LRLL_ok x93LRLR_ok
theorem x93LRRL_ok : x93.left.right.right.left.ok sub120Knots samples sector93.left 98304 16384 = true := axisJoin x93.left.right.right.left x93LRRL_head x93LRRLL_ok x93LRRLR_ok
theorem x93LRR_ok : x93.left.right.right.ok sub120Knots samples sector93.left 98304 32768 = true := axisJoin x93.left.right.right x93LRR_head x93LRRL_ok x93LRRR_ok
theorem x93LR_ok : x93.left.right.ok sub120Knots samples sector93.left 65536 65536 = true := axisJoin x93.left.right x93LR_head x93LRL_ok x93LRR_ok
theorem x93L_ok : x93.left.ok sub120Knots samples sector93.left 0 131072 = true := axisJoin x93.left x93L_head x93LL_ok x93LR_ok
theorem x93_ok : x93.ok sub120Knots samples sector93.left 0 262144 = true := axisJoin x93 x93_head x93L_ok x93R_ok
theorem y93LLLLR_ok : y93.left.left.left.left.right.ok sub120Knots samples sector93.right 8192 8192 = true := axisJoin y93.left.left.left.left.right y93LLLLR_head y93LLLLRL_ok y93LLLLRR_ok
theorem y93LLLL_ok : y93.left.left.left.left.ok sub120Knots samples sector93.right 0 16384 = true := axisJoin y93.left.left.left.left y93LLLL_head y93LLLLL_ok y93LLLLR_ok
theorem y93LLLR_ok : y93.left.left.left.right.ok sub120Knots samples sector93.right 16384 16384 = true := axisJoin y93.left.left.left.right y93LLLR_head y93LLLRL_ok y93LLLRR_ok
theorem y93LLL_ok : y93.left.left.left.ok sub120Knots samples sector93.right 0 32768 = true := axisJoin y93.left.left.left y93LLL_head y93LLLL_ok y93LLLR_ok
theorem y93LL_ok : y93.left.left.ok sub120Knots samples sector93.right 0 65536 = true := axisJoin y93.left.left y93LL_head y93LLL_ok y93LLR_ok
theorem y93L_ok : y93.left.ok sub120Knots samples sector93.right 0 131072 = true := axisJoin y93.left y93L_head y93LL_ok y93LR_ok
theorem y93_ok : y93.ok sub120Knots samples sector93.right 0 262144 = true := axisJoin y93 y93_head y93L_ok y93R_ok
theorem tiles93AAA_ok : tiles93AAA.ok sector93 0 0 32768 x93.left.left.left y93.left.left.left = true := diagJoin (by decide +kernel) tiles93AAAA_ok tiles93AAAB_ok tiles93AAAC_ok
theorem tiles93AAB_ok : tiles93AAB.ok sector93 32768 0 32768 x93.left.left.right y93.left.left.left = true := fullJoin (by decide +kernel) tiles93AABA_ok tiles93AABB_ok tiles93AABC_ok tiles93AABD_ok
theorem tiles93AA_ok : tiles93AA.ok sector93 0 0 65536 x93.left.left y93.left.left = true := diagJoin (by decide +kernel) tiles93AAA_ok tiles93AAB_ok tiles93AAC_ok
theorem tiles93ABA_ok : tiles93ABA.ok sector93 65536 0 32768 x93.left.right.left y93.left.left.left = true := fullJoin (by decide +kernel) tiles93ABAA_ok tiles93ABAB_ok tiles93ABAC_ok tiles93ABAD_ok
theorem tiles93ABD_ok : tiles93ABD.ok sector93 98304 32768 32768 x93.left.right.right y93.left.left.right = true := fullJoin (by decide +kernel) tiles93ABDA_ok tiles93ABDB_ok tiles93ABDC_ok tiles93ABDD_ok
theorem tiles93AB_ok : tiles93AB.ok sector93 65536 0 65536 x93.left.right y93.left.left = true := fullJoin (by decide +kernel) tiles93ABA_ok tiles93ABB_ok tiles93ABC_ok tiles93ABD_ok
theorem tiles93A_ok : tiles93A.ok sector93 0 0 131072 x93.left y93.left = true := diagJoin (by decide +kernel) tiles93AA_ok tiles93AB_ok tiles93AC_ok
theorem tiles93_ok : tiles93.ok sector93 0 0 262144 x93 y93 = true := diagJoin (by decide +kernel) tiles93A_ok tiles93B_ok tiles93C_ok
theorem x109LLLRLR_ok : x109.left.left.left.right.left.right.ok sub120Knots samples sector109.left 20480 4096 = true := axisJoin x109.left.left.left.right.left.right x109LLLRLR_head x109LLLRLRL_ok x109LLLRLRR_ok
theorem x109LLLRL_ok : x109.left.left.left.right.left.ok sub120Knots samples sector109.left 16384 8192 = true := axisJoin x109.left.left.left.right.left x109LLLRL_head x109LLLRLL_ok x109LLLRLR_ok
theorem x109LLLR_ok : x109.left.left.left.right.ok sub120Knots samples sector109.left 16384 16384 = true := axisJoin x109.left.left.left.right x109LLLR_head x109LLLRL_ok x109LLLRR_ok
theorem x109LLL_ok : x109.left.left.left.ok sub120Knots samples sector109.left 0 32768 = true := axisJoin x109.left.left.left x109LLL_head x109LLLL_ok x109LLLR_ok
theorem x109LLRL_ok : x109.left.left.right.left.ok sub120Knots samples sector109.left 32768 16384 = true := axisJoin x109.left.left.right.left x109LLRL_head x109LLRLL_ok x109LLRLR_ok
theorem x109LLRR_ok : x109.left.left.right.right.ok sub120Knots samples sector109.left 49152 16384 = true := axisJoin x109.left.left.right.right x109LLRR_head x109LLRRL_ok x109LLRRR_ok
theorem x109LLR_ok : x109.left.left.right.ok sub120Knots samples sector109.left 32768 32768 = true := axisJoin x109.left.left.right x109LLR_head x109LLRL_ok x109LLRR_ok
theorem x109LL_ok : x109.left.left.ok sub120Knots samples sector109.left 0 65536 = true := axisJoin x109.left.left x109LL_head x109LLL_ok x109LLR_ok
theorem x109LRLL_ok : x109.left.right.left.left.ok sub120Knots samples sector109.left 65536 16384 = true := axisJoin x109.left.right.left.left x109LRLL_head x109LRLLL_ok x109LRLLR_ok
theorem x109LRLRR_ok : x109.left.right.left.right.right.ok sub120Knots samples sector109.left 90112 8192 = true := axisJoin x109.left.right.left.right.right x109LRLRR_head x109LRLRRL_ok x109LRLRRR_ok
theorem x109LRLR_ok : x109.left.right.left.right.ok sub120Knots samples sector109.left 81920 16384 = true := axisJoin x109.left.right.left.right x109LRLR_head x109LRLRL_ok x109LRLRR_ok
theorem x109LRL_ok : x109.left.right.left.ok sub120Knots samples sector109.left 65536 32768 = true := axisJoin x109.left.right.left x109LRL_head x109LRLL_ok x109LRLR_ok
theorem x109LRRL_ok : x109.left.right.right.left.ok sub120Knots samples sector109.left 98304 16384 = true := axisJoin x109.left.right.right.left x109LRRL_head x109LRRLL_ok x109LRRLR_ok
theorem x109LRR_ok : x109.left.right.right.ok sub120Knots samples sector109.left 98304 32768 = true := axisJoin x109.left.right.right x109LRR_head x109LRRL_ok x109LRRR_ok
theorem x109LR_ok : x109.left.right.ok sub120Knots samples sector109.left 65536 65536 = true := axisJoin x109.left.right x109LR_head x109LRL_ok x109LRR_ok
theorem x109L_ok : x109.left.ok sub120Knots samples sector109.left 0 131072 = true := axisJoin x109.left x109L_head x109LL_ok x109LR_ok
theorem x109_ok : x109.ok sub120Knots samples sector109.left 0 262144 = true := axisJoin x109 x109_head x109L_ok x109R_ok
theorem y109LLLLRL_ok : y109.left.left.left.left.right.left.ok sub120Knots samples sector109.right 8192 4096 = true := axisJoin y109.left.left.left.left.right.left y109LLLLRL_head y109LLLLRLL_ok y109LLLLRLR_ok
theorem y109LLLLR_ok : y109.left.left.left.left.right.ok sub120Knots samples sector109.right 8192 8192 = true := axisJoin y109.left.left.left.left.right y109LLLLR_head y109LLLLRL_ok y109LLLLRR_ok
theorem y109LLLL_ok : y109.left.left.left.left.ok sub120Knots samples sector109.right 0 16384 = true := axisJoin y109.left.left.left.left y109LLLL_head y109LLLLL_ok y109LLLLR_ok
theorem y109LLLR_ok : y109.left.left.left.right.ok sub120Knots samples sector109.right 16384 16384 = true := axisJoin y109.left.left.left.right y109LLLR_head y109LLLRL_ok y109LLLRR_ok
theorem y109LLL_ok : y109.left.left.left.ok sub120Knots samples sector109.right 0 32768 = true := axisJoin y109.left.left.left y109LLL_head y109LLLL_ok y109LLLR_ok
theorem y109LLRL_ok : y109.left.left.right.left.ok sub120Knots samples sector109.right 32768 16384 = true := axisJoin y109.left.left.right.left y109LLRL_head y109LLRLL_ok y109LLRLR_ok
theorem y109LLR_ok : y109.left.left.right.ok sub120Knots samples sector109.right 32768 32768 = true := axisJoin y109.left.left.right y109LLR_head y109LLRL_ok y109LLRR_ok
theorem y109LL_ok : y109.left.left.ok sub120Knots samples sector109.right 0 65536 = true := axisJoin y109.left.left y109LL_head y109LLL_ok y109LLR_ok
theorem y109L_ok : y109.left.ok sub120Knots samples sector109.right 0 131072 = true := axisJoin y109.left y109L_head y109LL_ok y109LR_ok
theorem y109_ok : y109.ok sub120Knots samples sector109.right 0 262144 = true := axisJoin y109 y109_head y109L_ok y109R_ok
theorem tiles109AAAB_ok : tiles109AAAB.ok sector109 16384 0 16384 x109.left.left.left.right y109.left.left.left.left = true := fullJoin (by decide +kernel) tiles109AAABA_ok tiles109AAABB_ok tiles109AAABC_ok tiles109AAABD_ok
theorem tiles109AAA_ok : tiles109AAA.ok sector109 0 0 32768 x109.left.left.left y109.left.left.left = true := diagJoin (by decide +kernel) tiles109AAAA_ok tiles109AAAB_ok tiles109AAAC_ok
theorem tiles109AABD_ok : tiles109AABD.ok sector109 49152 16384 16384 x109.left.left.right.right y109.left.left.left.right = true := fullJoin (by decide +kernel) tiles109AABDA_ok tiles109AABDB_ok tiles109AABDC_ok tiles109AABDD_ok
theorem tiles109AAB_ok : tiles109AAB.ok sector109 32768 0 32768 x109.left.left.right y109.left.left.left = true := fullJoin (by decide +kernel) tiles109AABA_ok tiles109AABB_ok tiles109AABC_ok tiles109AABD_ok
theorem tiles109AA_ok : tiles109AA.ok sector109 0 0 65536 x109.left.left y109.left.left = true := diagJoin (by decide +kernel) tiles109AAA_ok tiles109AAB_ok tiles109AAC_ok
theorem tiles109ABBCD_ok : tiles109ABBCD.ok sector109 90112 40960 8192 x109.left.right.left.right.right y109.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles109ABBCDA_ok tiles109ABBCDB_ok tiles109ABBCDC_ok tiles109ABBCDD_ok
theorem tiles109ABBC_ok : tiles109ABBC.ok sector109 81920 32768 16384 x109.left.right.left.right y109.left.left.right.left = true := fullJoin (by decide +kernel) tiles109ABBCA_ok tiles109ABBCB_ok tiles109ABBCC_ok tiles109ABBCD_ok
theorem tiles109ABB_ok : tiles109ABB.ok sector109 65536 32768 32768 x109.left.right.left y109.left.left.right = true := fullJoin (by decide +kernel) tiles109ABBA_ok tiles109ABBB_ok tiles109ABBC_ok tiles109ABBD_ok
theorem tiles109ABD_ok : tiles109ABD.ok sector109 98304 32768 32768 x109.left.right.right y109.left.left.right = true := fullJoin (by decide +kernel) tiles109ABDA_ok tiles109ABDB_ok tiles109ABDC_ok tiles109ABDD_ok
theorem tiles109AB_ok : tiles109AB.ok sector109 65536 0 65536 x109.left.right y109.left.left = true := fullJoin (by decide +kernel) tiles109ABA_ok tiles109ABB_ok tiles109ABC_ok tiles109ABD_ok
theorem tiles109A_ok : tiles109A.ok sector109 0 0 131072 x109.left y109.left = true := diagJoin (by decide +kernel) tiles109AA_ok tiles109AB_ok tiles109AC_ok
theorem tiles109_ok : tiles109.ok sector109 0 0 262144 x109 y109 = true := diagJoin (by decide +kernel) tiles109A_ok tiles109B_ok tiles109C_ok
theorem x125LLLRLL_ok : x125.left.left.left.right.left.left.ok sub120Knots samples sector125.left 16384 4096 = true := axisJoin x125.left.left.left.right.left.left x125LLLRLL_head x125LLLRLLL_ok x125LLLRLLR_ok
theorem x125LLLRL_ok : x125.left.left.left.right.left.ok sub120Knots samples sector125.left 16384 8192 = true := axisJoin x125.left.left.left.right.left x125LLLRL_head x125LLLRLL_ok x125LLLRLR_ok
theorem x125LLLR_ok : x125.left.left.left.right.ok sub120Knots samples sector125.left 16384 16384 = true := axisJoin x125.left.left.left.right x125LLLR_head x125LLLRL_ok x125LLLRR_ok
theorem x125LLL_ok : x125.left.left.left.ok sub120Knots samples sector125.left 0 32768 = true := axisJoin x125.left.left.left x125LLL_head x125LLLL_ok x125LLLR_ok
theorem x125LLRL_ok : x125.left.left.right.left.ok sub120Knots samples sector125.left 32768 16384 = true := axisJoin x125.left.left.right.left x125LLRL_head x125LLRLL_ok x125LLRLR_ok
theorem x125LLRR_ok : x125.left.left.right.right.ok sub120Knots samples sector125.left 49152 16384 = true := axisJoin x125.left.left.right.right x125LLRR_head x125LLRRL_ok x125LLRRR_ok
theorem x125LLR_ok : x125.left.left.right.ok sub120Knots samples sector125.left 32768 32768 = true := axisJoin x125.left.left.right x125LLR_head x125LLRL_ok x125LLRR_ok
theorem x125LL_ok : x125.left.left.ok sub120Knots samples sector125.left 0 65536 = true := axisJoin x125.left.left x125LL_head x125LLL_ok x125LLR_ok
theorem x125LRLLL_ok : x125.left.right.left.left.left.ok sub120Knots samples sector125.left 65536 8192 = true := axisJoin x125.left.right.left.left.left x125LRLLL_head x125LRLLLL_ok x125LRLLLR_ok
theorem x125LRLL_ok : x125.left.right.left.left.ok sub120Knots samples sector125.left 65536 16384 = true := axisJoin x125.left.right.left.left x125LRLL_head x125LRLLL_ok x125LRLLR_ok
theorem x125LRLRL_ok : x125.left.right.left.right.left.ok sub120Knots samples sector125.left 81920 8192 = true := axisJoin x125.left.right.left.right.left x125LRLRL_head x125LRLRLL_ok x125LRLRLR_ok
theorem x125LRLR_ok : x125.left.right.left.right.ok sub120Knots samples sector125.left 81920 16384 = true := axisJoin x125.left.right.left.right x125LRLR_head x125LRLRL_ok x125LRLRR_ok
theorem x125LRL_ok : x125.left.right.left.ok sub120Knots samples sector125.left 65536 32768 = true := axisJoin x125.left.right.left x125LRL_head x125LRLL_ok x125LRLR_ok
theorem x125LR_ok : x125.left.right.ok sub120Knots samples sector125.left 65536 65536 = true := axisJoin x125.left.right x125LR_head x125LRL_ok x125LRR_ok
theorem x125L_ok : x125.left.ok sub120Knots samples sector125.left 0 131072 = true := axisJoin x125.left x125L_head x125LL_ok x125LR_ok
theorem x125_ok : x125.ok sub120Knots samples sector125.left 0 262144 = true := axisJoin x125 x125_head x125L_ok x125R_ok
theorem y125LLLLRL_ok : y125.left.left.left.left.right.left.ok sub120Knots samples sector125.right 8192 4096 = true := axisJoin y125.left.left.left.left.right.left y125LLLLRL_head y125LLLLRLL_ok y125LLLLRLR_ok
theorem y125LLLLR_ok : y125.left.left.left.left.right.ok sub120Knots samples sector125.right 8192 8192 = true := axisJoin y125.left.left.left.left.right y125LLLLR_head y125LLLLRL_ok y125LLLLRR_ok
theorem y125LLLL_ok : y125.left.left.left.left.ok sub120Knots samples sector125.right 0 16384 = true := axisJoin y125.left.left.left.left y125LLLL_head y125LLLLL_ok y125LLLLR_ok
theorem y125LLLR_ok : y125.left.left.left.right.ok sub120Knots samples sector125.right 16384 16384 = true := axisJoin y125.left.left.left.right y125LLLR_head y125LLLRL_ok y125LLLRR_ok
theorem y125LLL_ok : y125.left.left.left.ok sub120Knots samples sector125.right 0 32768 = true := axisJoin y125.left.left.left y125LLL_head y125LLLL_ok y125LLLR_ok
theorem y125LLRLL_ok : y125.left.left.right.left.left.ok sub120Knots samples sector125.right 32768 8192 = true := axisJoin y125.left.left.right.left.left y125LLRLL_head y125LLRLLL_ok y125LLRLLR_ok
theorem y125LLRL_ok : y125.left.left.right.left.ok sub120Knots samples sector125.right 32768 16384 = true := axisJoin y125.left.left.right.left y125LLRL_head y125LLRLL_ok y125LLRLR_ok
theorem y125LLR_ok : y125.left.left.right.ok sub120Knots samples sector125.right 32768 32768 = true := axisJoin y125.left.left.right y125LLR_head y125LLRL_ok y125LLRR_ok
theorem y125LL_ok : y125.left.left.ok sub120Knots samples sector125.right 0 65536 = true := axisJoin y125.left.left y125LL_head y125LLL_ok y125LLR_ok
theorem y125L_ok : y125.left.ok sub120Knots samples sector125.right 0 131072 = true := axisJoin y125.left y125L_head y125LL_ok y125LR_ok
theorem y125_ok : y125.ok sub120Knots samples sector125.right 0 262144 = true := axisJoin y125 y125_head y125L_ok y125R_ok
theorem tiles125AAABB_ok : tiles125AAABB.ok sector125 16384 8192 8192 x125.left.left.left.right.left y125.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles125AAABBA_ok tiles125AAABBB_ok tiles125AAABBC_ok tiles125AAABBD_ok
theorem tiles125AAAB_ok : tiles125AAAB.ok sector125 16384 0 16384 x125.left.left.left.right y125.left.left.left.left = true := fullJoin (by decide +kernel) tiles125AAABA_ok tiles125AAABB_ok tiles125AAABC_ok tiles125AAABD_ok
theorem tiles125AAA_ok : tiles125AAA.ok sector125 0 0 32768 x125.left.left.left y125.left.left.left = true := diagJoin (by decide +kernel) tiles125AAAA_ok tiles125AAAB_ok tiles125AAAC_ok
theorem tiles125AABB_ok : tiles125AABB.ok sector125 32768 16384 16384 x125.left.left.right.left y125.left.left.left.right = true := fullJoin (by decide +kernel) tiles125AABBA_ok tiles125AABBB_ok tiles125AABBC_ok tiles125AABBD_ok
theorem tiles125AAB_ok : tiles125AAB.ok sector125 32768 0 32768 x125.left.left.right y125.left.left.left = true := fullJoin (by decide +kernel) tiles125AABA_ok tiles125AABB_ok tiles125AABC_ok tiles125AABD_ok
theorem tiles125AA_ok : tiles125AA.ok sector125 0 0 65536 x125.left.left y125.left.left = true := diagJoin (by decide +kernel) tiles125AAA_ok tiles125AAB_ok tiles125AAC_ok
theorem tiles125ABBA_ok : tiles125ABBA.ok sector125 65536 32768 16384 x125.left.right.left.left y125.left.left.right.left = true := fullJoin (by decide +kernel) tiles125ABBAA_ok tiles125ABBAB_ok tiles125ABBAC_ok tiles125ABBAD_ok
theorem tiles125ABB_ok : tiles125ABB.ok sector125 65536 32768 32768 x125.left.right.left y125.left.left.right = true := fullJoin (by decide +kernel) tiles125ABBA_ok tiles125ABBB_ok tiles125ABBC_ok tiles125ABBD_ok
theorem tiles125AB_ok : tiles125AB.ok sector125 65536 0 65536 x125.left.right y125.left.left = true := fullJoin (by decide +kernel) tiles125ABA_ok tiles125ABB_ok tiles125ABC_ok tiles125ABD_ok
theorem tiles125A_ok : tiles125A.ok sector125 0 0 131072 x125.left y125.left = true := diagJoin (by decide +kernel) tiles125AA_ok tiles125AB_ok tiles125AC_ok
theorem tiles125_ok : tiles125.ok sector125 0 0 262144 x125 y125 = true := diagJoin (by decide +kernel) tiles125A_ok tiles125B_ok tiles125C_ok
theorem x141LLLLRRR_ok : x141.left.left.left.left.right.right.right.ok sub120Knots samples sector141.left 14336 2048 = true := axisJoin x141.left.left.left.left.right.right.right x141LLLLRRR_head x141LLLLRRRL_ok x141LLLLRRRR_ok
theorem x141LLLLRR_ok : x141.left.left.left.left.right.right.ok sub120Knots samples sector141.left 12288 4096 = true := axisJoin x141.left.left.left.left.right.right x141LLLLRR_head x141LLLLRRL_ok x141LLLLRRR_ok
theorem x141LLLLR_ok : x141.left.left.left.left.right.ok sub120Knots samples sector141.left 8192 8192 = true := axisJoin x141.left.left.left.left.right x141LLLLR_head x141LLLLRL_ok x141LLLLRR_ok
theorem x141LLLL_ok : x141.left.left.left.left.ok sub120Knots samples sector141.left 0 16384 = true := axisJoin x141.left.left.left.left x141LLLL_head x141LLLLL_ok x141LLLLR_ok
theorem x141LLLRL_ok : x141.left.left.left.right.left.ok sub120Knots samples sector141.left 16384 8192 = true := axisJoin x141.left.left.left.right.left x141LLLRL_head x141LLLRLL_ok x141LLLRLR_ok
theorem x141LLLR_ok : x141.left.left.left.right.ok sub120Knots samples sector141.left 16384 16384 = true := axisJoin x141.left.left.left.right x141LLLR_head x141LLLRL_ok x141LLLRR_ok
theorem x141LLL_ok : x141.left.left.left.ok sub120Knots samples sector141.left 0 32768 = true := axisJoin x141.left.left.left x141LLL_head x141LLLL_ok x141LLLR_ok
theorem x141LLRL_ok : x141.left.left.right.left.ok sub120Knots samples sector141.left 32768 16384 = true := axisJoin x141.left.left.right.left x141LLRL_head x141LLRLL_ok x141LLRLR_ok
theorem x141LLRR_ok : x141.left.left.right.right.ok sub120Knots samples sector141.left 49152 16384 = true := axisJoin x141.left.left.right.right x141LLRR_head x141LLRRL_ok x141LLRRR_ok
theorem x141LLR_ok : x141.left.left.right.ok sub120Knots samples sector141.left 32768 32768 = true := axisJoin x141.left.left.right x141LLR_head x141LLRL_ok x141LLRR_ok
theorem x141LL_ok : x141.left.left.ok sub120Knots samples sector141.left 0 65536 = true := axisJoin x141.left.left x141LL_head x141LLL_ok x141LLR_ok
theorem x141LRLL_ok : x141.left.right.left.left.ok sub120Knots samples sector141.left 65536 16384 = true := axisJoin x141.left.right.left.left x141LRLL_head x141LRLLL_ok x141LRLLR_ok
theorem x141LRL_ok : x141.left.right.left.ok sub120Knots samples sector141.left 65536 32768 = true := axisJoin x141.left.right.left x141LRL_head x141LRLL_ok x141LRLR_ok
theorem x141LR_ok : x141.left.right.ok sub120Knots samples sector141.left 65536 65536 = true := axisJoin x141.left.right x141LR_head x141LRL_ok x141LRR_ok
theorem x141L_ok : x141.left.ok sub120Knots samples sector141.left 0 131072 = true := axisJoin x141.left x141L_head x141LL_ok x141LR_ok
theorem x141_ok : x141.ok sub120Knots samples sector141.left 0 262144 = true := axisJoin x141 x141_head x141L_ok x141R_ok
theorem y141LLLLRLR_ok : y141.left.left.left.left.right.left.right.ok sub120Knots samples sector141.right 10240 2048 = true := axisJoin y141.left.left.left.left.right.left.right y141LLLLRLR_head y141LLLLRLRL_ok y141LLLLRLRR_ok
theorem y141LLLLRL_ok : y141.left.left.left.left.right.left.ok sub120Knots samples sector141.right 8192 4096 = true := axisJoin y141.left.left.left.left.right.left y141LLLLRL_head y141LLLLRLL_ok y141LLLLRLR_ok
theorem y141LLLLR_ok : y141.left.left.left.left.right.ok sub120Knots samples sector141.right 8192 8192 = true := axisJoin y141.left.left.left.left.right y141LLLLR_head y141LLLLRL_ok y141LLLLRR_ok
theorem y141LLLL_ok : y141.left.left.left.left.ok sub120Knots samples sector141.right 0 16384 = true := axisJoin y141.left.left.left.left y141LLLL_head y141LLLLL_ok y141LLLLR_ok
theorem y141LLLR_ok : y141.left.left.left.right.ok sub120Knots samples sector141.right 16384 16384 = true := axisJoin y141.left.left.left.right y141LLLR_head y141LLLRL_ok y141LLLRR_ok
theorem y141LLL_ok : y141.left.left.left.ok sub120Knots samples sector141.right 0 32768 = true := axisJoin y141.left.left.left y141LLL_head y141LLLL_ok y141LLLR_ok
theorem y141LLRL_ok : y141.left.left.right.left.ok sub120Knots samples sector141.right 32768 16384 = true := axisJoin y141.left.left.right.left y141LLRL_head y141LLRLL_ok y141LLRLR_ok
theorem y141LLRR_ok : y141.left.left.right.right.ok sub120Knots samples sector141.right 49152 16384 = true := axisJoin y141.left.left.right.right y141LLRR_head y141LLRRL_ok y141LLRRR_ok
theorem y141LLR_ok : y141.left.left.right.ok sub120Knots samples sector141.right 32768 32768 = true := axisJoin y141.left.left.right y141LLR_head y141LLRL_ok y141LLRR_ok
theorem y141LL_ok : y141.left.left.ok sub120Knots samples sector141.right 0 65536 = true := axisJoin y141.left.left y141LL_head y141LLL_ok y141LLR_ok
theorem y141L_ok : y141.left.ok sub120Knots samples sector141.right 0 131072 = true := axisJoin y141.left y141L_head y141LL_ok y141LR_ok
theorem y141_ok : y141.ok sub120Knots samples sector141.right 0 262144 = true := axisJoin y141 y141_head y141L_ok y141R_ok
theorem tiles141AAAACB_ok : tiles141AAAACB.ok sector141 12288 8192 4096 x141.left.left.left.left.right.right y141.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles141AAAACBA_ok tiles141AAAACBB_ok tiles141AAAACBC_ok tiles141AAAACBD_ok
theorem tiles141AAAAC_ok : tiles141AAAAC.ok sector141 8192 8192 8192 x141.left.left.left.left.right y141.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles141AAAACA_ok tiles141AAAACB_ok tiles141AAAACC_ok
theorem tiles141AAAA_ok : tiles141AAAA.ok sector141 0 0 16384 x141.left.left.left.left y141.left.left.left.left = true := diagJoin (by decide +kernel) tiles141AAAAA_ok tiles141AAAAB_ok tiles141AAAAC_ok
theorem tiles141AAAC_ok : tiles141AAAC.ok sector141 16384 16384 16384 x141.left.left.left.right y141.left.left.left.right = true := diagJoin (by decide +kernel) tiles141AAACA_ok tiles141AAACB_ok tiles141AAACC_ok
theorem tiles141AAA_ok : tiles141AAA.ok sector141 0 0 32768 x141.left.left.left y141.left.left.left = true := diagJoin (by decide +kernel) tiles141AAAA_ok tiles141AAAB_ok tiles141AAAC_ok
theorem tiles141AABB_ok : tiles141AABB.ok sector141 32768 16384 16384 x141.left.left.right.left y141.left.left.left.right = true := fullJoin (by decide +kernel) tiles141AABBA_ok tiles141AABBB_ok tiles141AABBC_ok tiles141AABBD_ok
theorem tiles141AAB_ok : tiles141AAB.ok sector141 32768 0 32768 x141.left.left.right y141.left.left.left = true := fullJoin (by decide +kernel) tiles141AABA_ok tiles141AABB_ok tiles141AABC_ok tiles141AABD_ok
theorem tiles141AACB_ok : tiles141AACB.ok sector141 49152 32768 16384 x141.left.left.right.right y141.left.left.right.left = true := fullJoin (by decide +kernel) tiles141AACBA_ok tiles141AACBB_ok tiles141AACBC_ok tiles141AACBD_ok
theorem tiles141AAC_ok : tiles141AAC.ok sector141 32768 32768 32768 x141.left.left.right y141.left.left.right = true := diagJoin (by decide +kernel) tiles141AACA_ok tiles141AACB_ok tiles141AACC_ok
theorem tiles141AA_ok : tiles141AA.ok sector141 0 0 65536 x141.left.left y141.left.left = true := diagJoin (by decide +kernel) tiles141AAA_ok tiles141AAB_ok tiles141AAC_ok
theorem tiles141ABBB_ok : tiles141ABBB.ok sector141 65536 49152 16384 x141.left.right.left.left y141.left.left.right.right = true := fullJoin (by decide +kernel) tiles141ABBBA_ok tiles141ABBBB_ok tiles141ABBBC_ok tiles141ABBBD_ok
theorem tiles141ABB_ok : tiles141ABB.ok sector141 65536 32768 32768 x141.left.right.left y141.left.left.right = true := fullJoin (by decide +kernel) tiles141ABBA_ok tiles141ABBB_ok tiles141ABBC_ok tiles141ABBD_ok
theorem tiles141AB_ok : tiles141AB.ok sector141 65536 0 65536 x141.left.right y141.left.left = true := fullJoin (by decide +kernel) tiles141ABA_ok tiles141ABB_ok tiles141ABC_ok tiles141ABD_ok
theorem tiles141A_ok : tiles141A.ok sector141 0 0 131072 x141.left y141.left = true := diagJoin (by decide +kernel) tiles141AA_ok tiles141AB_ok tiles141AC_ok
theorem tiles141_ok : tiles141.ok sector141 0 0 262144 x141 y141 = true := diagJoin (by decide +kernel) tiles141A_ok tiles141B_ok tiles141C_ok
theorem x157LLLLLL_ok : x157.left.left.left.left.left.left.ok sub120Knots samples sector157.left 0 4096 = true := axisJoin x157.left.left.left.left.left.left x157LLLLLL_head x157LLLLLLL_ok x157LLLLLLR_ok
theorem x157LLLLL_ok : x157.left.left.left.left.left.ok sub120Knots samples sector157.left 0 8192 = true := axisJoin x157.left.left.left.left.left x157LLLLL_head x157LLLLLL_ok x157LLLLLR_ok
theorem x157LLLLRRL_ok : x157.left.left.left.left.right.right.left.ok sub120Knots samples sector157.left 12288 2048 = true := axisJoin x157.left.left.left.left.right.right.left x157LLLLRRL_head x157LLLLRRLL_ok x157LLLLRRLR_ok
theorem x157LLLLRR_ok : x157.left.left.left.left.right.right.ok sub120Knots samples sector157.left 12288 4096 = true := axisJoin x157.left.left.left.left.right.right x157LLLLRR_head x157LLLLRRL_ok x157LLLLRRR_ok
theorem x157LLLLR_ok : x157.left.left.left.left.right.ok sub120Knots samples sector157.left 8192 8192 = true := axisJoin x157.left.left.left.left.right x157LLLLR_head x157LLLLRL_ok x157LLLLRR_ok
theorem x157LLLL_ok : x157.left.left.left.left.ok sub120Knots samples sector157.left 0 16384 = true := axisJoin x157.left.left.left.left x157LLLL_head x157LLLLL_ok x157LLLLR_ok
theorem x157LLLRL_ok : x157.left.left.left.right.left.ok sub120Knots samples sector157.left 16384 8192 = true := axisJoin x157.left.left.left.right.left x157LLLRL_head x157LLLRLL_ok x157LLLRLR_ok
theorem x157LLLRR_ok : x157.left.left.left.right.right.ok sub120Knots samples sector157.left 24576 8192 = true := axisJoin x157.left.left.left.right.right x157LLLRR_head x157LLLRRL_ok x157LLLRRR_ok
theorem x157LLLR_ok : x157.left.left.left.right.ok sub120Knots samples sector157.left 16384 16384 = true := axisJoin x157.left.left.left.right x157LLLR_head x157LLLRL_ok x157LLLRR_ok
theorem x157LLL_ok : x157.left.left.left.ok sub120Knots samples sector157.left 0 32768 = true := axisJoin x157.left.left.left x157LLL_head x157LLLL_ok x157LLLR_ok
theorem x157LLRLL_ok : x157.left.left.right.left.left.ok sub120Knots samples sector157.left 32768 8192 = true := axisJoin x157.left.left.right.left.left x157LLRLL_head x157LLRLLL_ok x157LLRLLR_ok
theorem x157LLRLR_ok : x157.left.left.right.left.right.ok sub120Knots samples sector157.left 40960 8192 = true := axisJoin x157.left.left.right.left.right x157LLRLR_head x157LLRLRL_ok x157LLRLRR_ok
theorem x157LLRL_ok : x157.left.left.right.left.ok sub120Knots samples sector157.left 32768 16384 = true := axisJoin x157.left.left.right.left x157LLRL_head x157LLRLL_ok x157LLRLR_ok
theorem x157LLRRL_ok : x157.left.left.right.right.left.ok sub120Knots samples sector157.left 49152 8192 = true := axisJoin x157.left.left.right.right.left x157LLRRL_head x157LLRRLL_ok x157LLRRLR_ok
theorem x157LLRRR_ok : x157.left.left.right.right.right.ok sub120Knots samples sector157.left 57344 8192 = true := axisJoin x157.left.left.right.right.right x157LLRRR_head x157LLRRRL_ok x157LLRRRR_ok
theorem x157LLRR_ok : x157.left.left.right.right.ok sub120Knots samples sector157.left 49152 16384 = true := axisJoin x157.left.left.right.right x157LLRR_head x157LLRRL_ok x157LLRRR_ok
theorem x157LLR_ok : x157.left.left.right.ok sub120Knots samples sector157.left 32768 32768 = true := axisJoin x157.left.left.right x157LLR_head x157LLRL_ok x157LLRR_ok
theorem x157LL_ok : x157.left.left.ok sub120Knots samples sector157.left 0 65536 = true := axisJoin x157.left.left x157LL_head x157LLL_ok x157LLR_ok
theorem x157LRL_ok : x157.left.right.left.ok sub120Knots samples sector157.left 65536 32768 = true := axisJoin x157.left.right.left x157LRL_head x157LRLL_ok x157LRLR_ok
theorem x157LR_ok : x157.left.right.ok sub120Knots samples sector157.left 65536 65536 = true := axisJoin x157.left.right x157LR_head x157LRL_ok x157LRR_ok
theorem x157L_ok : x157.left.ok sub120Knots samples sector157.left 0 131072 = true := axisJoin x157.left x157L_head x157LL_ok x157LR_ok
theorem x157_ok : x157.ok sub120Knots samples sector157.left 0 262144 = true := axisJoin x157 x157_head x157L_ok x157R_ok
theorem y157LLLLLL_ok : y157.left.left.left.left.left.left.ok sub120Knots samples sector157.right 0 4096 = true := axisJoin y157.left.left.left.left.left.left y157LLLLLL_head y157LLLLLLL_ok y157LLLLLLR_ok
theorem y157LLLLL_ok : y157.left.left.left.left.left.ok sub120Knots samples sector157.right 0 8192 = true := axisJoin y157.left.left.left.left.left y157LLLLL_head y157LLLLLL_ok y157LLLLLR_ok
theorem y157LLLLRLR_ok : y157.left.left.left.left.right.left.right.ok sub120Knots samples sector157.right 10240 2048 = true := axisJoin y157.left.left.left.left.right.left.right y157LLLLRLR_head y157LLLLRLRL_ok y157LLLLRLRR_ok
theorem y157LLLLRL_ok : y157.left.left.left.left.right.left.ok sub120Knots samples sector157.right 8192 4096 = true := axisJoin y157.left.left.left.left.right.left y157LLLLRL_head y157LLLLRLL_ok y157LLLLRLR_ok
theorem y157LLLLR_ok : y157.left.left.left.left.right.ok sub120Knots samples sector157.right 8192 8192 = true := axisJoin y157.left.left.left.left.right y157LLLLR_head y157LLLLRL_ok y157LLLLRR_ok
theorem y157LLLL_ok : y157.left.left.left.left.ok sub120Knots samples sector157.right 0 16384 = true := axisJoin y157.left.left.left.left y157LLLL_head y157LLLLL_ok y157LLLLR_ok
theorem y157LLLRLL_ok : y157.left.left.left.right.left.left.ok sub120Knots samples sector157.right 16384 4096 = true := axisJoin y157.left.left.left.right.left.left y157LLLRLL_head y157LLLRLLL_ok y157LLLRLLR_ok
theorem y157LLLRL_ok : y157.left.left.left.right.left.ok sub120Knots samples sector157.right 16384 8192 = true := axisJoin y157.left.left.left.right.left y157LLLRL_head y157LLLRLL_ok y157LLLRLR_ok
theorem y157LLLRR_ok : y157.left.left.left.right.right.ok sub120Knots samples sector157.right 24576 8192 = true := axisJoin y157.left.left.left.right.right y157LLLRR_head y157LLLRRL_ok y157LLLRRR_ok
theorem y157LLLR_ok : y157.left.left.left.right.ok sub120Knots samples sector157.right 16384 16384 = true := axisJoin y157.left.left.left.right y157LLLR_head y157LLLRL_ok y157LLLRR_ok
theorem y157LLL_ok : y157.left.left.left.ok sub120Knots samples sector157.right 0 32768 = true := axisJoin y157.left.left.left y157LLL_head y157LLLL_ok y157LLLR_ok
theorem y157LLRLL_ok : y157.left.left.right.left.left.ok sub120Knots samples sector157.right 32768 8192 = true := axisJoin y157.left.left.right.left.left y157LLRLL_head y157LLRLLL_ok y157LLRLLR_ok
theorem y157LLRLR_ok : y157.left.left.right.left.right.ok sub120Knots samples sector157.right 40960 8192 = true := axisJoin y157.left.left.right.left.right y157LLRLR_head y157LLRLRL_ok y157LLRLRR_ok
theorem y157LLRL_ok : y157.left.left.right.left.ok sub120Knots samples sector157.right 32768 16384 = true := axisJoin y157.left.left.right.left y157LLRL_head y157LLRLL_ok y157LLRLR_ok
theorem y157LLRRL_ok : y157.left.left.right.right.left.ok sub120Knots samples sector157.right 49152 8192 = true := axisJoin y157.left.left.right.right.left y157LLRRL_head y157LLRRLL_ok y157LLRRLR_ok
theorem y157LLRR_ok : y157.left.left.right.right.ok sub120Knots samples sector157.right 49152 16384 = true := axisJoin y157.left.left.right.right y157LLRR_head y157LLRRL_ok y157LLRRR_ok
theorem y157LLR_ok : y157.left.left.right.ok sub120Knots samples sector157.right 32768 32768 = true := axisJoin y157.left.left.right y157LLR_head y157LLRL_ok y157LLRR_ok
theorem y157LL_ok : y157.left.left.ok sub120Knots samples sector157.right 0 65536 = true := axisJoin y157.left.left y157LL_head y157LLL_ok y157LLR_ok
theorem y157L_ok : y157.left.ok sub120Knots samples sector157.right 0 131072 = true := axisJoin y157.left y157L_head y157LL_ok y157LR_ok
theorem y157_ok : y157.ok sub120Knots samples sector157.right 0 262144 = true := axisJoin y157 y157_head y157L_ok y157R_ok
theorem tiles157AAAACBB_ok : tiles157AAAACBB.ok sector157 12288 10240 2048 x157.left.left.left.left.right.right.left y157.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles157AAAACBBA_ok tiles157AAAACBBB_ok tiles157AAAACBBC_ok tiles157AAAACBBD_ok
theorem tiles157AAAACB_ok : tiles157AAAACB.ok sector157 12288 8192 4096 x157.left.left.left.left.right.right y157.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles157AAAACBA_ok tiles157AAAACBB_ok tiles157AAAACBC_ok tiles157AAAACBD_ok
theorem tiles157AAAAC_ok : tiles157AAAAC.ok sector157 8192 8192 8192 x157.left.left.left.left.right y157.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles157AAAACA_ok tiles157AAAACB_ok tiles157AAAACC_ok
theorem tiles157AAAA_ok : tiles157AAAA.ok sector157 0 0 16384 x157.left.left.left.left y157.left.left.left.left = true := diagJoin (by decide +kernel) tiles157AAAAA_ok tiles157AAAAB_ok tiles157AAAAC_ok
theorem tiles157AAACA_ok : tiles157AAACA.ok sector157 16384 16384 8192 x157.left.left.left.right.left y157.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles157AAACAA_ok tiles157AAACAB_ok tiles157AAACAC_ok
theorem tiles157AAAC_ok : tiles157AAAC.ok sector157 16384 16384 16384 x157.left.left.left.right y157.left.left.left.right = true := diagJoin (by decide +kernel) tiles157AAACA_ok tiles157AAACB_ok tiles157AAACC_ok
theorem tiles157AAA_ok : tiles157AAA.ok sector157 0 0 32768 x157.left.left.left y157.left.left.left = true := diagJoin (by decide +kernel) tiles157AAAA_ok tiles157AAAB_ok tiles157AAAC_ok
theorem tiles157AACAB_ok : tiles157AACAB.ok sector157 40960 32768 8192 x157.left.left.right.left.right y157.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles157AACABA_ok tiles157AACABB_ok tiles157AACABC_ok tiles157AACABD_ok
theorem tiles157AACA_ok : tiles157AACA.ok sector157 32768 32768 16384 x157.left.left.right.left y157.left.left.right.left = true := diagJoin (by decide +kernel) tiles157AACAA_ok tiles157AACAB_ok tiles157AACAC_ok
theorem tiles157AACBB_ok : tiles157AACBB.ok sector157 49152 40960 8192 x157.left.left.right.right.left y157.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles157AACBBA_ok tiles157AACBBB_ok tiles157AACBBC_ok tiles157AACBBD_ok
theorem tiles157AACB_ok : tiles157AACB.ok sector157 49152 32768 16384 x157.left.left.right.right y157.left.left.right.left = true := fullJoin (by decide +kernel) tiles157AACBA_ok tiles157AACBB_ok tiles157AACBC_ok tiles157AACBD_ok
theorem tiles157AACCB_ok : tiles157AACCB.ok sector157 57344 49152 8192 x157.left.left.right.right.right y157.left.left.right.right.left = true := fullJoin (by decide +kernel) tiles157AACCBA_ok tiles157AACCBB_ok tiles157AACCBC_ok tiles157AACCBD_ok
theorem tiles157AACC_ok : tiles157AACC.ok sector157 49152 49152 16384 x157.left.left.right.right y157.left.left.right.right = true := diagJoin (by decide +kernel) tiles157AACCA_ok tiles157AACCB_ok tiles157AACCC_ok
theorem tiles157AAC_ok : tiles157AAC.ok sector157 32768 32768 32768 x157.left.left.right y157.left.left.right = true := diagJoin (by decide +kernel) tiles157AACA_ok tiles157AACB_ok tiles157AACC_ok
theorem tiles157AA_ok : tiles157AA.ok sector157 0 0 65536 x157.left.left y157.left.left = true := diagJoin (by decide +kernel) tiles157AAA_ok tiles157AAB_ok tiles157AAC_ok
theorem tiles157ABBB_ok : tiles157ABBB.ok sector157 65536 49152 16384 x157.left.right.left.left y157.left.left.right.right = true := fullJoin (by decide +kernel) tiles157ABBBA_ok tiles157ABBBB_ok tiles157ABBBC_ok tiles157ABBBD_ok
theorem tiles157ABB_ok : tiles157ABB.ok sector157 65536 32768 32768 x157.left.right.left y157.left.left.right = true := fullJoin (by decide +kernel) tiles157ABBA_ok tiles157ABBB_ok tiles157ABBC_ok tiles157ABBD_ok
theorem tiles157AB_ok : tiles157AB.ok sector157 65536 0 65536 x157.left.right y157.left.left = true := fullJoin (by decide +kernel) tiles157ABA_ok tiles157ABB_ok tiles157ABC_ok tiles157ABD_ok
theorem tiles157A_ok : tiles157A.ok sector157 0 0 131072 x157.left y157.left = true := diagJoin (by decide +kernel) tiles157AA_ok tiles157AB_ok tiles157AC_ok
theorem tiles157_ok : tiles157.ok sector157 0 0 262144 x157 y157 = true := diagJoin (by decide +kernel) tiles157A_ok tiles157B_ok tiles157C_ok
end PerdewSunFx.Sub120
