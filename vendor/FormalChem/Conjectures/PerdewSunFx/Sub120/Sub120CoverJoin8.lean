import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk8
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk28
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk44
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk61
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk77
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk96
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk118
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk136
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk154

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x8_ok : x8.ok sub120Knots samples sector8.left 0 262144 = true := axisJoin x8 x8_head x8L_ok x8R_ok
theorem x24LR_ok : x24.left.right.ok sub120Knots samples sector24.left 65536 65536 = true := axisJoin x24.left.right x24LR_head x24LRL_ok x24LRR_ok
theorem x24L_ok : x24.left.ok sub120Knots samples sector24.left 0 131072 = true := axisJoin x24.left x24L_head x24LL_ok x24LR_ok
theorem x24_ok : x24.ok sub120Knots samples sector24.left 0 262144 = true := axisJoin x24 x24_head x24L_ok x24R_ok
theorem tiles24_ok : tiles24.ok sector24 0 0 262144 x24 y24 = true := diagJoin (by decide +kernel) tiles24A_ok tiles24B_ok tiles24C_ok
theorem x40LR_ok : x40.left.right.ok sub120Knots samples sector40.left 65536 65536 = true := axisJoin x40.left.right x40LR_head x40LRL_ok x40LRR_ok
theorem x40L_ok : x40.left.ok sub120Knots samples sector40.left 0 131072 = true := axisJoin x40.left x40L_head x40LL_ok x40LR_ok
theorem x40_ok : x40.ok sub120Knots samples sector40.left 0 262144 = true := axisJoin x40 x40_head x40L_ok x40R_ok
theorem tiles40AB_ok : tiles40AB.ok sector40 65536 0 65536 x40.left.right y40.left.left = true := fullJoin (by decide +kernel) tiles40ABA_ok tiles40ABB_ok tiles40ABC_ok tiles40ABD_ok
theorem tiles40A_ok : tiles40A.ok sector40 0 0 131072 x40.left y40.left = true := diagJoin (by decide +kernel) tiles40AA_ok tiles40AB_ok tiles40AC_ok
theorem tiles40_ok : tiles40.ok sector40 0 0 262144 x40 y40 = true := diagJoin (by decide +kernel) tiles40A_ok tiles40B_ok tiles40C_ok
theorem x56LLR_ok : x56.left.left.right.ok sub120Knots samples sector56.left 32768 32768 = true := axisJoin x56.left.left.right x56LLR_head x56LLRL_ok x56LLRR_ok
theorem x56LL_ok : x56.left.left.ok sub120Knots samples sector56.left 0 65536 = true := axisJoin x56.left.left x56LL_head x56LLL_ok x56LLR_ok
theorem x56LRL_ok : x56.left.right.left.ok sub120Knots samples sector56.left 65536 32768 = true := axisJoin x56.left.right.left x56LRL_head x56LRLL_ok x56LRLR_ok
theorem x56LRR_ok : x56.left.right.right.ok sub120Knots samples sector56.left 98304 32768 = true := axisJoin x56.left.right.right x56LRR_head x56LRRL_ok x56LRRR_ok
theorem x56LR_ok : x56.left.right.ok sub120Knots samples sector56.left 65536 65536 = true := axisJoin x56.left.right x56LR_head x56LRL_ok x56LRR_ok
theorem x56L_ok : x56.left.ok sub120Knots samples sector56.left 0 131072 = true := axisJoin x56.left x56L_head x56LL_ok x56LR_ok
theorem x56_ok : x56.ok sub120Knots samples sector56.left 0 262144 = true := axisJoin x56 x56_head x56L_ok x56R_ok
theorem y56LLL_ok : y56.left.left.left.ok sub120Knots samples sector56.right 0 32768 = true := axisJoin y56.left.left.left y56LLL_head y56LLLL_ok y56LLLR_ok
theorem y56LL_ok : y56.left.left.ok sub120Knots samples sector56.right 0 65536 = true := axisJoin y56.left.left y56LL_head y56LLL_ok y56LLR_ok
theorem y56L_ok : y56.left.ok sub120Knots samples sector56.right 0 131072 = true := axisJoin y56.left y56L_head y56LL_ok y56LR_ok
theorem y56_ok : y56.ok sub120Knots samples sector56.right 0 262144 = true := axisJoin y56 y56_head y56L_ok y56R_ok
theorem tiles56AB_ok : tiles56AB.ok sector56 65536 0 65536 x56.left.right y56.left.left = true := fullJoin (by decide +kernel) tiles56ABA_ok tiles56ABB_ok tiles56ABC_ok tiles56ABD_ok
theorem tiles56A_ok : tiles56A.ok sector56 0 0 131072 x56.left y56.left = true := diagJoin (by decide +kernel) tiles56AA_ok tiles56AB_ok tiles56AC_ok
theorem tiles56_ok : tiles56.ok sector56 0 0 262144 x56 y56 = true := diagJoin (by decide +kernel) tiles56A_ok tiles56B_ok tiles56C_ok
theorem x72LLRL_ok : x72.left.left.right.left.ok sub120Knots samples sector72.left 32768 16384 = true := axisJoin x72.left.left.right.left x72LLRL_head x72LLRLL_ok x72LLRLR_ok
theorem x72LLR_ok : x72.left.left.right.ok sub120Knots samples sector72.left 32768 32768 = true := axisJoin x72.left.left.right x72LLR_head x72LLRL_ok x72LLRR_ok
theorem x72LL_ok : x72.left.left.ok sub120Knots samples sector72.left 0 65536 = true := axisJoin x72.left.left x72LL_head x72LLL_ok x72LLR_ok
theorem x72LRL_ok : x72.left.right.left.ok sub120Knots samples sector72.left 65536 32768 = true := axisJoin x72.left.right.left x72LRL_head x72LRLL_ok x72LRLR_ok
theorem x72LRR_ok : x72.left.right.right.ok sub120Knots samples sector72.left 98304 32768 = true := axisJoin x72.left.right.right x72LRR_head x72LRRL_ok x72LRRR_ok
theorem x72LR_ok : x72.left.right.ok sub120Knots samples sector72.left 65536 65536 = true := axisJoin x72.left.right x72LR_head x72LRL_ok x72LRR_ok
theorem x72L_ok : x72.left.ok sub120Knots samples sector72.left 0 131072 = true := axisJoin x72.left x72L_head x72LL_ok x72LR_ok
theorem x72_ok : x72.ok sub120Knots samples sector72.left 0 262144 = true := axisJoin x72 x72_head x72L_ok x72R_ok
theorem y72LLL_ok : y72.left.left.left.ok sub120Knots samples sector72.right 0 32768 = true := axisJoin y72.left.left.left y72LLL_head y72LLLL_ok y72LLLR_ok
theorem y72LL_ok : y72.left.left.ok sub120Knots samples sector72.right 0 65536 = true := axisJoin y72.left.left y72LL_head y72LLL_ok y72LLR_ok
theorem y72L_ok : y72.left.ok sub120Knots samples sector72.right 0 131072 = true := axisJoin y72.left y72L_head y72LL_ok y72LR_ok
theorem y72_ok : y72.ok sub120Knots samples sector72.right 0 262144 = true := axisJoin y72 y72_head y72L_ok y72R_ok
theorem tiles72AAB_ok : tiles72AAB.ok sector72 32768 0 32768 x72.left.left.right y72.left.left.left = true := fullJoin (by decide +kernel) tiles72AABA_ok tiles72AABB_ok tiles72AABC_ok tiles72AABD_ok
theorem tiles72AA_ok : tiles72AA.ok sector72 0 0 65536 x72.left.left y72.left.left = true := diagJoin (by decide +kernel) tiles72AAA_ok tiles72AAB_ok tiles72AAC_ok
theorem tiles72ABA_ok : tiles72ABA.ok sector72 65536 0 32768 x72.left.right.left y72.left.left.left = true := fullJoin (by decide +kernel) tiles72ABAA_ok tiles72ABAB_ok tiles72ABAC_ok tiles72ABAD_ok
theorem tiles72AB_ok : tiles72AB.ok sector72 65536 0 65536 x72.left.right y72.left.left = true := fullJoin (by decide +kernel) tiles72ABA_ok tiles72ABB_ok tiles72ABC_ok tiles72ABD_ok
theorem tiles72A_ok : tiles72A.ok sector72 0 0 131072 x72.left y72.left = true := diagJoin (by decide +kernel) tiles72AA_ok tiles72AB_ok tiles72AC_ok
theorem tiles72_ok : tiles72.ok sector72 0 0 262144 x72 y72 = true := diagJoin (by decide +kernel) tiles72A_ok tiles72B_ok tiles72C_ok
theorem x88LLLRR_ok : x88.left.left.left.right.right.ok sub120Knots samples sector88.left 24576 8192 = true := axisJoin x88.left.left.left.right.right x88LLLRR_head x88LLLRRL_ok x88LLLRRR_ok
theorem x88LLLR_ok : x88.left.left.left.right.ok sub120Knots samples sector88.left 16384 16384 = true := axisJoin x88.left.left.left.right x88LLLR_head x88LLLRL_ok x88LLLRR_ok
theorem x88LLL_ok : x88.left.left.left.ok sub120Knots samples sector88.left 0 32768 = true := axisJoin x88.left.left.left x88LLL_head x88LLLL_ok x88LLLR_ok
theorem x88LLRL_ok : x88.left.left.right.left.ok sub120Knots samples sector88.left 32768 16384 = true := axisJoin x88.left.left.right.left x88LLRL_head x88LLRLL_ok x88LLRLR_ok
theorem x88LLR_ok : x88.left.left.right.ok sub120Knots samples sector88.left 32768 32768 = true := axisJoin x88.left.left.right x88LLR_head x88LLRL_ok x88LLRR_ok
theorem x88LL_ok : x88.left.left.ok sub120Knots samples sector88.left 0 65536 = true := axisJoin x88.left.left x88LL_head x88LLL_ok x88LLR_ok
theorem x88LRLR_ok : x88.left.right.left.right.ok sub120Knots samples sector88.left 81920 16384 = true := axisJoin x88.left.right.left.right x88LRLR_head x88LRLRL_ok x88LRLRR_ok
theorem x88LRL_ok : x88.left.right.left.ok sub120Knots samples sector88.left 65536 32768 = true := axisJoin x88.left.right.left x88LRL_head x88LRLL_ok x88LRLR_ok
theorem x88LRRL_ok : x88.left.right.right.left.ok sub120Knots samples sector88.left 98304 16384 = true := axisJoin x88.left.right.right.left x88LRRL_head x88LRRLL_ok x88LRRLR_ok
theorem x88LRR_ok : x88.left.right.right.ok sub120Knots samples sector88.left 98304 32768 = true := axisJoin x88.left.right.right x88LRR_head x88LRRL_ok x88LRRR_ok
theorem x88LR_ok : x88.left.right.ok sub120Knots samples sector88.left 65536 65536 = true := axisJoin x88.left.right x88LR_head x88LRL_ok x88LRR_ok
theorem x88L_ok : x88.left.ok sub120Knots samples sector88.left 0 131072 = true := axisJoin x88.left x88L_head x88LL_ok x88LR_ok
theorem x88_ok : x88.ok sub120Knots samples sector88.left 0 262144 = true := axisJoin x88 x88_head x88L_ok x88R_ok
theorem y88LLLLR_ok : y88.left.left.left.left.right.ok sub120Knots samples sector88.right 8192 8192 = true := axisJoin y88.left.left.left.left.right y88LLLLR_head y88LLLLRL_ok y88LLLLRR_ok
theorem y88LLLL_ok : y88.left.left.left.left.ok sub120Knots samples sector88.right 0 16384 = true := axisJoin y88.left.left.left.left y88LLLL_head y88LLLLL_ok y88LLLLR_ok
theorem y88LLL_ok : y88.left.left.left.ok sub120Knots samples sector88.right 0 32768 = true := axisJoin y88.left.left.left y88LLL_head y88LLLL_ok y88LLLR_ok
theorem y88LL_ok : y88.left.left.ok sub120Knots samples sector88.right 0 65536 = true := axisJoin y88.left.left y88LL_head y88LLL_ok y88LLR_ok
theorem y88L_ok : y88.left.ok sub120Knots samples sector88.right 0 131072 = true := axisJoin y88.left y88L_head y88LL_ok y88LR_ok
theorem y88_ok : y88.ok sub120Knots samples sector88.right 0 262144 = true := axisJoin y88 y88_head y88L_ok y88R_ok
theorem tiles88AAB_ok : tiles88AAB.ok sector88 32768 0 32768 x88.left.left.right y88.left.left.left = true := fullJoin (by decide +kernel) tiles88AABA_ok tiles88AABB_ok tiles88AABC_ok tiles88AABD_ok
theorem tiles88AA_ok : tiles88AA.ok sector88 0 0 65536 x88.left.left y88.left.left = true := diagJoin (by decide +kernel) tiles88AAA_ok tiles88AAB_ok tiles88AAC_ok
theorem tiles88ABAD_ok : tiles88ABAD.ok sector88 81920 16384 16384 x88.left.right.left.right y88.left.left.left.right = true := fullJoin (by decide +kernel) tiles88ABADA_ok tiles88ABADB_ok tiles88ABADC_ok tiles88ABADD_ok
theorem tiles88ABA_ok : tiles88ABA.ok sector88 65536 0 32768 x88.left.right.left y88.left.left.left = true := fullJoin (by decide +kernel) tiles88ABAA_ok tiles88ABAB_ok tiles88ABAC_ok tiles88ABAD_ok
theorem tiles88ABDA_ok : tiles88ABDA.ok sector88 98304 32768 16384 x88.left.right.right.left y88.left.left.right.left = true := fullJoin (by decide +kernel) tiles88ABDAA_ok tiles88ABDAB_ok tiles88ABDAC_ok tiles88ABDAD_ok
theorem tiles88ABD_ok : tiles88ABD.ok sector88 98304 32768 32768 x88.left.right.right y88.left.left.right = true := fullJoin (by decide +kernel) tiles88ABDA_ok tiles88ABDB_ok tiles88ABDC_ok tiles88ABDD_ok
theorem tiles88AB_ok : tiles88AB.ok sector88 65536 0 65536 x88.left.right y88.left.left = true := fullJoin (by decide +kernel) tiles88ABA_ok tiles88ABB_ok tiles88ABC_ok tiles88ABD_ok
theorem tiles88A_ok : tiles88A.ok sector88 0 0 131072 x88.left y88.left = true := diagJoin (by decide +kernel) tiles88AA_ok tiles88AB_ok tiles88AC_ok
theorem tiles88_ok : tiles88.ok sector88 0 0 262144 x88 y88 = true := diagJoin (by decide +kernel) tiles88A_ok tiles88B_ok tiles88C_ok
theorem x104LLLRLR_ok : x104.left.left.left.right.left.right.ok sub120Knots samples sector104.left 20480 4096 = true := axisJoin x104.left.left.left.right.left.right x104LLLRLR_head x104LLLRLRL_ok x104LLLRLRR_ok
theorem x104LLLRL_ok : x104.left.left.left.right.left.ok sub120Knots samples sector104.left 16384 8192 = true := axisJoin x104.left.left.left.right.left x104LLLRL_head x104LLLRLL_ok x104LLLRLR_ok
theorem x104LLLRR_ok : x104.left.left.left.right.right.ok sub120Knots samples sector104.left 24576 8192 = true := axisJoin x104.left.left.left.right.right x104LLLRR_head x104LLLRRL_ok x104LLLRRR_ok
theorem x104LLLR_ok : x104.left.left.left.right.ok sub120Knots samples sector104.left 16384 16384 = true := axisJoin x104.left.left.left.right x104LLLR_head x104LLLRL_ok x104LLLRR_ok
theorem x104LLL_ok : x104.left.left.left.ok sub120Knots samples sector104.left 0 32768 = true := axisJoin x104.left.left.left x104LLL_head x104LLLL_ok x104LLLR_ok
theorem x104LLRL_ok : x104.left.left.right.left.ok sub120Knots samples sector104.left 32768 16384 = true := axisJoin x104.left.left.right.left x104LLRL_head x104LLRLL_ok x104LLRLR_ok
theorem x104LLRR_ok : x104.left.left.right.right.ok sub120Knots samples sector104.left 49152 16384 = true := axisJoin x104.left.left.right.right x104LLRR_head x104LLRRL_ok x104LLRRR_ok
theorem x104LLR_ok : x104.left.left.right.ok sub120Knots samples sector104.left 32768 32768 = true := axisJoin x104.left.left.right x104LLR_head x104LLRL_ok x104LLRR_ok
theorem x104LL_ok : x104.left.left.ok sub120Knots samples sector104.left 0 65536 = true := axisJoin x104.left.left x104LL_head x104LLL_ok x104LLR_ok
theorem x104LRLL_ok : x104.left.right.left.left.ok sub120Knots samples sector104.left 65536 16384 = true := axisJoin x104.left.right.left.left x104LRLL_head x104LRLLL_ok x104LRLLR_ok
theorem x104LRLR_ok : x104.left.right.left.right.ok sub120Knots samples sector104.left 81920 16384 = true := axisJoin x104.left.right.left.right x104LRLR_head x104LRLRL_ok x104LRLRR_ok
theorem x104LRL_ok : x104.left.right.left.ok sub120Knots samples sector104.left 65536 32768 = true := axisJoin x104.left.right.left x104LRL_head x104LRLL_ok x104LRLR_ok
theorem x104LRR_ok : x104.left.right.right.ok sub120Knots samples sector104.left 98304 32768 = true := axisJoin x104.left.right.right x104LRR_head x104LRRL_ok x104LRRR_ok
theorem x104LR_ok : x104.left.right.ok sub120Knots samples sector104.left 65536 65536 = true := axisJoin x104.left.right x104LR_head x104LRL_ok x104LRR_ok
theorem x104L_ok : x104.left.ok sub120Knots samples sector104.left 0 131072 = true := axisJoin x104.left x104L_head x104LL_ok x104LR_ok
theorem x104_ok : x104.ok sub120Knots samples sector104.left 0 262144 = true := axisJoin x104 x104_head x104L_ok x104R_ok
theorem y104LLLLRL_ok : y104.left.left.left.left.right.left.ok sub120Knots samples sector104.right 8192 4096 = true := axisJoin y104.left.left.left.left.right.left y104LLLLRL_head y104LLLLRLL_ok y104LLLLRLR_ok
theorem y104LLLLR_ok : y104.left.left.left.left.right.ok sub120Knots samples sector104.right 8192 8192 = true := axisJoin y104.left.left.left.left.right y104LLLLR_head y104LLLLRL_ok y104LLLLRR_ok
theorem y104LLLL_ok : y104.left.left.left.left.ok sub120Knots samples sector104.right 0 16384 = true := axisJoin y104.left.left.left.left y104LLLL_head y104LLLLL_ok y104LLLLR_ok
theorem y104LLLR_ok : y104.left.left.left.right.ok sub120Knots samples sector104.right 16384 16384 = true := axisJoin y104.left.left.left.right y104LLLR_head y104LLLRL_ok y104LLLRR_ok
theorem y104LLL_ok : y104.left.left.left.ok sub120Knots samples sector104.right 0 32768 = true := axisJoin y104.left.left.left y104LLL_head y104LLLL_ok y104LLLR_ok
theorem y104LLRL_ok : y104.left.left.right.left.ok sub120Knots samples sector104.right 32768 16384 = true := axisJoin y104.left.left.right.left y104LLRL_head y104LLRLL_ok y104LLRLR_ok
theorem y104LLR_ok : y104.left.left.right.ok sub120Knots samples sector104.right 32768 32768 = true := axisJoin y104.left.left.right y104LLR_head y104LLRL_ok y104LLRR_ok
theorem y104LL_ok : y104.left.left.ok sub120Knots samples sector104.right 0 65536 = true := axisJoin y104.left.left y104LL_head y104LLL_ok y104LLR_ok
theorem y104L_ok : y104.left.ok sub120Knots samples sector104.right 0 131072 = true := axisJoin y104.left y104L_head y104LL_ok y104LR_ok
theorem y104_ok : y104.ok sub120Knots samples sector104.right 0 262144 = true := axisJoin y104 y104_head y104L_ok y104R_ok
theorem tiles104AAAB_ok : tiles104AAAB.ok sector104 16384 0 16384 x104.left.left.left.right y104.left.left.left.left = true := fullJoin (by decide +kernel) tiles104AAABA_ok tiles104AAABB_ok tiles104AAABC_ok tiles104AAABD_ok
theorem tiles104AAA_ok : tiles104AAA.ok sector104 0 0 32768 x104.left.left.left y104.left.left.left = true := diagJoin (by decide +kernel) tiles104AAAA_ok tiles104AAAB_ok tiles104AAAC_ok
theorem tiles104AABD_ok : tiles104AABD.ok sector104 49152 16384 16384 x104.left.left.right.right y104.left.left.left.right = true := fullJoin (by decide +kernel) tiles104AABDA_ok tiles104AABDB_ok tiles104AABDC_ok tiles104AABDD_ok
theorem tiles104AAB_ok : tiles104AAB.ok sector104 32768 0 32768 x104.left.left.right y104.left.left.left = true := fullJoin (by decide +kernel) tiles104AABA_ok tiles104AABB_ok tiles104AABC_ok tiles104AABD_ok
theorem tiles104AA_ok : tiles104AA.ok sector104 0 0 65536 x104.left.left y104.left.left = true := diagJoin (by decide +kernel) tiles104AAA_ok tiles104AAB_ok tiles104AAC_ok
theorem tiles104ABBC_ok : tiles104ABBC.ok sector104 81920 32768 16384 x104.left.right.left.right y104.left.left.right.left = true := fullJoin (by decide +kernel) tiles104ABBCA_ok tiles104ABBCB_ok tiles104ABBCC_ok tiles104ABBCD_ok
theorem tiles104ABB_ok : tiles104ABB.ok sector104 65536 32768 32768 x104.left.right.left y104.left.left.right = true := fullJoin (by decide +kernel) tiles104ABBA_ok tiles104ABBB_ok tiles104ABBC_ok tiles104ABBD_ok
theorem tiles104AB_ok : tiles104AB.ok sector104 65536 0 65536 x104.left.right y104.left.left = true := fullJoin (by decide +kernel) tiles104ABA_ok tiles104ABB_ok tiles104ABC_ok tiles104ABD_ok
theorem tiles104A_ok : tiles104A.ok sector104 0 0 131072 x104.left y104.left = true := diagJoin (by decide +kernel) tiles104AA_ok tiles104AB_ok tiles104AC_ok
theorem tiles104_ok : tiles104.ok sector104 0 0 262144 x104 y104 = true := diagJoin (by decide +kernel) tiles104A_ok tiles104B_ok tiles104C_ok
theorem x120LLLRLL_ok : x120.left.left.left.right.left.left.ok sub120Knots samples sector120.left 16384 4096 = true := axisJoin x120.left.left.left.right.left.left x120LLLRLL_head x120LLLRLLL_ok x120LLLRLLR_ok
theorem x120LLLRL_ok : x120.left.left.left.right.left.ok sub120Knots samples sector120.left 16384 8192 = true := axisJoin x120.left.left.left.right.left x120LLLRL_head x120LLLRLL_ok x120LLLRLR_ok
theorem x120LLLR_ok : x120.left.left.left.right.ok sub120Knots samples sector120.left 16384 16384 = true := axisJoin x120.left.left.left.right x120LLLR_head x120LLLRL_ok x120LLLRR_ok
theorem x120LLL_ok : x120.left.left.left.ok sub120Knots samples sector120.left 0 32768 = true := axisJoin x120.left.left.left x120LLL_head x120LLLL_ok x120LLLR_ok
theorem x120LLRL_ok : x120.left.left.right.left.ok sub120Knots samples sector120.left 32768 16384 = true := axisJoin x120.left.left.right.left x120LLRL_head x120LLRLL_ok x120LLRLR_ok
theorem x120LLRR_ok : x120.left.left.right.right.ok sub120Knots samples sector120.left 49152 16384 = true := axisJoin x120.left.left.right.right x120LLRR_head x120LLRRL_ok x120LLRRR_ok
theorem x120LLR_ok : x120.left.left.right.ok sub120Knots samples sector120.left 32768 32768 = true := axisJoin x120.left.left.right x120LLR_head x120LLRL_ok x120LLRR_ok
theorem x120LL_ok : x120.left.left.ok sub120Knots samples sector120.left 0 65536 = true := axisJoin x120.left.left x120LL_head x120LLL_ok x120LLR_ok
theorem x120LRLL_ok : x120.left.right.left.left.ok sub120Knots samples sector120.left 65536 16384 = true := axisJoin x120.left.right.left.left x120LRLL_head x120LRLLL_ok x120LRLLR_ok
theorem x120LRLR_ok : x120.left.right.left.right.ok sub120Knots samples sector120.left 81920 16384 = true := axisJoin x120.left.right.left.right x120LRLR_head x120LRLRL_ok x120LRLRR_ok
theorem x120LRL_ok : x120.left.right.left.ok sub120Knots samples sector120.left 65536 32768 = true := axisJoin x120.left.right.left x120LRL_head x120LRLL_ok x120LRLR_ok
theorem x120LR_ok : x120.left.right.ok sub120Knots samples sector120.left 65536 65536 = true := axisJoin x120.left.right x120LR_head x120LRL_ok x120LRR_ok
theorem x120L_ok : x120.left.ok sub120Knots samples sector120.left 0 131072 = true := axisJoin x120.left x120L_head x120LL_ok x120LR_ok
theorem x120_ok : x120.ok sub120Knots samples sector120.left 0 262144 = true := axisJoin x120 x120_head x120L_ok x120R_ok
theorem y120LLLLRL_ok : y120.left.left.left.left.right.left.ok sub120Knots samples sector120.right 8192 4096 = true := axisJoin y120.left.left.left.left.right.left y120LLLLRL_head y120LLLLRLL_ok y120LLLLRLR_ok
theorem y120LLLLR_ok : y120.left.left.left.left.right.ok sub120Knots samples sector120.right 8192 8192 = true := axisJoin y120.left.left.left.left.right y120LLLLR_head y120LLLLRL_ok y120LLLLRR_ok
theorem y120LLLL_ok : y120.left.left.left.left.ok sub120Knots samples sector120.right 0 16384 = true := axisJoin y120.left.left.left.left y120LLLL_head y120LLLLL_ok y120LLLLR_ok
theorem y120LLLR_ok : y120.left.left.left.right.ok sub120Knots samples sector120.right 16384 16384 = true := axisJoin y120.left.left.left.right y120LLLR_head y120LLLRL_ok y120LLLRR_ok
theorem y120LLL_ok : y120.left.left.left.ok sub120Knots samples sector120.right 0 32768 = true := axisJoin y120.left.left.left y120LLL_head y120LLLL_ok y120LLLR_ok
theorem y120LLRL_ok : y120.left.left.right.left.ok sub120Knots samples sector120.right 32768 16384 = true := axisJoin y120.left.left.right.left y120LLRL_head y120LLRLL_ok y120LLRLR_ok
theorem y120LLR_ok : y120.left.left.right.ok sub120Knots samples sector120.right 32768 32768 = true := axisJoin y120.left.left.right y120LLR_head y120LLRL_ok y120LLRR_ok
theorem y120LL_ok : y120.left.left.ok sub120Knots samples sector120.right 0 65536 = true := axisJoin y120.left.left y120LL_head y120LLL_ok y120LLR_ok
theorem y120L_ok : y120.left.ok sub120Knots samples sector120.right 0 131072 = true := axisJoin y120.left y120L_head y120LL_ok y120LR_ok
theorem y120_ok : y120.ok sub120Knots samples sector120.right 0 262144 = true := axisJoin y120 y120_head y120L_ok y120R_ok
theorem tiles120AAABB_ok : tiles120AAABB.ok sector120 16384 8192 8192 x120.left.left.left.right.left y120.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles120AAABBA_ok tiles120AAABBB_ok tiles120AAABBC_ok tiles120AAABBD_ok
theorem tiles120AAAB_ok : tiles120AAAB.ok sector120 16384 0 16384 x120.left.left.left.right y120.left.left.left.left = true := fullJoin (by decide +kernel) tiles120AAABA_ok tiles120AAABB_ok tiles120AAABC_ok tiles120AAABD_ok
theorem tiles120AAA_ok : tiles120AAA.ok sector120 0 0 32768 x120.left.left.left y120.left.left.left = true := diagJoin (by decide +kernel) tiles120AAAA_ok tiles120AAAB_ok tiles120AAAC_ok
theorem tiles120AABB_ok : tiles120AABB.ok sector120 32768 16384 16384 x120.left.left.right.left y120.left.left.left.right = true := fullJoin (by decide +kernel) tiles120AABBA_ok tiles120AABBB_ok tiles120AABBC_ok tiles120AABBD_ok
theorem tiles120AAB_ok : tiles120AAB.ok sector120 32768 0 32768 x120.left.left.right y120.left.left.left = true := fullJoin (by decide +kernel) tiles120AABA_ok tiles120AABB_ok tiles120AABC_ok tiles120AABD_ok
theorem tiles120AA_ok : tiles120AA.ok sector120 0 0 65536 x120.left.left y120.left.left = true := diagJoin (by decide +kernel) tiles120AAA_ok tiles120AAB_ok tiles120AAC_ok
theorem tiles120ABBA_ok : tiles120ABBA.ok sector120 65536 32768 16384 x120.left.right.left.left y120.left.left.right.left = true := fullJoin (by decide +kernel) tiles120ABBAA_ok tiles120ABBAB_ok tiles120ABBAC_ok tiles120ABBAD_ok
theorem tiles120ABB_ok : tiles120ABB.ok sector120 65536 32768 32768 x120.left.right.left y120.left.left.right = true := fullJoin (by decide +kernel) tiles120ABBA_ok tiles120ABBB_ok tiles120ABBC_ok tiles120ABBD_ok
theorem tiles120AB_ok : tiles120AB.ok sector120 65536 0 65536 x120.left.right y120.left.left = true := fullJoin (by decide +kernel) tiles120ABA_ok tiles120ABB_ok tiles120ABC_ok tiles120ABD_ok
theorem tiles120A_ok : tiles120A.ok sector120 0 0 131072 x120.left y120.left = true := diagJoin (by decide +kernel) tiles120AA_ok tiles120AB_ok tiles120AC_ok
theorem tiles120_ok : tiles120.ok sector120 0 0 262144 x120 y120 = true := diagJoin (by decide +kernel) tiles120A_ok tiles120B_ok tiles120C_ok
theorem x136LLLLRRR_ok : x136.left.left.left.left.right.right.right.ok sub120Knots samples sector136.left 14336 2048 = true := axisJoin x136.left.left.left.left.right.right.right x136LLLLRRR_head x136LLLLRRRL_ok x136LLLLRRRR_ok
theorem x136LLLLRR_ok : x136.left.left.left.left.right.right.ok sub120Knots samples sector136.left 12288 4096 = true := axisJoin x136.left.left.left.left.right.right x136LLLLRR_head x136LLLLRRL_ok x136LLLLRRR_ok
theorem x136LLLLR_ok : x136.left.left.left.left.right.ok sub120Knots samples sector136.left 8192 8192 = true := axisJoin x136.left.left.left.left.right x136LLLLR_head x136LLLLRL_ok x136LLLLRR_ok
theorem x136LLLL_ok : x136.left.left.left.left.ok sub120Knots samples sector136.left 0 16384 = true := axisJoin x136.left.left.left.left x136LLLL_head x136LLLLL_ok x136LLLLR_ok
theorem x136LLLRLL_ok : x136.left.left.left.right.left.left.ok sub120Knots samples sector136.left 16384 4096 = true := axisJoin x136.left.left.left.right.left.left x136LLLRLL_head x136LLLRLLL_ok x136LLLRLLR_ok
theorem x136LLLRL_ok : x136.left.left.left.right.left.ok sub120Knots samples sector136.left 16384 8192 = true := axisJoin x136.left.left.left.right.left x136LLLRL_head x136LLLRLL_ok x136LLLRLR_ok
theorem x136LLLR_ok : x136.left.left.left.right.ok sub120Knots samples sector136.left 16384 16384 = true := axisJoin x136.left.left.left.right x136LLLR_head x136LLLRL_ok x136LLLRR_ok
theorem x136LLL_ok : x136.left.left.left.ok sub120Knots samples sector136.left 0 32768 = true := axisJoin x136.left.left.left x136LLL_head x136LLLL_ok x136LLLR_ok
theorem x136LLRL_ok : x136.left.left.right.left.ok sub120Knots samples sector136.left 32768 16384 = true := axisJoin x136.left.left.right.left x136LLRL_head x136LLRLL_ok x136LLRLR_ok
theorem x136LLRRL_ok : x136.left.left.right.right.left.ok sub120Knots samples sector136.left 49152 8192 = true := axisJoin x136.left.left.right.right.left x136LLRRL_head x136LLRRLL_ok x136LLRRLR_ok
theorem x136LLRRR_ok : x136.left.left.right.right.right.ok sub120Knots samples sector136.left 57344 8192 = true := axisJoin x136.left.left.right.right.right x136LLRRR_head x136LLRRRL_ok x136LLRRRR_ok
theorem x136LLRR_ok : x136.left.left.right.right.ok sub120Knots samples sector136.left 49152 16384 = true := axisJoin x136.left.left.right.right x136LLRR_head x136LLRRL_ok x136LLRRR_ok
theorem x136LLR_ok : x136.left.left.right.ok sub120Knots samples sector136.left 32768 32768 = true := axisJoin x136.left.left.right x136LLR_head x136LLRL_ok x136LLRR_ok
theorem x136LL_ok : x136.left.left.ok sub120Knots samples sector136.left 0 65536 = true := axisJoin x136.left.left x136LL_head x136LLL_ok x136LLR_ok
theorem x136LRLL_ok : x136.left.right.left.left.ok sub120Knots samples sector136.left 65536 16384 = true := axisJoin x136.left.right.left.left x136LRLL_head x136LRLLL_ok x136LRLLR_ok
theorem x136LRL_ok : x136.left.right.left.ok sub120Knots samples sector136.left 65536 32768 = true := axisJoin x136.left.right.left x136LRL_head x136LRLL_ok x136LRLR_ok
theorem x136LR_ok : x136.left.right.ok sub120Knots samples sector136.left 65536 65536 = true := axisJoin x136.left.right x136LR_head x136LRL_ok x136LRR_ok
theorem x136L_ok : x136.left.ok sub120Knots samples sector136.left 0 131072 = true := axisJoin x136.left x136L_head x136LL_ok x136LR_ok
theorem x136_ok : x136.ok sub120Knots samples sector136.left 0 262144 = true := axisJoin x136 x136_head x136L_ok x136R_ok
theorem y136LLLLRLR_ok : y136.left.left.left.left.right.left.right.ok sub120Knots samples sector136.right 10240 2048 = true := axisJoin y136.left.left.left.left.right.left.right y136LLLLRLR_head y136LLLLRLRL_ok y136LLLLRLRR_ok
theorem y136LLLLRL_ok : y136.left.left.left.left.right.left.ok sub120Knots samples sector136.right 8192 4096 = true := axisJoin y136.left.left.left.left.right.left y136LLLLRL_head y136LLLLRLL_ok y136LLLLRLR_ok
theorem y136LLLLR_ok : y136.left.left.left.left.right.ok sub120Knots samples sector136.right 8192 8192 = true := axisJoin y136.left.left.left.left.right y136LLLLR_head y136LLLLRL_ok y136LLLLRR_ok
theorem y136LLLL_ok : y136.left.left.left.left.ok sub120Knots samples sector136.right 0 16384 = true := axisJoin y136.left.left.left.left y136LLLL_head y136LLLLL_ok y136LLLLR_ok
theorem y136LLLR_ok : y136.left.left.left.right.ok sub120Knots samples sector136.right 16384 16384 = true := axisJoin y136.left.left.left.right y136LLLR_head y136LLLRL_ok y136LLLRR_ok
theorem y136LLL_ok : y136.left.left.left.ok sub120Knots samples sector136.right 0 32768 = true := axisJoin y136.left.left.left y136LLL_head y136LLLL_ok y136LLLR_ok
theorem y136LLRLL_ok : y136.left.left.right.left.left.ok sub120Knots samples sector136.right 32768 8192 = true := axisJoin y136.left.left.right.left.left y136LLRLL_head y136LLRLLL_ok y136LLRLLR_ok
theorem y136LLRLR_ok : y136.left.left.right.left.right.ok sub120Knots samples sector136.right 40960 8192 = true := axisJoin y136.left.left.right.left.right y136LLRLR_head y136LLRLRL_ok y136LLRLRR_ok
theorem y136LLRL_ok : y136.left.left.right.left.ok sub120Knots samples sector136.right 32768 16384 = true := axisJoin y136.left.left.right.left y136LLRL_head y136LLRLL_ok y136LLRLR_ok
theorem y136LLR_ok : y136.left.left.right.ok sub120Knots samples sector136.right 32768 32768 = true := axisJoin y136.left.left.right y136LLR_head y136LLRL_ok y136LLRR_ok
theorem y136LL_ok : y136.left.left.ok sub120Knots samples sector136.right 0 65536 = true := axisJoin y136.left.left y136LL_head y136LLL_ok y136LLR_ok
theorem y136L_ok : y136.left.ok sub120Knots samples sector136.right 0 131072 = true := axisJoin y136.left y136L_head y136LL_ok y136LR_ok
theorem y136_ok : y136.ok sub120Knots samples sector136.right 0 262144 = true := axisJoin y136 y136_head y136L_ok y136R_ok
theorem tiles136AAAACB_ok : tiles136AAAACB.ok sector136 12288 8192 4096 x136.left.left.left.left.right.right y136.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles136AAAACBA_ok tiles136AAAACBB_ok tiles136AAAACBC_ok tiles136AAAACBD_ok
theorem tiles136AAAAC_ok : tiles136AAAAC.ok sector136 8192 8192 8192 x136.left.left.left.left.right y136.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles136AAAACA_ok tiles136AAAACB_ok tiles136AAAACC_ok
theorem tiles136AAAA_ok : tiles136AAAA.ok sector136 0 0 16384 x136.left.left.left.left y136.left.left.left.left = true := diagJoin (by decide +kernel) tiles136AAAAA_ok tiles136AAAAB_ok tiles136AAAAC_ok
theorem tiles136AAAB_ok : tiles136AAAB.ok sector136 16384 0 16384 x136.left.left.left.right y136.left.left.left.left = true := fullJoin (by decide +kernel) tiles136AAABA_ok tiles136AAABB_ok tiles136AAABC_ok tiles136AAABD_ok
theorem tiles136AAA_ok : tiles136AAA.ok sector136 0 0 32768 x136.left.left.left y136.left.left.left = true := diagJoin (by decide +kernel) tiles136AAAA_ok tiles136AAAB_ok tiles136AAAC_ok
theorem tiles136AABB_ok : tiles136AABB.ok sector136 32768 16384 16384 x136.left.left.right.left y136.left.left.left.right = true := fullJoin (by decide +kernel) tiles136AABBA_ok tiles136AABBB_ok tiles136AABBC_ok tiles136AABBD_ok
theorem tiles136AAB_ok : tiles136AAB.ok sector136 32768 0 32768 x136.left.left.right y136.left.left.left = true := fullJoin (by decide +kernel) tiles136AABA_ok tiles136AABB_ok tiles136AABC_ok tiles136AABD_ok
theorem tiles136AACB_ok : tiles136AACB.ok sector136 49152 32768 16384 x136.left.left.right.right y136.left.left.right.left = true := fullJoin (by decide +kernel) tiles136AACBA_ok tiles136AACBB_ok tiles136AACBC_ok tiles136AACBD_ok
theorem tiles136AAC_ok : tiles136AAC.ok sector136 32768 32768 32768 x136.left.left.right y136.left.left.right = true := diagJoin (by decide +kernel) tiles136AACA_ok tiles136AACB_ok tiles136AACC_ok
theorem tiles136AA_ok : tiles136AA.ok sector136 0 0 65536 x136.left.left y136.left.left = true := diagJoin (by decide +kernel) tiles136AAA_ok tiles136AAB_ok tiles136AAC_ok
theorem tiles136ABB_ok : tiles136ABB.ok sector136 65536 32768 32768 x136.left.right.left y136.left.left.right = true := fullJoin (by decide +kernel) tiles136ABBA_ok tiles136ABBB_ok tiles136ABBC_ok tiles136ABBD_ok
theorem tiles136AB_ok : tiles136AB.ok sector136 65536 0 65536 x136.left.right y136.left.left = true := fullJoin (by decide +kernel) tiles136ABA_ok tiles136ABB_ok tiles136ABC_ok tiles136ABD_ok
theorem tiles136A_ok : tiles136A.ok sector136 0 0 131072 x136.left y136.left = true := diagJoin (by decide +kernel) tiles136AA_ok tiles136AB_ok tiles136AC_ok
theorem tiles136_ok : tiles136.ok sector136 0 0 262144 x136 y136 = true := diagJoin (by decide +kernel) tiles136A_ok tiles136B_ok tiles136C_ok
theorem x152LLLLRRL_ok : x152.left.left.left.left.right.right.left.ok sub120Knots samples sector152.left 12288 2048 = true := axisJoin x152.left.left.left.left.right.right.left x152LLLLRRL_head x152LLLLRRLL_ok x152LLLLRRLR_ok
theorem x152LLLLRR_ok : x152.left.left.left.left.right.right.ok sub120Knots samples sector152.left 12288 4096 = true := axisJoin x152.left.left.left.left.right.right x152LLLLRR_head x152LLLLRRL_ok x152LLLLRRR_ok
theorem x152LLLLR_ok : x152.left.left.left.left.right.ok sub120Knots samples sector152.left 8192 8192 = true := axisJoin x152.left.left.left.left.right x152LLLLR_head x152LLLLRL_ok x152LLLLRR_ok
theorem x152LLLL_ok : x152.left.left.left.left.ok sub120Knots samples sector152.left 0 16384 = true := axisJoin x152.left.left.left.left x152LLLL_head x152LLLLL_ok x152LLLLR_ok
theorem x152LLLRR_ok : x152.left.left.left.right.right.ok sub120Knots samples sector152.left 24576 8192 = true := axisJoin x152.left.left.left.right.right x152LLLRR_head x152LLLRRL_ok x152LLLRRR_ok
theorem x152LLLR_ok : x152.left.left.left.right.ok sub120Knots samples sector152.left 16384 16384 = true := axisJoin x152.left.left.left.right x152LLLR_head x152LLLRL_ok x152LLLRR_ok
theorem x152LLL_ok : x152.left.left.left.ok sub120Knots samples sector152.left 0 32768 = true := axisJoin x152.left.left.left x152LLL_head x152LLLL_ok x152LLLR_ok
theorem x152LLRLR_ok : x152.left.left.right.left.right.ok sub120Knots samples sector152.left 40960 8192 = true := axisJoin x152.left.left.right.left.right x152LLRLR_head x152LLRLRL_ok x152LLRLRR_ok
theorem x152LLRL_ok : x152.left.left.right.left.ok sub120Knots samples sector152.left 32768 16384 = true := axisJoin x152.left.left.right.left x152LLRL_head x152LLRLL_ok x152LLRLR_ok
theorem x152LLRR_ok : x152.left.left.right.right.ok sub120Knots samples sector152.left 49152 16384 = true := axisJoin x152.left.left.right.right x152LLRR_head x152LLRRL_ok x152LLRRR_ok
theorem x152LLR_ok : x152.left.left.right.ok sub120Knots samples sector152.left 32768 32768 = true := axisJoin x152.left.left.right x152LLR_head x152LLRL_ok x152LLRR_ok
theorem x152LL_ok : x152.left.left.ok sub120Knots samples sector152.left 0 65536 = true := axisJoin x152.left.left x152LL_head x152LLL_ok x152LLR_ok
theorem x152LRLL_ok : x152.left.right.left.left.ok sub120Knots samples sector152.left 65536 16384 = true := axisJoin x152.left.right.left.left x152LRLL_head x152LRLLL_ok x152LRLLR_ok
theorem x152LRL_ok : x152.left.right.left.ok sub120Knots samples sector152.left 65536 32768 = true := axisJoin x152.left.right.left x152LRL_head x152LRLL_ok x152LRLR_ok
theorem x152LR_ok : x152.left.right.ok sub120Knots samples sector152.left 65536 65536 = true := axisJoin x152.left.right x152LR_head x152LRL_ok x152LRR_ok
theorem x152L_ok : x152.left.ok sub120Knots samples sector152.left 0 131072 = true := axisJoin x152.left x152L_head x152LL_ok x152LR_ok
theorem x152_ok : x152.ok sub120Knots samples sector152.left 0 262144 = true := axisJoin x152 x152_head x152L_ok x152R_ok
theorem y152LLLLRLR_ok : y152.left.left.left.left.right.left.right.ok sub120Knots samples sector152.right 10240 2048 = true := axisJoin y152.left.left.left.left.right.left.right y152LLLLRLR_head y152LLLLRLRL_ok y152LLLLRLRR_ok
theorem y152LLLLRL_ok : y152.left.left.left.left.right.left.ok sub120Knots samples sector152.right 8192 4096 = true := axisJoin y152.left.left.left.left.right.left y152LLLLRL_head y152LLLLRLL_ok y152LLLLRLR_ok
theorem y152LLLLR_ok : y152.left.left.left.left.right.ok sub120Knots samples sector152.right 8192 8192 = true := axisJoin y152.left.left.left.left.right y152LLLLR_head y152LLLLRL_ok y152LLLLRR_ok
theorem y152LLLL_ok : y152.left.left.left.left.ok sub120Knots samples sector152.right 0 16384 = true := axisJoin y152.left.left.left.left y152LLLL_head y152LLLLL_ok y152LLLLR_ok
theorem y152LLLRL_ok : y152.left.left.left.right.left.ok sub120Knots samples sector152.right 16384 8192 = true := axisJoin y152.left.left.left.right.left y152LLLRL_head y152LLLRLL_ok y152LLLRLR_ok
theorem y152LLLR_ok : y152.left.left.left.right.ok sub120Knots samples sector152.right 16384 16384 = true := axisJoin y152.left.left.left.right y152LLLR_head y152LLLRL_ok y152LLLRR_ok
theorem y152LLL_ok : y152.left.left.left.ok sub120Knots samples sector152.right 0 32768 = true := axisJoin y152.left.left.left y152LLL_head y152LLLL_ok y152LLLR_ok
theorem y152LLRLL_ok : y152.left.left.right.left.left.ok sub120Knots samples sector152.right 32768 8192 = true := axisJoin y152.left.left.right.left.left y152LLRLL_head y152LLRLLL_ok y152LLRLLR_ok
theorem y152LLRL_ok : y152.left.left.right.left.ok sub120Knots samples sector152.right 32768 16384 = true := axisJoin y152.left.left.right.left y152LLRL_head y152LLRLL_ok y152LLRLR_ok
theorem y152LLRR_ok : y152.left.left.right.right.ok sub120Knots samples sector152.right 49152 16384 = true := axisJoin y152.left.left.right.right y152LLRR_head y152LLRRL_ok y152LLRRR_ok
theorem y152LLR_ok : y152.left.left.right.ok sub120Knots samples sector152.right 32768 32768 = true := axisJoin y152.left.left.right y152LLR_head y152LLRL_ok y152LLRR_ok
theorem y152LL_ok : y152.left.left.ok sub120Knots samples sector152.right 0 65536 = true := axisJoin y152.left.left y152LL_head y152LLL_ok y152LLR_ok
theorem y152L_ok : y152.left.ok sub120Knots samples sector152.right 0 131072 = true := axisJoin y152.left y152L_head y152LL_ok y152LR_ok
theorem y152_ok : y152.ok sub120Knots samples sector152.right 0 262144 = true := axisJoin y152 y152_head y152L_ok y152R_ok
theorem tiles152AAAACBB_ok : tiles152AAAACBB.ok sector152 12288 10240 2048 x152.left.left.left.left.right.right.left y152.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles152AAAACBBA_ok tiles152AAAACBBB_ok tiles152AAAACBBC_ok tiles152AAAACBBD_ok
theorem tiles152AAAACB_ok : tiles152AAAACB.ok sector152 12288 8192 4096 x152.left.left.left.left.right.right y152.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles152AAAACBA_ok tiles152AAAACBB_ok tiles152AAAACBC_ok tiles152AAAACBD_ok
theorem tiles152AAAAC_ok : tiles152AAAAC.ok sector152 8192 8192 8192 x152.left.left.left.left.right y152.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles152AAAACA_ok tiles152AAAACB_ok tiles152AAAACC_ok
theorem tiles152AAAA_ok : tiles152AAAA.ok sector152 0 0 16384 x152.left.left.left.left y152.left.left.left.left = true := diagJoin (by decide +kernel) tiles152AAAAA_ok tiles152AAAAB_ok tiles152AAAAC_ok
theorem tiles152AAAC_ok : tiles152AAAC.ok sector152 16384 16384 16384 x152.left.left.left.right y152.left.left.left.right = true := diagJoin (by decide +kernel) tiles152AAACA_ok tiles152AAACB_ok tiles152AAACC_ok
theorem tiles152AAA_ok : tiles152AAA.ok sector152 0 0 32768 x152.left.left.left y152.left.left.left = true := diagJoin (by decide +kernel) tiles152AAAA_ok tiles152AAAB_ok tiles152AAAC_ok
theorem tiles152AACAB_ok : tiles152AACAB.ok sector152 40960 32768 8192 x152.left.left.right.left.right y152.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles152AACABA_ok tiles152AACABB_ok tiles152AACABC_ok tiles152AACABD_ok
theorem tiles152AACA_ok : tiles152AACA.ok sector152 32768 32768 16384 x152.left.left.right.left y152.left.left.right.left = true := diagJoin (by decide +kernel) tiles152AACAA_ok tiles152AACAB_ok tiles152AACAC_ok
theorem tiles152AACB_ok : tiles152AACB.ok sector152 49152 32768 16384 x152.left.left.right.right y152.left.left.right.left = true := fullJoin (by decide +kernel) tiles152AACBA_ok tiles152AACBB_ok tiles152AACBC_ok tiles152AACBD_ok
theorem tiles152AAC_ok : tiles152AAC.ok sector152 32768 32768 32768 x152.left.left.right y152.left.left.right = true := diagJoin (by decide +kernel) tiles152AACA_ok tiles152AACB_ok tiles152AACC_ok
theorem tiles152AA_ok : tiles152AA.ok sector152 0 0 65536 x152.left.left y152.left.left = true := diagJoin (by decide +kernel) tiles152AAA_ok tiles152AAB_ok tiles152AAC_ok
theorem tiles152ABBB_ok : tiles152ABBB.ok sector152 65536 49152 16384 x152.left.right.left.left y152.left.left.right.right = true := fullJoin (by decide +kernel) tiles152ABBBA_ok tiles152ABBBB_ok tiles152ABBBC_ok tiles152ABBBD_ok
theorem tiles152ABB_ok : tiles152ABB.ok sector152 65536 32768 32768 x152.left.right.left y152.left.left.right = true := fullJoin (by decide +kernel) tiles152ABBA_ok tiles152ABBB_ok tiles152ABBC_ok tiles152ABBD_ok
theorem tiles152AB_ok : tiles152AB.ok sector152 65536 0 65536 x152.left.right y152.left.left = true := fullJoin (by decide +kernel) tiles152ABA_ok tiles152ABB_ok tiles152ABC_ok tiles152ABD_ok
theorem tiles152A_ok : tiles152A.ok sector152 0 0 131072 x152.left y152.left = true := diagJoin (by decide +kernel) tiles152AA_ok tiles152AB_ok tiles152AC_ok
theorem tiles152_ok : tiles152.ok sector152 0 0 262144 x152 y152 = true := diagJoin (by decide +kernel) tiles152A_ok tiles152B_ok tiles152C_ok
end PerdewSunFx.Sub120
