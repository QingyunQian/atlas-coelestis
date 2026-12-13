import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk15
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk27
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk43
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk59
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk76
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk92
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk108
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk124
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk139
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk153

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x15_ok : x15.ok sub120Knots samples sector15.left 0 262144 = true := axisJoin x15 x15_head x15L_ok x15R_ok
theorem x31LRL_ok : x31.left.right.left.ok sub120Knots samples sector31.left 65536 32768 = true := axisJoin x31.left.right.left x31LRL_head x31LRLL_ok x31LRLR_ok
theorem x31LR_ok : x31.left.right.ok sub120Knots samples sector31.left 65536 65536 = true := axisJoin x31.left.right x31LR_head x31LRL_ok x31LRR_ok
theorem x31L_ok : x31.left.ok sub120Knots samples sector31.left 0 131072 = true := axisJoin x31.left x31L_head x31LL_ok x31LR_ok
theorem x31_ok : x31.ok sub120Knots samples sector31.left 0 262144 = true := axisJoin x31 x31_head x31L_ok x31R_ok
theorem tiles31AB_ok : tiles31AB.ok sector31 65536 0 65536 x31.left.right y31.left.left = true := fullJoin (by decide +kernel) tiles31ABA_ok tiles31ABB_ok tiles31ABC_ok tiles31ABD_ok
theorem tiles31A_ok : tiles31A.ok sector31 0 0 131072 x31.left y31.left = true := diagJoin (by decide +kernel) tiles31AA_ok tiles31AB_ok tiles31AC_ok
theorem tiles31_ok : tiles31.ok sector31 0 0 262144 x31 y31 = true := diagJoin (by decide +kernel) tiles31A_ok tiles31B_ok tiles31C_ok
theorem x47LRL_ok : x47.left.right.left.ok sub120Knots samples sector47.left 65536 32768 = true := axisJoin x47.left.right.left x47LRL_head x47LRLL_ok x47LRLR_ok
theorem x47LRR_ok : x47.left.right.right.ok sub120Knots samples sector47.left 98304 32768 = true := axisJoin x47.left.right.right x47LRR_head x47LRRL_ok x47LRRR_ok
theorem x47LR_ok : x47.left.right.ok sub120Knots samples sector47.left 65536 65536 = true := axisJoin x47.left.right x47LR_head x47LRL_ok x47LRR_ok
theorem x47L_ok : x47.left.ok sub120Knots samples sector47.left 0 131072 = true := axisJoin x47.left x47L_head x47LL_ok x47LR_ok
theorem x47_ok : x47.ok sub120Knots samples sector47.left 0 262144 = true := axisJoin x47 x47_head x47L_ok x47R_ok
theorem y47LLL_ok : y47.left.left.left.ok sub120Knots samples sector47.right 0 32768 = true := axisJoin y47.left.left.left y47LLL_head y47LLLL_ok y47LLLR_ok
theorem y47LL_ok : y47.left.left.ok sub120Knots samples sector47.right 0 65536 = true := axisJoin y47.left.left y47LL_head y47LLL_ok y47LLR_ok
theorem y47L_ok : y47.left.ok sub120Knots samples sector47.right 0 131072 = true := axisJoin y47.left y47L_head y47LL_ok y47LR_ok
theorem y47_ok : y47.ok sub120Knots samples sector47.right 0 262144 = true := axisJoin y47 y47_head y47L_ok y47R_ok
theorem tiles47AB_ok : tiles47AB.ok sector47 65536 0 65536 x47.left.right y47.left.left = true := fullJoin (by decide +kernel) tiles47ABA_ok tiles47ABB_ok tiles47ABC_ok tiles47ABD_ok
theorem tiles47A_ok : tiles47A.ok sector47 0 0 131072 x47.left y47.left = true := diagJoin (by decide +kernel) tiles47AA_ok tiles47AB_ok tiles47AC_ok
theorem tiles47_ok : tiles47.ok sector47 0 0 262144 x47 y47 = true := diagJoin (by decide +kernel) tiles47A_ok tiles47B_ok tiles47C_ok
theorem x63LLR_ok : x63.left.left.right.ok sub120Knots samples sector63.left 32768 32768 = true := axisJoin x63.left.left.right x63LLR_head x63LLRL_ok x63LLRR_ok
theorem x63LL_ok : x63.left.left.ok sub120Knots samples sector63.left 0 65536 = true := axisJoin x63.left.left x63LL_head x63LLL_ok x63LLR_ok
theorem x63LRL_ok : x63.left.right.left.ok sub120Knots samples sector63.left 65536 32768 = true := axisJoin x63.left.right.left x63LRL_head x63LRLL_ok x63LRLR_ok
theorem x63LRR_ok : x63.left.right.right.ok sub120Knots samples sector63.left 98304 32768 = true := axisJoin x63.left.right.right x63LRR_head x63LRRL_ok x63LRRR_ok
theorem x63LR_ok : x63.left.right.ok sub120Knots samples sector63.left 65536 65536 = true := axisJoin x63.left.right x63LR_head x63LRL_ok x63LRR_ok
theorem x63L_ok : x63.left.ok sub120Knots samples sector63.left 0 131072 = true := axisJoin x63.left x63L_head x63LL_ok x63LR_ok
theorem x63_ok : x63.ok sub120Knots samples sector63.left 0 262144 = true := axisJoin x63 x63_head x63L_ok x63R_ok
theorem y63LLL_ok : y63.left.left.left.ok sub120Knots samples sector63.right 0 32768 = true := axisJoin y63.left.left.left y63LLL_head y63LLLL_ok y63LLLR_ok
theorem y63LL_ok : y63.left.left.ok sub120Knots samples sector63.right 0 65536 = true := axisJoin y63.left.left y63LL_head y63LLL_ok y63LLR_ok
theorem y63L_ok : y63.left.ok sub120Knots samples sector63.right 0 131072 = true := axisJoin y63.left y63L_head y63LL_ok y63LR_ok
theorem y63_ok : y63.ok sub120Knots samples sector63.right 0 262144 = true := axisJoin y63 y63_head y63L_ok y63R_ok
theorem tiles63AB_ok : tiles63AB.ok sector63 65536 0 65536 x63.left.right y63.left.left = true := fullJoin (by decide +kernel) tiles63ABA_ok tiles63ABB_ok tiles63ABC_ok tiles63ABD_ok
theorem tiles63A_ok : tiles63A.ok sector63 0 0 131072 x63.left y63.left = true := diagJoin (by decide +kernel) tiles63AA_ok tiles63AB_ok tiles63AC_ok
theorem tiles63_ok : tiles63.ok sector63 0 0 262144 x63 y63 = true := diagJoin (by decide +kernel) tiles63A_ok tiles63B_ok tiles63C_ok
theorem x79LLRL_ok : x79.left.left.right.left.ok sub120Knots samples sector79.left 32768 16384 = true := axisJoin x79.left.left.right.left x79LLRL_head x79LLRLL_ok x79LLRLR_ok
theorem x79LLR_ok : x79.left.left.right.ok sub120Knots samples sector79.left 32768 32768 = true := axisJoin x79.left.left.right x79LLR_head x79LLRL_ok x79LLRR_ok
theorem x79LL_ok : x79.left.left.ok sub120Knots samples sector79.left 0 65536 = true := axisJoin x79.left.left x79LL_head x79LLL_ok x79LLR_ok
theorem x79LRL_ok : x79.left.right.left.ok sub120Knots samples sector79.left 65536 32768 = true := axisJoin x79.left.right.left x79LRL_head x79LRLL_ok x79LRLR_ok
theorem x79LRRL_ok : x79.left.right.right.left.ok sub120Knots samples sector79.left 98304 16384 = true := axisJoin x79.left.right.right.left x79LRRL_head x79LRRLL_ok x79LRRLR_ok
theorem x79LRR_ok : x79.left.right.right.ok sub120Knots samples sector79.left 98304 32768 = true := axisJoin x79.left.right.right x79LRR_head x79LRRL_ok x79LRRR_ok
theorem x79LR_ok : x79.left.right.ok sub120Knots samples sector79.left 65536 65536 = true := axisJoin x79.left.right x79LR_head x79LRL_ok x79LRR_ok
theorem x79L_ok : x79.left.ok sub120Knots samples sector79.left 0 131072 = true := axisJoin x79.left x79L_head x79LL_ok x79LR_ok
theorem x79_ok : x79.ok sub120Knots samples sector79.left 0 262144 = true := axisJoin x79 x79_head x79L_ok x79R_ok
theorem y79LLL_ok : y79.left.left.left.ok sub120Knots samples sector79.right 0 32768 = true := axisJoin y79.left.left.left y79LLL_head y79LLLL_ok y79LLLR_ok
theorem y79LL_ok : y79.left.left.ok sub120Knots samples sector79.right 0 65536 = true := axisJoin y79.left.left y79LL_head y79LLL_ok y79LLR_ok
theorem y79L_ok : y79.left.ok sub120Knots samples sector79.right 0 131072 = true := axisJoin y79.left y79L_head y79LL_ok y79LR_ok
theorem y79_ok : y79.ok sub120Knots samples sector79.right 0 262144 = true := axisJoin y79 y79_head y79L_ok y79R_ok
theorem tiles79AAB_ok : tiles79AAB.ok sector79 32768 0 32768 x79.left.left.right y79.left.left.left = true := fullJoin (by decide +kernel) tiles79AABA_ok tiles79AABB_ok tiles79AABC_ok tiles79AABD_ok
theorem tiles79AA_ok : tiles79AA.ok sector79 0 0 65536 x79.left.left y79.left.left = true := diagJoin (by decide +kernel) tiles79AAA_ok tiles79AAB_ok tiles79AAC_ok
theorem tiles79ABA_ok : tiles79ABA.ok sector79 65536 0 32768 x79.left.right.left y79.left.left.left = true := fullJoin (by decide +kernel) tiles79ABAA_ok tiles79ABAB_ok tiles79ABAC_ok tiles79ABAD_ok
theorem tiles79ABC_ok : tiles79ABC.ok sector79 98304 0 32768 x79.left.right.right y79.left.left.left = true := fullJoin (by decide +kernel) tiles79ABCA_ok tiles79ABCB_ok tiles79ABCC_ok tiles79ABCD_ok
theorem tiles79AB_ok : tiles79AB.ok sector79 65536 0 65536 x79.left.right y79.left.left = true := fullJoin (by decide +kernel) tiles79ABA_ok tiles79ABB_ok tiles79ABC_ok tiles79ABD_ok
theorem tiles79A_ok : tiles79A.ok sector79 0 0 131072 x79.left y79.left = true := diagJoin (by decide +kernel) tiles79AA_ok tiles79AB_ok tiles79AC_ok
theorem tiles79_ok : tiles79.ok sector79 0 0 262144 x79 y79 = true := diagJoin (by decide +kernel) tiles79A_ok tiles79B_ok tiles79C_ok
theorem x95LLLRRL_ok : x95.left.left.left.right.right.left.ok sub120Knots samples sector95.left 24576 4096 = true := axisJoin x95.left.left.left.right.right.left x95LLLRRL_head x95LLLRRLL_ok x95LLLRRLR_ok
theorem x95LLLRR_ok : x95.left.left.left.right.right.ok sub120Knots samples sector95.left 24576 8192 = true := axisJoin x95.left.left.left.right.right x95LLLRR_head x95LLLRRL_ok x95LLLRRR_ok
theorem x95LLLR_ok : x95.left.left.left.right.ok sub120Knots samples sector95.left 16384 16384 = true := axisJoin x95.left.left.left.right x95LLLR_head x95LLLRL_ok x95LLLRR_ok
theorem x95LLL_ok : x95.left.left.left.ok sub120Knots samples sector95.left 0 32768 = true := axisJoin x95.left.left.left x95LLL_head x95LLLL_ok x95LLLR_ok
theorem x95LLRL_ok : x95.left.left.right.left.ok sub120Knots samples sector95.left 32768 16384 = true := axisJoin x95.left.left.right.left x95LLRL_head x95LLRLL_ok x95LLRLR_ok
theorem x95LLR_ok : x95.left.left.right.ok sub120Knots samples sector95.left 32768 32768 = true := axisJoin x95.left.left.right x95LLR_head x95LLRL_ok x95LLRR_ok
theorem x95LL_ok : x95.left.left.ok sub120Knots samples sector95.left 0 65536 = true := axisJoin x95.left.left x95LL_head x95LLL_ok x95LLR_ok
theorem x95LRLL_ok : x95.left.right.left.left.ok sub120Knots samples sector95.left 65536 16384 = true := axisJoin x95.left.right.left.left x95LRLL_head x95LRLLL_ok x95LRLLR_ok
theorem x95LRLR_ok : x95.left.right.left.right.ok sub120Knots samples sector95.left 81920 16384 = true := axisJoin x95.left.right.left.right x95LRLR_head x95LRLRL_ok x95LRLRR_ok
theorem x95LRL_ok : x95.left.right.left.ok sub120Knots samples sector95.left 65536 32768 = true := axisJoin x95.left.right.left x95LRL_head x95LRLL_ok x95LRLR_ok
theorem x95LRR_ok : x95.left.right.right.ok sub120Knots samples sector95.left 98304 32768 = true := axisJoin x95.left.right.right x95LRR_head x95LRRL_ok x95LRRR_ok
theorem x95LR_ok : x95.left.right.ok sub120Knots samples sector95.left 65536 65536 = true := axisJoin x95.left.right x95LR_head x95LRL_ok x95LRR_ok
theorem x95L_ok : x95.left.ok sub120Knots samples sector95.left 0 131072 = true := axisJoin x95.left x95L_head x95LL_ok x95LR_ok
theorem x95_ok : x95.ok sub120Knots samples sector95.left 0 262144 = true := axisJoin x95 x95_head x95L_ok x95R_ok
theorem y95LLLLRL_ok : y95.left.left.left.left.right.left.ok sub120Knots samples sector95.right 8192 4096 = true := axisJoin y95.left.left.left.left.right.left y95LLLLRL_head y95LLLLRLL_ok y95LLLLRLR_ok
theorem y95LLLLR_ok : y95.left.left.left.left.right.ok sub120Knots samples sector95.right 8192 8192 = true := axisJoin y95.left.left.left.left.right y95LLLLR_head y95LLLLRL_ok y95LLLLRR_ok
theorem y95LLLL_ok : y95.left.left.left.left.ok sub120Knots samples sector95.right 0 16384 = true := axisJoin y95.left.left.left.left y95LLLL_head y95LLLLL_ok y95LLLLR_ok
theorem y95LLLR_ok : y95.left.left.left.right.ok sub120Knots samples sector95.right 16384 16384 = true := axisJoin y95.left.left.left.right y95LLLR_head y95LLLRL_ok y95LLLRR_ok
theorem y95LLL_ok : y95.left.left.left.ok sub120Knots samples sector95.right 0 32768 = true := axisJoin y95.left.left.left y95LLL_head y95LLLL_ok y95LLLR_ok
theorem y95LL_ok : y95.left.left.ok sub120Knots samples sector95.right 0 65536 = true := axisJoin y95.left.left y95LL_head y95LLL_ok y95LLR_ok
theorem y95L_ok : y95.left.ok sub120Knots samples sector95.right 0 131072 = true := axisJoin y95.left y95L_head y95LL_ok y95LR_ok
theorem y95_ok : y95.ok sub120Knots samples sector95.right 0 262144 = true := axisJoin y95 y95_head y95L_ok y95R_ok
theorem tiles95AAABD_ok : tiles95AAABD.ok sector95 24576 8192 8192 x95.left.left.left.right.right y95.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles95AAABDA_ok tiles95AAABDB_ok tiles95AAABDC_ok tiles95AAABDD_ok
theorem tiles95AAAB_ok : tiles95AAAB.ok sector95 16384 0 16384 x95.left.left.left.right y95.left.left.left.left = true := fullJoin (by decide +kernel) tiles95AAABA_ok tiles95AAABB_ok tiles95AAABC_ok tiles95AAABD_ok
theorem tiles95AAA_ok : tiles95AAA.ok sector95 0 0 32768 x95.left.left.left y95.left.left.left = true := diagJoin (by decide +kernel) tiles95AAAA_ok tiles95AAAB_ok tiles95AAAC_ok
theorem tiles95AAB_ok : tiles95AAB.ok sector95 32768 0 32768 x95.left.left.right y95.left.left.left = true := fullJoin (by decide +kernel) tiles95AABA_ok tiles95AABB_ok tiles95AABC_ok tiles95AABD_ok
theorem tiles95AA_ok : tiles95AA.ok sector95 0 0 65536 x95.left.left y95.left.left = true := diagJoin (by decide +kernel) tiles95AAA_ok tiles95AAB_ok tiles95AAC_ok
theorem tiles95ABAB_ok : tiles95ABAB.ok sector95 65536 16384 16384 x95.left.right.left.left y95.left.left.left.right = true := fullJoin (by decide +kernel) tiles95ABABA_ok tiles95ABABB_ok tiles95ABABC_ok tiles95ABABD_ok
theorem tiles95ABA_ok : tiles95ABA.ok sector95 65536 0 32768 x95.left.right.left y95.left.left.left = true := fullJoin (by decide +kernel) tiles95ABAA_ok tiles95ABAB_ok tiles95ABAC_ok tiles95ABAD_ok
theorem tiles95ABDA_ok : tiles95ABDA.ok sector95 98304 32768 16384 x95.left.right.right.left y95.left.left.right.left = true := fullJoin (by decide +kernel) tiles95ABDAA_ok tiles95ABDAB_ok tiles95ABDAC_ok tiles95ABDAD_ok
theorem tiles95ABD_ok : tiles95ABD.ok sector95 98304 32768 32768 x95.left.right.right y95.left.left.right = true := fullJoin (by decide +kernel) tiles95ABDA_ok tiles95ABDB_ok tiles95ABDC_ok tiles95ABDD_ok
theorem tiles95AB_ok : tiles95AB.ok sector95 65536 0 65536 x95.left.right y95.left.left = true := fullJoin (by decide +kernel) tiles95ABA_ok tiles95ABB_ok tiles95ABC_ok tiles95ABD_ok
theorem tiles95A_ok : tiles95A.ok sector95 0 0 131072 x95.left y95.left = true := diagJoin (by decide +kernel) tiles95AA_ok tiles95AB_ok tiles95AC_ok
theorem tiles95_ok : tiles95.ok sector95 0 0 262144 x95 y95 = true := diagJoin (by decide +kernel) tiles95A_ok tiles95B_ok tiles95C_ok
theorem x111LLLRLR_ok : x111.left.left.left.right.left.right.ok sub120Knots samples sector111.left 20480 4096 = true := axisJoin x111.left.left.left.right.left.right x111LLLRLR_head x111LLLRLRL_ok x111LLLRLRR_ok
theorem x111LLLRL_ok : x111.left.left.left.right.left.ok sub120Knots samples sector111.left 16384 8192 = true := axisJoin x111.left.left.left.right.left x111LLLRL_head x111LLLRLL_ok x111LLLRLR_ok
theorem x111LLLR_ok : x111.left.left.left.right.ok sub120Knots samples sector111.left 16384 16384 = true := axisJoin x111.left.left.left.right x111LLLR_head x111LLLRL_ok x111LLLRR_ok
theorem x111LLL_ok : x111.left.left.left.ok sub120Knots samples sector111.left 0 32768 = true := axisJoin x111.left.left.left x111LLL_head x111LLLL_ok x111LLLR_ok
theorem x111LLRL_ok : x111.left.left.right.left.ok sub120Knots samples sector111.left 32768 16384 = true := axisJoin x111.left.left.right.left x111LLRL_head x111LLRLL_ok x111LLRLR_ok
theorem x111LLRR_ok : x111.left.left.right.right.ok sub120Knots samples sector111.left 49152 16384 = true := axisJoin x111.left.left.right.right x111LLRR_head x111LLRRL_ok x111LLRRR_ok
theorem x111LLR_ok : x111.left.left.right.ok sub120Knots samples sector111.left 32768 32768 = true := axisJoin x111.left.left.right x111LLR_head x111LLRL_ok x111LLRR_ok
theorem x111LL_ok : x111.left.left.ok sub120Knots samples sector111.left 0 65536 = true := axisJoin x111.left.left x111LL_head x111LLL_ok x111LLR_ok
theorem x111LRLL_ok : x111.left.right.left.left.ok sub120Knots samples sector111.left 65536 16384 = true := axisJoin x111.left.right.left.left x111LRLL_head x111LRLLL_ok x111LRLLR_ok
theorem x111LRLR_ok : x111.left.right.left.right.ok sub120Knots samples sector111.left 81920 16384 = true := axisJoin x111.left.right.left.right x111LRLR_head x111LRLRL_ok x111LRLRR_ok
theorem x111LRL_ok : x111.left.right.left.ok sub120Knots samples sector111.left 65536 32768 = true := axisJoin x111.left.right.left x111LRL_head x111LRLL_ok x111LRLR_ok
theorem x111LR_ok : x111.left.right.ok sub120Knots samples sector111.left 65536 65536 = true := axisJoin x111.left.right x111LR_head x111LRL_ok x111LRR_ok
theorem x111L_ok : x111.left.ok sub120Knots samples sector111.left 0 131072 = true := axisJoin x111.left x111L_head x111LL_ok x111LR_ok
theorem x111_ok : x111.ok sub120Knots samples sector111.left 0 262144 = true := axisJoin x111 x111_head x111L_ok x111R_ok
theorem y111LLLLRL_ok : y111.left.left.left.left.right.left.ok sub120Knots samples sector111.right 8192 4096 = true := axisJoin y111.left.left.left.left.right.left y111LLLLRL_head y111LLLLRLL_ok y111LLLLRLR_ok
theorem y111LLLLR_ok : y111.left.left.left.left.right.ok sub120Knots samples sector111.right 8192 8192 = true := axisJoin y111.left.left.left.left.right y111LLLLR_head y111LLLLRL_ok y111LLLLRR_ok
theorem y111LLLL_ok : y111.left.left.left.left.ok sub120Knots samples sector111.right 0 16384 = true := axisJoin y111.left.left.left.left y111LLLL_head y111LLLLL_ok y111LLLLR_ok
theorem y111LLLR_ok : y111.left.left.left.right.ok sub120Knots samples sector111.right 16384 16384 = true := axisJoin y111.left.left.left.right y111LLLR_head y111LLLRL_ok y111LLLRR_ok
theorem y111LLL_ok : y111.left.left.left.ok sub120Knots samples sector111.right 0 32768 = true := axisJoin y111.left.left.left y111LLL_head y111LLLL_ok y111LLLR_ok
theorem y111LLRL_ok : y111.left.left.right.left.ok sub120Knots samples sector111.right 32768 16384 = true := axisJoin y111.left.left.right.left y111LLRL_head y111LLRLL_ok y111LLRLR_ok
theorem y111LLR_ok : y111.left.left.right.ok sub120Knots samples sector111.right 32768 32768 = true := axisJoin y111.left.left.right y111LLR_head y111LLRL_ok y111LLRR_ok
theorem y111LL_ok : y111.left.left.ok sub120Knots samples sector111.right 0 65536 = true := axisJoin y111.left.left y111LL_head y111LLL_ok y111LLR_ok
theorem y111L_ok : y111.left.ok sub120Knots samples sector111.right 0 131072 = true := axisJoin y111.left y111L_head y111LL_ok y111LR_ok
theorem y111_ok : y111.ok sub120Knots samples sector111.right 0 262144 = true := axisJoin y111 y111_head y111L_ok y111R_ok
theorem tiles111AAAB_ok : tiles111AAAB.ok sector111 16384 0 16384 x111.left.left.left.right y111.left.left.left.left = true := fullJoin (by decide +kernel) tiles111AAABA_ok tiles111AAABB_ok tiles111AAABC_ok tiles111AAABD_ok
theorem tiles111AAA_ok : tiles111AAA.ok sector111 0 0 32768 x111.left.left.left y111.left.left.left = true := diagJoin (by decide +kernel) tiles111AAAA_ok tiles111AAAB_ok tiles111AAAC_ok
theorem tiles111AABD_ok : tiles111AABD.ok sector111 49152 16384 16384 x111.left.left.right.right y111.left.left.left.right = true := fullJoin (by decide +kernel) tiles111AABDA_ok tiles111AABDB_ok tiles111AABDC_ok tiles111AABDD_ok
theorem tiles111AAB_ok : tiles111AAB.ok sector111 32768 0 32768 x111.left.left.right y111.left.left.left = true := fullJoin (by decide +kernel) tiles111AABA_ok tiles111AABB_ok tiles111AABC_ok tiles111AABD_ok
theorem tiles111AA_ok : tiles111AA.ok sector111 0 0 65536 x111.left.left y111.left.left = true := diagJoin (by decide +kernel) tiles111AAA_ok tiles111AAB_ok tiles111AAC_ok
theorem tiles111ABBC_ok : tiles111ABBC.ok sector111 81920 32768 16384 x111.left.right.left.right y111.left.left.right.left = true := fullJoin (by decide +kernel) tiles111ABBCA_ok tiles111ABBCB_ok tiles111ABBCC_ok tiles111ABBCD_ok
theorem tiles111ABB_ok : tiles111ABB.ok sector111 65536 32768 32768 x111.left.right.left y111.left.left.right = true := fullJoin (by decide +kernel) tiles111ABBA_ok tiles111ABBB_ok tiles111ABBC_ok tiles111ABBD_ok
theorem tiles111AB_ok : tiles111AB.ok sector111 65536 0 65536 x111.left.right y111.left.left = true := fullJoin (by decide +kernel) tiles111ABA_ok tiles111ABB_ok tiles111ABC_ok tiles111ABD_ok
theorem tiles111A_ok : tiles111A.ok sector111 0 0 131072 x111.left y111.left = true := diagJoin (by decide +kernel) tiles111AA_ok tiles111AB_ok tiles111AC_ok
theorem tiles111_ok : tiles111.ok sector111 0 0 262144 x111 y111 = true := diagJoin (by decide +kernel) tiles111A_ok tiles111B_ok tiles111C_ok
theorem x127LLLRLL_ok : x127.left.left.left.right.left.left.ok sub120Knots samples sector127.left 16384 4096 = true := axisJoin x127.left.left.left.right.left.left x127LLLRLL_head x127LLLRLLL_ok x127LLLRLLR_ok
theorem x127LLLRL_ok : x127.left.left.left.right.left.ok sub120Knots samples sector127.left 16384 8192 = true := axisJoin x127.left.left.left.right.left x127LLLRL_head x127LLLRLL_ok x127LLLRLR_ok
theorem x127LLLR_ok : x127.left.left.left.right.ok sub120Knots samples sector127.left 16384 16384 = true := axisJoin x127.left.left.left.right x127LLLR_head x127LLLRL_ok x127LLLRR_ok
theorem x127LLL_ok : x127.left.left.left.ok sub120Knots samples sector127.left 0 32768 = true := axisJoin x127.left.left.left x127LLL_head x127LLLL_ok x127LLLR_ok
theorem x127LLRL_ok : x127.left.left.right.left.ok sub120Knots samples sector127.left 32768 16384 = true := axisJoin x127.left.left.right.left x127LLRL_head x127LLRLL_ok x127LLRLR_ok
theorem x127LLRR_ok : x127.left.left.right.right.ok sub120Knots samples sector127.left 49152 16384 = true := axisJoin x127.left.left.right.right x127LLRR_head x127LLRRL_ok x127LLRRR_ok
theorem x127LLR_ok : x127.left.left.right.ok sub120Knots samples sector127.left 32768 32768 = true := axisJoin x127.left.left.right x127LLR_head x127LLRL_ok x127LLRR_ok
theorem x127LL_ok : x127.left.left.ok sub120Knots samples sector127.left 0 65536 = true := axisJoin x127.left.left x127LL_head x127LLL_ok x127LLR_ok
theorem x127LRLL_ok : x127.left.right.left.left.ok sub120Knots samples sector127.left 65536 16384 = true := axisJoin x127.left.right.left.left x127LRLL_head x127LRLLL_ok x127LRLLR_ok
theorem x127LRLR_ok : x127.left.right.left.right.ok sub120Knots samples sector127.left 81920 16384 = true := axisJoin x127.left.right.left.right x127LRLR_head x127LRLRL_ok x127LRLRR_ok
theorem x127LRL_ok : x127.left.right.left.ok sub120Knots samples sector127.left 65536 32768 = true := axisJoin x127.left.right.left x127LRL_head x127LRLL_ok x127LRLR_ok
theorem x127LR_ok : x127.left.right.ok sub120Knots samples sector127.left 65536 65536 = true := axisJoin x127.left.right x127LR_head x127LRL_ok x127LRR_ok
theorem x127L_ok : x127.left.ok sub120Knots samples sector127.left 0 131072 = true := axisJoin x127.left x127L_head x127LL_ok x127LR_ok
theorem x127_ok : x127.ok sub120Knots samples sector127.left 0 262144 = true := axisJoin x127 x127_head x127L_ok x127R_ok
theorem y127LLLLRL_ok : y127.left.left.left.left.right.left.ok sub120Knots samples sector127.right 8192 4096 = true := axisJoin y127.left.left.left.left.right.left y127LLLLRL_head y127LLLLRLL_ok y127LLLLRLR_ok
theorem y127LLLLR_ok : y127.left.left.left.left.right.ok sub120Knots samples sector127.right 8192 8192 = true := axisJoin y127.left.left.left.left.right y127LLLLR_head y127LLLLRL_ok y127LLLLRR_ok
theorem y127LLLL_ok : y127.left.left.left.left.ok sub120Knots samples sector127.right 0 16384 = true := axisJoin y127.left.left.left.left y127LLLL_head y127LLLLL_ok y127LLLLR_ok
theorem y127LLLR_ok : y127.left.left.left.right.ok sub120Knots samples sector127.right 16384 16384 = true := axisJoin y127.left.left.left.right y127LLLR_head y127LLLRL_ok y127LLLRR_ok
theorem y127LLL_ok : y127.left.left.left.ok sub120Knots samples sector127.right 0 32768 = true := axisJoin y127.left.left.left y127LLL_head y127LLLL_ok y127LLLR_ok
theorem y127LLRL_ok : y127.left.left.right.left.ok sub120Knots samples sector127.right 32768 16384 = true := axisJoin y127.left.left.right.left y127LLRL_head y127LLRLL_ok y127LLRLR_ok
theorem y127LLR_ok : y127.left.left.right.ok sub120Knots samples sector127.right 32768 32768 = true := axisJoin y127.left.left.right y127LLR_head y127LLRL_ok y127LLRR_ok
theorem y127LL_ok : y127.left.left.ok sub120Knots samples sector127.right 0 65536 = true := axisJoin y127.left.left y127LL_head y127LLL_ok y127LLR_ok
theorem y127L_ok : y127.left.ok sub120Knots samples sector127.right 0 131072 = true := axisJoin y127.left y127L_head y127LL_ok y127LR_ok
theorem y127_ok : y127.ok sub120Knots samples sector127.right 0 262144 = true := axisJoin y127 y127_head y127L_ok y127R_ok
theorem tiles127AAABB_ok : tiles127AAABB.ok sector127 16384 8192 8192 x127.left.left.left.right.left y127.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles127AAABBA_ok tiles127AAABBB_ok tiles127AAABBC_ok tiles127AAABBD_ok
theorem tiles127AAAB_ok : tiles127AAAB.ok sector127 16384 0 16384 x127.left.left.left.right y127.left.left.left.left = true := fullJoin (by decide +kernel) tiles127AAABA_ok tiles127AAABB_ok tiles127AAABC_ok tiles127AAABD_ok
theorem tiles127AAA_ok : tiles127AAA.ok sector127 0 0 32768 x127.left.left.left y127.left.left.left = true := diagJoin (by decide +kernel) tiles127AAAA_ok tiles127AAAB_ok tiles127AAAC_ok
theorem tiles127AABB_ok : tiles127AABB.ok sector127 32768 16384 16384 x127.left.left.right.left y127.left.left.left.right = true := fullJoin (by decide +kernel) tiles127AABBA_ok tiles127AABBB_ok tiles127AABBC_ok tiles127AABBD_ok
theorem tiles127AAB_ok : tiles127AAB.ok sector127 32768 0 32768 x127.left.left.right y127.left.left.left = true := fullJoin (by decide +kernel) tiles127AABA_ok tiles127AABB_ok tiles127AABC_ok tiles127AABD_ok
theorem tiles127AA_ok : tiles127AA.ok sector127 0 0 65536 x127.left.left y127.left.left = true := diagJoin (by decide +kernel) tiles127AAA_ok tiles127AAB_ok tiles127AAC_ok
theorem tiles127ABBA_ok : tiles127ABBA.ok sector127 65536 32768 16384 x127.left.right.left.left y127.left.left.right.left = true := fullJoin (by decide +kernel) tiles127ABBAA_ok tiles127ABBAB_ok tiles127ABBAC_ok tiles127ABBAD_ok
theorem tiles127ABB_ok : tiles127ABB.ok sector127 65536 32768 32768 x127.left.right.left y127.left.left.right = true := fullJoin (by decide +kernel) tiles127ABBA_ok tiles127ABBB_ok tiles127ABBC_ok tiles127ABBD_ok
theorem tiles127AB_ok : tiles127AB.ok sector127 65536 0 65536 x127.left.right y127.left.left = true := fullJoin (by decide +kernel) tiles127ABA_ok tiles127ABB_ok tiles127ABC_ok tiles127ABD_ok
theorem tiles127A_ok : tiles127A.ok sector127 0 0 131072 x127.left y127.left = true := diagJoin (by decide +kernel) tiles127AA_ok tiles127AB_ok tiles127AC_ok
theorem tiles127_ok : tiles127.ok sector127 0 0 262144 x127 y127 = true := diagJoin (by decide +kernel) tiles127A_ok tiles127B_ok tiles127C_ok
theorem x143LLLLRRR_ok : x143.left.left.left.left.right.right.right.ok sub120Knots samples sector143.left 14336 2048 = true := axisJoin x143.left.left.left.left.right.right.right x143LLLLRRR_head x143LLLLRRRL_ok x143LLLLRRRR_ok
theorem x143LLLLRR_ok : x143.left.left.left.left.right.right.ok sub120Knots samples sector143.left 12288 4096 = true := axisJoin x143.left.left.left.left.right.right x143LLLLRR_head x143LLLLRRL_ok x143LLLLRRR_ok
theorem x143LLLLR_ok : x143.left.left.left.left.right.ok sub120Knots samples sector143.left 8192 8192 = true := axisJoin x143.left.left.left.left.right x143LLLLR_head x143LLLLRL_ok x143LLLLRR_ok
theorem x143LLLL_ok : x143.left.left.left.left.ok sub120Knots samples sector143.left 0 16384 = true := axisJoin x143.left.left.left.left x143LLLL_head x143LLLLL_ok x143LLLLR_ok
theorem x143LLLRL_ok : x143.left.left.left.right.left.ok sub120Knots samples sector143.left 16384 8192 = true := axisJoin x143.left.left.left.right.left x143LLLRL_head x143LLLRLL_ok x143LLLRLR_ok
theorem x143LLLR_ok : x143.left.left.left.right.ok sub120Knots samples sector143.left 16384 16384 = true := axisJoin x143.left.left.left.right x143LLLR_head x143LLLRL_ok x143LLLRR_ok
theorem x143LLL_ok : x143.left.left.left.ok sub120Knots samples sector143.left 0 32768 = true := axisJoin x143.left.left.left x143LLL_head x143LLLL_ok x143LLLR_ok
theorem x143LLRLR_ok : x143.left.left.right.left.right.ok sub120Knots samples sector143.left 40960 8192 = true := axisJoin x143.left.left.right.left.right x143LLRLR_head x143LLRLRL_ok x143LLRLRR_ok
theorem x143LLRL_ok : x143.left.left.right.left.ok sub120Knots samples sector143.left 32768 16384 = true := axisJoin x143.left.left.right.left x143LLRL_head x143LLRLL_ok x143LLRLR_ok
theorem x143LLRR_ok : x143.left.left.right.right.ok sub120Knots samples sector143.left 49152 16384 = true := axisJoin x143.left.left.right.right x143LLRR_head x143LLRRL_ok x143LLRRR_ok
theorem x143LLR_ok : x143.left.left.right.ok sub120Knots samples sector143.left 32768 32768 = true := axisJoin x143.left.left.right x143LLR_head x143LLRL_ok x143LLRR_ok
theorem x143LL_ok : x143.left.left.ok sub120Knots samples sector143.left 0 65536 = true := axisJoin x143.left.left x143LL_head x143LLL_ok x143LLR_ok
theorem x143LRLL_ok : x143.left.right.left.left.ok sub120Knots samples sector143.left 65536 16384 = true := axisJoin x143.left.right.left.left x143LRLL_head x143LRLLL_ok x143LRLLR_ok
theorem x143LRL_ok : x143.left.right.left.ok sub120Knots samples sector143.left 65536 32768 = true := axisJoin x143.left.right.left x143LRL_head x143LRLL_ok x143LRLR_ok
theorem x143LR_ok : x143.left.right.ok sub120Knots samples sector143.left 65536 65536 = true := axisJoin x143.left.right x143LR_head x143LRL_ok x143LRR_ok
theorem x143L_ok : x143.left.ok sub120Knots samples sector143.left 0 131072 = true := axisJoin x143.left x143L_head x143LL_ok x143LR_ok
theorem x143_ok : x143.ok sub120Knots samples sector143.left 0 262144 = true := axisJoin x143 x143_head x143L_ok x143R_ok
theorem y143LLLLRLRL_ok : y143.left.left.left.left.right.left.right.left.ok sub120Knots samples sector143.right 10240 1024 = true := axisJoin y143.left.left.left.left.right.left.right.left y143LLLLRLRL_head y143LLLLRLRLL_ok y143LLLLRLRLR_ok
theorem y143LLLLRLR_ok : y143.left.left.left.left.right.left.right.ok sub120Knots samples sector143.right 10240 2048 = true := axisJoin y143.left.left.left.left.right.left.right y143LLLLRLR_head y143LLLLRLRL_ok y143LLLLRLRR_ok
theorem y143LLLLRL_ok : y143.left.left.left.left.right.left.ok sub120Knots samples sector143.right 8192 4096 = true := axisJoin y143.left.left.left.left.right.left y143LLLLRL_head y143LLLLRLL_ok y143LLLLRLR_ok
theorem y143LLLLR_ok : y143.left.left.left.left.right.ok sub120Knots samples sector143.right 8192 8192 = true := axisJoin y143.left.left.left.left.right y143LLLLR_head y143LLLLRL_ok y143LLLLRR_ok
theorem y143LLLL_ok : y143.left.left.left.left.ok sub120Knots samples sector143.right 0 16384 = true := axisJoin y143.left.left.left.left y143LLLL_head y143LLLLL_ok y143LLLLR_ok
theorem y143LLLR_ok : y143.left.left.left.right.ok sub120Knots samples sector143.right 16384 16384 = true := axisJoin y143.left.left.left.right y143LLLR_head y143LLLRL_ok y143LLLRR_ok
theorem y143LLL_ok : y143.left.left.left.ok sub120Knots samples sector143.right 0 32768 = true := axisJoin y143.left.left.left y143LLL_head y143LLLL_ok y143LLLR_ok
theorem y143LLRL_ok : y143.left.left.right.left.ok sub120Knots samples sector143.right 32768 16384 = true := axisJoin y143.left.left.right.left y143LLRL_head y143LLRLL_ok y143LLRLR_ok
theorem y143LLRR_ok : y143.left.left.right.right.ok sub120Knots samples sector143.right 49152 16384 = true := axisJoin y143.left.left.right.right y143LLRR_head y143LLRRL_ok y143LLRRR_ok
theorem y143LLR_ok : y143.left.left.right.ok sub120Knots samples sector143.right 32768 32768 = true := axisJoin y143.left.left.right y143LLR_head y143LLRL_ok y143LLRR_ok
theorem y143LL_ok : y143.left.left.ok sub120Knots samples sector143.right 0 65536 = true := axisJoin y143.left.left y143LL_head y143LLL_ok y143LLR_ok
theorem y143L_ok : y143.left.ok sub120Knots samples sector143.right 0 131072 = true := axisJoin y143.left y143L_head y143LL_ok y143LR_ok
theorem y143_ok : y143.ok sub120Knots samples sector143.right 0 262144 = true := axisJoin y143 y143_head y143L_ok y143R_ok
theorem tiles143AAAACB_ok : tiles143AAAACB.ok sector143 12288 8192 4096 x143.left.left.left.left.right.right y143.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles143AAAACBA_ok tiles143AAAACBB_ok tiles143AAAACBC_ok tiles143AAAACBD_ok
theorem tiles143AAAAC_ok : tiles143AAAAC.ok sector143 8192 8192 8192 x143.left.left.left.left.right y143.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles143AAAACA_ok tiles143AAAACB_ok tiles143AAAACC_ok
theorem tiles143AAAA_ok : tiles143AAAA.ok sector143 0 0 16384 x143.left.left.left.left y143.left.left.left.left = true := diagJoin (by decide +kernel) tiles143AAAAA_ok tiles143AAAAB_ok tiles143AAAAC_ok
theorem tiles143AAAC_ok : tiles143AAAC.ok sector143 16384 16384 16384 x143.left.left.left.right y143.left.left.left.right = true := diagJoin (by decide +kernel) tiles143AAACA_ok tiles143AAACB_ok tiles143AAACC_ok
theorem tiles143AAA_ok : tiles143AAA.ok sector143 0 0 32768 x143.left.left.left y143.left.left.left = true := diagJoin (by decide +kernel) tiles143AAAA_ok tiles143AAAB_ok tiles143AAAC_ok
theorem tiles143AABB_ok : tiles143AABB.ok sector143 32768 16384 16384 x143.left.left.right.left y143.left.left.left.right = true := fullJoin (by decide +kernel) tiles143AABBA_ok tiles143AABBB_ok tiles143AABBC_ok tiles143AABBD_ok
theorem tiles143AAB_ok : tiles143AAB.ok sector143 32768 0 32768 x143.left.left.right y143.left.left.left = true := fullJoin (by decide +kernel) tiles143AABA_ok tiles143AABB_ok tiles143AABC_ok tiles143AABD_ok
theorem tiles143AACB_ok : tiles143AACB.ok sector143 49152 32768 16384 x143.left.left.right.right y143.left.left.right.left = true := fullJoin (by decide +kernel) tiles143AACBA_ok tiles143AACBB_ok tiles143AACBC_ok tiles143AACBD_ok
theorem tiles143AAC_ok : tiles143AAC.ok sector143 32768 32768 32768 x143.left.left.right y143.left.left.right = true := diagJoin (by decide +kernel) tiles143AACA_ok tiles143AACB_ok tiles143AACC_ok
theorem tiles143AA_ok : tiles143AA.ok sector143 0 0 65536 x143.left.left y143.left.left = true := diagJoin (by decide +kernel) tiles143AAA_ok tiles143AAB_ok tiles143AAC_ok
theorem tiles143ABBB_ok : tiles143ABBB.ok sector143 65536 49152 16384 x143.left.right.left.left y143.left.left.right.right = true := fullJoin (by decide +kernel) tiles143ABBBA_ok tiles143ABBBB_ok tiles143ABBBC_ok tiles143ABBBD_ok
theorem tiles143ABB_ok : tiles143ABB.ok sector143 65536 32768 32768 x143.left.right.left y143.left.left.right = true := fullJoin (by decide +kernel) tiles143ABBA_ok tiles143ABBB_ok tiles143ABBC_ok tiles143ABBD_ok
theorem tiles143AB_ok : tiles143AB.ok sector143 65536 0 65536 x143.left.right y143.left.left = true := fullJoin (by decide +kernel) tiles143ABA_ok tiles143ABB_ok tiles143ABC_ok tiles143ABD_ok
theorem tiles143A_ok : tiles143A.ok sector143 0 0 131072 x143.left y143.left = true := diagJoin (by decide +kernel) tiles143AA_ok tiles143AB_ok tiles143AC_ok
theorem tiles143_ok : tiles143.ok sector143 0 0 262144 x143 y143 = true := diagJoin (by decide +kernel) tiles143A_ok tiles143B_ok tiles143C_ok
theorem x159LLLLLL_ok : x159.left.left.left.left.left.left.ok sub120Knots samples sector159.left 0 4096 = true := axisJoin x159.left.left.left.left.left.left x159LLLLLL_head x159LLLLLLL_ok x159LLLLLLR_ok
theorem x159LLLLL_ok : x159.left.left.left.left.left.ok sub120Knots samples sector159.left 0 8192 = true := axisJoin x159.left.left.left.left.left x159LLLLL_head x159LLLLLL_ok x159LLLLLR_ok
theorem x159LLLLRL_ok : x159.left.left.left.left.right.left.ok sub120Knots samples sector159.left 8192 4096 = true := axisJoin x159.left.left.left.left.right.left x159LLLLRL_head x159LLLLRLL_ok x159LLLLRLR_ok
theorem x159LLLLRRL_ok : x159.left.left.left.left.right.right.left.ok sub120Knots samples sector159.left 12288 2048 = true := axisJoin x159.left.left.left.left.right.right.left x159LLLLRRL_head x159LLLLRRLL_ok x159LLLLRRLR_ok
theorem x159LLLLRR_ok : x159.left.left.left.left.right.right.ok sub120Knots samples sector159.left 12288 4096 = true := axisJoin x159.left.left.left.left.right.right x159LLLLRR_head x159LLLLRRL_ok x159LLLLRRR_ok
theorem x159LLLLR_ok : x159.left.left.left.left.right.ok sub120Knots samples sector159.left 8192 8192 = true := axisJoin x159.left.left.left.left.right x159LLLLR_head x159LLLLRL_ok x159LLLLRR_ok
theorem x159LLLL_ok : x159.left.left.left.left.ok sub120Knots samples sector159.left 0 16384 = true := axisJoin x159.left.left.left.left x159LLLL_head x159LLLLL_ok x159LLLLR_ok
theorem x159LLLRL_ok : x159.left.left.left.right.left.ok sub120Knots samples sector159.left 16384 8192 = true := axisJoin x159.left.left.left.right.left x159LLLRL_head x159LLLRLL_ok x159LLLRLR_ok
theorem x159LLLR_ok : x159.left.left.left.right.ok sub120Knots samples sector159.left 16384 16384 = true := axisJoin x159.left.left.left.right x159LLLR_head x159LLLRL_ok x159LLLRR_ok
theorem x159LLL_ok : x159.left.left.left.ok sub120Knots samples sector159.left 0 32768 = true := axisJoin x159.left.left.left x159LLL_head x159LLLL_ok x159LLLR_ok
theorem x159LLRLL_ok : x159.left.left.right.left.left.ok sub120Knots samples sector159.left 32768 8192 = true := axisJoin x159.left.left.right.left.left x159LLRLL_head x159LLRLLL_ok x159LLRLLR_ok
theorem x159LLRLR_ok : x159.left.left.right.left.right.ok sub120Knots samples sector159.left 40960 8192 = true := axisJoin x159.left.left.right.left.right x159LLRLR_head x159LLRLRL_ok x159LLRLRR_ok
theorem x159LLRL_ok : x159.left.left.right.left.ok sub120Knots samples sector159.left 32768 16384 = true := axisJoin x159.left.left.right.left x159LLRL_head x159LLRLL_ok x159LLRLR_ok
theorem x159LLRR_ok : x159.left.left.right.right.ok sub120Knots samples sector159.left 49152 16384 = true := axisJoin x159.left.left.right.right x159LLRR_head x159LLRRL_ok x159LLRRR_ok
theorem x159LLR_ok : x159.left.left.right.ok sub120Knots samples sector159.left 32768 32768 = true := axisJoin x159.left.left.right x159LLR_head x159LLRL_ok x159LLRR_ok
theorem x159LL_ok : x159.left.left.ok sub120Knots samples sector159.left 0 65536 = true := axisJoin x159.left.left x159LL_head x159LLL_ok x159LLR_ok
theorem x159LRLL_ok : x159.left.right.left.left.ok sub120Knots samples sector159.left 65536 16384 = true := axisJoin x159.left.right.left.left x159LRLL_head x159LRLLL_ok x159LRLLR_ok
theorem x159LRL_ok : x159.left.right.left.ok sub120Knots samples sector159.left 65536 32768 = true := axisJoin x159.left.right.left x159LRL_head x159LRLL_ok x159LRLR_ok
theorem x159LR_ok : x159.left.right.ok sub120Knots samples sector159.left 65536 65536 = true := axisJoin x159.left.right x159LR_head x159LRL_ok x159LRR_ok
theorem x159L_ok : x159.left.ok sub120Knots samples sector159.left 0 131072 = true := axisJoin x159.left x159L_head x159LL_ok x159LR_ok
theorem x159_ok : x159.ok sub120Knots samples sector159.left 0 262144 = true := axisJoin x159 x159_head x159L_ok x159R_ok
theorem y159LLLLLL_ok : y159.left.left.left.left.left.left.ok sub120Knots samples sector159.right 0 4096 = true := axisJoin y159.left.left.left.left.left.left y159LLLLLL_head y159LLLLLLL_ok y159LLLLLLR_ok
theorem y159LLLLL_ok : y159.left.left.left.left.left.ok sub120Knots samples sector159.right 0 8192 = true := axisJoin y159.left.left.left.left.left y159LLLLL_head y159LLLLLL_ok y159LLLLLR_ok
theorem y159LLLLRLR_ok : y159.left.left.left.left.right.left.right.ok sub120Knots samples sector159.right 10240 2048 = true := axisJoin y159.left.left.left.left.right.left.right y159LLLLRLR_head y159LLLLRLRL_ok y159LLLLRLRR_ok
theorem y159LLLLRL_ok : y159.left.left.left.left.right.left.ok sub120Knots samples sector159.right 8192 4096 = true := axisJoin y159.left.left.left.left.right.left y159LLLLRL_head y159LLLLRLL_ok y159LLLLRLR_ok
theorem y159LLLLR_ok : y159.left.left.left.left.right.ok sub120Knots samples sector159.right 8192 8192 = true := axisJoin y159.left.left.left.left.right y159LLLLR_head y159LLLLRL_ok y159LLLLRR_ok
theorem y159LLLL_ok : y159.left.left.left.left.ok sub120Knots samples sector159.right 0 16384 = true := axisJoin y159.left.left.left.left y159LLLL_head y159LLLLL_ok y159LLLLR_ok
theorem y159LLLRL_ok : y159.left.left.left.right.left.ok sub120Knots samples sector159.right 16384 8192 = true := axisJoin y159.left.left.left.right.left y159LLLRL_head y159LLLRLL_ok y159LLLRLR_ok
theorem y159LLLR_ok : y159.left.left.left.right.ok sub120Knots samples sector159.right 16384 16384 = true := axisJoin y159.left.left.left.right y159LLLR_head y159LLLRL_ok y159LLLRR_ok
theorem y159LLL_ok : y159.left.left.left.ok sub120Knots samples sector159.right 0 32768 = true := axisJoin y159.left.left.left y159LLL_head y159LLLL_ok y159LLLR_ok
theorem y159LLRLL_ok : y159.left.left.right.left.left.ok sub120Knots samples sector159.right 32768 8192 = true := axisJoin y159.left.left.right.left.left y159LLRLL_head y159LLRLLL_ok y159LLRLLR_ok
theorem y159LLRLR_ok : y159.left.left.right.left.right.ok sub120Knots samples sector159.right 40960 8192 = true := axisJoin y159.left.left.right.left.right y159LLRLR_head y159LLRLRL_ok y159LLRLRR_ok
theorem y159LLRL_ok : y159.left.left.right.left.ok sub120Knots samples sector159.right 32768 16384 = true := axisJoin y159.left.left.right.left y159LLRL_head y159LLRLL_ok y159LLRLR_ok
theorem y159LLRR_ok : y159.left.left.right.right.ok sub120Knots samples sector159.right 49152 16384 = true := axisJoin y159.left.left.right.right y159LLRR_head y159LLRRL_ok y159LLRRR_ok
theorem y159LLR_ok : y159.left.left.right.ok sub120Knots samples sector159.right 32768 32768 = true := axisJoin y159.left.left.right y159LLR_head y159LLRL_ok y159LLRR_ok
theorem y159LL_ok : y159.left.left.ok sub120Knots samples sector159.right 0 65536 = true := axisJoin y159.left.left y159LL_head y159LLL_ok y159LLR_ok
theorem y159L_ok : y159.left.ok sub120Knots samples sector159.right 0 131072 = true := axisJoin y159.left y159L_head y159LL_ok y159LR_ok
theorem y159_ok : y159.ok sub120Knots samples sector159.right 0 262144 = true := axisJoin y159 y159_head y159L_ok y159R_ok
theorem tiles159AAAACBB_ok : tiles159AAAACBB.ok sector159 12288 10240 2048 x159.left.left.left.left.right.right.left y159.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles159AAAACBBA_ok tiles159AAAACBBB_ok tiles159AAAACBBC_ok tiles159AAAACBBD_ok
theorem tiles159AAAACB_ok : tiles159AAAACB.ok sector159 12288 8192 4096 x159.left.left.left.left.right.right y159.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles159AAAACBA_ok tiles159AAAACBB_ok tiles159AAAACBC_ok tiles159AAAACBD_ok
theorem tiles159AAAAC_ok : tiles159AAAAC.ok sector159 8192 8192 8192 x159.left.left.left.left.right y159.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles159AAAACA_ok tiles159AAAACB_ok tiles159AAAACC_ok
theorem tiles159AAAA_ok : tiles159AAAA.ok sector159 0 0 16384 x159.left.left.left.left y159.left.left.left.left = true := diagJoin (by decide +kernel) tiles159AAAAA_ok tiles159AAAAB_ok tiles159AAAAC_ok
theorem tiles159AAAC_ok : tiles159AAAC.ok sector159 16384 16384 16384 x159.left.left.left.right y159.left.left.left.right = true := diagJoin (by decide +kernel) tiles159AAACA_ok tiles159AAACB_ok tiles159AAACC_ok
theorem tiles159AAA_ok : tiles159AAA.ok sector159 0 0 32768 x159.left.left.left y159.left.left.left = true := diagJoin (by decide +kernel) tiles159AAAA_ok tiles159AAAB_ok tiles159AAAC_ok
theorem tiles159AACA_ok : tiles159AACA.ok sector159 32768 32768 16384 x159.left.left.right.left y159.left.left.right.left = true := diagJoin (by decide +kernel) tiles159AACAA_ok tiles159AACAB_ok tiles159AACAC_ok
theorem tiles159AAC_ok : tiles159AAC.ok sector159 32768 32768 32768 x159.left.left.right y159.left.left.right = true := diagJoin (by decide +kernel) tiles159AACA_ok tiles159AACB_ok tiles159AACC_ok
theorem tiles159AA_ok : tiles159AA.ok sector159 0 0 65536 x159.left.left y159.left.left = true := diagJoin (by decide +kernel) tiles159AAA_ok tiles159AAB_ok tiles159AAC_ok
theorem tiles159ABBBB_ok : tiles159ABBBB.ok sector159 65536 57344 8192 x159.left.right.left.left.left y159.left.left.right.right.right = true := fullJoin (by decide +kernel) tiles159ABBBBA_ok tiles159ABBBBB_ok tiles159ABBBBC_ok tiles159ABBBBD_ok
theorem tiles159ABBB_ok : tiles159ABBB.ok sector159 65536 49152 16384 x159.left.right.left.left y159.left.left.right.right = true := fullJoin (by decide +kernel) tiles159ABBBA_ok tiles159ABBBB_ok tiles159ABBBC_ok tiles159ABBBD_ok
theorem tiles159ABB_ok : tiles159ABB.ok sector159 65536 32768 32768 x159.left.right.left y159.left.left.right = true := fullJoin (by decide +kernel) tiles159ABBA_ok tiles159ABBB_ok tiles159ABBC_ok tiles159ABBD_ok
theorem tiles159AB_ok : tiles159AB.ok sector159 65536 0 65536 x159.left.right y159.left.left = true := fullJoin (by decide +kernel) tiles159ABA_ok tiles159ABB_ok tiles159ABC_ok tiles159ABD_ok
theorem tiles159A_ok : tiles159A.ok sector159 0 0 131072 x159.left y159.left = true := diagJoin (by decide +kernel) tiles159AA_ok tiles159AB_ok tiles159AC_ok
theorem tiles159_ok : tiles159.ok sector159 0 0 262144 x159 y159 = true := diagJoin (by decide +kernel) tiles159A_ok tiles159B_ok tiles159C_ok
end PerdewSunFx.Sub120
