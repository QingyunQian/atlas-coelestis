import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk1
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk21
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk37
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk53
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk69
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk86
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk100
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk114
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk130
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk146

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x17_ok : x17.ok sub120Knots samples sector17.left 0 262144 = true := axisJoin x17 x17_head x17L_ok x17R_ok
theorem tiles17_ok : tiles17.ok sector17 0 0 262144 x17 y17 = true := diagJoin (by decide +kernel) tiles17A_ok tiles17B_ok tiles17C_ok
theorem x33LR_ok : x33.left.right.ok sub120Knots samples sector33.left 65536 65536 = true := axisJoin x33.left.right x33LR_head x33LRL_ok x33LRR_ok
theorem x33L_ok : x33.left.ok sub120Knots samples sector33.left 0 131072 = true := axisJoin x33.left x33L_head x33LL_ok x33LR_ok
theorem x33_ok : x33.ok sub120Knots samples sector33.left 0 262144 = true := axisJoin x33 x33_head x33L_ok x33R_ok
theorem tiles33A_ok : tiles33A.ok sector33 0 0 131072 x33.left y33.left = true := diagJoin (by decide +kernel) tiles33AA_ok tiles33AB_ok tiles33AC_ok
theorem tiles33_ok : tiles33.ok sector33 0 0 262144 x33 y33 = true := diagJoin (by decide +kernel) tiles33A_ok tiles33B_ok tiles33C_ok
theorem x49LRL_ok : x49.left.right.left.ok sub120Knots samples sector49.left 65536 32768 = true := axisJoin x49.left.right.left x49LRL_head x49LRLL_ok x49LRLR_ok
theorem x49LRR_ok : x49.left.right.right.ok sub120Knots samples sector49.left 98304 32768 = true := axisJoin x49.left.right.right x49LRR_head x49LRRL_ok x49LRRR_ok
theorem x49LR_ok : x49.left.right.ok sub120Knots samples sector49.left 65536 65536 = true := axisJoin x49.left.right x49LR_head x49LRL_ok x49LRR_ok
theorem x49L_ok : x49.left.ok sub120Knots samples sector49.left 0 131072 = true := axisJoin x49.left x49L_head x49LL_ok x49LR_ok
theorem x49_ok : x49.ok sub120Knots samples sector49.left 0 262144 = true := axisJoin x49 x49_head x49L_ok x49R_ok
theorem y49LLL_ok : y49.left.left.left.ok sub120Knots samples sector49.right 0 32768 = true := axisJoin y49.left.left.left y49LLL_head y49LLLL_ok y49LLLR_ok
theorem y49LL_ok : y49.left.left.ok sub120Knots samples sector49.right 0 65536 = true := axisJoin y49.left.left y49LL_head y49LLL_ok y49LLR_ok
theorem y49L_ok : y49.left.ok sub120Knots samples sector49.right 0 131072 = true := axisJoin y49.left y49L_head y49LL_ok y49LR_ok
theorem y49_ok : y49.ok sub120Knots samples sector49.right 0 262144 = true := axisJoin y49 y49_head y49L_ok y49R_ok
theorem tiles49AB_ok : tiles49AB.ok sector49 65536 0 65536 x49.left.right y49.left.left = true := fullJoin (by decide +kernel) tiles49ABA_ok tiles49ABB_ok tiles49ABC_ok tiles49ABD_ok
theorem tiles49A_ok : tiles49A.ok sector49 0 0 131072 x49.left y49.left = true := diagJoin (by decide +kernel) tiles49AA_ok tiles49AB_ok tiles49AC_ok
theorem tiles49_ok : tiles49.ok sector49 0 0 262144 x49 y49 = true := diagJoin (by decide +kernel) tiles49A_ok tiles49B_ok tiles49C_ok
theorem x65LLR_ok : x65.left.left.right.ok sub120Knots samples sector65.left 32768 32768 = true := axisJoin x65.left.left.right x65LLR_head x65LLRL_ok x65LLRR_ok
theorem x65LL_ok : x65.left.left.ok sub120Knots samples sector65.left 0 65536 = true := axisJoin x65.left.left x65LL_head x65LLL_ok x65LLR_ok
theorem x65LRL_ok : x65.left.right.left.ok sub120Knots samples sector65.left 65536 32768 = true := axisJoin x65.left.right.left x65LRL_head x65LRLL_ok x65LRLR_ok
theorem x65LRR_ok : x65.left.right.right.ok sub120Knots samples sector65.left 98304 32768 = true := axisJoin x65.left.right.right x65LRR_head x65LRRL_ok x65LRRR_ok
theorem x65LR_ok : x65.left.right.ok sub120Knots samples sector65.left 65536 65536 = true := axisJoin x65.left.right x65LR_head x65LRL_ok x65LRR_ok
theorem x65L_ok : x65.left.ok sub120Knots samples sector65.left 0 131072 = true := axisJoin x65.left x65L_head x65LL_ok x65LR_ok
theorem x65_ok : x65.ok sub120Knots samples sector65.left 0 262144 = true := axisJoin x65 x65_head x65L_ok x65R_ok
theorem y65LLL_ok : y65.left.left.left.ok sub120Knots samples sector65.right 0 32768 = true := axisJoin y65.left.left.left y65LLL_head y65LLLL_ok y65LLLR_ok
theorem y65LL_ok : y65.left.left.ok sub120Knots samples sector65.right 0 65536 = true := axisJoin y65.left.left y65LL_head y65LLL_ok y65LLR_ok
theorem y65L_ok : y65.left.ok sub120Knots samples sector65.right 0 131072 = true := axisJoin y65.left y65L_head y65LL_ok y65LR_ok
theorem y65_ok : y65.ok sub120Knots samples sector65.right 0 262144 = true := axisJoin y65 y65_head y65L_ok y65R_ok
theorem tiles65AA_ok : tiles65AA.ok sector65 0 0 65536 x65.left.left y65.left.left = true := diagJoin (by decide +kernel) tiles65AAA_ok tiles65AAB_ok tiles65AAC_ok
theorem tiles65AB_ok : tiles65AB.ok sector65 65536 0 65536 x65.left.right y65.left.left = true := fullJoin (by decide +kernel) tiles65ABA_ok tiles65ABB_ok tiles65ABC_ok tiles65ABD_ok
theorem tiles65A_ok : tiles65A.ok sector65 0 0 131072 x65.left y65.left = true := diagJoin (by decide +kernel) tiles65AA_ok tiles65AB_ok tiles65AC_ok
theorem tiles65_ok : tiles65.ok sector65 0 0 262144 x65 y65 = true := diagJoin (by decide +kernel) tiles65A_ok tiles65B_ok tiles65C_ok
theorem x81LLRL_ok : x81.left.left.right.left.ok sub120Knots samples sector81.left 32768 16384 = true := axisJoin x81.left.left.right.left x81LLRL_head x81LLRLL_ok x81LLRLR_ok
theorem x81LLR_ok : x81.left.left.right.ok sub120Knots samples sector81.left 32768 32768 = true := axisJoin x81.left.left.right x81LLR_head x81LLRL_ok x81LLRR_ok
theorem x81LL_ok : x81.left.left.ok sub120Knots samples sector81.left 0 65536 = true := axisJoin x81.left.left x81LL_head x81LLL_ok x81LLR_ok
theorem x81LRLR_ok : x81.left.right.left.right.ok sub120Knots samples sector81.left 81920 16384 = true := axisJoin x81.left.right.left.right x81LRLR_head x81LRLRL_ok x81LRLRR_ok
theorem x81LRL_ok : x81.left.right.left.ok sub120Knots samples sector81.left 65536 32768 = true := axisJoin x81.left.right.left x81LRL_head x81LRLL_ok x81LRLR_ok
theorem x81LRRL_ok : x81.left.right.right.left.ok sub120Knots samples sector81.left 98304 16384 = true := axisJoin x81.left.right.right.left x81LRRL_head x81LRRLL_ok x81LRRLR_ok
theorem x81LRR_ok : x81.left.right.right.ok sub120Knots samples sector81.left 98304 32768 = true := axisJoin x81.left.right.right x81LRR_head x81LRRL_ok x81LRRR_ok
theorem x81LR_ok : x81.left.right.ok sub120Knots samples sector81.left 65536 65536 = true := axisJoin x81.left.right x81LR_head x81LRL_ok x81LRR_ok
theorem x81L_ok : x81.left.ok sub120Knots samples sector81.left 0 131072 = true := axisJoin x81.left x81L_head x81LL_ok x81LR_ok
theorem x81_ok : x81.ok sub120Knots samples sector81.left 0 262144 = true := axisJoin x81 x81_head x81L_ok x81R_ok
theorem y81LLLL_ok : y81.left.left.left.left.ok sub120Knots samples sector81.right 0 16384 = true := axisJoin y81.left.left.left.left y81LLLL_head y81LLLLL_ok y81LLLLR_ok
theorem y81LLL_ok : y81.left.left.left.ok sub120Knots samples sector81.right 0 32768 = true := axisJoin y81.left.left.left y81LLL_head y81LLLL_ok y81LLLR_ok
theorem y81LL_ok : y81.left.left.ok sub120Knots samples sector81.right 0 65536 = true := axisJoin y81.left.left y81LL_head y81LLL_ok y81LLR_ok
theorem y81L_ok : y81.left.ok sub120Knots samples sector81.right 0 131072 = true := axisJoin y81.left y81L_head y81LL_ok y81LR_ok
theorem y81_ok : y81.ok sub120Knots samples sector81.right 0 262144 = true := axisJoin y81 y81_head y81L_ok y81R_ok
theorem tiles81AAB_ok : tiles81AAB.ok sector81 32768 0 32768 x81.left.left.right y81.left.left.left = true := fullJoin (by decide +kernel) tiles81AABA_ok tiles81AABB_ok tiles81AABC_ok tiles81AABD_ok
theorem tiles81AA_ok : tiles81AA.ok sector81 0 0 65536 x81.left.left y81.left.left = true := diagJoin (by decide +kernel) tiles81AAA_ok tiles81AAB_ok tiles81AAC_ok
theorem tiles81ABA_ok : tiles81ABA.ok sector81 65536 0 32768 x81.left.right.left y81.left.left.left = true := fullJoin (by decide +kernel) tiles81ABAA_ok tiles81ABAB_ok tiles81ABAC_ok tiles81ABAD_ok
theorem tiles81ABCB_ok : tiles81ABCB.ok sector81 98304 16384 16384 x81.left.right.right.left y81.left.left.left.right = true := fullJoin (by decide +kernel) tiles81ABCBA_ok tiles81ABCBB_ok tiles81ABCBC_ok tiles81ABCBD_ok
theorem tiles81ABC_ok : tiles81ABC.ok sector81 98304 0 32768 x81.left.right.right y81.left.left.left = true := fullJoin (by decide +kernel) tiles81ABCA_ok tiles81ABCB_ok tiles81ABCC_ok tiles81ABCD_ok
theorem tiles81AB_ok : tiles81AB.ok sector81 65536 0 65536 x81.left.right y81.left.left = true := fullJoin (by decide +kernel) tiles81ABA_ok tiles81ABB_ok tiles81ABC_ok tiles81ABD_ok
theorem tiles81A_ok : tiles81A.ok sector81 0 0 131072 x81.left y81.left = true := diagJoin (by decide +kernel) tiles81AA_ok tiles81AB_ok tiles81AC_ok
theorem tiles81_ok : tiles81.ok sector81 0 0 262144 x81 y81 = true := diagJoin (by decide +kernel) tiles81A_ok tiles81B_ok tiles81C_ok
theorem x97LLLRRL_ok : x97.left.left.left.right.right.left.ok sub120Knots samples sector97.left 24576 4096 = true := axisJoin x97.left.left.left.right.right.left x97LLLRRL_head x97LLLRRLL_ok x97LLLRRLR_ok
theorem x97LLLRR_ok : x97.left.left.left.right.right.ok sub120Knots samples sector97.left 24576 8192 = true := axisJoin x97.left.left.left.right.right x97LLLRR_head x97LLLRRL_ok x97LLLRRR_ok
theorem x97LLLR_ok : x97.left.left.left.right.ok sub120Knots samples sector97.left 16384 16384 = true := axisJoin x97.left.left.left.right x97LLLR_head x97LLLRL_ok x97LLLRR_ok
theorem x97LLL_ok : x97.left.left.left.ok sub120Knots samples sector97.left 0 32768 = true := axisJoin x97.left.left.left x97LLL_head x97LLLL_ok x97LLLR_ok
theorem x97LLRL_ok : x97.left.left.right.left.ok sub120Knots samples sector97.left 32768 16384 = true := axisJoin x97.left.left.right.left x97LLRL_head x97LLRLL_ok x97LLRLR_ok
theorem x97LLRR_ok : x97.left.left.right.right.ok sub120Knots samples sector97.left 49152 16384 = true := axisJoin x97.left.left.right.right x97LLRR_head x97LLRRL_ok x97LLRRR_ok
theorem x97LLR_ok : x97.left.left.right.ok sub120Knots samples sector97.left 32768 32768 = true := axisJoin x97.left.left.right x97LLR_head x97LLRL_ok x97LLRR_ok
theorem x97LL_ok : x97.left.left.ok sub120Knots samples sector97.left 0 65536 = true := axisJoin x97.left.left x97LL_head x97LLL_ok x97LLR_ok
theorem x97LRLL_ok : x97.left.right.left.left.ok sub120Knots samples sector97.left 65536 16384 = true := axisJoin x97.left.right.left.left x97LRLL_head x97LRLLL_ok x97LRLLR_ok
theorem x97LRLR_ok : x97.left.right.left.right.ok sub120Knots samples sector97.left 81920 16384 = true := axisJoin x97.left.right.left.right x97LRLR_head x97LRLRL_ok x97LRLRR_ok
theorem x97LRL_ok : x97.left.right.left.ok sub120Knots samples sector97.left 65536 32768 = true := axisJoin x97.left.right.left x97LRL_head x97LRLL_ok x97LRLR_ok
theorem x97LRRL_ok : x97.left.right.right.left.ok sub120Knots samples sector97.left 98304 16384 = true := axisJoin x97.left.right.right.left x97LRRL_head x97LRRLL_ok x97LRRLR_ok
theorem x97LRR_ok : x97.left.right.right.ok sub120Knots samples sector97.left 98304 32768 = true := axisJoin x97.left.right.right x97LRR_head x97LRRL_ok x97LRRR_ok
theorem x97LR_ok : x97.left.right.ok sub120Knots samples sector97.left 65536 65536 = true := axisJoin x97.left.right x97LR_head x97LRL_ok x97LRR_ok
theorem x97L_ok : x97.left.ok sub120Knots samples sector97.left 0 131072 = true := axisJoin x97.left x97L_head x97LL_ok x97LR_ok
theorem x97_ok : x97.ok sub120Knots samples sector97.left 0 262144 = true := axisJoin x97 x97_head x97L_ok x97R_ok
theorem y97LLLLR_ok : y97.left.left.left.left.right.ok sub120Knots samples sector97.right 8192 8192 = true := axisJoin y97.left.left.left.left.right y97LLLLR_head y97LLLLRL_ok y97LLLLRR_ok
theorem y97LLLL_ok : y97.left.left.left.left.ok sub120Knots samples sector97.right 0 16384 = true := axisJoin y97.left.left.left.left y97LLLL_head y97LLLLL_ok y97LLLLR_ok
theorem y97LLLR_ok : y97.left.left.left.right.ok sub120Knots samples sector97.right 16384 16384 = true := axisJoin y97.left.left.left.right y97LLLR_head y97LLLRL_ok y97LLLRR_ok
theorem y97LLL_ok : y97.left.left.left.ok sub120Knots samples sector97.right 0 32768 = true := axisJoin y97.left.left.left y97LLL_head y97LLLL_ok y97LLLR_ok
theorem y97LL_ok : y97.left.left.ok sub120Knots samples sector97.right 0 65536 = true := axisJoin y97.left.left y97LL_head y97LLL_ok y97LLR_ok
theorem y97L_ok : y97.left.ok sub120Knots samples sector97.right 0 131072 = true := axisJoin y97.left y97L_head y97LL_ok y97LR_ok
theorem y97_ok : y97.ok sub120Knots samples sector97.right 0 262144 = true := axisJoin y97 y97_head y97L_ok y97R_ok
theorem tiles97AAAB_ok : tiles97AAAB.ok sector97 16384 0 16384 x97.left.left.left.right y97.left.left.left.left = true := fullJoin (by decide +kernel) tiles97AAABA_ok tiles97AAABB_ok tiles97AAABC_ok tiles97AAABD_ok
theorem tiles97AAA_ok : tiles97AAA.ok sector97 0 0 32768 x97.left.left.left y97.left.left.left = true := diagJoin (by decide +kernel) tiles97AAAA_ok tiles97AAAB_ok tiles97AAAC_ok
theorem tiles97AAB_ok : tiles97AAB.ok sector97 32768 0 32768 x97.left.left.right y97.left.left.left = true := fullJoin (by decide +kernel) tiles97AABA_ok tiles97AABB_ok tiles97AABC_ok tiles97AABD_ok
theorem tiles97AA_ok : tiles97AA.ok sector97 0 0 65536 x97.left.left y97.left.left = true := diagJoin (by decide +kernel) tiles97AAA_ok tiles97AAB_ok tiles97AAC_ok
theorem tiles97ABAB_ok : tiles97ABAB.ok sector97 65536 16384 16384 x97.left.right.left.left y97.left.left.left.right = true := fullJoin (by decide +kernel) tiles97ABABA_ok tiles97ABABB_ok tiles97ABABC_ok tiles97ABABD_ok
theorem tiles97ABA_ok : tiles97ABA.ok sector97 65536 0 32768 x97.left.right.left y97.left.left.left = true := fullJoin (by decide +kernel) tiles97ABAA_ok tiles97ABAB_ok tiles97ABAC_ok tiles97ABAD_ok
theorem tiles97ABD_ok : tiles97ABD.ok sector97 98304 32768 32768 x97.left.right.right y97.left.left.right = true := fullJoin (by decide +kernel) tiles97ABDA_ok tiles97ABDB_ok tiles97ABDC_ok tiles97ABDD_ok
theorem tiles97AB_ok : tiles97AB.ok sector97 65536 0 65536 x97.left.right y97.left.left = true := fullJoin (by decide +kernel) tiles97ABA_ok tiles97ABB_ok tiles97ABC_ok tiles97ABD_ok
theorem tiles97A_ok : tiles97A.ok sector97 0 0 131072 x97.left y97.left = true := diagJoin (by decide +kernel) tiles97AA_ok tiles97AB_ok tiles97AC_ok
theorem tiles97_ok : tiles97.ok sector97 0 0 262144 x97 y97 = true := diagJoin (by decide +kernel) tiles97A_ok tiles97B_ok tiles97C_ok
theorem x113LLLRLR_ok : x113.left.left.left.right.left.right.ok sub120Knots samples sector113.left 20480 4096 = true := axisJoin x113.left.left.left.right.left.right x113LLLRLR_head x113LLLRLRL_ok x113LLLRLRR_ok
theorem x113LLLRL_ok : x113.left.left.left.right.left.ok sub120Knots samples sector113.left 16384 8192 = true := axisJoin x113.left.left.left.right.left x113LLLRL_head x113LLLRLL_ok x113LLLRLR_ok
theorem x113LLLR_ok : x113.left.left.left.right.ok sub120Knots samples sector113.left 16384 16384 = true := axisJoin x113.left.left.left.right x113LLLR_head x113LLLRL_ok x113LLLRR_ok
theorem x113LLL_ok : x113.left.left.left.ok sub120Knots samples sector113.left 0 32768 = true := axisJoin x113.left.left.left x113LLL_head x113LLLL_ok x113LLLR_ok
theorem x113LLRL_ok : x113.left.left.right.left.ok sub120Knots samples sector113.left 32768 16384 = true := axisJoin x113.left.left.right.left x113LLRL_head x113LLRLL_ok x113LLRLR_ok
theorem x113LLRR_ok : x113.left.left.right.right.ok sub120Knots samples sector113.left 49152 16384 = true := axisJoin x113.left.left.right.right x113LLRR_head x113LLRRL_ok x113LLRRR_ok
theorem x113LLR_ok : x113.left.left.right.ok sub120Knots samples sector113.left 32768 32768 = true := axisJoin x113.left.left.right x113LLR_head x113LLRL_ok x113LLRR_ok
theorem x113LL_ok : x113.left.left.ok sub120Knots samples sector113.left 0 65536 = true := axisJoin x113.left.left x113LL_head x113LLL_ok x113LLR_ok
theorem x113LRLL_ok : x113.left.right.left.left.ok sub120Knots samples sector113.left 65536 16384 = true := axisJoin x113.left.right.left.left x113LRLL_head x113LRLLL_ok x113LRLLR_ok
theorem x113LRLR_ok : x113.left.right.left.right.ok sub120Knots samples sector113.left 81920 16384 = true := axisJoin x113.left.right.left.right x113LRLR_head x113LRLRL_ok x113LRLRR_ok
theorem x113LRL_ok : x113.left.right.left.ok sub120Knots samples sector113.left 65536 32768 = true := axisJoin x113.left.right.left x113LRL_head x113LRLL_ok x113LRLR_ok
theorem x113LR_ok : x113.left.right.ok sub120Knots samples sector113.left 65536 65536 = true := axisJoin x113.left.right x113LR_head x113LRL_ok x113LRR_ok
theorem x113L_ok : x113.left.ok sub120Knots samples sector113.left 0 131072 = true := axisJoin x113.left x113L_head x113LL_ok x113LR_ok
theorem x113_ok : x113.ok sub120Knots samples sector113.left 0 262144 = true := axisJoin x113 x113_head x113L_ok x113R_ok
theorem y113LLLLRL_ok : y113.left.left.left.left.right.left.ok sub120Knots samples sector113.right 8192 4096 = true := axisJoin y113.left.left.left.left.right.left y113LLLLRL_head y113LLLLRLL_ok y113LLLLRLR_ok
theorem y113LLLLR_ok : y113.left.left.left.left.right.ok sub120Knots samples sector113.right 8192 8192 = true := axisJoin y113.left.left.left.left.right y113LLLLR_head y113LLLLRL_ok y113LLLLRR_ok
theorem y113LLLL_ok : y113.left.left.left.left.ok sub120Knots samples sector113.right 0 16384 = true := axisJoin y113.left.left.left.left y113LLLL_head y113LLLLL_ok y113LLLLR_ok
theorem y113LLLR_ok : y113.left.left.left.right.ok sub120Knots samples sector113.right 16384 16384 = true := axisJoin y113.left.left.left.right y113LLLR_head y113LLLRL_ok y113LLLRR_ok
theorem y113LLL_ok : y113.left.left.left.ok sub120Knots samples sector113.right 0 32768 = true := axisJoin y113.left.left.left y113LLL_head y113LLLL_ok y113LLLR_ok
theorem y113LLRL_ok : y113.left.left.right.left.ok sub120Knots samples sector113.right 32768 16384 = true := axisJoin y113.left.left.right.left y113LLRL_head y113LLRLL_ok y113LLRLR_ok
theorem y113LLR_ok : y113.left.left.right.ok sub120Knots samples sector113.right 32768 32768 = true := axisJoin y113.left.left.right y113LLR_head y113LLRL_ok y113LLRR_ok
theorem y113LL_ok : y113.left.left.ok sub120Knots samples sector113.right 0 65536 = true := axisJoin y113.left.left y113LL_head y113LLL_ok y113LLR_ok
theorem y113L_ok : y113.left.ok sub120Knots samples sector113.right 0 131072 = true := axisJoin y113.left y113L_head y113LL_ok y113LR_ok
theorem y113_ok : y113.ok sub120Knots samples sector113.right 0 262144 = true := axisJoin y113 y113_head y113L_ok y113R_ok
theorem tiles113AAABB_ok : tiles113AAABB.ok sector113 16384 8192 8192 x113.left.left.left.right.left y113.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles113AAABBA_ok tiles113AAABBB_ok tiles113AAABBC_ok tiles113AAABBD_ok
theorem tiles113AAAB_ok : tiles113AAAB.ok sector113 16384 0 16384 x113.left.left.left.right y113.left.left.left.left = true := fullJoin (by decide +kernel) tiles113AAABA_ok tiles113AAABB_ok tiles113AAABC_ok tiles113AAABD_ok
theorem tiles113AAA_ok : tiles113AAA.ok sector113 0 0 32768 x113.left.left.left y113.left.left.left = true := diagJoin (by decide +kernel) tiles113AAAA_ok tiles113AAAB_ok tiles113AAAC_ok
theorem tiles113AABB_ok : tiles113AABB.ok sector113 32768 16384 16384 x113.left.left.right.left y113.left.left.left.right = true := fullJoin (by decide +kernel) tiles113AABBA_ok tiles113AABBB_ok tiles113AABBC_ok tiles113AABBD_ok
theorem tiles113AABD_ok : tiles113AABD.ok sector113 49152 16384 16384 x113.left.left.right.right y113.left.left.left.right = true := fullJoin (by decide +kernel) tiles113AABDA_ok tiles113AABDB_ok tiles113AABDC_ok tiles113AABDD_ok
theorem tiles113AAB_ok : tiles113AAB.ok sector113 32768 0 32768 x113.left.left.right y113.left.left.left = true := fullJoin (by decide +kernel) tiles113AABA_ok tiles113AABB_ok tiles113AABC_ok tiles113AABD_ok
theorem tiles113AA_ok : tiles113AA.ok sector113 0 0 65536 x113.left.left y113.left.left = true := diagJoin (by decide +kernel) tiles113AAA_ok tiles113AAB_ok tiles113AAC_ok
theorem tiles113ABBA_ok : tiles113ABBA.ok sector113 65536 32768 16384 x113.left.right.left.left y113.left.left.right.left = true := fullJoin (by decide +kernel) tiles113ABBAA_ok tiles113ABBAB_ok tiles113ABBAC_ok tiles113ABBAD_ok
theorem tiles113ABBC_ok : tiles113ABBC.ok sector113 81920 32768 16384 x113.left.right.left.right y113.left.left.right.left = true := fullJoin (by decide +kernel) tiles113ABBCA_ok tiles113ABBCB_ok tiles113ABBCC_ok tiles113ABBCD_ok
theorem tiles113ABB_ok : tiles113ABB.ok sector113 65536 32768 32768 x113.left.right.left y113.left.left.right = true := fullJoin (by decide +kernel) tiles113ABBA_ok tiles113ABBB_ok tiles113ABBC_ok tiles113ABBD_ok
theorem tiles113AB_ok : tiles113AB.ok sector113 65536 0 65536 x113.left.right y113.left.left = true := fullJoin (by decide +kernel) tiles113ABA_ok tiles113ABB_ok tiles113ABC_ok tiles113ABD_ok
theorem tiles113A_ok : tiles113A.ok sector113 0 0 131072 x113.left y113.left = true := diagJoin (by decide +kernel) tiles113AA_ok tiles113AB_ok tiles113AC_ok
theorem tiles113_ok : tiles113.ok sector113 0 0 262144 x113 y113 = true := diagJoin (by decide +kernel) tiles113A_ok tiles113B_ok tiles113C_ok
theorem x129LLLRLL_ok : x129.left.left.left.right.left.left.ok sub120Knots samples sector129.left 16384 4096 = true := axisJoin x129.left.left.left.right.left.left x129LLLRLL_head x129LLLRLLL_ok x129LLLRLLR_ok
theorem x129LLLRL_ok : x129.left.left.left.right.left.ok sub120Knots samples sector129.left 16384 8192 = true := axisJoin x129.left.left.left.right.left x129LLLRL_head x129LLLRLL_ok x129LLLRLR_ok
theorem x129LLLR_ok : x129.left.left.left.right.ok sub120Knots samples sector129.left 16384 16384 = true := axisJoin x129.left.left.left.right x129LLLR_head x129LLLRL_ok x129LLLRR_ok
theorem x129LLL_ok : x129.left.left.left.ok sub120Knots samples sector129.left 0 32768 = true := axisJoin x129.left.left.left x129LLL_head x129LLLL_ok x129LLLR_ok
theorem x129LLRL_ok : x129.left.left.right.left.ok sub120Knots samples sector129.left 32768 16384 = true := axisJoin x129.left.left.right.left x129LLRL_head x129LLRLL_ok x129LLRLR_ok
theorem x129LLRR_ok : x129.left.left.right.right.ok sub120Knots samples sector129.left 49152 16384 = true := axisJoin x129.left.left.right.right x129LLRR_head x129LLRRL_ok x129LLRRR_ok
theorem x129LLR_ok : x129.left.left.right.ok sub120Knots samples sector129.left 32768 32768 = true := axisJoin x129.left.left.right x129LLR_head x129LLRL_ok x129LLRR_ok
theorem x129LL_ok : x129.left.left.ok sub120Knots samples sector129.left 0 65536 = true := axisJoin x129.left.left x129LL_head x129LLL_ok x129LLR_ok
theorem x129LRLL_ok : x129.left.right.left.left.ok sub120Knots samples sector129.left 65536 16384 = true := axisJoin x129.left.right.left.left x129LRLL_head x129LRLLL_ok x129LRLLR_ok
theorem x129LRL_ok : x129.left.right.left.ok sub120Knots samples sector129.left 65536 32768 = true := axisJoin x129.left.right.left x129LRL_head x129LRLL_ok x129LRLR_ok
theorem x129LR_ok : x129.left.right.ok sub120Knots samples sector129.left 65536 65536 = true := axisJoin x129.left.right x129LR_head x129LRL_ok x129LRR_ok
theorem x129L_ok : x129.left.ok sub120Knots samples sector129.left 0 131072 = true := axisJoin x129.left x129L_head x129LL_ok x129LR_ok
theorem x129_ok : x129.ok sub120Knots samples sector129.left 0 262144 = true := axisJoin x129 x129_head x129L_ok x129R_ok
theorem y129LLLLRL_ok : y129.left.left.left.left.right.left.ok sub120Knots samples sector129.right 8192 4096 = true := axisJoin y129.left.left.left.left.right.left y129LLLLRL_head y129LLLLRLL_ok y129LLLLRLR_ok
theorem y129LLLLR_ok : y129.left.left.left.left.right.ok sub120Knots samples sector129.right 8192 8192 = true := axisJoin y129.left.left.left.left.right y129LLLLR_head y129LLLLRL_ok y129LLLLRR_ok
theorem y129LLLL_ok : y129.left.left.left.left.ok sub120Knots samples sector129.right 0 16384 = true := axisJoin y129.left.left.left.left y129LLLL_head y129LLLLL_ok y129LLLLR_ok
theorem y129LLLR_ok : y129.left.left.left.right.ok sub120Knots samples sector129.right 16384 16384 = true := axisJoin y129.left.left.left.right y129LLLR_head y129LLLRL_ok y129LLLRR_ok
theorem y129LLL_ok : y129.left.left.left.ok sub120Knots samples sector129.right 0 32768 = true := axisJoin y129.left.left.left y129LLL_head y129LLLL_ok y129LLLR_ok
theorem y129LLRL_ok : y129.left.left.right.left.ok sub120Knots samples sector129.right 32768 16384 = true := axisJoin y129.left.left.right.left y129LLRL_head y129LLRLL_ok y129LLRLR_ok
theorem y129LLR_ok : y129.left.left.right.ok sub120Knots samples sector129.right 32768 32768 = true := axisJoin y129.left.left.right y129LLR_head y129LLRL_ok y129LLRR_ok
theorem y129LL_ok : y129.left.left.ok sub120Knots samples sector129.right 0 65536 = true := axisJoin y129.left.left y129LL_head y129LLL_ok y129LLR_ok
theorem y129L_ok : y129.left.ok sub120Knots samples sector129.right 0 131072 = true := axisJoin y129.left y129L_head y129LL_ok y129LR_ok
theorem y129_ok : y129.ok sub120Knots samples sector129.right 0 262144 = true := axisJoin y129 y129_head y129L_ok y129R_ok
theorem tiles129AAABB_ok : tiles129AAABB.ok sector129 16384 8192 8192 x129.left.left.left.right.left y129.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles129AAABBA_ok tiles129AAABBB_ok tiles129AAABBC_ok tiles129AAABBD_ok
theorem tiles129AAAB_ok : tiles129AAAB.ok sector129 16384 0 16384 x129.left.left.left.right y129.left.left.left.left = true := fullJoin (by decide +kernel) tiles129AAABA_ok tiles129AAABB_ok tiles129AAABC_ok tiles129AAABD_ok
theorem tiles129AAA_ok : tiles129AAA.ok sector129 0 0 32768 x129.left.left.left y129.left.left.left = true := diagJoin (by decide +kernel) tiles129AAAA_ok tiles129AAAB_ok tiles129AAAC_ok
theorem tiles129AABB_ok : tiles129AABB.ok sector129 32768 16384 16384 x129.left.left.right.left y129.left.left.left.right = true := fullJoin (by decide +kernel) tiles129AABBA_ok tiles129AABBB_ok tiles129AABBC_ok tiles129AABBD_ok
theorem tiles129AAB_ok : tiles129AAB.ok sector129 32768 0 32768 x129.left.left.right y129.left.left.left = true := fullJoin (by decide +kernel) tiles129AABA_ok tiles129AABB_ok tiles129AABC_ok tiles129AABD_ok
theorem tiles129AA_ok : tiles129AA.ok sector129 0 0 65536 x129.left.left y129.left.left = true := diagJoin (by decide +kernel) tiles129AAA_ok tiles129AAB_ok tiles129AAC_ok
theorem tiles129ABBA_ok : tiles129ABBA.ok sector129 65536 32768 16384 x129.left.right.left.left y129.left.left.right.left = true := fullJoin (by decide +kernel) tiles129ABBAA_ok tiles129ABBAB_ok tiles129ABBAC_ok tiles129ABBAD_ok
theorem tiles129ABB_ok : tiles129ABB.ok sector129 65536 32768 32768 x129.left.right.left y129.left.left.right = true := fullJoin (by decide +kernel) tiles129ABBA_ok tiles129ABBB_ok tiles129ABBC_ok tiles129ABBD_ok
theorem tiles129AB_ok : tiles129AB.ok sector129 65536 0 65536 x129.left.right y129.left.left = true := fullJoin (by decide +kernel) tiles129ABA_ok tiles129ABB_ok tiles129ABC_ok tiles129ABD_ok
theorem tiles129A_ok : tiles129A.ok sector129 0 0 131072 x129.left y129.left = true := diagJoin (by decide +kernel) tiles129AA_ok tiles129AB_ok tiles129AC_ok
theorem tiles129_ok : tiles129.ok sector129 0 0 262144 x129 y129 = true := diagJoin (by decide +kernel) tiles129A_ok tiles129B_ok tiles129C_ok
theorem x145LLLLRRR_ok : x145.left.left.left.left.right.right.right.ok sub120Knots samples sector145.left 14336 2048 = true := axisJoin x145.left.left.left.left.right.right.right x145LLLLRRR_head x145LLLLRRRL_ok x145LLLLRRRR_ok
theorem x145LLLLRR_ok : x145.left.left.left.left.right.right.ok sub120Knots samples sector145.left 12288 4096 = true := axisJoin x145.left.left.left.left.right.right x145LLLLRR_head x145LLLLRRL_ok x145LLLLRRR_ok
theorem x145LLLLR_ok : x145.left.left.left.left.right.ok sub120Knots samples sector145.left 8192 8192 = true := axisJoin x145.left.left.left.left.right x145LLLLR_head x145LLLLRL_ok x145LLLLRR_ok
theorem x145LLLL_ok : x145.left.left.left.left.ok sub120Knots samples sector145.left 0 16384 = true := axisJoin x145.left.left.left.left x145LLLL_head x145LLLLL_ok x145LLLLR_ok
theorem x145LLLRR_ok : x145.left.left.left.right.right.ok sub120Knots samples sector145.left 24576 8192 = true := axisJoin x145.left.left.left.right.right x145LLLRR_head x145LLLRRL_ok x145LLLRRR_ok
theorem x145LLLR_ok : x145.left.left.left.right.ok sub120Knots samples sector145.left 16384 16384 = true := axisJoin x145.left.left.left.right x145LLLR_head x145LLLRL_ok x145LLLRR_ok
theorem x145LLL_ok : x145.left.left.left.ok sub120Knots samples sector145.left 0 32768 = true := axisJoin x145.left.left.left x145LLL_head x145LLLL_ok x145LLLR_ok
theorem x145LLRL_ok : x145.left.left.right.left.ok sub120Knots samples sector145.left 32768 16384 = true := axisJoin x145.left.left.right.left x145LLRL_head x145LLRLL_ok x145LLRLR_ok
theorem x145LLRRL_ok : x145.left.left.right.right.left.ok sub120Knots samples sector145.left 49152 8192 = true := axisJoin x145.left.left.right.right.left x145LLRRL_head x145LLRRLL_ok x145LLRRLR_ok
theorem x145LLRR_ok : x145.left.left.right.right.ok sub120Knots samples sector145.left 49152 16384 = true := axisJoin x145.left.left.right.right x145LLRR_head x145LLRRL_ok x145LLRRR_ok
theorem x145LLR_ok : x145.left.left.right.ok sub120Knots samples sector145.left 32768 32768 = true := axisJoin x145.left.left.right x145LLR_head x145LLRL_ok x145LLRR_ok
theorem x145LL_ok : x145.left.left.ok sub120Knots samples sector145.left 0 65536 = true := axisJoin x145.left.left x145LL_head x145LLL_ok x145LLR_ok
theorem x145LRLL_ok : x145.left.right.left.left.ok sub120Knots samples sector145.left 65536 16384 = true := axisJoin x145.left.right.left.left x145LRLL_head x145LRLLL_ok x145LRLLR_ok
theorem x145LRL_ok : x145.left.right.left.ok sub120Knots samples sector145.left 65536 32768 = true := axisJoin x145.left.right.left x145LRL_head x145LRLL_ok x145LRLR_ok
theorem x145LR_ok : x145.left.right.ok sub120Knots samples sector145.left 65536 65536 = true := axisJoin x145.left.right x145LR_head x145LRL_ok x145LRR_ok
theorem x145L_ok : x145.left.ok sub120Knots samples sector145.left 0 131072 = true := axisJoin x145.left x145L_head x145LL_ok x145LR_ok
theorem x145_ok : x145.ok sub120Knots samples sector145.left 0 262144 = true := axisJoin x145 x145_head x145L_ok x145R_ok
theorem y145LLLLRLR_ok : y145.left.left.left.left.right.left.right.ok sub120Knots samples sector145.right 10240 2048 = true := axisJoin y145.left.left.left.left.right.left.right y145LLLLRLR_head y145LLLLRLRL_ok y145LLLLRLRR_ok
theorem y145LLLLRL_ok : y145.left.left.left.left.right.left.ok sub120Knots samples sector145.right 8192 4096 = true := axisJoin y145.left.left.left.left.right.left y145LLLLRL_head y145LLLLRLL_ok y145LLLLRLR_ok
theorem y145LLLLR_ok : y145.left.left.left.left.right.ok sub120Knots samples sector145.right 8192 8192 = true := axisJoin y145.left.left.left.left.right y145LLLLR_head y145LLLLRL_ok y145LLLLRR_ok
theorem y145LLLL_ok : y145.left.left.left.left.ok sub120Knots samples sector145.right 0 16384 = true := axisJoin y145.left.left.left.left y145LLLL_head y145LLLLL_ok y145LLLLR_ok
theorem y145LLLRL_ok : y145.left.left.left.right.left.ok sub120Knots samples sector145.right 16384 8192 = true := axisJoin y145.left.left.left.right.left y145LLLRL_head y145LLLRLL_ok y145LLLRLR_ok
theorem y145LLLR_ok : y145.left.left.left.right.ok sub120Knots samples sector145.right 16384 16384 = true := axisJoin y145.left.left.left.right y145LLLR_head y145LLLRL_ok y145LLLRR_ok
theorem y145LLL_ok : y145.left.left.left.ok sub120Knots samples sector145.right 0 32768 = true := axisJoin y145.left.left.left y145LLL_head y145LLLL_ok y145LLLR_ok
theorem y145LLRLL_ok : y145.left.left.right.left.left.ok sub120Knots samples sector145.right 32768 8192 = true := axisJoin y145.left.left.right.left.left y145LLRLL_head y145LLRLLL_ok y145LLRLLR_ok
theorem y145LLRL_ok : y145.left.left.right.left.ok sub120Knots samples sector145.right 32768 16384 = true := axisJoin y145.left.left.right.left y145LLRL_head y145LLRLL_ok y145LLRLR_ok
theorem y145LLRR_ok : y145.left.left.right.right.ok sub120Knots samples sector145.right 49152 16384 = true := axisJoin y145.left.left.right.right y145LLRR_head y145LLRRL_ok y145LLRRR_ok
theorem y145LLR_ok : y145.left.left.right.ok sub120Knots samples sector145.right 32768 32768 = true := axisJoin y145.left.left.right y145LLR_head y145LLRL_ok y145LLRR_ok
theorem y145LL_ok : y145.left.left.ok sub120Knots samples sector145.right 0 65536 = true := axisJoin y145.left.left y145LL_head y145LLL_ok y145LLR_ok
theorem y145L_ok : y145.left.ok sub120Knots samples sector145.right 0 131072 = true := axisJoin y145.left y145L_head y145LL_ok y145LR_ok
theorem y145_ok : y145.ok sub120Knots samples sector145.right 0 262144 = true := axisJoin y145 y145_head y145L_ok y145R_ok
theorem tiles145AAAACB_ok : tiles145AAAACB.ok sector145 12288 8192 4096 x145.left.left.left.left.right.right y145.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles145AAAACBA_ok tiles145AAAACBB_ok tiles145AAAACBC_ok tiles145AAAACBD_ok
theorem tiles145AAAAC_ok : tiles145AAAAC.ok sector145 8192 8192 8192 x145.left.left.left.left.right y145.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles145AAAACA_ok tiles145AAAACB_ok tiles145AAAACC_ok
theorem tiles145AAAA_ok : tiles145AAAA.ok sector145 0 0 16384 x145.left.left.left.left y145.left.left.left.left = true := diagJoin (by decide +kernel) tiles145AAAAA_ok tiles145AAAAB_ok tiles145AAAAC_ok
theorem tiles145AAAC_ok : tiles145AAAC.ok sector145 16384 16384 16384 x145.left.left.left.right y145.left.left.left.right = true := diagJoin (by decide +kernel) tiles145AAACA_ok tiles145AAACB_ok tiles145AAACC_ok
theorem tiles145AAA_ok : tiles145AAA.ok sector145 0 0 32768 x145.left.left.left y145.left.left.left = true := diagJoin (by decide +kernel) tiles145AAAA_ok tiles145AAAB_ok tiles145AAAC_ok
theorem tiles145AABB_ok : tiles145AABB.ok sector145 32768 16384 16384 x145.left.left.right.left y145.left.left.left.right = true := fullJoin (by decide +kernel) tiles145AABBA_ok tiles145AABBB_ok tiles145AABBC_ok tiles145AABBD_ok
theorem tiles145AAB_ok : tiles145AAB.ok sector145 32768 0 32768 x145.left.left.right y145.left.left.left = true := fullJoin (by decide +kernel) tiles145AABA_ok tiles145AABB_ok tiles145AABC_ok tiles145AABD_ok
theorem tiles145AACB_ok : tiles145AACB.ok sector145 49152 32768 16384 x145.left.left.right.right y145.left.left.right.left = true := fullJoin (by decide +kernel) tiles145AACBA_ok tiles145AACBB_ok tiles145AACBC_ok tiles145AACBD_ok
theorem tiles145AAC_ok : tiles145AAC.ok sector145 32768 32768 32768 x145.left.left.right y145.left.left.right = true := diagJoin (by decide +kernel) tiles145AACA_ok tiles145AACB_ok tiles145AACC_ok
theorem tiles145AA_ok : tiles145AA.ok sector145 0 0 65536 x145.left.left y145.left.left = true := diagJoin (by decide +kernel) tiles145AAA_ok tiles145AAB_ok tiles145AAC_ok
theorem tiles145ABBB_ok : tiles145ABBB.ok sector145 65536 49152 16384 x145.left.right.left.left y145.left.left.right.right = true := fullJoin (by decide +kernel) tiles145ABBBA_ok tiles145ABBBB_ok tiles145ABBBC_ok tiles145ABBBD_ok
theorem tiles145ABB_ok : tiles145ABB.ok sector145 65536 32768 32768 x145.left.right.left y145.left.left.right = true := fullJoin (by decide +kernel) tiles145ABBA_ok tiles145ABBB_ok tiles145ABBC_ok tiles145ABBD_ok
theorem tiles145AB_ok : tiles145AB.ok sector145 65536 0 65536 x145.left.right y145.left.left = true := fullJoin (by decide +kernel) tiles145ABA_ok tiles145ABB_ok tiles145ABC_ok tiles145ABD_ok
theorem tiles145A_ok : tiles145A.ok sector145 0 0 131072 x145.left y145.left = true := diagJoin (by decide +kernel) tiles145AA_ok tiles145AB_ok tiles145AC_ok
theorem tiles145_ok : tiles145.ok sector145 0 0 262144 x145 y145 = true := diagJoin (by decide +kernel) tiles145A_ok tiles145B_ok tiles145C_ok
theorem x161LLLLLLL_ok : x161.left.left.left.left.left.left.left.ok sub120Knots samples sector161.left 0 2048 = true := axisJoin x161.left.left.left.left.left.left.left x161LLLLLLL_head x161LLLLLLLL_ok x161LLLLLLLR_ok
theorem x161LLLLLL_ok : x161.left.left.left.left.left.left.ok sub120Knots samples sector161.left 0 4096 = true := axisJoin x161.left.left.left.left.left.left x161LLLLLL_head x161LLLLLLL_ok x161LLLLLLR_ok
theorem x161LLLLL_ok : x161.left.left.left.left.left.ok sub120Knots samples sector161.left 0 8192 = true := axisJoin x161.left.left.left.left.left x161LLLLL_head x161LLLLLL_ok x161LLLLLR_ok
theorem x161LLLLRLR_ok : x161.left.left.left.left.right.left.right.ok sub120Knots samples sector161.left 10240 2048 = true := axisJoin x161.left.left.left.left.right.left.right x161LLLLRLR_head x161LLLLRLRL_ok x161LLLLRLRR_ok
theorem x161LLLLRL_ok : x161.left.left.left.left.right.left.ok sub120Knots samples sector161.left 8192 4096 = true := axisJoin x161.left.left.left.left.right.left x161LLLLRL_head x161LLLLRLL_ok x161LLLLRLR_ok
theorem x161LLLLRRL_ok : x161.left.left.left.left.right.right.left.ok sub120Knots samples sector161.left 12288 2048 = true := axisJoin x161.left.left.left.left.right.right.left x161LLLLRRL_head x161LLLLRRLL_ok x161LLLLRRLR_ok
theorem x161LLLLRR_ok : x161.left.left.left.left.right.right.ok sub120Knots samples sector161.left 12288 4096 = true := axisJoin x161.left.left.left.left.right.right x161LLLLRR_head x161LLLLRRL_ok x161LLLLRRR_ok
theorem x161LLLLR_ok : x161.left.left.left.left.right.ok sub120Knots samples sector161.left 8192 8192 = true := axisJoin x161.left.left.left.left.right x161LLLLR_head x161LLLLRL_ok x161LLLLRR_ok
theorem x161LLLL_ok : x161.left.left.left.left.ok sub120Knots samples sector161.left 0 16384 = true := axisJoin x161.left.left.left.left x161LLLL_head x161LLLLL_ok x161LLLLR_ok
theorem x161LLLRL_ok : x161.left.left.left.right.left.ok sub120Knots samples sector161.left 16384 8192 = true := axisJoin x161.left.left.left.right.left x161LLLRL_head x161LLLRLL_ok x161LLLRLR_ok
theorem x161LLLR_ok : x161.left.left.left.right.ok sub120Knots samples sector161.left 16384 16384 = true := axisJoin x161.left.left.left.right x161LLLR_head x161LLLRL_ok x161LLLRR_ok
theorem x161LLL_ok : x161.left.left.left.ok sub120Knots samples sector161.left 0 32768 = true := axisJoin x161.left.left.left x161LLL_head x161LLLL_ok x161LLLR_ok
theorem x161LLRLL_ok : x161.left.left.right.left.left.ok sub120Knots samples sector161.left 32768 8192 = true := axisJoin x161.left.left.right.left.left x161LLRLL_head x161LLRLLL_ok x161LLRLLR_ok
theorem x161LLRL_ok : x161.left.left.right.left.ok sub120Knots samples sector161.left 32768 16384 = true := axisJoin x161.left.left.right.left x161LLRL_head x161LLRLL_ok x161LLRLR_ok
theorem x161LLRRL_ok : x161.left.left.right.right.left.ok sub120Knots samples sector161.left 49152 8192 = true := axisJoin x161.left.left.right.right.left x161LLRRL_head x161LLRRLL_ok x161LLRRLR_ok
theorem x161LLRR_ok : x161.left.left.right.right.ok sub120Knots samples sector161.left 49152 16384 = true := axisJoin x161.left.left.right.right x161LLRR_head x161LLRRL_ok x161LLRRR_ok
theorem x161LLR_ok : x161.left.left.right.ok sub120Knots samples sector161.left 32768 32768 = true := axisJoin x161.left.left.right x161LLR_head x161LLRL_ok x161LLRR_ok
theorem x161LL_ok : x161.left.left.ok sub120Knots samples sector161.left 0 65536 = true := axisJoin x161.left.left x161LL_head x161LLL_ok x161LLR_ok
theorem x161LRL_ok : x161.left.right.left.ok sub120Knots samples sector161.left 65536 32768 = true := axisJoin x161.left.right.left x161LRL_head x161LRLL_ok x161LRLR_ok
theorem x161LR_ok : x161.left.right.ok sub120Knots samples sector161.left 65536 65536 = true := axisJoin x161.left.right x161LR_head x161LRL_ok x161LRR_ok
theorem x161L_ok : x161.left.ok sub120Knots samples sector161.left 0 131072 = true := axisJoin x161.left x161L_head x161LL_ok x161LR_ok
theorem x161_ok : x161.ok sub120Knots samples sector161.left 0 262144 = true := axisJoin x161 x161_head x161L_ok x161R_ok
theorem y161LLLLLLL_ok : y161.left.left.left.left.left.left.left.ok sub120Knots samples sector161.right 0 2048 = true := axisJoin y161.left.left.left.left.left.left.left y161LLLLLLL_head y161LLLLLLLL_ok y161LLLLLLLR_ok
theorem y161LLLLLL_ok : y161.left.left.left.left.left.left.ok sub120Knots samples sector161.right 0 4096 = true := axisJoin y161.left.left.left.left.left.left y161LLLLLL_head y161LLLLLLL_ok y161LLLLLLR_ok
theorem y161LLLLL_ok : y161.left.left.left.left.left.ok sub120Knots samples sector161.right 0 8192 = true := axisJoin y161.left.left.left.left.left y161LLLLL_head y161LLLLLL_ok y161LLLLLR_ok
theorem y161LLLLRLR_ok : y161.left.left.left.left.right.left.right.ok sub120Knots samples sector161.right 10240 2048 = true := axisJoin y161.left.left.left.left.right.left.right y161LLLLRLR_head y161LLLLRLRL_ok y161LLLLRLRR_ok
theorem y161LLLLRL_ok : y161.left.left.left.left.right.left.ok sub120Knots samples sector161.right 8192 4096 = true := axisJoin y161.left.left.left.left.right.left y161LLLLRL_head y161LLLLRLL_ok y161LLLLRLR_ok
theorem y161LLLLR_ok : y161.left.left.left.left.right.ok sub120Knots samples sector161.right 8192 8192 = true := axisJoin y161.left.left.left.left.right y161LLLLR_head y161LLLLRL_ok y161LLLLRR_ok
theorem y161LLLL_ok : y161.left.left.left.left.ok sub120Knots samples sector161.right 0 16384 = true := axisJoin y161.left.left.left.left y161LLLL_head y161LLLLL_ok y161LLLLR_ok
theorem y161LLLR_ok : y161.left.left.left.right.ok sub120Knots samples sector161.right 16384 16384 = true := axisJoin y161.left.left.left.right y161LLLR_head y161LLLRL_ok y161LLLRR_ok
theorem y161LLL_ok : y161.left.left.left.ok sub120Knots samples sector161.right 0 32768 = true := axisJoin y161.left.left.left y161LLL_head y161LLLL_ok y161LLLR_ok
theorem y161LLRLL_ok : y161.left.left.right.left.left.ok sub120Knots samples sector161.right 32768 8192 = true := axisJoin y161.left.left.right.left.left y161LLRLL_head y161LLRLLL_ok y161LLRLLR_ok
theorem y161LLRLR_ok : y161.left.left.right.left.right.ok sub120Knots samples sector161.right 40960 8192 = true := axisJoin y161.left.left.right.left.right y161LLRLR_head y161LLRLRL_ok y161LLRLRR_ok
theorem y161LLRL_ok : y161.left.left.right.left.ok sub120Knots samples sector161.right 32768 16384 = true := axisJoin y161.left.left.right.left y161LLRL_head y161LLRLL_ok y161LLRLR_ok
theorem y161LLRR_ok : y161.left.left.right.right.ok sub120Knots samples sector161.right 49152 16384 = true := axisJoin y161.left.left.right.right y161LLRR_head y161LLRRL_ok y161LLRRR_ok
theorem y161LLR_ok : y161.left.left.right.ok sub120Knots samples sector161.right 32768 32768 = true := axisJoin y161.left.left.right y161LLR_head y161LLRL_ok y161LLRR_ok
theorem y161LL_ok : y161.left.left.ok sub120Knots samples sector161.right 0 65536 = true := axisJoin y161.left.left y161LL_head y161LLL_ok y161LLR_ok
theorem y161L_ok : y161.left.ok sub120Knots samples sector161.right 0 131072 = true := axisJoin y161.left y161L_head y161LL_ok y161LR_ok
theorem y161_ok : y161.ok sub120Knots samples sector161.right 0 262144 = true := axisJoin y161 y161_head y161L_ok y161R_ok
theorem tiles161AAAAC_ok : tiles161AAAAC.ok sector161 8192 8192 8192 x161.left.left.left.left.right y161.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles161AAAACA_ok tiles161AAAACB_ok tiles161AAAACC_ok
theorem tiles161AAAA_ok : tiles161AAAA.ok sector161 0 0 16384 x161.left.left.left.left y161.left.left.left.left = true := diagJoin (by decide +kernel) tiles161AAAAA_ok tiles161AAAAB_ok tiles161AAAAC_ok
theorem tiles161AAACA_ok : tiles161AAACA.ok sector161 16384 16384 8192 x161.left.left.left.right.left y161.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles161AAACAA_ok tiles161AAACAB_ok tiles161AAACAC_ok
theorem tiles161AAAC_ok : tiles161AAAC.ok sector161 16384 16384 16384 x161.left.left.left.right y161.left.left.left.right = true := diagJoin (by decide +kernel) tiles161AAACA_ok tiles161AAACB_ok tiles161AAACC_ok
theorem tiles161AAA_ok : tiles161AAA.ok sector161 0 0 32768 x161.left.left.left y161.left.left.left = true := diagJoin (by decide +kernel) tiles161AAAA_ok tiles161AAAB_ok tiles161AAAC_ok
theorem tiles161AACA_ok : tiles161AACA.ok sector161 32768 32768 16384 x161.left.left.right.left y161.left.left.right.left = true := diagJoin (by decide +kernel) tiles161AACAA_ok tiles161AACAB_ok tiles161AACAC_ok
theorem tiles161AACC_ok : tiles161AACC.ok sector161 49152 49152 16384 x161.left.left.right.right y161.left.left.right.right = true := diagJoin (by decide +kernel) tiles161AACCA_ok tiles161AACCB_ok tiles161AACCC_ok
theorem tiles161AAC_ok : tiles161AAC.ok sector161 32768 32768 32768 x161.left.left.right y161.left.left.right = true := diagJoin (by decide +kernel) tiles161AACA_ok tiles161AACB_ok tiles161AACC_ok
theorem tiles161AA_ok : tiles161AA.ok sector161 0 0 65536 x161.left.left y161.left.left = true := diagJoin (by decide +kernel) tiles161AAA_ok tiles161AAB_ok tiles161AAC_ok
theorem tiles161A_ok : tiles161A.ok sector161 0 0 131072 x161.left y161.left = true := diagJoin (by decide +kernel) tiles161AA_ok tiles161AB_ok tiles161AC_ok
theorem tiles161_ok : tiles161.ok sector161 0 0 262144 x161 y161 = true := diagJoin (by decide +kernel) tiles161A_ok tiles161B_ok tiles161C_ok
end PerdewSunFx.Sub120
