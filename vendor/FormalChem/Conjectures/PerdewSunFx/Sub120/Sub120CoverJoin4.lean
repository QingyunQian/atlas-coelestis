import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk4
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk23
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk39
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk55
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk71
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk88
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk104
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk116
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk132
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk149

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x20_ok : x20.ok sub120Knots samples sector20.left 0 262144 = true := axisJoin x20 x20_head x20L_ok x20R_ok
theorem tiles20_ok : tiles20.ok sector20 0 0 262144 x20 y20 = true := diagJoin (by decide +kernel) tiles20A_ok tiles20B_ok tiles20C_ok
theorem x36LR_ok : x36.left.right.ok sub120Knots samples sector36.left 65536 65536 = true := axisJoin x36.left.right x36LR_head x36LRL_ok x36LRR_ok
theorem x36L_ok : x36.left.ok sub120Knots samples sector36.left 0 131072 = true := axisJoin x36.left x36L_head x36LL_ok x36LR_ok
theorem x36_ok : x36.ok sub120Knots samples sector36.left 0 262144 = true := axisJoin x36 x36_head x36L_ok x36R_ok
theorem tiles36AB_ok : tiles36AB.ok sector36 65536 0 65536 x36.left.right y36.left.left = true := fullJoin (by decide +kernel) tiles36ABA_ok tiles36ABB_ok tiles36ABC_ok tiles36ABD_ok
theorem tiles36A_ok : tiles36A.ok sector36 0 0 131072 x36.left y36.left = true := diagJoin (by decide +kernel) tiles36AA_ok tiles36AB_ok tiles36AC_ok
theorem tiles36_ok : tiles36.ok sector36 0 0 262144 x36 y36 = true := diagJoin (by decide +kernel) tiles36A_ok tiles36B_ok tiles36C_ok
theorem x52LL_ok : x52.left.left.ok sub120Knots samples sector52.left 0 65536 = true := axisJoin x52.left.left x52LL_head x52LLL_ok x52LLR_ok
theorem x52LRL_ok : x52.left.right.left.ok sub120Knots samples sector52.left 65536 32768 = true := axisJoin x52.left.right.left x52LRL_head x52LRLL_ok x52LRLR_ok
theorem x52LRR_ok : x52.left.right.right.ok sub120Knots samples sector52.left 98304 32768 = true := axisJoin x52.left.right.right x52LRR_head x52LRRL_ok x52LRRR_ok
theorem x52LR_ok : x52.left.right.ok sub120Knots samples sector52.left 65536 65536 = true := axisJoin x52.left.right x52LR_head x52LRL_ok x52LRR_ok
theorem x52L_ok : x52.left.ok sub120Knots samples sector52.left 0 131072 = true := axisJoin x52.left x52L_head x52LL_ok x52LR_ok
theorem x52_ok : x52.ok sub120Knots samples sector52.left 0 262144 = true := axisJoin x52 x52_head x52L_ok x52R_ok
theorem y52LLL_ok : y52.left.left.left.ok sub120Knots samples sector52.right 0 32768 = true := axisJoin y52.left.left.left y52LLL_head y52LLLL_ok y52LLLR_ok
theorem y52LL_ok : y52.left.left.ok sub120Knots samples sector52.right 0 65536 = true := axisJoin y52.left.left y52LL_head y52LLL_ok y52LLR_ok
theorem y52L_ok : y52.left.ok sub120Knots samples sector52.right 0 131072 = true := axisJoin y52.left y52L_head y52LL_ok y52LR_ok
theorem y52_ok : y52.ok sub120Knots samples sector52.right 0 262144 = true := axisJoin y52 y52_head y52L_ok y52R_ok
theorem tiles52AB_ok : tiles52AB.ok sector52 65536 0 65536 x52.left.right y52.left.left = true := fullJoin (by decide +kernel) tiles52ABA_ok tiles52ABB_ok tiles52ABC_ok tiles52ABD_ok
theorem tiles52A_ok : tiles52A.ok sector52 0 0 131072 x52.left y52.left = true := diagJoin (by decide +kernel) tiles52AA_ok tiles52AB_ok tiles52AC_ok
theorem tiles52_ok : tiles52.ok sector52 0 0 262144 x52 y52 = true := diagJoin (by decide +kernel) tiles52A_ok tiles52B_ok tiles52C_ok
theorem x68LLRL_ok : x68.left.left.right.left.ok sub120Knots samples sector68.left 32768 16384 = true := axisJoin x68.left.left.right.left x68LLRL_head x68LLRLL_ok x68LLRLR_ok
theorem x68LLR_ok : x68.left.left.right.ok sub120Knots samples sector68.left 32768 32768 = true := axisJoin x68.left.left.right x68LLR_head x68LLRL_ok x68LLRR_ok
theorem x68LL_ok : x68.left.left.ok sub120Knots samples sector68.left 0 65536 = true := axisJoin x68.left.left x68LL_head x68LLL_ok x68LLR_ok
theorem x68LRL_ok : x68.left.right.left.ok sub120Knots samples sector68.left 65536 32768 = true := axisJoin x68.left.right.left x68LRL_head x68LRLL_ok x68LRLR_ok
theorem x68LRR_ok : x68.left.right.right.ok sub120Knots samples sector68.left 98304 32768 = true := axisJoin x68.left.right.right x68LRR_head x68LRRL_ok x68LRRR_ok
theorem x68LR_ok : x68.left.right.ok sub120Knots samples sector68.left 65536 65536 = true := axisJoin x68.left.right x68LR_head x68LRL_ok x68LRR_ok
theorem x68L_ok : x68.left.ok sub120Knots samples sector68.left 0 131072 = true := axisJoin x68.left x68L_head x68LL_ok x68LR_ok
theorem x68_ok : x68.ok sub120Knots samples sector68.left 0 262144 = true := axisJoin x68 x68_head x68L_ok x68R_ok
theorem y68LLL_ok : y68.left.left.left.ok sub120Knots samples sector68.right 0 32768 = true := axisJoin y68.left.left.left y68LLL_head y68LLLL_ok y68LLLR_ok
theorem y68LL_ok : y68.left.left.ok sub120Knots samples sector68.right 0 65536 = true := axisJoin y68.left.left y68LL_head y68LLL_ok y68LLR_ok
theorem y68L_ok : y68.left.ok sub120Knots samples sector68.right 0 131072 = true := axisJoin y68.left y68L_head y68LL_ok y68LR_ok
theorem y68_ok : y68.ok sub120Knots samples sector68.right 0 262144 = true := axisJoin y68 y68_head y68L_ok y68R_ok
theorem tiles68AAB_ok : tiles68AAB.ok sector68 32768 0 32768 x68.left.left.right y68.left.left.left = true := fullJoin (by decide +kernel) tiles68AABA_ok tiles68AABB_ok tiles68AABC_ok tiles68AABD_ok
theorem tiles68AA_ok : tiles68AA.ok sector68 0 0 65536 x68.left.left y68.left.left = true := diagJoin (by decide +kernel) tiles68AAA_ok tiles68AAB_ok tiles68AAC_ok
theorem tiles68ABA_ok : tiles68ABA.ok sector68 65536 0 32768 x68.left.right.left y68.left.left.left = true := fullJoin (by decide +kernel) tiles68ABAA_ok tiles68ABAB_ok tiles68ABAC_ok tiles68ABAD_ok
theorem tiles68ABC_ok : tiles68ABC.ok sector68 98304 0 32768 x68.left.right.right y68.left.left.left = true := fullJoin (by decide +kernel) tiles68ABCA_ok tiles68ABCB_ok tiles68ABCC_ok tiles68ABCD_ok
theorem tiles68AB_ok : tiles68AB.ok sector68 65536 0 65536 x68.left.right y68.left.left = true := fullJoin (by decide +kernel) tiles68ABA_ok tiles68ABB_ok tiles68ABC_ok tiles68ABD_ok
theorem tiles68A_ok : tiles68A.ok sector68 0 0 131072 x68.left y68.left = true := diagJoin (by decide +kernel) tiles68AA_ok tiles68AB_ok tiles68AC_ok
theorem tiles68_ok : tiles68.ok sector68 0 0 262144 x68 y68 = true := diagJoin (by decide +kernel) tiles68A_ok tiles68B_ok tiles68C_ok
theorem x84LLLR_ok : x84.left.left.left.right.ok sub120Knots samples sector84.left 16384 16384 = true := axisJoin x84.left.left.left.right x84LLLR_head x84LLLRL_ok x84LLLRR_ok
theorem x84LLL_ok : x84.left.left.left.ok sub120Knots samples sector84.left 0 32768 = true := axisJoin x84.left.left.left x84LLL_head x84LLLL_ok x84LLLR_ok
theorem x84LLRL_ok : x84.left.left.right.left.ok sub120Knots samples sector84.left 32768 16384 = true := axisJoin x84.left.left.right.left x84LLRL_head x84LLRLL_ok x84LLRLR_ok
theorem x84LLR_ok : x84.left.left.right.ok sub120Knots samples sector84.left 32768 32768 = true := axisJoin x84.left.left.right x84LLR_head x84LLRL_ok x84LLRR_ok
theorem x84LL_ok : x84.left.left.ok sub120Knots samples sector84.left 0 65536 = true := axisJoin x84.left.left x84LL_head x84LLL_ok x84LLR_ok
theorem x84LRLR_ok : x84.left.right.left.right.ok sub120Knots samples sector84.left 81920 16384 = true := axisJoin x84.left.right.left.right x84LRLR_head x84LRLRL_ok x84LRLRR_ok
theorem x84LRL_ok : x84.left.right.left.ok sub120Knots samples sector84.left 65536 32768 = true := axisJoin x84.left.right.left x84LRL_head x84LRLL_ok x84LRLR_ok
theorem x84LRRL_ok : x84.left.right.right.left.ok sub120Knots samples sector84.left 98304 16384 = true := axisJoin x84.left.right.right.left x84LRRL_head x84LRRLL_ok x84LRRLR_ok
theorem x84LRR_ok : x84.left.right.right.ok sub120Knots samples sector84.left 98304 32768 = true := axisJoin x84.left.right.right x84LRR_head x84LRRL_ok x84LRRR_ok
theorem x84LR_ok : x84.left.right.ok sub120Knots samples sector84.left 65536 65536 = true := axisJoin x84.left.right x84LR_head x84LRL_ok x84LRR_ok
theorem x84L_ok : x84.left.ok sub120Knots samples sector84.left 0 131072 = true := axisJoin x84.left x84L_head x84LL_ok x84LR_ok
theorem x84_ok : x84.ok sub120Knots samples sector84.left 0 262144 = true := axisJoin x84 x84_head x84L_ok x84R_ok
theorem y84LLLR_ok : y84.left.left.left.right.ok sub120Knots samples sector84.right 16384 16384 = true := axisJoin y84.left.left.left.right y84LLLR_head y84LLLRL_ok y84LLLRR_ok
theorem y84LLL_ok : y84.left.left.left.ok sub120Knots samples sector84.right 0 32768 = true := axisJoin y84.left.left.left y84LLL_head y84LLLL_ok y84LLLR_ok
theorem y84LL_ok : y84.left.left.ok sub120Knots samples sector84.right 0 65536 = true := axisJoin y84.left.left y84LL_head y84LLL_ok y84LLR_ok
theorem y84L_ok : y84.left.ok sub120Knots samples sector84.right 0 131072 = true := axisJoin y84.left y84L_head y84LL_ok y84LR_ok
theorem y84_ok : y84.ok sub120Knots samples sector84.right 0 262144 = true := axisJoin y84 y84_head y84L_ok y84R_ok
theorem tiles84AAB_ok : tiles84AAB.ok sector84 32768 0 32768 x84.left.left.right y84.left.left.left = true := fullJoin (by decide +kernel) tiles84AABA_ok tiles84AABB_ok tiles84AABC_ok tiles84AABD_ok
theorem tiles84AA_ok : tiles84AA.ok sector84 0 0 65536 x84.left.left y84.left.left = true := diagJoin (by decide +kernel) tiles84AAA_ok tiles84AAB_ok tiles84AAC_ok
theorem tiles84ABAD_ok : tiles84ABAD.ok sector84 81920 16384 16384 x84.left.right.left.right y84.left.left.left.right = true := fullJoin (by decide +kernel) tiles84ABADA_ok tiles84ABADB_ok tiles84ABADC_ok tiles84ABADD_ok
theorem tiles84ABA_ok : tiles84ABA.ok sector84 65536 0 32768 x84.left.right.left y84.left.left.left = true := fullJoin (by decide +kernel) tiles84ABAA_ok tiles84ABAB_ok tiles84ABAC_ok tiles84ABAD_ok
theorem tiles84ABD_ok : tiles84ABD.ok sector84 98304 32768 32768 x84.left.right.right y84.left.left.right = true := fullJoin (by decide +kernel) tiles84ABDA_ok tiles84ABDB_ok tiles84ABDC_ok tiles84ABDD_ok
theorem tiles84AB_ok : tiles84AB.ok sector84 65536 0 65536 x84.left.right y84.left.left = true := fullJoin (by decide +kernel) tiles84ABA_ok tiles84ABB_ok tiles84ABC_ok tiles84ABD_ok
theorem tiles84A_ok : tiles84A.ok sector84 0 0 131072 x84.left y84.left = true := diagJoin (by decide +kernel) tiles84AA_ok tiles84AB_ok tiles84AC_ok
theorem tiles84_ok : tiles84.ok sector84 0 0 262144 x84 y84 = true := diagJoin (by decide +kernel) tiles84A_ok tiles84B_ok tiles84C_ok
theorem x100LLLRL_ok : x100.left.left.left.right.left.ok sub120Knots samples sector100.left 16384 8192 = true := axisJoin x100.left.left.left.right.left x100LLLRL_head x100LLLRLL_ok x100LLLRLR_ok
theorem x100LLLRRL_ok : x100.left.left.left.right.right.left.ok sub120Knots samples sector100.left 24576 4096 = true := axisJoin x100.left.left.left.right.right.left x100LLLRRL_head x100LLLRRLL_ok x100LLLRRLR_ok
theorem x100LLLRR_ok : x100.left.left.left.right.right.ok sub120Knots samples sector100.left 24576 8192 = true := axisJoin x100.left.left.left.right.right x100LLLRR_head x100LLLRRL_ok x100LLLRRR_ok
theorem x100LLLR_ok : x100.left.left.left.right.ok sub120Knots samples sector100.left 16384 16384 = true := axisJoin x100.left.left.left.right x100LLLR_head x100LLLRL_ok x100LLLRR_ok
theorem x100LLL_ok : x100.left.left.left.ok sub120Knots samples sector100.left 0 32768 = true := axisJoin x100.left.left.left x100LLL_head x100LLLL_ok x100LLLR_ok
theorem x100LLRL_ok : x100.left.left.right.left.ok sub120Knots samples sector100.left 32768 16384 = true := axisJoin x100.left.left.right.left x100LLRL_head x100LLRLL_ok x100LLRLR_ok
theorem x100LLRR_ok : x100.left.left.right.right.ok sub120Knots samples sector100.left 49152 16384 = true := axisJoin x100.left.left.right.right x100LLRR_head x100LLRRL_ok x100LLRRR_ok
theorem x100LLR_ok : x100.left.left.right.ok sub120Knots samples sector100.left 32768 32768 = true := axisJoin x100.left.left.right x100LLR_head x100LLRL_ok x100LLRR_ok
theorem x100LL_ok : x100.left.left.ok sub120Knots samples sector100.left 0 65536 = true := axisJoin x100.left.left x100LL_head x100LLL_ok x100LLR_ok
theorem x100LRLL_ok : x100.left.right.left.left.ok sub120Knots samples sector100.left 65536 16384 = true := axisJoin x100.left.right.left.left x100LRLL_head x100LRLLL_ok x100LRLLR_ok
theorem x100LRLR_ok : x100.left.right.left.right.ok sub120Knots samples sector100.left 81920 16384 = true := axisJoin x100.left.right.left.right x100LRLR_head x100LRLRL_ok x100LRLRR_ok
theorem x100LRL_ok : x100.left.right.left.ok sub120Knots samples sector100.left 65536 32768 = true := axisJoin x100.left.right.left x100LRL_head x100LRLL_ok x100LRLR_ok
theorem x100LRRL_ok : x100.left.right.right.left.ok sub120Knots samples sector100.left 98304 16384 = true := axisJoin x100.left.right.right.left x100LRRL_head x100LRRLL_ok x100LRRLR_ok
theorem x100LRR_ok : x100.left.right.right.ok sub120Knots samples sector100.left 98304 32768 = true := axisJoin x100.left.right.right x100LRR_head x100LRRL_ok x100LRRR_ok
theorem x100LR_ok : x100.left.right.ok sub120Knots samples sector100.left 65536 65536 = true := axisJoin x100.left.right x100LR_head x100LRL_ok x100LRR_ok
theorem x100L_ok : x100.left.ok sub120Knots samples sector100.left 0 131072 = true := axisJoin x100.left x100L_head x100LL_ok x100LR_ok
theorem x100_ok : x100.ok sub120Knots samples sector100.left 0 262144 = true := axisJoin x100 x100_head x100L_ok x100R_ok
theorem y100LLLLRL_ok : y100.left.left.left.left.right.left.ok sub120Knots samples sector100.right 8192 4096 = true := axisJoin y100.left.left.left.left.right.left y100LLLLRL_head y100LLLLRLL_ok y100LLLLRLR_ok
theorem y100LLLLR_ok : y100.left.left.left.left.right.ok sub120Knots samples sector100.right 8192 8192 = true := axisJoin y100.left.left.left.left.right y100LLLLR_head y100LLLLRL_ok y100LLLLRR_ok
theorem y100LLLL_ok : y100.left.left.left.left.ok sub120Knots samples sector100.right 0 16384 = true := axisJoin y100.left.left.left.left y100LLLL_head y100LLLLL_ok y100LLLLR_ok
theorem y100LLLR_ok : y100.left.left.left.right.ok sub120Knots samples sector100.right 16384 16384 = true := axisJoin y100.left.left.left.right y100LLLR_head y100LLLRL_ok y100LLLRR_ok
theorem y100LLL_ok : y100.left.left.left.ok sub120Knots samples sector100.right 0 32768 = true := axisJoin y100.left.left.left y100LLL_head y100LLLL_ok y100LLLR_ok
theorem y100LLRL_ok : y100.left.left.right.left.ok sub120Knots samples sector100.right 32768 16384 = true := axisJoin y100.left.left.right.left y100LLRL_head y100LLRLL_ok y100LLRLR_ok
theorem y100LLR_ok : y100.left.left.right.ok sub120Knots samples sector100.right 32768 32768 = true := axisJoin y100.left.left.right y100LLR_head y100LLRL_ok y100LLRR_ok
theorem y100LL_ok : y100.left.left.ok sub120Knots samples sector100.right 0 65536 = true := axisJoin y100.left.left y100LL_head y100LLL_ok y100LLR_ok
theorem y100L_ok : y100.left.ok sub120Knots samples sector100.right 0 131072 = true := axisJoin y100.left y100L_head y100LL_ok y100LR_ok
theorem y100_ok : y100.ok sub120Knots samples sector100.right 0 262144 = true := axisJoin y100 y100_head y100L_ok y100R_ok
theorem tiles100AAABD_ok : tiles100AAABD.ok sector100 24576 8192 8192 x100.left.left.left.right.right y100.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles100AAABDA_ok tiles100AAABDB_ok tiles100AAABDC_ok tiles100AAABDD_ok
theorem tiles100AAAB_ok : tiles100AAAB.ok sector100 16384 0 16384 x100.left.left.left.right y100.left.left.left.left = true := fullJoin (by decide +kernel) tiles100AAABA_ok tiles100AAABB_ok tiles100AAABC_ok tiles100AAABD_ok
theorem tiles100AAA_ok : tiles100AAA.ok sector100 0 0 32768 x100.left.left.left y100.left.left.left = true := diagJoin (by decide +kernel) tiles100AAAA_ok tiles100AAAB_ok tiles100AAAC_ok
theorem tiles100AABD_ok : tiles100AABD.ok sector100 49152 16384 16384 x100.left.left.right.right y100.left.left.left.right = true := fullJoin (by decide +kernel) tiles100AABDA_ok tiles100AABDB_ok tiles100AABDC_ok tiles100AABDD_ok
theorem tiles100AAB_ok : tiles100AAB.ok sector100 32768 0 32768 x100.left.left.right y100.left.left.left = true := fullJoin (by decide +kernel) tiles100AABA_ok tiles100AABB_ok tiles100AABC_ok tiles100AABD_ok
theorem tiles100AA_ok : tiles100AA.ok sector100 0 0 65536 x100.left.left y100.left.left = true := diagJoin (by decide +kernel) tiles100AAA_ok tiles100AAB_ok tiles100AAC_ok
theorem tiles100ABAB_ok : tiles100ABAB.ok sector100 65536 16384 16384 x100.left.right.left.left y100.left.left.left.right = true := fullJoin (by decide +kernel) tiles100ABABA_ok tiles100ABABB_ok tiles100ABABC_ok tiles100ABABD_ok
theorem tiles100ABA_ok : tiles100ABA.ok sector100 65536 0 32768 x100.left.right.left y100.left.left.left = true := fullJoin (by decide +kernel) tiles100ABAA_ok tiles100ABAB_ok tiles100ABAC_ok tiles100ABAD_ok
theorem tiles100ABBC_ok : tiles100ABBC.ok sector100 81920 32768 16384 x100.left.right.left.right y100.left.left.right.left = true := fullJoin (by decide +kernel) tiles100ABBCA_ok tiles100ABBCB_ok tiles100ABBCC_ok tiles100ABBCD_ok
theorem tiles100ABB_ok : tiles100ABB.ok sector100 65536 32768 32768 x100.left.right.left y100.left.left.right = true := fullJoin (by decide +kernel) tiles100ABBA_ok tiles100ABBB_ok tiles100ABBC_ok tiles100ABBD_ok
theorem tiles100ABDA_ok : tiles100ABDA.ok sector100 98304 32768 16384 x100.left.right.right.left y100.left.left.right.left = true := fullJoin (by decide +kernel) tiles100ABDAA_ok tiles100ABDAB_ok tiles100ABDAC_ok tiles100ABDAD_ok
theorem tiles100ABD_ok : tiles100ABD.ok sector100 98304 32768 32768 x100.left.right.right y100.left.left.right = true := fullJoin (by decide +kernel) tiles100ABDA_ok tiles100ABDB_ok tiles100ABDC_ok tiles100ABDD_ok
theorem tiles100AB_ok : tiles100AB.ok sector100 65536 0 65536 x100.left.right y100.left.left = true := fullJoin (by decide +kernel) tiles100ABA_ok tiles100ABB_ok tiles100ABC_ok tiles100ABD_ok
theorem tiles100A_ok : tiles100A.ok sector100 0 0 131072 x100.left y100.left = true := diagJoin (by decide +kernel) tiles100AA_ok tiles100AB_ok tiles100AC_ok
theorem tiles100_ok : tiles100.ok sector100 0 0 262144 x100 y100 = true := diagJoin (by decide +kernel) tiles100A_ok tiles100B_ok tiles100C_ok
theorem x116LLLRLR_ok : x116.left.left.left.right.left.right.ok sub120Knots samples sector116.left 20480 4096 = true := axisJoin x116.left.left.left.right.left.right x116LLLRLR_head x116LLLRLRL_ok x116LLLRLRR_ok
theorem x116LLLRL_ok : x116.left.left.left.right.left.ok sub120Knots samples sector116.left 16384 8192 = true := axisJoin x116.left.left.left.right.left x116LLLRL_head x116LLLRLL_ok x116LLLRLR_ok
theorem x116LLLR_ok : x116.left.left.left.right.ok sub120Knots samples sector116.left 16384 16384 = true := axisJoin x116.left.left.left.right x116LLLR_head x116LLLRL_ok x116LLLRR_ok
theorem x116LLL_ok : x116.left.left.left.ok sub120Knots samples sector116.left 0 32768 = true := axisJoin x116.left.left.left x116LLL_head x116LLLL_ok x116LLLR_ok
theorem x116LLRL_ok : x116.left.left.right.left.ok sub120Knots samples sector116.left 32768 16384 = true := axisJoin x116.left.left.right.left x116LLRL_head x116LLRLL_ok x116LLRLR_ok
theorem x116LLRR_ok : x116.left.left.right.right.ok sub120Knots samples sector116.left 49152 16384 = true := axisJoin x116.left.left.right.right x116LLRR_head x116LLRRL_ok x116LLRRR_ok
theorem x116LLR_ok : x116.left.left.right.ok sub120Knots samples sector116.left 32768 32768 = true := axisJoin x116.left.left.right x116LLR_head x116LLRL_ok x116LLRR_ok
theorem x116LL_ok : x116.left.left.ok sub120Knots samples sector116.left 0 65536 = true := axisJoin x116.left.left x116LL_head x116LLL_ok x116LLR_ok
theorem x116LRLL_ok : x116.left.right.left.left.ok sub120Knots samples sector116.left 65536 16384 = true := axisJoin x116.left.right.left.left x116LRLL_head x116LRLLL_ok x116LRLLR_ok
theorem x116LRLR_ok : x116.left.right.left.right.ok sub120Knots samples sector116.left 81920 16384 = true := axisJoin x116.left.right.left.right x116LRLR_head x116LRLRL_ok x116LRLRR_ok
theorem x116LRL_ok : x116.left.right.left.ok sub120Knots samples sector116.left 65536 32768 = true := axisJoin x116.left.right.left x116LRL_head x116LRLL_ok x116LRLR_ok
theorem x116LR_ok : x116.left.right.ok sub120Knots samples sector116.left 65536 65536 = true := axisJoin x116.left.right x116LR_head x116LRL_ok x116LRR_ok
theorem x116L_ok : x116.left.ok sub120Knots samples sector116.left 0 131072 = true := axisJoin x116.left x116L_head x116LL_ok x116LR_ok
theorem x116_ok : x116.ok sub120Knots samples sector116.left 0 262144 = true := axisJoin x116 x116_head x116L_ok x116R_ok
theorem y116LLLLRL_ok : y116.left.left.left.left.right.left.ok sub120Knots samples sector116.right 8192 4096 = true := axisJoin y116.left.left.left.left.right.left y116LLLLRL_head y116LLLLRLL_ok y116LLLLRLR_ok
theorem y116LLLLR_ok : y116.left.left.left.left.right.ok sub120Knots samples sector116.right 8192 8192 = true := axisJoin y116.left.left.left.left.right y116LLLLR_head y116LLLLRL_ok y116LLLLRR_ok
theorem y116LLLL_ok : y116.left.left.left.left.ok sub120Knots samples sector116.right 0 16384 = true := axisJoin y116.left.left.left.left y116LLLL_head y116LLLLL_ok y116LLLLR_ok
theorem y116LLLR_ok : y116.left.left.left.right.ok sub120Knots samples sector116.right 16384 16384 = true := axisJoin y116.left.left.left.right y116LLLR_head y116LLLRL_ok y116LLLRR_ok
theorem y116LLL_ok : y116.left.left.left.ok sub120Knots samples sector116.right 0 32768 = true := axisJoin y116.left.left.left y116LLL_head y116LLLL_ok y116LLLR_ok
theorem y116LLRL_ok : y116.left.left.right.left.ok sub120Knots samples sector116.right 32768 16384 = true := axisJoin y116.left.left.right.left y116LLRL_head y116LLRLL_ok y116LLRLR_ok
theorem y116LLR_ok : y116.left.left.right.ok sub120Knots samples sector116.right 32768 32768 = true := axisJoin y116.left.left.right y116LLR_head y116LLRL_ok y116LLRR_ok
theorem y116LL_ok : y116.left.left.ok sub120Knots samples sector116.right 0 65536 = true := axisJoin y116.left.left y116LL_head y116LLL_ok y116LLR_ok
theorem y116L_ok : y116.left.ok sub120Knots samples sector116.right 0 131072 = true := axisJoin y116.left y116L_head y116LL_ok y116LR_ok
theorem y116_ok : y116.ok sub120Knots samples sector116.right 0 262144 = true := axisJoin y116 y116_head y116L_ok y116R_ok
theorem tiles116AAABB_ok : tiles116AAABB.ok sector116 16384 8192 8192 x116.left.left.left.right.left y116.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles116AAABBA_ok tiles116AAABBB_ok tiles116AAABBC_ok tiles116AAABBD_ok
theorem tiles116AAAB_ok : tiles116AAAB.ok sector116 16384 0 16384 x116.left.left.left.right y116.left.left.left.left = true := fullJoin (by decide +kernel) tiles116AAABA_ok tiles116AAABB_ok tiles116AAABC_ok tiles116AAABD_ok
theorem tiles116AAA_ok : tiles116AAA.ok sector116 0 0 32768 x116.left.left.left y116.left.left.left = true := diagJoin (by decide +kernel) tiles116AAAA_ok tiles116AAAB_ok tiles116AAAC_ok
theorem tiles116AABB_ok : tiles116AABB.ok sector116 32768 16384 16384 x116.left.left.right.left y116.left.left.left.right = true := fullJoin (by decide +kernel) tiles116AABBA_ok tiles116AABBB_ok tiles116AABBC_ok tiles116AABBD_ok
theorem tiles116AABD_ok : tiles116AABD.ok sector116 49152 16384 16384 x116.left.left.right.right y116.left.left.left.right = true := fullJoin (by decide +kernel) tiles116AABDA_ok tiles116AABDB_ok tiles116AABDC_ok tiles116AABDD_ok
theorem tiles116AAB_ok : tiles116AAB.ok sector116 32768 0 32768 x116.left.left.right y116.left.left.left = true := fullJoin (by decide +kernel) tiles116AABA_ok tiles116AABB_ok tiles116AABC_ok tiles116AABD_ok
theorem tiles116AA_ok : tiles116AA.ok sector116 0 0 65536 x116.left.left y116.left.left = true := diagJoin (by decide +kernel) tiles116AAA_ok tiles116AAB_ok tiles116AAC_ok
theorem tiles116ABBC_ok : tiles116ABBC.ok sector116 81920 32768 16384 x116.left.right.left.right y116.left.left.right.left = true := fullJoin (by decide +kernel) tiles116ABBCA_ok tiles116ABBCB_ok tiles116ABBCC_ok tiles116ABBCD_ok
theorem tiles116ABB_ok : tiles116ABB.ok sector116 65536 32768 32768 x116.left.right.left y116.left.left.right = true := fullJoin (by decide +kernel) tiles116ABBA_ok tiles116ABBB_ok tiles116ABBC_ok tiles116ABBD_ok
theorem tiles116AB_ok : tiles116AB.ok sector116 65536 0 65536 x116.left.right y116.left.left = true := fullJoin (by decide +kernel) tiles116ABA_ok tiles116ABB_ok tiles116ABC_ok tiles116ABD_ok
theorem tiles116A_ok : tiles116A.ok sector116 0 0 131072 x116.left y116.left = true := diagJoin (by decide +kernel) tiles116AA_ok tiles116AB_ok tiles116AC_ok
theorem tiles116_ok : tiles116.ok sector116 0 0 262144 x116 y116 = true := diagJoin (by decide +kernel) tiles116A_ok tiles116B_ok tiles116C_ok
theorem x132LLLLRR_ok : x132.left.left.left.left.right.right.ok sub120Knots samples sector132.left 12288 4096 = true := axisJoin x132.left.left.left.left.right.right x132LLLLRR_head x132LLLLRRL_ok x132LLLLRRR_ok
theorem x132LLLLR_ok : x132.left.left.left.left.right.ok sub120Knots samples sector132.left 8192 8192 = true := axisJoin x132.left.left.left.left.right x132LLLLR_head x132LLLLRL_ok x132LLLLRR_ok
theorem x132LLLL_ok : x132.left.left.left.left.ok sub120Knots samples sector132.left 0 16384 = true := axisJoin x132.left.left.left.left x132LLLL_head x132LLLLL_ok x132LLLLR_ok
theorem x132LLLRLL_ok : x132.left.left.left.right.left.left.ok sub120Knots samples sector132.left 16384 4096 = true := axisJoin x132.left.left.left.right.left.left x132LLLRLL_head x132LLLRLLL_ok x132LLLRLLR_ok
theorem x132LLLRL_ok : x132.left.left.left.right.left.ok sub120Knots samples sector132.left 16384 8192 = true := axisJoin x132.left.left.left.right.left x132LLLRL_head x132LLLRLL_ok x132LLLRLR_ok
theorem x132LLLR_ok : x132.left.left.left.right.ok sub120Knots samples sector132.left 16384 16384 = true := axisJoin x132.left.left.left.right x132LLLR_head x132LLLRL_ok x132LLLRR_ok
theorem x132LLL_ok : x132.left.left.left.ok sub120Knots samples sector132.left 0 32768 = true := axisJoin x132.left.left.left x132LLL_head x132LLLL_ok x132LLLR_ok
theorem x132LLRL_ok : x132.left.left.right.left.ok sub120Knots samples sector132.left 32768 16384 = true := axisJoin x132.left.left.right.left x132LLRL_head x132LLRLL_ok x132LLRLR_ok
theorem x132LLRRR_ok : x132.left.left.right.right.right.ok sub120Knots samples sector132.left 57344 8192 = true := axisJoin x132.left.left.right.right.right x132LLRRR_head x132LLRRRL_ok x132LLRRRR_ok
theorem x132LLRR_ok : x132.left.left.right.right.ok sub120Knots samples sector132.left 49152 16384 = true := axisJoin x132.left.left.right.right x132LLRR_head x132LLRRL_ok x132LLRRR_ok
theorem x132LLR_ok : x132.left.left.right.ok sub120Knots samples sector132.left 32768 32768 = true := axisJoin x132.left.left.right x132LLR_head x132LLRL_ok x132LLRR_ok
theorem x132LL_ok : x132.left.left.ok sub120Knots samples sector132.left 0 65536 = true := axisJoin x132.left.left x132LL_head x132LLL_ok x132LLR_ok
theorem x132LRLL_ok : x132.left.right.left.left.ok sub120Knots samples sector132.left 65536 16384 = true := axisJoin x132.left.right.left.left x132LRLL_head x132LRLLL_ok x132LRLLR_ok
theorem x132LRL_ok : x132.left.right.left.ok sub120Knots samples sector132.left 65536 32768 = true := axisJoin x132.left.right.left x132LRL_head x132LRLL_ok x132LRLR_ok
theorem x132LR_ok : x132.left.right.ok sub120Knots samples sector132.left 65536 65536 = true := axisJoin x132.left.right x132LR_head x132LRL_ok x132LRR_ok
theorem x132L_ok : x132.left.ok sub120Knots samples sector132.left 0 131072 = true := axisJoin x132.left x132L_head x132LL_ok x132LR_ok
theorem x132_ok : x132.ok sub120Knots samples sector132.left 0 262144 = true := axisJoin x132 x132_head x132L_ok x132R_ok
theorem y132LLLLRL_ok : y132.left.left.left.left.right.left.ok sub120Knots samples sector132.right 8192 4096 = true := axisJoin y132.left.left.left.left.right.left y132LLLLRL_head y132LLLLRLL_ok y132LLLLRLR_ok
theorem y132LLLLR_ok : y132.left.left.left.left.right.ok sub120Knots samples sector132.right 8192 8192 = true := axisJoin y132.left.left.left.left.right y132LLLLR_head y132LLLLRL_ok y132LLLLRR_ok
theorem y132LLLL_ok : y132.left.left.left.left.ok sub120Knots samples sector132.right 0 16384 = true := axisJoin y132.left.left.left.left y132LLLL_head y132LLLLL_ok y132LLLLR_ok
theorem y132LLLR_ok : y132.left.left.left.right.ok sub120Knots samples sector132.right 16384 16384 = true := axisJoin y132.left.left.left.right y132LLLR_head y132LLLRL_ok y132LLLRR_ok
theorem y132LLL_ok : y132.left.left.left.ok sub120Knots samples sector132.right 0 32768 = true := axisJoin y132.left.left.left y132LLL_head y132LLLL_ok y132LLLR_ok
theorem y132LLRLL_ok : y132.left.left.right.left.left.ok sub120Knots samples sector132.right 32768 8192 = true := axisJoin y132.left.left.right.left.left y132LLRLL_head y132LLRLLL_ok y132LLRLLR_ok
theorem y132LLRL_ok : y132.left.left.right.left.ok sub120Knots samples sector132.right 32768 16384 = true := axisJoin y132.left.left.right.left y132LLRL_head y132LLRLL_ok y132LLRLR_ok
theorem y132LLR_ok : y132.left.left.right.ok sub120Knots samples sector132.right 32768 32768 = true := axisJoin y132.left.left.right y132LLR_head y132LLRL_ok y132LLRR_ok
theorem y132LL_ok : y132.left.left.ok sub120Knots samples sector132.right 0 65536 = true := axisJoin y132.left.left y132LL_head y132LLL_ok y132LLR_ok
theorem y132L_ok : y132.left.ok sub120Knots samples sector132.right 0 131072 = true := axisJoin y132.left y132L_head y132LL_ok y132LR_ok
theorem y132_ok : y132.ok sub120Knots samples sector132.right 0 262144 = true := axisJoin y132 y132_head y132L_ok y132R_ok
theorem tiles132AAABB_ok : tiles132AAABB.ok sector132 16384 8192 8192 x132.left.left.left.right.left y132.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles132AAABBA_ok tiles132AAABBB_ok tiles132AAABBC_ok tiles132AAABBD_ok
theorem tiles132AAAB_ok : tiles132AAAB.ok sector132 16384 0 16384 x132.left.left.left.right y132.left.left.left.left = true := fullJoin (by decide +kernel) tiles132AAABA_ok tiles132AAABB_ok tiles132AAABC_ok tiles132AAABD_ok
theorem tiles132AAA_ok : tiles132AAA.ok sector132 0 0 32768 x132.left.left.left y132.left.left.left = true := diagJoin (by decide +kernel) tiles132AAAA_ok tiles132AAAB_ok tiles132AAAC_ok
theorem tiles132AABB_ok : tiles132AABB.ok sector132 32768 16384 16384 x132.left.left.right.left y132.left.left.left.right = true := fullJoin (by decide +kernel) tiles132AABBA_ok tiles132AABBB_ok tiles132AABBC_ok tiles132AABBD_ok
theorem tiles132AAB_ok : tiles132AAB.ok sector132 32768 0 32768 x132.left.left.right y132.left.left.left = true := fullJoin (by decide +kernel) tiles132AABA_ok tiles132AABB_ok tiles132AABC_ok tiles132AABD_ok
theorem tiles132AACB_ok : tiles132AACB.ok sector132 49152 32768 16384 x132.left.left.right.right y132.left.left.right.left = true := fullJoin (by decide +kernel) tiles132AACBA_ok tiles132AACBB_ok tiles132AACBC_ok tiles132AACBD_ok
theorem tiles132AAC_ok : tiles132AAC.ok sector132 32768 32768 32768 x132.left.left.right y132.left.left.right = true := diagJoin (by decide +kernel) tiles132AACA_ok tiles132AACB_ok tiles132AACC_ok
theorem tiles132AA_ok : tiles132AA.ok sector132 0 0 65536 x132.left.left y132.left.left = true := diagJoin (by decide +kernel) tiles132AAA_ok tiles132AAB_ok tiles132AAC_ok
theorem tiles132ABBA_ok : tiles132ABBA.ok sector132 65536 32768 16384 x132.left.right.left.left y132.left.left.right.left = true := fullJoin (by decide +kernel) tiles132ABBAA_ok tiles132ABBAB_ok tiles132ABBAC_ok tiles132ABBAD_ok
theorem tiles132ABB_ok : tiles132ABB.ok sector132 65536 32768 32768 x132.left.right.left y132.left.left.right = true := fullJoin (by decide +kernel) tiles132ABBA_ok tiles132ABBB_ok tiles132ABBC_ok tiles132ABBD_ok
theorem tiles132AB_ok : tiles132AB.ok sector132 65536 0 65536 x132.left.right y132.left.left = true := fullJoin (by decide +kernel) tiles132ABA_ok tiles132ABB_ok tiles132ABC_ok tiles132ABD_ok
theorem tiles132A_ok : tiles132A.ok sector132 0 0 131072 x132.left y132.left = true := diagJoin (by decide +kernel) tiles132AA_ok tiles132AB_ok tiles132AC_ok
theorem tiles132_ok : tiles132.ok sector132 0 0 262144 x132 y132 = true := diagJoin (by decide +kernel) tiles132A_ok tiles132B_ok tiles132C_ok
theorem x148LLLLRR_ok : x148.left.left.left.left.right.right.ok sub120Knots samples sector148.left 12288 4096 = true := axisJoin x148.left.left.left.left.right.right x148LLLLRR_head x148LLLLRRL_ok x148LLLLRRR_ok
theorem x148LLLLR_ok : x148.left.left.left.left.right.ok sub120Knots samples sector148.left 8192 8192 = true := axisJoin x148.left.left.left.left.right x148LLLLR_head x148LLLLRL_ok x148LLLLRR_ok
theorem x148LLLL_ok : x148.left.left.left.left.ok sub120Knots samples sector148.left 0 16384 = true := axisJoin x148.left.left.left.left x148LLLL_head x148LLLLL_ok x148LLLLR_ok
theorem x148LLLRL_ok : x148.left.left.left.right.left.ok sub120Knots samples sector148.left 16384 8192 = true := axisJoin x148.left.left.left.right.left x148LLLRL_head x148LLLRLL_ok x148LLLRLR_ok
theorem x148LLLR_ok : x148.left.left.left.right.ok sub120Knots samples sector148.left 16384 16384 = true := axisJoin x148.left.left.left.right x148LLLR_head x148LLLRL_ok x148LLLRR_ok
theorem x148LLL_ok : x148.left.left.left.ok sub120Knots samples sector148.left 0 32768 = true := axisJoin x148.left.left.left x148LLL_head x148LLLL_ok x148LLLR_ok
theorem x148LLRL_ok : x148.left.left.right.left.ok sub120Knots samples sector148.left 32768 16384 = true := axisJoin x148.left.left.right.left x148LLRL_head x148LLRLL_ok x148LLRLR_ok
theorem x148LLRR_ok : x148.left.left.right.right.ok sub120Knots samples sector148.left 49152 16384 = true := axisJoin x148.left.left.right.right x148LLRR_head x148LLRRL_ok x148LLRRR_ok
theorem x148LLR_ok : x148.left.left.right.ok sub120Knots samples sector148.left 32768 32768 = true := axisJoin x148.left.left.right x148LLR_head x148LLRL_ok x148LLRR_ok
theorem x148LL_ok : x148.left.left.ok sub120Knots samples sector148.left 0 65536 = true := axisJoin x148.left.left x148LL_head x148LLL_ok x148LLR_ok
theorem x148LRLL_ok : x148.left.right.left.left.ok sub120Knots samples sector148.left 65536 16384 = true := axisJoin x148.left.right.left.left x148LRLL_head x148LRLLL_ok x148LRLLR_ok
theorem x148LRL_ok : x148.left.right.left.ok sub120Knots samples sector148.left 65536 32768 = true := axisJoin x148.left.right.left x148LRL_head x148LRLL_ok x148LRLR_ok
theorem x148LR_ok : x148.left.right.ok sub120Knots samples sector148.left 65536 65536 = true := axisJoin x148.left.right x148LR_head x148LRL_ok x148LRR_ok
theorem x148L_ok : x148.left.ok sub120Knots samples sector148.left 0 131072 = true := axisJoin x148.left x148L_head x148LL_ok x148LR_ok
theorem x148_ok : x148.ok sub120Knots samples sector148.left 0 262144 = true := axisJoin x148 x148_head x148L_ok x148R_ok
theorem y148LLLLRLR_ok : y148.left.left.left.left.right.left.right.ok sub120Knots samples sector148.right 10240 2048 = true := axisJoin y148.left.left.left.left.right.left.right y148LLLLRLR_head y148LLLLRLRL_ok y148LLLLRLRR_ok
theorem y148LLLLRL_ok : y148.left.left.left.left.right.left.ok sub120Knots samples sector148.right 8192 4096 = true := axisJoin y148.left.left.left.left.right.left y148LLLLRL_head y148LLLLRLL_ok y148LLLLRLR_ok
theorem y148LLLLR_ok : y148.left.left.left.left.right.ok sub120Knots samples sector148.right 8192 8192 = true := axisJoin y148.left.left.left.left.right y148LLLLR_head y148LLLLRL_ok y148LLLLRR_ok
theorem y148LLLL_ok : y148.left.left.left.left.ok sub120Knots samples sector148.right 0 16384 = true := axisJoin y148.left.left.left.left y148LLLL_head y148LLLLL_ok y148LLLLR_ok
theorem y148LLLR_ok : y148.left.left.left.right.ok sub120Knots samples sector148.right 16384 16384 = true := axisJoin y148.left.left.left.right y148LLLR_head y148LLLRL_ok y148LLLRR_ok
theorem y148LLL_ok : y148.left.left.left.ok sub120Knots samples sector148.right 0 32768 = true := axisJoin y148.left.left.left y148LLL_head y148LLLL_ok y148LLLR_ok
theorem y148LLRL_ok : y148.left.left.right.left.ok sub120Knots samples sector148.right 32768 16384 = true := axisJoin y148.left.left.right.left y148LLRL_head y148LLRLL_ok y148LLRLR_ok
theorem y148LLRR_ok : y148.left.left.right.right.ok sub120Knots samples sector148.right 49152 16384 = true := axisJoin y148.left.left.right.right y148LLRR_head y148LLRRL_ok y148LLRRR_ok
theorem y148LLR_ok : y148.left.left.right.ok sub120Knots samples sector148.right 32768 32768 = true := axisJoin y148.left.left.right y148LLR_head y148LLRL_ok y148LLRR_ok
theorem y148LL_ok : y148.left.left.ok sub120Knots samples sector148.right 0 65536 = true := axisJoin y148.left.left y148LL_head y148LLL_ok y148LLR_ok
theorem y148L_ok : y148.left.ok sub120Knots samples sector148.right 0 131072 = true := axisJoin y148.left y148L_head y148LL_ok y148LR_ok
theorem y148_ok : y148.ok sub120Knots samples sector148.right 0 262144 = true := axisJoin y148 y148_head y148L_ok y148R_ok
theorem tiles148AAAACB_ok : tiles148AAAACB.ok sector148 12288 8192 4096 x148.left.left.left.left.right.right y148.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles148AAAACBA_ok tiles148AAAACBB_ok tiles148AAAACBC_ok tiles148AAAACBD_ok
theorem tiles148AAAAC_ok : tiles148AAAAC.ok sector148 8192 8192 8192 x148.left.left.left.left.right y148.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles148AAAACA_ok tiles148AAAACB_ok tiles148AAAACC_ok
theorem tiles148AAAA_ok : tiles148AAAA.ok sector148 0 0 16384 x148.left.left.left.left y148.left.left.left.left = true := diagJoin (by decide +kernel) tiles148AAAAA_ok tiles148AAAAB_ok tiles148AAAAC_ok
theorem tiles148AAAC_ok : tiles148AAAC.ok sector148 16384 16384 16384 x148.left.left.left.right y148.left.left.left.right = true := diagJoin (by decide +kernel) tiles148AAACA_ok tiles148AAACB_ok tiles148AAACC_ok
theorem tiles148AAA_ok : tiles148AAA.ok sector148 0 0 32768 x148.left.left.left y148.left.left.left = true := diagJoin (by decide +kernel) tiles148AAAA_ok tiles148AAAB_ok tiles148AAAC_ok
theorem tiles148AACB_ok : tiles148AACB.ok sector148 49152 32768 16384 x148.left.left.right.right y148.left.left.right.left = true := fullJoin (by decide +kernel) tiles148AACBA_ok tiles148AACBB_ok tiles148AACBC_ok tiles148AACBD_ok
theorem tiles148AAC_ok : tiles148AAC.ok sector148 32768 32768 32768 x148.left.left.right y148.left.left.right = true := diagJoin (by decide +kernel) tiles148AACA_ok tiles148AACB_ok tiles148AACC_ok
theorem tiles148AA_ok : tiles148AA.ok sector148 0 0 65536 x148.left.left y148.left.left = true := diagJoin (by decide +kernel) tiles148AAA_ok tiles148AAB_ok tiles148AAC_ok
theorem tiles148ABBB_ok : tiles148ABBB.ok sector148 65536 49152 16384 x148.left.right.left.left y148.left.left.right.right = true := fullJoin (by decide +kernel) tiles148ABBBA_ok tiles148ABBBB_ok tiles148ABBBC_ok tiles148ABBBD_ok
theorem tiles148ABB_ok : tiles148ABB.ok sector148 65536 32768 32768 x148.left.right.left y148.left.left.right = true := fullJoin (by decide +kernel) tiles148ABBA_ok tiles148ABBB_ok tiles148ABBC_ok tiles148ABBD_ok
theorem tiles148AB_ok : tiles148AB.ok sector148 65536 0 65536 x148.left.right y148.left.left = true := fullJoin (by decide +kernel) tiles148ABA_ok tiles148ABB_ok tiles148ABC_ok tiles148ABD_ok
theorem tiles148A_ok : tiles148A.ok sector148 0 0 131072 x148.left y148.left = true := diagJoin (by decide +kernel) tiles148AA_ok tiles148AB_ok tiles148AC_ok
theorem tiles148_ok : tiles148.ok sector148 0 0 262144 x148 y148 = true := diagJoin (by decide +kernel) tiles148A_ok tiles148B_ok tiles148C_ok
theorem x164LLLLLLL_ok : x164.left.left.left.left.left.left.left.ok sub120Knots samples sector164.left 0 2048 = true := axisJoin x164.left.left.left.left.left.left.left x164LLLLLLL_head x164LLLLLLLL_ok x164LLLLLLLR_ok
theorem x164LLLLLL_ok : x164.left.left.left.left.left.left.ok sub120Knots samples sector164.left 0 4096 = true := axisJoin x164.left.left.left.left.left.left x164LLLLLL_head x164LLLLLLL_ok x164LLLLLLR_ok
theorem x164LLLLL_ok : x164.left.left.left.left.left.ok sub120Knots samples sector164.left 0 8192 = true := axisJoin x164.left.left.left.left.left x164LLLLL_head x164LLLLLL_ok x164LLLLLR_ok
theorem x164LLLLRL_ok : x164.left.left.left.left.right.left.ok sub120Knots samples sector164.left 8192 4096 = true := axisJoin x164.left.left.left.left.right.left x164LLLLRL_head x164LLLLRLL_ok x164LLLLRLR_ok
theorem x164LLLLR_ok : x164.left.left.left.left.right.ok sub120Knots samples sector164.left 8192 8192 = true := axisJoin x164.left.left.left.left.right x164LLLLR_head x164LLLLRL_ok x164LLLLRR_ok
theorem x164LLLL_ok : x164.left.left.left.left.ok sub120Knots samples sector164.left 0 16384 = true := axisJoin x164.left.left.left.left x164LLLL_head x164LLLLL_ok x164LLLLR_ok
theorem x164LLLRL_ok : x164.left.left.left.right.left.ok sub120Knots samples sector164.left 16384 8192 = true := axisJoin x164.left.left.left.right.left x164LLLRL_head x164LLLRLL_ok x164LLLRLR_ok
theorem x164LLLR_ok : x164.left.left.left.right.ok sub120Knots samples sector164.left 16384 16384 = true := axisJoin x164.left.left.left.right x164LLLR_head x164LLLRL_ok x164LLLRR_ok
theorem x164LLL_ok : x164.left.left.left.ok sub120Knots samples sector164.left 0 32768 = true := axisJoin x164.left.left.left x164LLL_head x164LLLL_ok x164LLLR_ok
theorem x164LLRL_ok : x164.left.left.right.left.ok sub120Knots samples sector164.left 32768 16384 = true := axisJoin x164.left.left.right.left x164LLRL_head x164LLRLL_ok x164LLRLR_ok
theorem x164LLRR_ok : x164.left.left.right.right.ok sub120Knots samples sector164.left 49152 16384 = true := axisJoin x164.left.left.right.right x164LLRR_head x164LLRRL_ok x164LLRRR_ok
theorem x164LLR_ok : x164.left.left.right.ok sub120Knots samples sector164.left 32768 32768 = true := axisJoin x164.left.left.right x164LLR_head x164LLRL_ok x164LLRR_ok
theorem x164LL_ok : x164.left.left.ok sub120Knots samples sector164.left 0 65536 = true := axisJoin x164.left.left x164LL_head x164LLL_ok x164LLR_ok
theorem x164LRL_ok : x164.left.right.left.ok sub120Knots samples sector164.left 65536 32768 = true := axisJoin x164.left.right.left x164LRL_head x164LRLL_ok x164LRLR_ok
theorem x164LR_ok : x164.left.right.ok sub120Knots samples sector164.left 65536 65536 = true := axisJoin x164.left.right x164LR_head x164LRL_ok x164LRR_ok
theorem x164L_ok : x164.left.ok sub120Knots samples sector164.left 0 131072 = true := axisJoin x164.left x164L_head x164LL_ok x164LR_ok
theorem x164_ok : x164.ok sub120Knots samples sector164.left 0 262144 = true := axisJoin x164 x164_head x164L_ok x164R_ok
theorem y164LLLLLLL_ok : y164.left.left.left.left.left.left.left.ok sub120Knots samples sector164.right 0 2048 = true := axisJoin y164.left.left.left.left.left.left.left y164LLLLLLL_head y164LLLLLLLL_ok y164LLLLLLLR_ok
theorem y164LLLLLL_ok : y164.left.left.left.left.left.left.ok sub120Knots samples sector164.right 0 4096 = true := axisJoin y164.left.left.left.left.left.left y164LLLLLL_head y164LLLLLLL_ok y164LLLLLLR_ok
theorem y164LLLLL_ok : y164.left.left.left.left.left.ok sub120Knots samples sector164.right 0 8192 = true := axisJoin y164.left.left.left.left.left y164LLLLL_head y164LLLLLL_ok y164LLLLLR_ok
theorem y164LLLLRL_ok : y164.left.left.left.left.right.left.ok sub120Knots samples sector164.right 8192 4096 = true := axisJoin y164.left.left.left.left.right.left y164LLLLRL_head y164LLLLRLL_ok y164LLLLRLR_ok
theorem y164LLLLR_ok : y164.left.left.left.left.right.ok sub120Knots samples sector164.right 8192 8192 = true := axisJoin y164.left.left.left.left.right y164LLLLR_head y164LLLLRL_ok y164LLLLRR_ok
theorem y164LLLL_ok : y164.left.left.left.left.ok sub120Knots samples sector164.right 0 16384 = true := axisJoin y164.left.left.left.left y164LLLL_head y164LLLLL_ok y164LLLLR_ok
theorem y164LLLRL_ok : y164.left.left.left.right.left.ok sub120Knots samples sector164.right 16384 8192 = true := axisJoin y164.left.left.left.right.left y164LLLRL_head y164LLLRLL_ok y164LLLRLR_ok
theorem y164LLLR_ok : y164.left.left.left.right.ok sub120Knots samples sector164.right 16384 16384 = true := axisJoin y164.left.left.left.right y164LLLR_head y164LLLRL_ok y164LLLRR_ok
theorem y164LLL_ok : y164.left.left.left.ok sub120Knots samples sector164.right 0 32768 = true := axisJoin y164.left.left.left y164LLL_head y164LLLL_ok y164LLLR_ok
theorem y164LLRL_ok : y164.left.left.right.left.ok sub120Knots samples sector164.right 32768 16384 = true := axisJoin y164.left.left.right.left y164LLRL_head y164LLRLL_ok y164LLRLR_ok
theorem y164LLRR_ok : y164.left.left.right.right.ok sub120Knots samples sector164.right 49152 16384 = true := axisJoin y164.left.left.right.right y164LLRR_head y164LLRRL_ok y164LLRRR_ok
theorem y164LLR_ok : y164.left.left.right.ok sub120Knots samples sector164.right 32768 32768 = true := axisJoin y164.left.left.right y164LLR_head y164LLRL_ok y164LLRR_ok
theorem y164LL_ok : y164.left.left.ok sub120Knots samples sector164.right 0 65536 = true := axisJoin y164.left.left y164LL_head y164LLL_ok y164LLR_ok
theorem y164L_ok : y164.left.ok sub120Knots samples sector164.right 0 131072 = true := axisJoin y164.left y164L_head y164LL_ok y164LR_ok
theorem y164_ok : y164.ok sub120Knots samples sector164.right 0 262144 = true := axisJoin y164 y164_head y164L_ok y164R_ok
theorem tiles164AAAAC_ok : tiles164AAAAC.ok sector164 8192 8192 8192 x164.left.left.left.left.right y164.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles164AAAACA_ok tiles164AAAACB_ok tiles164AAAACC_ok
theorem tiles164AAAA_ok : tiles164AAAA.ok sector164 0 0 16384 x164.left.left.left.left y164.left.left.left.left = true := diagJoin (by decide +kernel) tiles164AAAAA_ok tiles164AAAAB_ok tiles164AAAAC_ok
theorem tiles164AAACA_ok : tiles164AAACA.ok sector164 16384 16384 8192 x164.left.left.left.right.left y164.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles164AAACAA_ok tiles164AAACAB_ok tiles164AAACAC_ok
theorem tiles164AAAC_ok : tiles164AAAC.ok sector164 16384 16384 16384 x164.left.left.left.right y164.left.left.left.right = true := diagJoin (by decide +kernel) tiles164AAACA_ok tiles164AAACB_ok tiles164AAACC_ok
theorem tiles164AAA_ok : tiles164AAA.ok sector164 0 0 32768 x164.left.left.left y164.left.left.left = true := diagJoin (by decide +kernel) tiles164AAAA_ok tiles164AAAB_ok tiles164AAAC_ok
theorem tiles164AACA_ok : tiles164AACA.ok sector164 32768 32768 16384 x164.left.left.right.left y164.left.left.right.left = true := diagJoin (by decide +kernel) tiles164AACAA_ok tiles164AACAB_ok tiles164AACAC_ok
theorem tiles164AACC_ok : tiles164AACC.ok sector164 49152 49152 16384 x164.left.left.right.right y164.left.left.right.right = true := diagJoin (by decide +kernel) tiles164AACCA_ok tiles164AACCB_ok tiles164AACCC_ok
theorem tiles164AAC_ok : tiles164AAC.ok sector164 32768 32768 32768 x164.left.left.right y164.left.left.right = true := diagJoin (by decide +kernel) tiles164AACA_ok tiles164AACB_ok tiles164AACC_ok
theorem tiles164AA_ok : tiles164AA.ok sector164 0 0 65536 x164.left.left y164.left.left = true := diagJoin (by decide +kernel) tiles164AAA_ok tiles164AAB_ok tiles164AAC_ok
theorem tiles164A_ok : tiles164A.ok sector164 0 0 131072 x164.left y164.left = true := diagJoin (by decide +kernel) tiles164AA_ok tiles164AB_ok tiles164AC_ok
theorem tiles164_ok : tiles164.ok sector164 0 0 262144 x164 y164 = true := diagJoin (by decide +kernel) tiles164A_ok tiles164B_ok tiles164C_ok
end PerdewSunFx.Sub120
