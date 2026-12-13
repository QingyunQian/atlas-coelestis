import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk9
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk31
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk47
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk64
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk80
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk103
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk122
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk141
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk157

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x9_ok : x9.ok sub120Knots samples sector9.left 0 262144 = true := axisJoin x9 x9_head x9L_ok x9R_ok
theorem x25LR_ok : x25.left.right.ok sub120Knots samples sector25.left 65536 65536 = true := axisJoin x25.left.right x25LR_head x25LRL_ok x25LRR_ok
theorem x25L_ok : x25.left.ok sub120Knots samples sector25.left 0 131072 = true := axisJoin x25.left x25L_head x25LL_ok x25LR_ok
theorem x25_ok : x25.ok sub120Knots samples sector25.left 0 262144 = true := axisJoin x25 x25_head x25L_ok x25R_ok
theorem tiles25A_ok : tiles25A.ok sector25 0 0 131072 x25.left y25.left = true := diagJoin (by decide +kernel) tiles25AA_ok tiles25AB_ok tiles25AC_ok
theorem tiles25_ok : tiles25.ok sector25 0 0 262144 x25 y25 = true := diagJoin (by decide +kernel) tiles25A_ok tiles25B_ok tiles25C_ok
theorem x41LRR_ok : x41.left.right.right.ok sub120Knots samples sector41.left 98304 32768 = true := axisJoin x41.left.right.right x41LRR_head x41LRRL_ok x41LRRR_ok
theorem x41LR_ok : x41.left.right.ok sub120Knots samples sector41.left 65536 65536 = true := axisJoin x41.left.right x41LR_head x41LRL_ok x41LRR_ok
theorem x41L_ok : x41.left.ok sub120Knots samples sector41.left 0 131072 = true := axisJoin x41.left x41L_head x41LL_ok x41LR_ok
theorem x41_ok : x41.ok sub120Knots samples sector41.left 0 262144 = true := axisJoin x41 x41_head x41L_ok x41R_ok
theorem tiles41AB_ok : tiles41AB.ok sector41 65536 0 65536 x41.left.right y41.left.left = true := fullJoin (by decide +kernel) tiles41ABA_ok tiles41ABB_ok tiles41ABC_ok tiles41ABD_ok
theorem tiles41A_ok : tiles41A.ok sector41 0 0 131072 x41.left y41.left = true := diagJoin (by decide +kernel) tiles41AA_ok tiles41AB_ok tiles41AC_ok
theorem tiles41_ok : tiles41.ok sector41 0 0 262144 x41 y41 = true := diagJoin (by decide +kernel) tiles41A_ok tiles41B_ok tiles41C_ok
theorem x57LLR_ok : x57.left.left.right.ok sub120Knots samples sector57.left 32768 32768 = true := axisJoin x57.left.left.right x57LLR_head x57LLRL_ok x57LLRR_ok
theorem x57LL_ok : x57.left.left.ok sub120Knots samples sector57.left 0 65536 = true := axisJoin x57.left.left x57LL_head x57LLL_ok x57LLR_ok
theorem x57LRL_ok : x57.left.right.left.ok sub120Knots samples sector57.left 65536 32768 = true := axisJoin x57.left.right.left x57LRL_head x57LRLL_ok x57LRLR_ok
theorem x57LRR_ok : x57.left.right.right.ok sub120Knots samples sector57.left 98304 32768 = true := axisJoin x57.left.right.right x57LRR_head x57LRRL_ok x57LRRR_ok
theorem x57LR_ok : x57.left.right.ok sub120Knots samples sector57.left 65536 65536 = true := axisJoin x57.left.right x57LR_head x57LRL_ok x57LRR_ok
theorem x57L_ok : x57.left.ok sub120Knots samples sector57.left 0 131072 = true := axisJoin x57.left x57L_head x57LL_ok x57LR_ok
theorem x57_ok : x57.ok sub120Knots samples sector57.left 0 262144 = true := axisJoin x57 x57_head x57L_ok x57R_ok
theorem y57LLL_ok : y57.left.left.left.ok sub120Knots samples sector57.right 0 32768 = true := axisJoin y57.left.left.left y57LLL_head y57LLLL_ok y57LLLR_ok
theorem y57LL_ok : y57.left.left.ok sub120Knots samples sector57.right 0 65536 = true := axisJoin y57.left.left y57LL_head y57LLL_ok y57LLR_ok
theorem y57L_ok : y57.left.ok sub120Knots samples sector57.right 0 131072 = true := axisJoin y57.left y57L_head y57LL_ok y57LR_ok
theorem y57_ok : y57.ok sub120Knots samples sector57.right 0 262144 = true := axisJoin y57 y57_head y57L_ok y57R_ok
theorem tiles57AB_ok : tiles57AB.ok sector57 65536 0 65536 x57.left.right y57.left.left = true := fullJoin (by decide +kernel) tiles57ABA_ok tiles57ABB_ok tiles57ABC_ok tiles57ABD_ok
theorem tiles57A_ok : tiles57A.ok sector57 0 0 131072 x57.left y57.left = true := diagJoin (by decide +kernel) tiles57AA_ok tiles57AB_ok tiles57AC_ok
theorem tiles57_ok : tiles57.ok sector57 0 0 262144 x57 y57 = true := diagJoin (by decide +kernel) tiles57A_ok tiles57B_ok tiles57C_ok
theorem x73LLR_ok : x73.left.left.right.ok sub120Knots samples sector73.left 32768 32768 = true := axisJoin x73.left.left.right x73LLR_head x73LLRL_ok x73LLRR_ok
theorem x73LL_ok : x73.left.left.ok sub120Knots samples sector73.left 0 65536 = true := axisJoin x73.left.left x73LL_head x73LLL_ok x73LLR_ok
theorem x73LRL_ok : x73.left.right.left.ok sub120Knots samples sector73.left 65536 32768 = true := axisJoin x73.left.right.left x73LRL_head x73LRLL_ok x73LRLR_ok
theorem x73LRR_ok : x73.left.right.right.ok sub120Knots samples sector73.left 98304 32768 = true := axisJoin x73.left.right.right x73LRR_head x73LRRL_ok x73LRRR_ok
theorem x73LR_ok : x73.left.right.ok sub120Knots samples sector73.left 65536 65536 = true := axisJoin x73.left.right x73LR_head x73LRL_ok x73LRR_ok
theorem x73L_ok : x73.left.ok sub120Knots samples sector73.left 0 131072 = true := axisJoin x73.left x73L_head x73LL_ok x73LR_ok
theorem x73_ok : x73.ok sub120Knots samples sector73.left 0 262144 = true := axisJoin x73 x73_head x73L_ok x73R_ok
theorem y73LLL_ok : y73.left.left.left.ok sub120Knots samples sector73.right 0 32768 = true := axisJoin y73.left.left.left y73LLL_head y73LLLL_ok y73LLLR_ok
theorem y73LL_ok : y73.left.left.ok sub120Knots samples sector73.right 0 65536 = true := axisJoin y73.left.left y73LL_head y73LLL_ok y73LLR_ok
theorem y73L_ok : y73.left.ok sub120Knots samples sector73.right 0 131072 = true := axisJoin y73.left y73L_head y73LL_ok y73LR_ok
theorem y73_ok : y73.ok sub120Knots samples sector73.right 0 262144 = true := axisJoin y73 y73_head y73L_ok y73R_ok
theorem tiles73AAB_ok : tiles73AAB.ok sector73 32768 0 32768 x73.left.left.right y73.left.left.left = true := fullJoin (by decide +kernel) tiles73AABA_ok tiles73AABB_ok tiles73AABC_ok tiles73AABD_ok
theorem tiles73AA_ok : tiles73AA.ok sector73 0 0 65536 x73.left.left y73.left.left = true := diagJoin (by decide +kernel) tiles73AAA_ok tiles73AAB_ok tiles73AAC_ok
theorem tiles73AB_ok : tiles73AB.ok sector73 65536 0 65536 x73.left.right y73.left.left = true := fullJoin (by decide +kernel) tiles73ABA_ok tiles73ABB_ok tiles73ABC_ok tiles73ABD_ok
theorem tiles73A_ok : tiles73A.ok sector73 0 0 131072 x73.left y73.left = true := diagJoin (by decide +kernel) tiles73AA_ok tiles73AB_ok tiles73AC_ok
theorem tiles73_ok : tiles73.ok sector73 0 0 262144 x73 y73 = true := diagJoin (by decide +kernel) tiles73A_ok tiles73B_ok tiles73C_ok
theorem x89LLLRR_ok : x89.left.left.left.right.right.ok sub120Knots samples sector89.left 24576 8192 = true := axisJoin x89.left.left.left.right.right x89LLLRR_head x89LLLRRL_ok x89LLLRRR_ok
theorem x89LLLR_ok : x89.left.left.left.right.ok sub120Knots samples sector89.left 16384 16384 = true := axisJoin x89.left.left.left.right x89LLLR_head x89LLLRL_ok x89LLLRR_ok
theorem x89LLL_ok : x89.left.left.left.ok sub120Knots samples sector89.left 0 32768 = true := axisJoin x89.left.left.left x89LLL_head x89LLLL_ok x89LLLR_ok
theorem x89LLRL_ok : x89.left.left.right.left.ok sub120Knots samples sector89.left 32768 16384 = true := axisJoin x89.left.left.right.left x89LLRL_head x89LLRLL_ok x89LLRLR_ok
theorem x89LLR_ok : x89.left.left.right.ok sub120Knots samples sector89.left 32768 32768 = true := axisJoin x89.left.left.right x89LLR_head x89LLRL_ok x89LLRR_ok
theorem x89LL_ok : x89.left.left.ok sub120Knots samples sector89.left 0 65536 = true := axisJoin x89.left.left x89LL_head x89LLL_ok x89LLR_ok
theorem x89LRLR_ok : x89.left.right.left.right.ok sub120Knots samples sector89.left 81920 16384 = true := axisJoin x89.left.right.left.right x89LRLR_head x89LRLRL_ok x89LRLRR_ok
theorem x89LRL_ok : x89.left.right.left.ok sub120Knots samples sector89.left 65536 32768 = true := axisJoin x89.left.right.left x89LRL_head x89LRLL_ok x89LRLR_ok
theorem x89LRRL_ok : x89.left.right.right.left.ok sub120Knots samples sector89.left 98304 16384 = true := axisJoin x89.left.right.right.left x89LRRL_head x89LRRLL_ok x89LRRLR_ok
theorem x89LRR_ok : x89.left.right.right.ok sub120Knots samples sector89.left 98304 32768 = true := axisJoin x89.left.right.right x89LRR_head x89LRRL_ok x89LRRR_ok
theorem x89LR_ok : x89.left.right.ok sub120Knots samples sector89.left 65536 65536 = true := axisJoin x89.left.right x89LR_head x89LRL_ok x89LRR_ok
theorem x89L_ok : x89.left.ok sub120Knots samples sector89.left 0 131072 = true := axisJoin x89.left x89L_head x89LL_ok x89LR_ok
theorem x89_ok : x89.ok sub120Knots samples sector89.left 0 262144 = true := axisJoin x89 x89_head x89L_ok x89R_ok
theorem y89LLLLR_ok : y89.left.left.left.left.right.ok sub120Knots samples sector89.right 8192 8192 = true := axisJoin y89.left.left.left.left.right y89LLLLR_head y89LLLLRL_ok y89LLLLRR_ok
theorem y89LLLL_ok : y89.left.left.left.left.ok sub120Knots samples sector89.right 0 16384 = true := axisJoin y89.left.left.left.left y89LLLL_head y89LLLLL_ok y89LLLLR_ok
theorem y89LLLR_ok : y89.left.left.left.right.ok sub120Knots samples sector89.right 16384 16384 = true := axisJoin y89.left.left.left.right y89LLLR_head y89LLLRL_ok y89LLLRR_ok
theorem y89LLL_ok : y89.left.left.left.ok sub120Knots samples sector89.right 0 32768 = true := axisJoin y89.left.left.left y89LLL_head y89LLLL_ok y89LLLR_ok
theorem y89LL_ok : y89.left.left.ok sub120Knots samples sector89.right 0 65536 = true := axisJoin y89.left.left y89LL_head y89LLL_ok y89LLR_ok
theorem y89L_ok : y89.left.ok sub120Knots samples sector89.right 0 131072 = true := axisJoin y89.left y89L_head y89LL_ok y89LR_ok
theorem y89_ok : y89.ok sub120Knots samples sector89.right 0 262144 = true := axisJoin y89 y89_head y89L_ok y89R_ok
theorem tiles89AAB_ok : tiles89AAB.ok sector89 32768 0 32768 x89.left.left.right y89.left.left.left = true := fullJoin (by decide +kernel) tiles89AABA_ok tiles89AABB_ok tiles89AABC_ok tiles89AABD_ok
theorem tiles89AA_ok : tiles89AA.ok sector89 0 0 65536 x89.left.left y89.left.left = true := diagJoin (by decide +kernel) tiles89AAA_ok tiles89AAB_ok tiles89AAC_ok
theorem tiles89ABA_ok : tiles89ABA.ok sector89 65536 0 32768 x89.left.right.left y89.left.left.left = true := fullJoin (by decide +kernel) tiles89ABAA_ok tiles89ABAB_ok tiles89ABAC_ok tiles89ABAD_ok
theorem tiles89ABDA_ok : tiles89ABDA.ok sector89 98304 32768 16384 x89.left.right.right.left y89.left.left.right.left = true := fullJoin (by decide +kernel) tiles89ABDAA_ok tiles89ABDAB_ok tiles89ABDAC_ok tiles89ABDAD_ok
theorem tiles89ABD_ok : tiles89ABD.ok sector89 98304 32768 32768 x89.left.right.right y89.left.left.right = true := fullJoin (by decide +kernel) tiles89ABDA_ok tiles89ABDB_ok tiles89ABDC_ok tiles89ABDD_ok
theorem tiles89AB_ok : tiles89AB.ok sector89 65536 0 65536 x89.left.right y89.left.left = true := fullJoin (by decide +kernel) tiles89ABA_ok tiles89ABB_ok tiles89ABC_ok tiles89ABD_ok
theorem tiles89A_ok : tiles89A.ok sector89 0 0 131072 x89.left y89.left = true := diagJoin (by decide +kernel) tiles89AA_ok tiles89AB_ok tiles89AC_ok
theorem tiles89_ok : tiles89.ok sector89 0 0 262144 x89 y89 = true := diagJoin (by decide +kernel) tiles89A_ok tiles89B_ok tiles89C_ok
theorem x105LLLRL_ok : x105.left.left.left.right.left.ok sub120Knots samples sector105.left 16384 8192 = true := axisJoin x105.left.left.left.right.left x105LLLRL_head x105LLLRLL_ok x105LLLRLR_ok
theorem x105LLLRR_ok : x105.left.left.left.right.right.ok sub120Knots samples sector105.left 24576 8192 = true := axisJoin x105.left.left.left.right.right x105LLLRR_head x105LLLRRL_ok x105LLLRRR_ok
theorem x105LLLR_ok : x105.left.left.left.right.ok sub120Knots samples sector105.left 16384 16384 = true := axisJoin x105.left.left.left.right x105LLLR_head x105LLLRL_ok x105LLLRR_ok
theorem x105LLL_ok : x105.left.left.left.ok sub120Knots samples sector105.left 0 32768 = true := axisJoin x105.left.left.left x105LLL_head x105LLLL_ok x105LLLR_ok
theorem x105LLRL_ok : x105.left.left.right.left.ok sub120Knots samples sector105.left 32768 16384 = true := axisJoin x105.left.left.right.left x105LLRL_head x105LLRLL_ok x105LLRLR_ok
theorem x105LLRR_ok : x105.left.left.right.right.ok sub120Knots samples sector105.left 49152 16384 = true := axisJoin x105.left.left.right.right x105LLRR_head x105LLRRL_ok x105LLRRR_ok
theorem x105LLR_ok : x105.left.left.right.ok sub120Knots samples sector105.left 32768 32768 = true := axisJoin x105.left.left.right x105LLR_head x105LLRL_ok x105LLRR_ok
theorem x105LL_ok : x105.left.left.ok sub120Knots samples sector105.left 0 65536 = true := axisJoin x105.left.left x105LL_head x105LLL_ok x105LLR_ok
theorem x105LRLL_ok : x105.left.right.left.left.ok sub120Knots samples sector105.left 65536 16384 = true := axisJoin x105.left.right.left.left x105LRLL_head x105LRLLL_ok x105LRLLR_ok
theorem x105LRLR_ok : x105.left.right.left.right.ok sub120Knots samples sector105.left 81920 16384 = true := axisJoin x105.left.right.left.right x105LRLR_head x105LRLRL_ok x105LRLRR_ok
theorem x105LRL_ok : x105.left.right.left.ok sub120Knots samples sector105.left 65536 32768 = true := axisJoin x105.left.right.left x105LRL_head x105LRLL_ok x105LRLR_ok
theorem x105LRR_ok : x105.left.right.right.ok sub120Knots samples sector105.left 98304 32768 = true := axisJoin x105.left.right.right x105LRR_head x105LRRL_ok x105LRRR_ok
theorem x105LR_ok : x105.left.right.ok sub120Knots samples sector105.left 65536 65536 = true := axisJoin x105.left.right x105LR_head x105LRL_ok x105LRR_ok
theorem x105L_ok : x105.left.ok sub120Knots samples sector105.left 0 131072 = true := axisJoin x105.left x105L_head x105LL_ok x105LR_ok
theorem x105_ok : x105.ok sub120Knots samples sector105.left 0 262144 = true := axisJoin x105 x105_head x105L_ok x105R_ok
theorem y105LLLLR_ok : y105.left.left.left.left.right.ok sub120Knots samples sector105.right 8192 8192 = true := axisJoin y105.left.left.left.left.right y105LLLLR_head y105LLLLRL_ok y105LLLLRR_ok
theorem y105LLLL_ok : y105.left.left.left.left.ok sub120Knots samples sector105.right 0 16384 = true := axisJoin y105.left.left.left.left y105LLLL_head y105LLLLL_ok y105LLLLR_ok
theorem y105LLLR_ok : y105.left.left.left.right.ok sub120Knots samples sector105.right 16384 16384 = true := axisJoin y105.left.left.left.right y105LLLR_head y105LLLRL_ok y105LLLRR_ok
theorem y105LLL_ok : y105.left.left.left.ok sub120Knots samples sector105.right 0 32768 = true := axisJoin y105.left.left.left y105LLL_head y105LLLL_ok y105LLLR_ok
theorem y105LLRL_ok : y105.left.left.right.left.ok sub120Knots samples sector105.right 32768 16384 = true := axisJoin y105.left.left.right.left y105LLRL_head y105LLRLL_ok y105LLRLR_ok
theorem y105LLR_ok : y105.left.left.right.ok sub120Knots samples sector105.right 32768 32768 = true := axisJoin y105.left.left.right y105LLR_head y105LLRL_ok y105LLRR_ok
theorem y105LL_ok : y105.left.left.ok sub120Knots samples sector105.right 0 65536 = true := axisJoin y105.left.left y105LL_head y105LLL_ok y105LLR_ok
theorem y105L_ok : y105.left.ok sub120Knots samples sector105.right 0 131072 = true := axisJoin y105.left y105L_head y105LL_ok y105LR_ok
theorem y105_ok : y105.ok sub120Knots samples sector105.right 0 262144 = true := axisJoin y105 y105_head y105L_ok y105R_ok
theorem tiles105AAAB_ok : tiles105AAAB.ok sector105 16384 0 16384 x105.left.left.left.right y105.left.left.left.left = true := fullJoin (by decide +kernel) tiles105AAABA_ok tiles105AAABB_ok tiles105AAABC_ok tiles105AAABD_ok
theorem tiles105AAA_ok : tiles105AAA.ok sector105 0 0 32768 x105.left.left.left y105.left.left.left = true := diagJoin (by decide +kernel) tiles105AAAA_ok tiles105AAAB_ok tiles105AAAC_ok
theorem tiles105AABD_ok : tiles105AABD.ok sector105 49152 16384 16384 x105.left.left.right.right y105.left.left.left.right = true := fullJoin (by decide +kernel) tiles105AABDA_ok tiles105AABDB_ok tiles105AABDC_ok tiles105AABDD_ok
theorem tiles105AAB_ok : tiles105AAB.ok sector105 32768 0 32768 x105.left.left.right y105.left.left.left = true := fullJoin (by decide +kernel) tiles105AABA_ok tiles105AABB_ok tiles105AABC_ok tiles105AABD_ok
theorem tiles105AA_ok : tiles105AA.ok sector105 0 0 65536 x105.left.left y105.left.left = true := diagJoin (by decide +kernel) tiles105AAA_ok tiles105AAB_ok tiles105AAC_ok
theorem tiles105ABBC_ok : tiles105ABBC.ok sector105 81920 32768 16384 x105.left.right.left.right y105.left.left.right.left = true := fullJoin (by decide +kernel) tiles105ABBCA_ok tiles105ABBCB_ok tiles105ABBCC_ok tiles105ABBCD_ok
theorem tiles105ABB_ok : tiles105ABB.ok sector105 65536 32768 32768 x105.left.right.left y105.left.left.right = true := fullJoin (by decide +kernel) tiles105ABBA_ok tiles105ABBB_ok tiles105ABBC_ok tiles105ABBD_ok
theorem tiles105AB_ok : tiles105AB.ok sector105 65536 0 65536 x105.left.right y105.left.left = true := fullJoin (by decide +kernel) tiles105ABA_ok tiles105ABB_ok tiles105ABC_ok tiles105ABD_ok
theorem tiles105A_ok : tiles105A.ok sector105 0 0 131072 x105.left y105.left = true := diagJoin (by decide +kernel) tiles105AA_ok tiles105AB_ok tiles105AC_ok
theorem tiles105_ok : tiles105.ok sector105 0 0 262144 x105 y105 = true := diagJoin (by decide +kernel) tiles105A_ok tiles105B_ok tiles105C_ok
theorem x121LLLRLL_ok : x121.left.left.left.right.left.left.ok sub120Knots samples sector121.left 16384 4096 = true := axisJoin x121.left.left.left.right.left.left x121LLLRLL_head x121LLLRLLL_ok x121LLLRLLR_ok
theorem x121LLLRL_ok : x121.left.left.left.right.left.ok sub120Knots samples sector121.left 16384 8192 = true := axisJoin x121.left.left.left.right.left x121LLLRL_head x121LLLRLL_ok x121LLLRLR_ok
theorem x121LLLR_ok : x121.left.left.left.right.ok sub120Knots samples sector121.left 16384 16384 = true := axisJoin x121.left.left.left.right x121LLLR_head x121LLLRL_ok x121LLLRR_ok
theorem x121LLL_ok : x121.left.left.left.ok sub120Knots samples sector121.left 0 32768 = true := axisJoin x121.left.left.left x121LLL_head x121LLLL_ok x121LLLR_ok
theorem x121LLRL_ok : x121.left.left.right.left.ok sub120Knots samples sector121.left 32768 16384 = true := axisJoin x121.left.left.right.left x121LLRL_head x121LLRLL_ok x121LLRLR_ok
theorem x121LLRR_ok : x121.left.left.right.right.ok sub120Knots samples sector121.left 49152 16384 = true := axisJoin x121.left.left.right.right x121LLRR_head x121LLRRL_ok x121LLRRR_ok
theorem x121LLR_ok : x121.left.left.right.ok sub120Knots samples sector121.left 32768 32768 = true := axisJoin x121.left.left.right x121LLR_head x121LLRL_ok x121LLRR_ok
theorem x121LL_ok : x121.left.left.ok sub120Knots samples sector121.left 0 65536 = true := axisJoin x121.left.left x121LL_head x121LLL_ok x121LLR_ok
theorem x121LRLL_ok : x121.left.right.left.left.ok sub120Knots samples sector121.left 65536 16384 = true := axisJoin x121.left.right.left.left x121LRLL_head x121LRLLL_ok x121LRLLR_ok
theorem x121LRLR_ok : x121.left.right.left.right.ok sub120Knots samples sector121.left 81920 16384 = true := axisJoin x121.left.right.left.right x121LRLR_head x121LRLRL_ok x121LRLRR_ok
theorem x121LRL_ok : x121.left.right.left.ok sub120Knots samples sector121.left 65536 32768 = true := axisJoin x121.left.right.left x121LRL_head x121LRLL_ok x121LRLR_ok
theorem x121LR_ok : x121.left.right.ok sub120Knots samples sector121.left 65536 65536 = true := axisJoin x121.left.right x121LR_head x121LRL_ok x121LRR_ok
theorem x121L_ok : x121.left.ok sub120Knots samples sector121.left 0 131072 = true := axisJoin x121.left x121L_head x121LL_ok x121LR_ok
theorem x121_ok : x121.ok sub120Knots samples sector121.left 0 262144 = true := axisJoin x121 x121_head x121L_ok x121R_ok
theorem y121LLLLRL_ok : y121.left.left.left.left.right.left.ok sub120Knots samples sector121.right 8192 4096 = true := axisJoin y121.left.left.left.left.right.left y121LLLLRL_head y121LLLLRLL_ok y121LLLLRLR_ok
theorem y121LLLLR_ok : y121.left.left.left.left.right.ok sub120Knots samples sector121.right 8192 8192 = true := axisJoin y121.left.left.left.left.right y121LLLLR_head y121LLLLRL_ok y121LLLLRR_ok
theorem y121LLLL_ok : y121.left.left.left.left.ok sub120Knots samples sector121.right 0 16384 = true := axisJoin y121.left.left.left.left y121LLLL_head y121LLLLL_ok y121LLLLR_ok
theorem y121LLLR_ok : y121.left.left.left.right.ok sub120Knots samples sector121.right 16384 16384 = true := axisJoin y121.left.left.left.right y121LLLR_head y121LLLRL_ok y121LLLRR_ok
theorem y121LLL_ok : y121.left.left.left.ok sub120Knots samples sector121.right 0 32768 = true := axisJoin y121.left.left.left y121LLL_head y121LLLL_ok y121LLLR_ok
theorem y121LLRL_ok : y121.left.left.right.left.ok sub120Knots samples sector121.right 32768 16384 = true := axisJoin y121.left.left.right.left y121LLRL_head y121LLRLL_ok y121LLRLR_ok
theorem y121LLR_ok : y121.left.left.right.ok sub120Knots samples sector121.right 32768 32768 = true := axisJoin y121.left.left.right y121LLR_head y121LLRL_ok y121LLRR_ok
theorem y121LL_ok : y121.left.left.ok sub120Knots samples sector121.right 0 65536 = true := axisJoin y121.left.left y121LL_head y121LLL_ok y121LLR_ok
theorem y121L_ok : y121.left.ok sub120Knots samples sector121.right 0 131072 = true := axisJoin y121.left y121L_head y121LL_ok y121LR_ok
theorem y121_ok : y121.ok sub120Knots samples sector121.right 0 262144 = true := axisJoin y121 y121_head y121L_ok y121R_ok
theorem tiles121AAABB_ok : tiles121AAABB.ok sector121 16384 8192 8192 x121.left.left.left.right.left y121.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles121AAABBA_ok tiles121AAABBB_ok tiles121AAABBC_ok tiles121AAABBD_ok
theorem tiles121AAAB_ok : tiles121AAAB.ok sector121 16384 0 16384 x121.left.left.left.right y121.left.left.left.left = true := fullJoin (by decide +kernel) tiles121AAABA_ok tiles121AAABB_ok tiles121AAABC_ok tiles121AAABD_ok
theorem tiles121AAA_ok : tiles121AAA.ok sector121 0 0 32768 x121.left.left.left y121.left.left.left = true := diagJoin (by decide +kernel) tiles121AAAA_ok tiles121AAAB_ok tiles121AAAC_ok
theorem tiles121AABB_ok : tiles121AABB.ok sector121 32768 16384 16384 x121.left.left.right.left y121.left.left.left.right = true := fullJoin (by decide +kernel) tiles121AABBA_ok tiles121AABBB_ok tiles121AABBC_ok tiles121AABBD_ok
theorem tiles121AAB_ok : tiles121AAB.ok sector121 32768 0 32768 x121.left.left.right y121.left.left.left = true := fullJoin (by decide +kernel) tiles121AABA_ok tiles121AABB_ok tiles121AABC_ok tiles121AABD_ok
theorem tiles121AA_ok : tiles121AA.ok sector121 0 0 65536 x121.left.left y121.left.left = true := diagJoin (by decide +kernel) tiles121AAA_ok tiles121AAB_ok tiles121AAC_ok
theorem tiles121ABBA_ok : tiles121ABBA.ok sector121 65536 32768 16384 x121.left.right.left.left y121.left.left.right.left = true := fullJoin (by decide +kernel) tiles121ABBAA_ok tiles121ABBAB_ok tiles121ABBAC_ok tiles121ABBAD_ok
theorem tiles121ABB_ok : tiles121ABB.ok sector121 65536 32768 32768 x121.left.right.left y121.left.left.right = true := fullJoin (by decide +kernel) tiles121ABBA_ok tiles121ABBB_ok tiles121ABBC_ok tiles121ABBD_ok
theorem tiles121AB_ok : tiles121AB.ok sector121 65536 0 65536 x121.left.right y121.left.left = true := fullJoin (by decide +kernel) tiles121ABA_ok tiles121ABB_ok tiles121ABC_ok tiles121ABD_ok
theorem tiles121A_ok : tiles121A.ok sector121 0 0 131072 x121.left y121.left = true := diagJoin (by decide +kernel) tiles121AA_ok tiles121AB_ok tiles121AC_ok
theorem tiles121_ok : tiles121.ok sector121 0 0 262144 x121 y121 = true := diagJoin (by decide +kernel) tiles121A_ok tiles121B_ok tiles121C_ok
theorem x137LLLLRRR_ok : x137.left.left.left.left.right.right.right.ok sub120Knots samples sector137.left 14336 2048 = true := axisJoin x137.left.left.left.left.right.right.right x137LLLLRRR_head x137LLLLRRRL_ok x137LLLLRRRR_ok
theorem x137LLLLRR_ok : x137.left.left.left.left.right.right.ok sub120Knots samples sector137.left 12288 4096 = true := axisJoin x137.left.left.left.left.right.right x137LLLLRR_head x137LLLLRRL_ok x137LLLLRRR_ok
theorem x137LLLLR_ok : x137.left.left.left.left.right.ok sub120Knots samples sector137.left 8192 8192 = true := axisJoin x137.left.left.left.left.right x137LLLLR_head x137LLLLRL_ok x137LLLLRR_ok
theorem x137LLLL_ok : x137.left.left.left.left.ok sub120Knots samples sector137.left 0 16384 = true := axisJoin x137.left.left.left.left x137LLLL_head x137LLLLL_ok x137LLLLR_ok
theorem x137LLLRL_ok : x137.left.left.left.right.left.ok sub120Knots samples sector137.left 16384 8192 = true := axisJoin x137.left.left.left.right.left x137LLLRL_head x137LLLRLL_ok x137LLLRLR_ok
theorem x137LLLR_ok : x137.left.left.left.right.ok sub120Knots samples sector137.left 16384 16384 = true := axisJoin x137.left.left.left.right x137LLLR_head x137LLLRL_ok x137LLLRR_ok
theorem x137LLL_ok : x137.left.left.left.ok sub120Knots samples sector137.left 0 32768 = true := axisJoin x137.left.left.left x137LLL_head x137LLLL_ok x137LLLR_ok
theorem x137LLRL_ok : x137.left.left.right.left.ok sub120Knots samples sector137.left 32768 16384 = true := axisJoin x137.left.left.right.left x137LLRL_head x137LLRLL_ok x137LLRLR_ok
theorem x137LLRRR_ok : x137.left.left.right.right.right.ok sub120Knots samples sector137.left 57344 8192 = true := axisJoin x137.left.left.right.right.right x137LLRRR_head x137LLRRRL_ok x137LLRRRR_ok
theorem x137LLRR_ok : x137.left.left.right.right.ok sub120Knots samples sector137.left 49152 16384 = true := axisJoin x137.left.left.right.right x137LLRR_head x137LLRRL_ok x137LLRRR_ok
theorem x137LLR_ok : x137.left.left.right.ok sub120Knots samples sector137.left 32768 32768 = true := axisJoin x137.left.left.right x137LLR_head x137LLRL_ok x137LLRR_ok
theorem x137LL_ok : x137.left.left.ok sub120Knots samples sector137.left 0 65536 = true := axisJoin x137.left.left x137LL_head x137LLL_ok x137LLR_ok
theorem x137LRLL_ok : x137.left.right.left.left.ok sub120Knots samples sector137.left 65536 16384 = true := axisJoin x137.left.right.left.left x137LRLL_head x137LRLLL_ok x137LRLLR_ok
theorem x137LRL_ok : x137.left.right.left.ok sub120Knots samples sector137.left 65536 32768 = true := axisJoin x137.left.right.left x137LRL_head x137LRLL_ok x137LRLR_ok
theorem x137LR_ok : x137.left.right.ok sub120Knots samples sector137.left 65536 65536 = true := axisJoin x137.left.right x137LR_head x137LRL_ok x137LRR_ok
theorem x137L_ok : x137.left.ok sub120Knots samples sector137.left 0 131072 = true := axisJoin x137.left x137L_head x137LL_ok x137LR_ok
theorem x137_ok : x137.ok sub120Knots samples sector137.left 0 262144 = true := axisJoin x137 x137_head x137L_ok x137R_ok
theorem y137LLLLRLR_ok : y137.left.left.left.left.right.left.right.ok sub120Knots samples sector137.right 10240 2048 = true := axisJoin y137.left.left.left.left.right.left.right y137LLLLRLR_head y137LLLLRLRL_ok y137LLLLRLRR_ok
theorem y137LLLLRL_ok : y137.left.left.left.left.right.left.ok sub120Knots samples sector137.right 8192 4096 = true := axisJoin y137.left.left.left.left.right.left y137LLLLRL_head y137LLLLRLL_ok y137LLLLRLR_ok
theorem y137LLLLR_ok : y137.left.left.left.left.right.ok sub120Knots samples sector137.right 8192 8192 = true := axisJoin y137.left.left.left.left.right y137LLLLR_head y137LLLLRL_ok y137LLLLRR_ok
theorem y137LLLL_ok : y137.left.left.left.left.ok sub120Knots samples sector137.right 0 16384 = true := axisJoin y137.left.left.left.left y137LLLL_head y137LLLLL_ok y137LLLLR_ok
theorem y137LLLR_ok : y137.left.left.left.right.ok sub120Knots samples sector137.right 16384 16384 = true := axisJoin y137.left.left.left.right y137LLLR_head y137LLLRL_ok y137LLLRR_ok
theorem y137LLL_ok : y137.left.left.left.ok sub120Knots samples sector137.right 0 32768 = true := axisJoin y137.left.left.left y137LLL_head y137LLLL_ok y137LLLR_ok
theorem y137LLRL_ok : y137.left.left.right.left.ok sub120Knots samples sector137.right 32768 16384 = true := axisJoin y137.left.left.right.left y137LLRL_head y137LLRLL_ok y137LLRLR_ok
theorem y137LLR_ok : y137.left.left.right.ok sub120Knots samples sector137.right 32768 32768 = true := axisJoin y137.left.left.right y137LLR_head y137LLRL_ok y137LLRR_ok
theorem y137LL_ok : y137.left.left.ok sub120Knots samples sector137.right 0 65536 = true := axisJoin y137.left.left y137LL_head y137LLL_ok y137LLR_ok
theorem y137L_ok : y137.left.ok sub120Knots samples sector137.right 0 131072 = true := axisJoin y137.left y137L_head y137LL_ok y137LR_ok
theorem y137_ok : y137.ok sub120Knots samples sector137.right 0 262144 = true := axisJoin y137 y137_head y137L_ok y137R_ok
theorem tiles137AAAACB_ok : tiles137AAAACB.ok sector137 12288 8192 4096 x137.left.left.left.left.right.right y137.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles137AAAACBA_ok tiles137AAAACBB_ok tiles137AAAACBC_ok tiles137AAAACBD_ok
theorem tiles137AAAAC_ok : tiles137AAAAC.ok sector137 8192 8192 8192 x137.left.left.left.left.right y137.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles137AAAACA_ok tiles137AAAACB_ok tiles137AAAACC_ok
theorem tiles137AAAA_ok : tiles137AAAA.ok sector137 0 0 16384 x137.left.left.left.left y137.left.left.left.left = true := diagJoin (by decide +kernel) tiles137AAAAA_ok tiles137AAAAB_ok tiles137AAAAC_ok
theorem tiles137AAA_ok : tiles137AAA.ok sector137 0 0 32768 x137.left.left.left y137.left.left.left = true := diagJoin (by decide +kernel) tiles137AAAA_ok tiles137AAAB_ok tiles137AAAC_ok
theorem tiles137AABB_ok : tiles137AABB.ok sector137 32768 16384 16384 x137.left.left.right.left y137.left.left.left.right = true := fullJoin (by decide +kernel) tiles137AABBA_ok tiles137AABBB_ok tiles137AABBC_ok tiles137AABBD_ok
theorem tiles137AAB_ok : tiles137AAB.ok sector137 32768 0 32768 x137.left.left.right y137.left.left.left = true := fullJoin (by decide +kernel) tiles137AABA_ok tiles137AABB_ok tiles137AABC_ok tiles137AABD_ok
theorem tiles137AACB_ok : tiles137AACB.ok sector137 49152 32768 16384 x137.left.left.right.right y137.left.left.right.left = true := fullJoin (by decide +kernel) tiles137AACBA_ok tiles137AACBB_ok tiles137AACBC_ok tiles137AACBD_ok
theorem tiles137AAC_ok : tiles137AAC.ok sector137 32768 32768 32768 x137.left.left.right y137.left.left.right = true := diagJoin (by decide +kernel) tiles137AACA_ok tiles137AACB_ok tiles137AACC_ok
theorem tiles137AA_ok : tiles137AA.ok sector137 0 0 65536 x137.left.left y137.left.left = true := diagJoin (by decide +kernel) tiles137AAA_ok tiles137AAB_ok tiles137AAC_ok
theorem tiles137ABB_ok : tiles137ABB.ok sector137 65536 32768 32768 x137.left.right.left y137.left.left.right = true := fullJoin (by decide +kernel) tiles137ABBA_ok tiles137ABBB_ok tiles137ABBC_ok tiles137ABBD_ok
theorem tiles137AB_ok : tiles137AB.ok sector137 65536 0 65536 x137.left.right y137.left.left = true := fullJoin (by decide +kernel) tiles137ABA_ok tiles137ABB_ok tiles137ABC_ok tiles137ABD_ok
theorem tiles137A_ok : tiles137A.ok sector137 0 0 131072 x137.left y137.left = true := diagJoin (by decide +kernel) tiles137AA_ok tiles137AB_ok tiles137AC_ok
theorem tiles137_ok : tiles137.ok sector137 0 0 262144 x137 y137 = true := diagJoin (by decide +kernel) tiles137A_ok tiles137B_ok tiles137C_ok
theorem x153LLLLL_ok : x153.left.left.left.left.left.ok sub120Knots samples sector153.left 0 8192 = true := axisJoin x153.left.left.left.left.left x153LLLLL_head x153LLLLLL_ok x153LLLLLR_ok
theorem x153LLLLRRL_ok : x153.left.left.left.left.right.right.left.ok sub120Knots samples sector153.left 12288 2048 = true := axisJoin x153.left.left.left.left.right.right.left x153LLLLRRL_head x153LLLLRRLL_ok x153LLLLRRLR_ok
theorem x153LLLLRR_ok : x153.left.left.left.left.right.right.ok sub120Knots samples sector153.left 12288 4096 = true := axisJoin x153.left.left.left.left.right.right x153LLLLRR_head x153LLLLRRL_ok x153LLLLRRR_ok
theorem x153LLLLR_ok : x153.left.left.left.left.right.ok sub120Knots samples sector153.left 8192 8192 = true := axisJoin x153.left.left.left.left.right x153LLLLR_head x153LLLLRL_ok x153LLLLRR_ok
theorem x153LLLL_ok : x153.left.left.left.left.ok sub120Knots samples sector153.left 0 16384 = true := axisJoin x153.left.left.left.left x153LLLL_head x153LLLLL_ok x153LLLLR_ok
theorem x153LLLRL_ok : x153.left.left.left.right.left.ok sub120Knots samples sector153.left 16384 8192 = true := axisJoin x153.left.left.left.right.left x153LLLRL_head x153LLLRLL_ok x153LLLRLR_ok
theorem x153LLLR_ok : x153.left.left.left.right.ok sub120Knots samples sector153.left 16384 16384 = true := axisJoin x153.left.left.left.right x153LLLR_head x153LLLRL_ok x153LLLRR_ok
theorem x153LLL_ok : x153.left.left.left.ok sub120Knots samples sector153.left 0 32768 = true := axisJoin x153.left.left.left x153LLL_head x153LLLL_ok x153LLLR_ok
theorem x153LLRLR_ok : x153.left.left.right.left.right.ok sub120Knots samples sector153.left 40960 8192 = true := axisJoin x153.left.left.right.left.right x153LLRLR_head x153LLRLRL_ok x153LLRLRR_ok
theorem x153LLRL_ok : x153.left.left.right.left.ok sub120Knots samples sector153.left 32768 16384 = true := axisJoin x153.left.left.right.left x153LLRL_head x153LLRLL_ok x153LLRLR_ok
theorem x153LLRR_ok : x153.left.left.right.right.ok sub120Knots samples sector153.left 49152 16384 = true := axisJoin x153.left.left.right.right x153LLRR_head x153LLRRL_ok x153LLRRR_ok
theorem x153LLR_ok : x153.left.left.right.ok sub120Knots samples sector153.left 32768 32768 = true := axisJoin x153.left.left.right x153LLR_head x153LLRL_ok x153LLRR_ok
theorem x153LL_ok : x153.left.left.ok sub120Knots samples sector153.left 0 65536 = true := axisJoin x153.left.left x153LL_head x153LLL_ok x153LLR_ok
theorem x153LRLL_ok : x153.left.right.left.left.ok sub120Knots samples sector153.left 65536 16384 = true := axisJoin x153.left.right.left.left x153LRLL_head x153LRLLL_ok x153LRLLR_ok
theorem x153LRL_ok : x153.left.right.left.ok sub120Knots samples sector153.left 65536 32768 = true := axisJoin x153.left.right.left x153LRL_head x153LRLL_ok x153LRLR_ok
theorem x153LR_ok : x153.left.right.ok sub120Knots samples sector153.left 65536 65536 = true := axisJoin x153.left.right x153LR_head x153LRL_ok x153LRR_ok
theorem x153L_ok : x153.left.ok sub120Knots samples sector153.left 0 131072 = true := axisJoin x153.left x153L_head x153LL_ok x153LR_ok
theorem x153_ok : x153.ok sub120Knots samples sector153.left 0 262144 = true := axisJoin x153 x153_head x153L_ok x153R_ok
theorem y153LLLLL_ok : y153.left.left.left.left.left.ok sub120Knots samples sector153.right 0 8192 = true := axisJoin y153.left.left.left.left.left y153LLLLL_head y153LLLLLL_ok y153LLLLLR_ok
theorem y153LLLLRLR_ok : y153.left.left.left.left.right.left.right.ok sub120Knots samples sector153.right 10240 2048 = true := axisJoin y153.left.left.left.left.right.left.right y153LLLLRLR_head y153LLLLRLRL_ok y153LLLLRLRR_ok
theorem y153LLLLRL_ok : y153.left.left.left.left.right.left.ok sub120Knots samples sector153.right 8192 4096 = true := axisJoin y153.left.left.left.left.right.left y153LLLLRL_head y153LLLLRLL_ok y153LLLLRLR_ok
theorem y153LLLLR_ok : y153.left.left.left.left.right.ok sub120Knots samples sector153.right 8192 8192 = true := axisJoin y153.left.left.left.left.right y153LLLLR_head y153LLLLRL_ok y153LLLLRR_ok
theorem y153LLLL_ok : y153.left.left.left.left.ok sub120Knots samples sector153.right 0 16384 = true := axisJoin y153.left.left.left.left y153LLLL_head y153LLLLL_ok y153LLLLR_ok
theorem y153LLLR_ok : y153.left.left.left.right.ok sub120Knots samples sector153.right 16384 16384 = true := axisJoin y153.left.left.left.right y153LLLR_head y153LLLRL_ok y153LLLRR_ok
theorem y153LLL_ok : y153.left.left.left.ok sub120Knots samples sector153.right 0 32768 = true := axisJoin y153.left.left.left y153LLL_head y153LLLL_ok y153LLLR_ok
theorem y153LLRLL_ok : y153.left.left.right.left.left.ok sub120Knots samples sector153.right 32768 8192 = true := axisJoin y153.left.left.right.left.left y153LLRLL_head y153LLRLLL_ok y153LLRLLR_ok
theorem y153LLRL_ok : y153.left.left.right.left.ok sub120Knots samples sector153.right 32768 16384 = true := axisJoin y153.left.left.right.left y153LLRL_head y153LLRLL_ok y153LLRLR_ok
theorem y153LLRR_ok : y153.left.left.right.right.ok sub120Knots samples sector153.right 49152 16384 = true := axisJoin y153.left.left.right.right y153LLRR_head y153LLRRL_ok y153LLRRR_ok
theorem y153LLR_ok : y153.left.left.right.ok sub120Knots samples sector153.right 32768 32768 = true := axisJoin y153.left.left.right y153LLR_head y153LLRL_ok y153LLRR_ok
theorem y153LL_ok : y153.left.left.ok sub120Knots samples sector153.right 0 65536 = true := axisJoin y153.left.left y153LL_head y153LLL_ok y153LLR_ok
theorem y153L_ok : y153.left.ok sub120Knots samples sector153.right 0 131072 = true := axisJoin y153.left y153L_head y153LL_ok y153LR_ok
theorem y153_ok : y153.ok sub120Knots samples sector153.right 0 262144 = true := axisJoin y153 y153_head y153L_ok y153R_ok
theorem tiles153AAAACB_ok : tiles153AAAACB.ok sector153 12288 8192 4096 x153.left.left.left.left.right.right y153.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles153AAAACBA_ok tiles153AAAACBB_ok tiles153AAAACBC_ok tiles153AAAACBD_ok
theorem tiles153AAAAC_ok : tiles153AAAAC.ok sector153 8192 8192 8192 x153.left.left.left.left.right y153.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles153AAAACA_ok tiles153AAAACB_ok tiles153AAAACC_ok
theorem tiles153AAAA_ok : tiles153AAAA.ok sector153 0 0 16384 x153.left.left.left.left y153.left.left.left.left = true := diagJoin (by decide +kernel) tiles153AAAAA_ok tiles153AAAAB_ok tiles153AAAAC_ok
theorem tiles153AAAC_ok : tiles153AAAC.ok sector153 16384 16384 16384 x153.left.left.left.right y153.left.left.left.right = true := diagJoin (by decide +kernel) tiles153AAACA_ok tiles153AAACB_ok tiles153AAACC_ok
theorem tiles153AAA_ok : tiles153AAA.ok sector153 0 0 32768 x153.left.left.left y153.left.left.left = true := diagJoin (by decide +kernel) tiles153AAAA_ok tiles153AAAB_ok tiles153AAAC_ok
theorem tiles153AACAB_ok : tiles153AACAB.ok sector153 40960 32768 8192 x153.left.left.right.left.right y153.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles153AACABA_ok tiles153AACABB_ok tiles153AACABC_ok tiles153AACABD_ok
theorem tiles153AACA_ok : tiles153AACA.ok sector153 32768 32768 16384 x153.left.left.right.left y153.left.left.right.left = true := diagJoin (by decide +kernel) tiles153AACAA_ok tiles153AACAB_ok tiles153AACAC_ok
theorem tiles153AACB_ok : tiles153AACB.ok sector153 49152 32768 16384 x153.left.left.right.right y153.left.left.right.left = true := fullJoin (by decide +kernel) tiles153AACBA_ok tiles153AACBB_ok tiles153AACBC_ok tiles153AACBD_ok
theorem tiles153AAC_ok : tiles153AAC.ok sector153 32768 32768 32768 x153.left.left.right y153.left.left.right = true := diagJoin (by decide +kernel) tiles153AACA_ok tiles153AACB_ok tiles153AACC_ok
theorem tiles153AA_ok : tiles153AA.ok sector153 0 0 65536 x153.left.left y153.left.left = true := diagJoin (by decide +kernel) tiles153AAA_ok tiles153AAB_ok tiles153AAC_ok
theorem tiles153ABBB_ok : tiles153ABBB.ok sector153 65536 49152 16384 x153.left.right.left.left y153.left.left.right.right = true := fullJoin (by decide +kernel) tiles153ABBBA_ok tiles153ABBBB_ok tiles153ABBBC_ok tiles153ABBBD_ok
theorem tiles153ABB_ok : tiles153ABB.ok sector153 65536 32768 32768 x153.left.right.left y153.left.left.right = true := fullJoin (by decide +kernel) tiles153ABBA_ok tiles153ABBB_ok tiles153ABBC_ok tiles153ABBD_ok
theorem tiles153AB_ok : tiles153AB.ok sector153 65536 0 65536 x153.left.right y153.left.left = true := fullJoin (by decide +kernel) tiles153ABA_ok tiles153ABB_ok tiles153ABC_ok tiles153ABD_ok
theorem tiles153A_ok : tiles153A.ok sector153 0 0 131072 x153.left y153.left = true := diagJoin (by decide +kernel) tiles153AA_ok tiles153AB_ok tiles153AC_ok
theorem tiles153_ok : tiles153.ok sector153 0 0 262144 x153 y153 = true := diagJoin (by decide +kernel) tiles153A_ok tiles153B_ok tiles153C_ok
end PerdewSunFx.Sub120
