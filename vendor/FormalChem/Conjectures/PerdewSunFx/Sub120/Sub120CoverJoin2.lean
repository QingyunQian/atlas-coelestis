import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk2
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk20
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk36
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk52
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk68
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk85
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk99
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk113
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk129
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x18L_ok : x18.left.ok sub120Knots samples sector18.left 0 131072 = true := axisJoin x18.left x18L_head x18LL_ok x18LR_ok
theorem x18_ok : x18.ok sub120Knots samples sector18.left 0 262144 = true := axisJoin x18 x18_head x18L_ok x18R_ok
theorem tiles18_ok : tiles18.ok sector18 0 0 262144 x18 y18 = true := diagJoin (by decide +kernel) tiles18A_ok tiles18B_ok tiles18C_ok
theorem x34LR_ok : x34.left.right.ok sub120Knots samples sector34.left 65536 65536 = true := axisJoin x34.left.right x34LR_head x34LRL_ok x34LRR_ok
theorem x34L_ok : x34.left.ok sub120Knots samples sector34.left 0 131072 = true := axisJoin x34.left x34L_head x34LL_ok x34LR_ok
theorem x34_ok : x34.ok sub120Knots samples sector34.left 0 262144 = true := axisJoin x34 x34_head x34L_ok x34R_ok
theorem tiles34AB_ok : tiles34AB.ok sector34 65536 0 65536 x34.left.right y34.left.left = true := fullJoin (by decide +kernel) tiles34ABA_ok tiles34ABB_ok tiles34ABC_ok tiles34ABD_ok
theorem tiles34A_ok : tiles34A.ok sector34 0 0 131072 x34.left y34.left = true := diagJoin (by decide +kernel) tiles34AA_ok tiles34AB_ok tiles34AC_ok
theorem tiles34_ok : tiles34.ok sector34 0 0 262144 x34 y34 = true := diagJoin (by decide +kernel) tiles34A_ok tiles34B_ok tiles34C_ok
theorem x50LL_ok : x50.left.left.ok sub120Knots samples sector50.left 0 65536 = true := axisJoin x50.left.left x50LL_head x50LLL_ok x50LLR_ok
theorem x50LRL_ok : x50.left.right.left.ok sub120Knots samples sector50.left 65536 32768 = true := axisJoin x50.left.right.left x50LRL_head x50LRLL_ok x50LRLR_ok
theorem x50LRR_ok : x50.left.right.right.ok sub120Knots samples sector50.left 98304 32768 = true := axisJoin x50.left.right.right x50LRR_head x50LRRL_ok x50LRRR_ok
theorem x50LR_ok : x50.left.right.ok sub120Knots samples sector50.left 65536 65536 = true := axisJoin x50.left.right x50LR_head x50LRL_ok x50LRR_ok
theorem x50L_ok : x50.left.ok sub120Knots samples sector50.left 0 131072 = true := axisJoin x50.left x50L_head x50LL_ok x50LR_ok
theorem x50_ok : x50.ok sub120Knots samples sector50.left 0 262144 = true := axisJoin x50 x50_head x50L_ok x50R_ok
theorem y50LLL_ok : y50.left.left.left.ok sub120Knots samples sector50.right 0 32768 = true := axisJoin y50.left.left.left y50LLL_head y50LLLL_ok y50LLLR_ok
theorem y50LL_ok : y50.left.left.ok sub120Knots samples sector50.right 0 65536 = true := axisJoin y50.left.left y50LL_head y50LLL_ok y50LLR_ok
theorem y50L_ok : y50.left.ok sub120Knots samples sector50.right 0 131072 = true := axisJoin y50.left y50L_head y50LL_ok y50LR_ok
theorem y50_ok : y50.ok sub120Knots samples sector50.right 0 262144 = true := axisJoin y50 y50_head y50L_ok y50R_ok
theorem tiles50ABC_ok : tiles50ABC.ok sector50 98304 0 32768 x50.left.right.right y50.left.left.left = true := fullJoin (by decide +kernel) tiles50ABCA_ok tiles50ABCB_ok tiles50ABCC_ok tiles50ABCD_ok
theorem tiles50AB_ok : tiles50AB.ok sector50 65536 0 65536 x50.left.right y50.left.left = true := fullJoin (by decide +kernel) tiles50ABA_ok tiles50ABB_ok tiles50ABC_ok tiles50ABD_ok
theorem tiles50A_ok : tiles50A.ok sector50 0 0 131072 x50.left y50.left = true := diagJoin (by decide +kernel) tiles50AA_ok tiles50AB_ok tiles50AC_ok
theorem tiles50_ok : tiles50.ok sector50 0 0 262144 x50 y50 = true := diagJoin (by decide +kernel) tiles50A_ok tiles50B_ok tiles50C_ok
theorem x66LLR_ok : x66.left.left.right.ok sub120Knots samples sector66.left 32768 32768 = true := axisJoin x66.left.left.right x66LLR_head x66LLRL_ok x66LLRR_ok
theorem x66LL_ok : x66.left.left.ok sub120Knots samples sector66.left 0 65536 = true := axisJoin x66.left.left x66LL_head x66LLL_ok x66LLR_ok
theorem x66LRL_ok : x66.left.right.left.ok sub120Knots samples sector66.left 65536 32768 = true := axisJoin x66.left.right.left x66LRL_head x66LRLL_ok x66LRLR_ok
theorem x66LRR_ok : x66.left.right.right.ok sub120Knots samples sector66.left 98304 32768 = true := axisJoin x66.left.right.right x66LRR_head x66LRRL_ok x66LRRR_ok
theorem x66LR_ok : x66.left.right.ok sub120Knots samples sector66.left 65536 65536 = true := axisJoin x66.left.right x66LR_head x66LRL_ok x66LRR_ok
theorem x66L_ok : x66.left.ok sub120Knots samples sector66.left 0 131072 = true := axisJoin x66.left x66L_head x66LL_ok x66LR_ok
theorem x66_ok : x66.ok sub120Knots samples sector66.left 0 262144 = true := axisJoin x66 x66_head x66L_ok x66R_ok
theorem y66LLL_ok : y66.left.left.left.ok sub120Knots samples sector66.right 0 32768 = true := axisJoin y66.left.left.left y66LLL_head y66LLLL_ok y66LLLR_ok
theorem y66LL_ok : y66.left.left.ok sub120Knots samples sector66.right 0 65536 = true := axisJoin y66.left.left y66LL_head y66LLL_ok y66LLR_ok
theorem y66L_ok : y66.left.ok sub120Knots samples sector66.right 0 131072 = true := axisJoin y66.left y66L_head y66LL_ok y66LR_ok
theorem y66_ok : y66.ok sub120Knots samples sector66.right 0 262144 = true := axisJoin y66 y66_head y66L_ok y66R_ok
theorem tiles66AA_ok : tiles66AA.ok sector66 0 0 65536 x66.left.left y66.left.left = true := diagJoin (by decide +kernel) tiles66AAA_ok tiles66AAB_ok tiles66AAC_ok
theorem tiles66AB_ok : tiles66AB.ok sector66 65536 0 65536 x66.left.right y66.left.left = true := fullJoin (by decide +kernel) tiles66ABA_ok tiles66ABB_ok tiles66ABC_ok tiles66ABD_ok
theorem tiles66A_ok : tiles66A.ok sector66 0 0 131072 x66.left y66.left = true := diagJoin (by decide +kernel) tiles66AA_ok tiles66AB_ok tiles66AC_ok
theorem tiles66_ok : tiles66.ok sector66 0 0 262144 x66 y66 = true := diagJoin (by decide +kernel) tiles66A_ok tiles66B_ok tiles66C_ok
theorem x82LLRL_ok : x82.left.left.right.left.ok sub120Knots samples sector82.left 32768 16384 = true := axisJoin x82.left.left.right.left x82LLRL_head x82LLRLL_ok x82LLRLR_ok
theorem x82LLR_ok : x82.left.left.right.ok sub120Knots samples sector82.left 32768 32768 = true := axisJoin x82.left.left.right x82LLR_head x82LLRL_ok x82LLRR_ok
theorem x82LL_ok : x82.left.left.ok sub120Knots samples sector82.left 0 65536 = true := axisJoin x82.left.left x82LL_head x82LLL_ok x82LLR_ok
theorem x82LRLR_ok : x82.left.right.left.right.ok sub120Knots samples sector82.left 81920 16384 = true := axisJoin x82.left.right.left.right x82LRLR_head x82LRLRL_ok x82LRLRR_ok
theorem x82LRL_ok : x82.left.right.left.ok sub120Knots samples sector82.left 65536 32768 = true := axisJoin x82.left.right.left x82LRL_head x82LRLL_ok x82LRLR_ok
theorem x82LRRL_ok : x82.left.right.right.left.ok sub120Knots samples sector82.left 98304 16384 = true := axisJoin x82.left.right.right.left x82LRRL_head x82LRRLL_ok x82LRRLR_ok
theorem x82LRR_ok : x82.left.right.right.ok sub120Knots samples sector82.left 98304 32768 = true := axisJoin x82.left.right.right x82LRR_head x82LRRL_ok x82LRRR_ok
theorem x82LR_ok : x82.left.right.ok sub120Knots samples sector82.left 65536 65536 = true := axisJoin x82.left.right x82LR_head x82LRL_ok x82LRR_ok
theorem x82L_ok : x82.left.ok sub120Knots samples sector82.left 0 131072 = true := axisJoin x82.left x82L_head x82LL_ok x82LR_ok
theorem x82_ok : x82.ok sub120Knots samples sector82.left 0 262144 = true := axisJoin x82 x82_head x82L_ok x82R_ok
theorem y82LLLR_ok : y82.left.left.left.right.ok sub120Knots samples sector82.right 16384 16384 = true := axisJoin y82.left.left.left.right y82LLLR_head y82LLLRL_ok y82LLLRR_ok
theorem y82LLL_ok : y82.left.left.left.ok sub120Knots samples sector82.right 0 32768 = true := axisJoin y82.left.left.left y82LLL_head y82LLLL_ok y82LLLR_ok
theorem y82LL_ok : y82.left.left.ok sub120Knots samples sector82.right 0 65536 = true := axisJoin y82.left.left y82LL_head y82LLL_ok y82LLR_ok
theorem y82L_ok : y82.left.ok sub120Knots samples sector82.right 0 131072 = true := axisJoin y82.left y82L_head y82LL_ok y82LR_ok
theorem y82_ok : y82.ok sub120Knots samples sector82.right 0 262144 = true := axisJoin y82 y82_head y82L_ok y82R_ok
theorem tiles82AAB_ok : tiles82AAB.ok sector82 32768 0 32768 x82.left.left.right y82.left.left.left = true := fullJoin (by decide +kernel) tiles82AABA_ok tiles82AABB_ok tiles82AABC_ok tiles82AABD_ok
theorem tiles82AA_ok : tiles82AA.ok sector82 0 0 65536 x82.left.left y82.left.left = true := diagJoin (by decide +kernel) tiles82AAA_ok tiles82AAB_ok tiles82AAC_ok
theorem tiles82ABAD_ok : tiles82ABAD.ok sector82 81920 16384 16384 x82.left.right.left.right y82.left.left.left.right = true := fullJoin (by decide +kernel) tiles82ABADA_ok tiles82ABADB_ok tiles82ABADC_ok tiles82ABADD_ok
theorem tiles82ABA_ok : tiles82ABA.ok sector82 65536 0 32768 x82.left.right.left y82.left.left.left = true := fullJoin (by decide +kernel) tiles82ABAA_ok tiles82ABAB_ok tiles82ABAC_ok tiles82ABAD_ok
theorem tiles82AB_ok : tiles82AB.ok sector82 65536 0 65536 x82.left.right y82.left.left = true := fullJoin (by decide +kernel) tiles82ABA_ok tiles82ABB_ok tiles82ABC_ok tiles82ABD_ok
theorem tiles82A_ok : tiles82A.ok sector82 0 0 131072 x82.left y82.left = true := diagJoin (by decide +kernel) tiles82AA_ok tiles82AB_ok tiles82AC_ok
theorem tiles82_ok : tiles82.ok sector82 0 0 262144 x82 y82 = true := diagJoin (by decide +kernel) tiles82A_ok tiles82B_ok tiles82C_ok
theorem x98LLLRRL_ok : x98.left.left.left.right.right.left.ok sub120Knots samples sector98.left 24576 4096 = true := axisJoin x98.left.left.left.right.right.left x98LLLRRL_head x98LLLRRLL_ok x98LLLRRLR_ok
theorem x98LLLRR_ok : x98.left.left.left.right.right.ok sub120Knots samples sector98.left 24576 8192 = true := axisJoin x98.left.left.left.right.right x98LLLRR_head x98LLLRRL_ok x98LLLRRR_ok
theorem x98LLLR_ok : x98.left.left.left.right.ok sub120Knots samples sector98.left 16384 16384 = true := axisJoin x98.left.left.left.right x98LLLR_head x98LLLRL_ok x98LLLRR_ok
theorem x98LLL_ok : x98.left.left.left.ok sub120Knots samples sector98.left 0 32768 = true := axisJoin x98.left.left.left x98LLL_head x98LLLL_ok x98LLLR_ok
theorem x98LLRL_ok : x98.left.left.right.left.ok sub120Knots samples sector98.left 32768 16384 = true := axisJoin x98.left.left.right.left x98LLRL_head x98LLRLL_ok x98LLRLR_ok
theorem x98LLRR_ok : x98.left.left.right.right.ok sub120Knots samples sector98.left 49152 16384 = true := axisJoin x98.left.left.right.right x98LLRR_head x98LLRRL_ok x98LLRRR_ok
theorem x98LLR_ok : x98.left.left.right.ok sub120Knots samples sector98.left 32768 32768 = true := axisJoin x98.left.left.right x98LLR_head x98LLRL_ok x98LLRR_ok
theorem x98LL_ok : x98.left.left.ok sub120Knots samples sector98.left 0 65536 = true := axisJoin x98.left.left x98LL_head x98LLL_ok x98LLR_ok
theorem x98LRLL_ok : x98.left.right.left.left.ok sub120Knots samples sector98.left 65536 16384 = true := axisJoin x98.left.right.left.left x98LRLL_head x98LRLLL_ok x98LRLLR_ok
theorem x98LRLR_ok : x98.left.right.left.right.ok sub120Knots samples sector98.left 81920 16384 = true := axisJoin x98.left.right.left.right x98LRLR_head x98LRLRL_ok x98LRLRR_ok
theorem x98LRL_ok : x98.left.right.left.ok sub120Knots samples sector98.left 65536 32768 = true := axisJoin x98.left.right.left x98LRL_head x98LRLL_ok x98LRLR_ok
theorem x98LRR_ok : x98.left.right.right.ok sub120Knots samples sector98.left 98304 32768 = true := axisJoin x98.left.right.right x98LRR_head x98LRRL_ok x98LRRR_ok
theorem x98LR_ok : x98.left.right.ok sub120Knots samples sector98.left 65536 65536 = true := axisJoin x98.left.right x98LR_head x98LRL_ok x98LRR_ok
theorem x98L_ok : x98.left.ok sub120Knots samples sector98.left 0 131072 = true := axisJoin x98.left x98L_head x98LL_ok x98LR_ok
theorem x98_ok : x98.ok sub120Knots samples sector98.left 0 262144 = true := axisJoin x98 x98_head x98L_ok x98R_ok
theorem y98LLLLRL_ok : y98.left.left.left.left.right.left.ok sub120Knots samples sector98.right 8192 4096 = true := axisJoin y98.left.left.left.left.right.left y98LLLLRL_head y98LLLLRLL_ok y98LLLLRLR_ok
theorem y98LLLLR_ok : y98.left.left.left.left.right.ok sub120Knots samples sector98.right 8192 8192 = true := axisJoin y98.left.left.left.left.right y98LLLLR_head y98LLLLRL_ok y98LLLLRR_ok
theorem y98LLLL_ok : y98.left.left.left.left.ok sub120Knots samples sector98.right 0 16384 = true := axisJoin y98.left.left.left.left y98LLLL_head y98LLLLL_ok y98LLLLR_ok
theorem y98LLLR_ok : y98.left.left.left.right.ok sub120Knots samples sector98.right 16384 16384 = true := axisJoin y98.left.left.left.right y98LLLR_head y98LLLRL_ok y98LLLRR_ok
theorem y98LLL_ok : y98.left.left.left.ok sub120Knots samples sector98.right 0 32768 = true := axisJoin y98.left.left.left y98LLL_head y98LLLL_ok y98LLLR_ok
theorem y98LL_ok : y98.left.left.ok sub120Knots samples sector98.right 0 65536 = true := axisJoin y98.left.left y98LL_head y98LLL_ok y98LLR_ok
theorem y98L_ok : y98.left.ok sub120Knots samples sector98.right 0 131072 = true := axisJoin y98.left y98L_head y98LL_ok y98LR_ok
theorem y98_ok : y98.ok sub120Knots samples sector98.right 0 262144 = true := axisJoin y98 y98_head y98L_ok y98R_ok
theorem tiles98AAABD_ok : tiles98AAABD.ok sector98 24576 8192 8192 x98.left.left.left.right.right y98.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles98AAABDA_ok tiles98AAABDB_ok tiles98AAABDC_ok tiles98AAABDD_ok
theorem tiles98AAAB_ok : tiles98AAAB.ok sector98 16384 0 16384 x98.left.left.left.right y98.left.left.left.left = true := fullJoin (by decide +kernel) tiles98AAABA_ok tiles98AAABB_ok tiles98AAABC_ok tiles98AAABD_ok
theorem tiles98AAA_ok : tiles98AAA.ok sector98 0 0 32768 x98.left.left.left y98.left.left.left = true := diagJoin (by decide +kernel) tiles98AAAA_ok tiles98AAAB_ok tiles98AAAC_ok
theorem tiles98AAB_ok : tiles98AAB.ok sector98 32768 0 32768 x98.left.left.right y98.left.left.left = true := fullJoin (by decide +kernel) tiles98AABA_ok tiles98AABB_ok tiles98AABC_ok tiles98AABD_ok
theorem tiles98AA_ok : tiles98AA.ok sector98 0 0 65536 x98.left.left y98.left.left = true := diagJoin (by decide +kernel) tiles98AAA_ok tiles98AAB_ok tiles98AAC_ok
theorem tiles98ABAB_ok : tiles98ABAB.ok sector98 65536 16384 16384 x98.left.right.left.left y98.left.left.left.right = true := fullJoin (by decide +kernel) tiles98ABABA_ok tiles98ABABB_ok tiles98ABABC_ok tiles98ABABD_ok
theorem tiles98ABA_ok : tiles98ABA.ok sector98 65536 0 32768 x98.left.right.left y98.left.left.left = true := fullJoin (by decide +kernel) tiles98ABAA_ok tiles98ABAB_ok tiles98ABAC_ok tiles98ABAD_ok
theorem tiles98ABD_ok : tiles98ABD.ok sector98 98304 32768 32768 x98.left.right.right y98.left.left.right = true := fullJoin (by decide +kernel) tiles98ABDA_ok tiles98ABDB_ok tiles98ABDC_ok tiles98ABDD_ok
theorem tiles98AB_ok : tiles98AB.ok sector98 65536 0 65536 x98.left.right y98.left.left = true := fullJoin (by decide +kernel) tiles98ABA_ok tiles98ABB_ok tiles98ABC_ok tiles98ABD_ok
theorem tiles98A_ok : tiles98A.ok sector98 0 0 131072 x98.left y98.left = true := diagJoin (by decide +kernel) tiles98AA_ok tiles98AB_ok tiles98AC_ok
theorem tiles98_ok : tiles98.ok sector98 0 0 262144 x98 y98 = true := diagJoin (by decide +kernel) tiles98A_ok tiles98B_ok tiles98C_ok
theorem x114LLLRL_ok : x114.left.left.left.right.left.ok sub120Knots samples sector114.left 16384 8192 = true := axisJoin x114.left.left.left.right.left x114LLLRL_head x114LLLRLL_ok x114LLLRLR_ok
theorem x114LLLR_ok : x114.left.left.left.right.ok sub120Knots samples sector114.left 16384 16384 = true := axisJoin x114.left.left.left.right x114LLLR_head x114LLLRL_ok x114LLLRR_ok
theorem x114LLL_ok : x114.left.left.left.ok sub120Knots samples sector114.left 0 32768 = true := axisJoin x114.left.left.left x114LLL_head x114LLLL_ok x114LLLR_ok
theorem x114LLRL_ok : x114.left.left.right.left.ok sub120Knots samples sector114.left 32768 16384 = true := axisJoin x114.left.left.right.left x114LLRL_head x114LLRLL_ok x114LLRLR_ok
theorem x114LLRR_ok : x114.left.left.right.right.ok sub120Knots samples sector114.left 49152 16384 = true := axisJoin x114.left.left.right.right x114LLRR_head x114LLRRL_ok x114LLRRR_ok
theorem x114LLR_ok : x114.left.left.right.ok sub120Knots samples sector114.left 32768 32768 = true := axisJoin x114.left.left.right x114LLR_head x114LLRL_ok x114LLRR_ok
theorem x114LL_ok : x114.left.left.ok sub120Knots samples sector114.left 0 65536 = true := axisJoin x114.left.left x114LL_head x114LLL_ok x114LLR_ok
theorem x114LRLL_ok : x114.left.right.left.left.ok sub120Knots samples sector114.left 65536 16384 = true := axisJoin x114.left.right.left.left x114LRLL_head x114LRLLL_ok x114LRLLR_ok
theorem x114LRLR_ok : x114.left.right.left.right.ok sub120Knots samples sector114.left 81920 16384 = true := axisJoin x114.left.right.left.right x114LRLR_head x114LRLRL_ok x114LRLRR_ok
theorem x114LRL_ok : x114.left.right.left.ok sub120Knots samples sector114.left 65536 32768 = true := axisJoin x114.left.right.left x114LRL_head x114LRLL_ok x114LRLR_ok
theorem x114LR_ok : x114.left.right.ok sub120Knots samples sector114.left 65536 65536 = true := axisJoin x114.left.right x114LR_head x114LRL_ok x114LRR_ok
theorem x114L_ok : x114.left.ok sub120Knots samples sector114.left 0 131072 = true := axisJoin x114.left x114L_head x114LL_ok x114LR_ok
theorem x114_ok : x114.ok sub120Knots samples sector114.left 0 262144 = true := axisJoin x114 x114_head x114L_ok x114R_ok
theorem y114LLLLR_ok : y114.left.left.left.left.right.ok sub120Knots samples sector114.right 8192 8192 = true := axisJoin y114.left.left.left.left.right y114LLLLR_head y114LLLLRL_ok y114LLLLRR_ok
theorem y114LLLL_ok : y114.left.left.left.left.ok sub120Knots samples sector114.right 0 16384 = true := axisJoin y114.left.left.left.left y114LLLL_head y114LLLLL_ok y114LLLLR_ok
theorem y114LLLR_ok : y114.left.left.left.right.ok sub120Knots samples sector114.right 16384 16384 = true := axisJoin y114.left.left.left.right y114LLLR_head y114LLLRL_ok y114LLLRR_ok
theorem y114LLL_ok : y114.left.left.left.ok sub120Knots samples sector114.right 0 32768 = true := axisJoin y114.left.left.left y114LLL_head y114LLLL_ok y114LLLR_ok
theorem y114LLRL_ok : y114.left.left.right.left.ok sub120Knots samples sector114.right 32768 16384 = true := axisJoin y114.left.left.right.left y114LLRL_head y114LLRLL_ok y114LLRLR_ok
theorem y114LLR_ok : y114.left.left.right.ok sub120Knots samples sector114.right 32768 32768 = true := axisJoin y114.left.left.right y114LLR_head y114LLRL_ok y114LLRR_ok
theorem y114LL_ok : y114.left.left.ok sub120Knots samples sector114.right 0 65536 = true := axisJoin y114.left.left y114LL_head y114LLL_ok y114LLR_ok
theorem y114L_ok : y114.left.ok sub120Knots samples sector114.right 0 131072 = true := axisJoin y114.left y114L_head y114LL_ok y114LR_ok
theorem y114_ok : y114.ok sub120Knots samples sector114.right 0 262144 = true := axisJoin y114 y114_head y114L_ok y114R_ok
theorem tiles114AAAB_ok : tiles114AAAB.ok sector114 16384 0 16384 x114.left.left.left.right y114.left.left.left.left = true := fullJoin (by decide +kernel) tiles114AAABA_ok tiles114AAABB_ok tiles114AAABC_ok tiles114AAABD_ok
theorem tiles114AAA_ok : tiles114AAA.ok sector114 0 0 32768 x114.left.left.left y114.left.left.left = true := diagJoin (by decide +kernel) tiles114AAAA_ok tiles114AAAB_ok tiles114AAAC_ok
theorem tiles114AABD_ok : tiles114AABD.ok sector114 49152 16384 16384 x114.left.left.right.right y114.left.left.left.right = true := fullJoin (by decide +kernel) tiles114AABDA_ok tiles114AABDB_ok tiles114AABDC_ok tiles114AABDD_ok
theorem tiles114AAB_ok : tiles114AAB.ok sector114 32768 0 32768 x114.left.left.right y114.left.left.left = true := fullJoin (by decide +kernel) tiles114AABA_ok tiles114AABB_ok tiles114AABC_ok tiles114AABD_ok
theorem tiles114AA_ok : tiles114AA.ok sector114 0 0 65536 x114.left.left y114.left.left = true := diagJoin (by decide +kernel) tiles114AAA_ok tiles114AAB_ok tiles114AAC_ok
theorem tiles114ABBC_ok : tiles114ABBC.ok sector114 81920 32768 16384 x114.left.right.left.right y114.left.left.right.left = true := fullJoin (by decide +kernel) tiles114ABBCA_ok tiles114ABBCB_ok tiles114ABBCC_ok tiles114ABBCD_ok
theorem tiles114ABB_ok : tiles114ABB.ok sector114 65536 32768 32768 x114.left.right.left y114.left.left.right = true := fullJoin (by decide +kernel) tiles114ABBA_ok tiles114ABBB_ok tiles114ABBC_ok tiles114ABBD_ok
theorem tiles114AB_ok : tiles114AB.ok sector114 65536 0 65536 x114.left.right y114.left.left = true := fullJoin (by decide +kernel) tiles114ABA_ok tiles114ABB_ok tiles114ABC_ok tiles114ABD_ok
theorem tiles114A_ok : tiles114A.ok sector114 0 0 131072 x114.left y114.left = true := diagJoin (by decide +kernel) tiles114AA_ok tiles114AB_ok tiles114AC_ok
theorem tiles114_ok : tiles114.ok sector114 0 0 262144 x114 y114 = true := diagJoin (by decide +kernel) tiles114A_ok tiles114B_ok tiles114C_ok
theorem x130LLLRLL_ok : x130.left.left.left.right.left.left.ok sub120Knots samples sector130.left 16384 4096 = true := axisJoin x130.left.left.left.right.left.left x130LLLRLL_head x130LLLRLLL_ok x130LLLRLLR_ok
theorem x130LLLRL_ok : x130.left.left.left.right.left.ok sub120Knots samples sector130.left 16384 8192 = true := axisJoin x130.left.left.left.right.left x130LLLRL_head x130LLLRLL_ok x130LLLRLR_ok
theorem x130LLLR_ok : x130.left.left.left.right.ok sub120Knots samples sector130.left 16384 16384 = true := axisJoin x130.left.left.left.right x130LLLR_head x130LLLRL_ok x130LLLRR_ok
theorem x130LLL_ok : x130.left.left.left.ok sub120Knots samples sector130.left 0 32768 = true := axisJoin x130.left.left.left x130LLL_head x130LLLL_ok x130LLLR_ok
theorem x130LLRL_ok : x130.left.left.right.left.ok sub120Knots samples sector130.left 32768 16384 = true := axisJoin x130.left.left.right.left x130LLRL_head x130LLRLL_ok x130LLRLR_ok
theorem x130LLRR_ok : x130.left.left.right.right.ok sub120Knots samples sector130.left 49152 16384 = true := axisJoin x130.left.left.right.right x130LLRR_head x130LLRRL_ok x130LLRRR_ok
theorem x130LLR_ok : x130.left.left.right.ok sub120Knots samples sector130.left 32768 32768 = true := axisJoin x130.left.left.right x130LLR_head x130LLRL_ok x130LLRR_ok
theorem x130LL_ok : x130.left.left.ok sub120Knots samples sector130.left 0 65536 = true := axisJoin x130.left.left x130LL_head x130LLL_ok x130LLR_ok
theorem x130LRLL_ok : x130.left.right.left.left.ok sub120Knots samples sector130.left 65536 16384 = true := axisJoin x130.left.right.left.left x130LRLL_head x130LRLLL_ok x130LRLLR_ok
theorem x130LRL_ok : x130.left.right.left.ok sub120Knots samples sector130.left 65536 32768 = true := axisJoin x130.left.right.left x130LRL_head x130LRLL_ok x130LRLR_ok
theorem x130LR_ok : x130.left.right.ok sub120Knots samples sector130.left 65536 65536 = true := axisJoin x130.left.right x130LR_head x130LRL_ok x130LRR_ok
theorem x130L_ok : x130.left.ok sub120Knots samples sector130.left 0 131072 = true := axisJoin x130.left x130L_head x130LL_ok x130LR_ok
theorem x130_ok : x130.ok sub120Knots samples sector130.left 0 262144 = true := axisJoin x130 x130_head x130L_ok x130R_ok
theorem y130LLLLRL_ok : y130.left.left.left.left.right.left.ok sub120Knots samples sector130.right 8192 4096 = true := axisJoin y130.left.left.left.left.right.left y130LLLLRL_head y130LLLLRLL_ok y130LLLLRLR_ok
theorem y130LLLLR_ok : y130.left.left.left.left.right.ok sub120Knots samples sector130.right 8192 8192 = true := axisJoin y130.left.left.left.left.right y130LLLLR_head y130LLLLRL_ok y130LLLLRR_ok
theorem y130LLLL_ok : y130.left.left.left.left.ok sub120Knots samples sector130.right 0 16384 = true := axisJoin y130.left.left.left.left y130LLLL_head y130LLLLL_ok y130LLLLR_ok
theorem y130LLLR_ok : y130.left.left.left.right.ok sub120Knots samples sector130.right 16384 16384 = true := axisJoin y130.left.left.left.right y130LLLR_head y130LLLRL_ok y130LLLRR_ok
theorem y130LLL_ok : y130.left.left.left.ok sub120Knots samples sector130.right 0 32768 = true := axisJoin y130.left.left.left y130LLL_head y130LLLL_ok y130LLLR_ok
theorem y130LLRL_ok : y130.left.left.right.left.ok sub120Knots samples sector130.right 32768 16384 = true := axisJoin y130.left.left.right.left y130LLRL_head y130LLRLL_ok y130LLRLR_ok
theorem y130LLR_ok : y130.left.left.right.ok sub120Knots samples sector130.right 32768 32768 = true := axisJoin y130.left.left.right y130LLR_head y130LLRL_ok y130LLRR_ok
theorem y130LL_ok : y130.left.left.ok sub120Knots samples sector130.right 0 65536 = true := axisJoin y130.left.left y130LL_head y130LLL_ok y130LLR_ok
theorem y130L_ok : y130.left.ok sub120Knots samples sector130.right 0 131072 = true := axisJoin y130.left y130L_head y130LL_ok y130LR_ok
theorem y130_ok : y130.ok sub120Knots samples sector130.right 0 262144 = true := axisJoin y130 y130_head y130L_ok y130R_ok
theorem tiles130AAABB_ok : tiles130AAABB.ok sector130 16384 8192 8192 x130.left.left.left.right.left y130.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles130AAABBA_ok tiles130AAABBB_ok tiles130AAABBC_ok tiles130AAABBD_ok
theorem tiles130AAAB_ok : tiles130AAAB.ok sector130 16384 0 16384 x130.left.left.left.right y130.left.left.left.left = true := fullJoin (by decide +kernel) tiles130AAABA_ok tiles130AAABB_ok tiles130AAABC_ok tiles130AAABD_ok
theorem tiles130AAA_ok : tiles130AAA.ok sector130 0 0 32768 x130.left.left.left y130.left.left.left = true := diagJoin (by decide +kernel) tiles130AAAA_ok tiles130AAAB_ok tiles130AAAC_ok
theorem tiles130AABB_ok : tiles130AABB.ok sector130 32768 16384 16384 x130.left.left.right.left y130.left.left.left.right = true := fullJoin (by decide +kernel) tiles130AABBA_ok tiles130AABBB_ok tiles130AABBC_ok tiles130AABBD_ok
theorem tiles130AAB_ok : tiles130AAB.ok sector130 32768 0 32768 x130.left.left.right y130.left.left.left = true := fullJoin (by decide +kernel) tiles130AABA_ok tiles130AABB_ok tiles130AABC_ok tiles130AABD_ok
theorem tiles130AA_ok : tiles130AA.ok sector130 0 0 65536 x130.left.left y130.left.left = true := diagJoin (by decide +kernel) tiles130AAA_ok tiles130AAB_ok tiles130AAC_ok
theorem tiles130ABBA_ok : tiles130ABBA.ok sector130 65536 32768 16384 x130.left.right.left.left y130.left.left.right.left = true := fullJoin (by decide +kernel) tiles130ABBAA_ok tiles130ABBAB_ok tiles130ABBAC_ok tiles130ABBAD_ok
theorem tiles130ABB_ok : tiles130ABB.ok sector130 65536 32768 32768 x130.left.right.left y130.left.left.right = true := fullJoin (by decide +kernel) tiles130ABBA_ok tiles130ABBB_ok tiles130ABBC_ok tiles130ABBD_ok
theorem tiles130AB_ok : tiles130AB.ok sector130 65536 0 65536 x130.left.right y130.left.left = true := fullJoin (by decide +kernel) tiles130ABA_ok tiles130ABB_ok tiles130ABC_ok tiles130ABD_ok
theorem tiles130A_ok : tiles130A.ok sector130 0 0 131072 x130.left y130.left = true := diagJoin (by decide +kernel) tiles130AA_ok tiles130AB_ok tiles130AC_ok
theorem tiles130_ok : tiles130.ok sector130 0 0 262144 x130 y130 = true := diagJoin (by decide +kernel) tiles130A_ok tiles130B_ok tiles130C_ok
theorem x146LLLLRRR_ok : x146.left.left.left.left.right.right.right.ok sub120Knots samples sector146.left 14336 2048 = true := axisJoin x146.left.left.left.left.right.right.right x146LLLLRRR_head x146LLLLRRRL_ok x146LLLLRRRR_ok
theorem x146LLLLRR_ok : x146.left.left.left.left.right.right.ok sub120Knots samples sector146.left 12288 4096 = true := axisJoin x146.left.left.left.left.right.right x146LLLLRR_head x146LLLLRRL_ok x146LLLLRRR_ok
theorem x146LLLLR_ok : x146.left.left.left.left.right.ok sub120Knots samples sector146.left 8192 8192 = true := axisJoin x146.left.left.left.left.right x146LLLLR_head x146LLLLRL_ok x146LLLLRR_ok
theorem x146LLLL_ok : x146.left.left.left.left.ok sub120Knots samples sector146.left 0 16384 = true := axisJoin x146.left.left.left.left x146LLLL_head x146LLLLL_ok x146LLLLR_ok
theorem x146LLLRL_ok : x146.left.left.left.right.left.ok sub120Knots samples sector146.left 16384 8192 = true := axisJoin x146.left.left.left.right.left x146LLLRL_head x146LLLRLL_ok x146LLLRLR_ok
theorem x146LLLRR_ok : x146.left.left.left.right.right.ok sub120Knots samples sector146.left 24576 8192 = true := axisJoin x146.left.left.left.right.right x146LLLRR_head x146LLLRRL_ok x146LLLRRR_ok
theorem x146LLLR_ok : x146.left.left.left.right.ok sub120Knots samples sector146.left 16384 16384 = true := axisJoin x146.left.left.left.right x146LLLR_head x146LLLRL_ok x146LLLRR_ok
theorem x146LLL_ok : x146.left.left.left.ok sub120Knots samples sector146.left 0 32768 = true := axisJoin x146.left.left.left x146LLL_head x146LLLL_ok x146LLLR_ok
theorem x146LLRLR_ok : x146.left.left.right.left.right.ok sub120Knots samples sector146.left 40960 8192 = true := axisJoin x146.left.left.right.left.right x146LLRLR_head x146LLRLRL_ok x146LLRLRR_ok
theorem x146LLRL_ok : x146.left.left.right.left.ok sub120Knots samples sector146.left 32768 16384 = true := axisJoin x146.left.left.right.left x146LLRL_head x146LLRLL_ok x146LLRLR_ok
theorem x146LLRR_ok : x146.left.left.right.right.ok sub120Knots samples sector146.left 49152 16384 = true := axisJoin x146.left.left.right.right x146LLRR_head x146LLRRL_ok x146LLRRR_ok
theorem x146LLR_ok : x146.left.left.right.ok sub120Knots samples sector146.left 32768 32768 = true := axisJoin x146.left.left.right x146LLR_head x146LLRL_ok x146LLRR_ok
theorem x146LL_ok : x146.left.left.ok sub120Knots samples sector146.left 0 65536 = true := axisJoin x146.left.left x146LL_head x146LLL_ok x146LLR_ok
theorem x146LRLLL_ok : x146.left.right.left.left.left.ok sub120Knots samples sector146.left 65536 8192 = true := axisJoin x146.left.right.left.left.left x146LRLLL_head x146LRLLLL_ok x146LRLLLR_ok
theorem x146LRLL_ok : x146.left.right.left.left.ok sub120Knots samples sector146.left 65536 16384 = true := axisJoin x146.left.right.left.left x146LRLL_head x146LRLLL_ok x146LRLLR_ok
theorem x146LRL_ok : x146.left.right.left.ok sub120Knots samples sector146.left 65536 32768 = true := axisJoin x146.left.right.left x146LRL_head x146LRLL_ok x146LRLR_ok
theorem x146LR_ok : x146.left.right.ok sub120Knots samples sector146.left 65536 65536 = true := axisJoin x146.left.right x146LR_head x146LRL_ok x146LRR_ok
theorem x146L_ok : x146.left.ok sub120Knots samples sector146.left 0 131072 = true := axisJoin x146.left x146L_head x146LL_ok x146LR_ok
theorem x146_ok : x146.ok sub120Knots samples sector146.left 0 262144 = true := axisJoin x146 x146_head x146L_ok x146R_ok
theorem y146LLLLRLR_ok : y146.left.left.left.left.right.left.right.ok sub120Knots samples sector146.right 10240 2048 = true := axisJoin y146.left.left.left.left.right.left.right y146LLLLRLR_head y146LLLLRLRL_ok y146LLLLRLRR_ok
theorem y146LLLLRL_ok : y146.left.left.left.left.right.left.ok sub120Knots samples sector146.right 8192 4096 = true := axisJoin y146.left.left.left.left.right.left y146LLLLRL_head y146LLLLRLL_ok y146LLLLRLR_ok
theorem y146LLLLR_ok : y146.left.left.left.left.right.ok sub120Knots samples sector146.right 8192 8192 = true := axisJoin y146.left.left.left.left.right y146LLLLR_head y146LLLLRL_ok y146LLLLRR_ok
theorem y146LLLL_ok : y146.left.left.left.left.ok sub120Knots samples sector146.right 0 16384 = true := axisJoin y146.left.left.left.left y146LLLL_head y146LLLLL_ok y146LLLLR_ok
theorem y146LLLRL_ok : y146.left.left.left.right.left.ok sub120Knots samples sector146.right 16384 8192 = true := axisJoin y146.left.left.left.right.left y146LLLRL_head y146LLLRLL_ok y146LLLRLR_ok
theorem y146LLLR_ok : y146.left.left.left.right.ok sub120Knots samples sector146.right 16384 16384 = true := axisJoin y146.left.left.left.right y146LLLR_head y146LLLRL_ok y146LLLRR_ok
theorem y146LLL_ok : y146.left.left.left.ok sub120Knots samples sector146.right 0 32768 = true := axisJoin y146.left.left.left y146LLL_head y146LLLL_ok y146LLLR_ok
theorem y146LLRLL_ok : y146.left.left.right.left.left.ok sub120Knots samples sector146.right 32768 8192 = true := axisJoin y146.left.left.right.left.left y146LLRLL_head y146LLRLLL_ok y146LLRLLR_ok
theorem y146LLRL_ok : y146.left.left.right.left.ok sub120Knots samples sector146.right 32768 16384 = true := axisJoin y146.left.left.right.left y146LLRL_head y146LLRLL_ok y146LLRLR_ok
theorem y146LLRR_ok : y146.left.left.right.right.ok sub120Knots samples sector146.right 49152 16384 = true := axisJoin y146.left.left.right.right y146LLRR_head y146LLRRL_ok y146LLRRR_ok
theorem y146LLR_ok : y146.left.left.right.ok sub120Knots samples sector146.right 32768 32768 = true := axisJoin y146.left.left.right y146LLR_head y146LLRL_ok y146LLRR_ok
theorem y146LL_ok : y146.left.left.ok sub120Knots samples sector146.right 0 65536 = true := axisJoin y146.left.left y146LL_head y146LLL_ok y146LLR_ok
theorem y146L_ok : y146.left.ok sub120Knots samples sector146.right 0 131072 = true := axisJoin y146.left y146L_head y146LL_ok y146LR_ok
theorem y146_ok : y146.ok sub120Knots samples sector146.right 0 262144 = true := axisJoin y146 y146_head y146L_ok y146R_ok
theorem tiles146AAAACB_ok : tiles146AAAACB.ok sector146 12288 8192 4096 x146.left.left.left.left.right.right y146.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles146AAAACBA_ok tiles146AAAACBB_ok tiles146AAAACBC_ok tiles146AAAACBD_ok
theorem tiles146AAAAC_ok : tiles146AAAAC.ok sector146 8192 8192 8192 x146.left.left.left.left.right y146.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles146AAAACA_ok tiles146AAAACB_ok tiles146AAAACC_ok
theorem tiles146AAAA_ok : tiles146AAAA.ok sector146 0 0 16384 x146.left.left.left.left y146.left.left.left.left = true := diagJoin (by decide +kernel) tiles146AAAAA_ok tiles146AAAAB_ok tiles146AAAAC_ok
theorem tiles146AAAC_ok : tiles146AAAC.ok sector146 16384 16384 16384 x146.left.left.left.right y146.left.left.left.right = true := diagJoin (by decide +kernel) tiles146AAACA_ok tiles146AAACB_ok tiles146AAACC_ok
theorem tiles146AAA_ok : tiles146AAA.ok sector146 0 0 32768 x146.left.left.left y146.left.left.left = true := diagJoin (by decide +kernel) tiles146AAAA_ok tiles146AAAB_ok tiles146AAAC_ok
theorem tiles146AABB_ok : tiles146AABB.ok sector146 32768 16384 16384 x146.left.left.right.left y146.left.left.left.right = true := fullJoin (by decide +kernel) tiles146AABBA_ok tiles146AABBB_ok tiles146AABBC_ok tiles146AABBD_ok
theorem tiles146AAB_ok : tiles146AAB.ok sector146 32768 0 32768 x146.left.left.right y146.left.left.left = true := fullJoin (by decide +kernel) tiles146AABA_ok tiles146AABB_ok tiles146AABC_ok tiles146AABD_ok
theorem tiles146AACB_ok : tiles146AACB.ok sector146 49152 32768 16384 x146.left.left.right.right y146.left.left.right.left = true := fullJoin (by decide +kernel) tiles146AACBA_ok tiles146AACBB_ok tiles146AACBC_ok tiles146AACBD_ok
theorem tiles146AAC_ok : tiles146AAC.ok sector146 32768 32768 32768 x146.left.left.right y146.left.left.right = true := diagJoin (by decide +kernel) tiles146AACA_ok tiles146AACB_ok tiles146AACC_ok
theorem tiles146AA_ok : tiles146AA.ok sector146 0 0 65536 x146.left.left y146.left.left = true := diagJoin (by decide +kernel) tiles146AAA_ok tiles146AAB_ok tiles146AAC_ok
theorem tiles146ABBB_ok : tiles146ABBB.ok sector146 65536 49152 16384 x146.left.right.left.left y146.left.left.right.right = true := fullJoin (by decide +kernel) tiles146ABBBA_ok tiles146ABBBB_ok tiles146ABBBC_ok tiles146ABBBD_ok
theorem tiles146ABB_ok : tiles146ABB.ok sector146 65536 32768 32768 x146.left.right.left y146.left.left.right = true := fullJoin (by decide +kernel) tiles146ABBA_ok tiles146ABBB_ok tiles146ABBC_ok tiles146ABBD_ok
theorem tiles146AB_ok : tiles146AB.ok sector146 65536 0 65536 x146.left.right y146.left.left = true := fullJoin (by decide +kernel) tiles146ABA_ok tiles146ABB_ok tiles146ABC_ok tiles146ABD_ok
theorem tiles146A_ok : tiles146A.ok sector146 0 0 131072 x146.left y146.left = true := diagJoin (by decide +kernel) tiles146AA_ok tiles146AB_ok tiles146AC_ok
theorem tiles146_ok : tiles146.ok sector146 0 0 262144 x146 y146 = true := diagJoin (by decide +kernel) tiles146A_ok tiles146B_ok tiles146C_ok
theorem x162LLLLLLL_ok : x162.left.left.left.left.left.left.left.ok sub120Knots samples sector162.left 0 2048 = true := axisJoin x162.left.left.left.left.left.left.left x162LLLLLLL_head x162LLLLLLLL_ok x162LLLLLLLR_ok
theorem x162LLLLLL_ok : x162.left.left.left.left.left.left.ok sub120Knots samples sector162.left 0 4096 = true := axisJoin x162.left.left.left.left.left.left x162LLLLLL_head x162LLLLLLL_ok x162LLLLLLR_ok
theorem x162LLLLL_ok : x162.left.left.left.left.left.ok sub120Knots samples sector162.left 0 8192 = true := axisJoin x162.left.left.left.left.left x162LLLLL_head x162LLLLLL_ok x162LLLLLR_ok
theorem x162LLLLRLR_ok : x162.left.left.left.left.right.left.right.ok sub120Knots samples sector162.left 10240 2048 = true := axisJoin x162.left.left.left.left.right.left.right x162LLLLRLR_head x162LLLLRLRL_ok x162LLLLRLRR_ok
theorem x162LLLLRL_ok : x162.left.left.left.left.right.left.ok sub120Knots samples sector162.left 8192 4096 = true := axisJoin x162.left.left.left.left.right.left x162LLLLRL_head x162LLLLRLL_ok x162LLLLRLR_ok
theorem x162LLLLRRL_ok : x162.left.left.left.left.right.right.left.ok sub120Knots samples sector162.left 12288 2048 = true := axisJoin x162.left.left.left.left.right.right.left x162LLLLRRL_head x162LLLLRRLL_ok x162LLLLRRLR_ok
theorem x162LLLLRR_ok : x162.left.left.left.left.right.right.ok sub120Knots samples sector162.left 12288 4096 = true := axisJoin x162.left.left.left.left.right.right x162LLLLRR_head x162LLLLRRL_ok x162LLLLRRR_ok
theorem x162LLLLR_ok : x162.left.left.left.left.right.ok sub120Knots samples sector162.left 8192 8192 = true := axisJoin x162.left.left.left.left.right x162LLLLR_head x162LLLLRL_ok x162LLLLRR_ok
theorem x162LLLL_ok : x162.left.left.left.left.ok sub120Knots samples sector162.left 0 16384 = true := axisJoin x162.left.left.left.left x162LLLL_head x162LLLLL_ok x162LLLLR_ok
theorem x162LLLRL_ok : x162.left.left.left.right.left.ok sub120Knots samples sector162.left 16384 8192 = true := axisJoin x162.left.left.left.right.left x162LLLRL_head x162LLLRLL_ok x162LLLRLR_ok
theorem x162LLLR_ok : x162.left.left.left.right.ok sub120Knots samples sector162.left 16384 16384 = true := axisJoin x162.left.left.left.right x162LLLR_head x162LLLRL_ok x162LLLRR_ok
theorem x162LLL_ok : x162.left.left.left.ok sub120Knots samples sector162.left 0 32768 = true := axisJoin x162.left.left.left x162LLL_head x162LLLL_ok x162LLLR_ok
theorem x162LLRLL_ok : x162.left.left.right.left.left.ok sub120Knots samples sector162.left 32768 8192 = true := axisJoin x162.left.left.right.left.left x162LLRLL_head x162LLRLLL_ok x162LLRLLR_ok
theorem x162LLRLR_ok : x162.left.left.right.left.right.ok sub120Knots samples sector162.left 40960 8192 = true := axisJoin x162.left.left.right.left.right x162LLRLR_head x162LLRLRL_ok x162LLRLRR_ok
theorem x162LLRL_ok : x162.left.left.right.left.ok sub120Knots samples sector162.left 32768 16384 = true := axisJoin x162.left.left.right.left x162LLRL_head x162LLRLL_ok x162LLRLR_ok
theorem x162LLRRL_ok : x162.left.left.right.right.left.ok sub120Knots samples sector162.left 49152 8192 = true := axisJoin x162.left.left.right.right.left x162LLRRL_head x162LLRRLL_ok x162LLRRLR_ok
theorem x162LLRR_ok : x162.left.left.right.right.ok sub120Knots samples sector162.left 49152 16384 = true := axisJoin x162.left.left.right.right x162LLRR_head x162LLRRL_ok x162LLRRR_ok
theorem x162LLR_ok : x162.left.left.right.ok sub120Knots samples sector162.left 32768 32768 = true := axisJoin x162.left.left.right x162LLR_head x162LLRL_ok x162LLRR_ok
theorem x162LL_ok : x162.left.left.ok sub120Knots samples sector162.left 0 65536 = true := axisJoin x162.left.left x162LL_head x162LLL_ok x162LLR_ok
theorem x162LRL_ok : x162.left.right.left.ok sub120Knots samples sector162.left 65536 32768 = true := axisJoin x162.left.right.left x162LRL_head x162LRLL_ok x162LRLR_ok
theorem x162LR_ok : x162.left.right.ok sub120Knots samples sector162.left 65536 65536 = true := axisJoin x162.left.right x162LR_head x162LRL_ok x162LRR_ok
theorem x162L_ok : x162.left.ok sub120Knots samples sector162.left 0 131072 = true := axisJoin x162.left x162L_head x162LL_ok x162LR_ok
theorem x162_ok : x162.ok sub120Knots samples sector162.left 0 262144 = true := axisJoin x162 x162_head x162L_ok x162R_ok
theorem y162LLLLLLL_ok : y162.left.left.left.left.left.left.left.ok sub120Knots samples sector162.right 0 2048 = true := axisJoin y162.left.left.left.left.left.left.left y162LLLLLLL_head y162LLLLLLLL_ok y162LLLLLLLR_ok
theorem y162LLLLLL_ok : y162.left.left.left.left.left.left.ok sub120Knots samples sector162.right 0 4096 = true := axisJoin y162.left.left.left.left.left.left y162LLLLLL_head y162LLLLLLL_ok y162LLLLLLR_ok
theorem y162LLLLL_ok : y162.left.left.left.left.left.ok sub120Knots samples sector162.right 0 8192 = true := axisJoin y162.left.left.left.left.left y162LLLLL_head y162LLLLLL_ok y162LLLLLR_ok
theorem y162LLLLRLR_ok : y162.left.left.left.left.right.left.right.ok sub120Knots samples sector162.right 10240 2048 = true := axisJoin y162.left.left.left.left.right.left.right y162LLLLRLR_head y162LLLLRLRL_ok y162LLLLRLRR_ok
theorem y162LLLLRL_ok : y162.left.left.left.left.right.left.ok sub120Knots samples sector162.right 8192 4096 = true := axisJoin y162.left.left.left.left.right.left y162LLLLRL_head y162LLLLRLL_ok y162LLLLRLR_ok
theorem y162LLLLR_ok : y162.left.left.left.left.right.ok sub120Knots samples sector162.right 8192 8192 = true := axisJoin y162.left.left.left.left.right y162LLLLR_head y162LLLLRL_ok y162LLLLRR_ok
theorem y162LLLL_ok : y162.left.left.left.left.ok sub120Knots samples sector162.right 0 16384 = true := axisJoin y162.left.left.left.left y162LLLL_head y162LLLLL_ok y162LLLLR_ok
theorem y162LLLRL_ok : y162.left.left.left.right.left.ok sub120Knots samples sector162.right 16384 8192 = true := axisJoin y162.left.left.left.right.left y162LLLRL_head y162LLLRLL_ok y162LLLRLR_ok
theorem y162LLLR_ok : y162.left.left.left.right.ok sub120Knots samples sector162.right 16384 16384 = true := axisJoin y162.left.left.left.right y162LLLR_head y162LLLRL_ok y162LLLRR_ok
theorem y162LLL_ok : y162.left.left.left.ok sub120Knots samples sector162.right 0 32768 = true := axisJoin y162.left.left.left y162LLL_head y162LLLL_ok y162LLLR_ok
theorem y162LLRLL_ok : y162.left.left.right.left.left.ok sub120Knots samples sector162.right 32768 8192 = true := axisJoin y162.left.left.right.left.left y162LLRLL_head y162LLRLLL_ok y162LLRLLR_ok
theorem y162LLRLR_ok : y162.left.left.right.left.right.ok sub120Knots samples sector162.right 40960 8192 = true := axisJoin y162.left.left.right.left.right y162LLRLR_head y162LLRLRL_ok y162LLRLRR_ok
theorem y162LLRL_ok : y162.left.left.right.left.ok sub120Knots samples sector162.right 32768 16384 = true := axisJoin y162.left.left.right.left y162LLRL_head y162LLRLL_ok y162LLRLR_ok
theorem y162LLRR_ok : y162.left.left.right.right.ok sub120Knots samples sector162.right 49152 16384 = true := axisJoin y162.left.left.right.right y162LLRR_head y162LLRRL_ok y162LLRRR_ok
theorem y162LLR_ok : y162.left.left.right.ok sub120Knots samples sector162.right 32768 32768 = true := axisJoin y162.left.left.right y162LLR_head y162LLRL_ok y162LLRR_ok
theorem y162LL_ok : y162.left.left.ok sub120Knots samples sector162.right 0 65536 = true := axisJoin y162.left.left y162LL_head y162LLL_ok y162LLR_ok
theorem y162L_ok : y162.left.ok sub120Knots samples sector162.right 0 131072 = true := axisJoin y162.left y162L_head y162LL_ok y162LR_ok
theorem y162_ok : y162.ok sub120Knots samples sector162.right 0 262144 = true := axisJoin y162 y162_head y162L_ok y162R_ok
theorem tiles162AAAAC_ok : tiles162AAAAC.ok sector162 8192 8192 8192 x162.left.left.left.left.right y162.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles162AAAACA_ok tiles162AAAACB_ok tiles162AAAACC_ok
theorem tiles162AAAA_ok : tiles162AAAA.ok sector162 0 0 16384 x162.left.left.left.left y162.left.left.left.left = true := diagJoin (by decide +kernel) tiles162AAAAA_ok tiles162AAAAB_ok tiles162AAAAC_ok
theorem tiles162AAACA_ok : tiles162AAACA.ok sector162 16384 16384 8192 x162.left.left.left.right.left y162.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles162AAACAA_ok tiles162AAACAB_ok tiles162AAACAC_ok
theorem tiles162AAAC_ok : tiles162AAAC.ok sector162 16384 16384 16384 x162.left.left.left.right y162.left.left.left.right = true := diagJoin (by decide +kernel) tiles162AAACA_ok tiles162AAACB_ok tiles162AAACC_ok
theorem tiles162AAA_ok : tiles162AAA.ok sector162 0 0 32768 x162.left.left.left y162.left.left.left = true := diagJoin (by decide +kernel) tiles162AAAA_ok tiles162AAAB_ok tiles162AAAC_ok
theorem tiles162AACA_ok : tiles162AACA.ok sector162 32768 32768 16384 x162.left.left.right.left y162.left.left.right.left = true := diagJoin (by decide +kernel) tiles162AACAA_ok tiles162AACAB_ok tiles162AACAC_ok
theorem tiles162AACC_ok : tiles162AACC.ok sector162 49152 49152 16384 x162.left.left.right.right y162.left.left.right.right = true := diagJoin (by decide +kernel) tiles162AACCA_ok tiles162AACCB_ok tiles162AACCC_ok
theorem tiles162AAC_ok : tiles162AAC.ok sector162 32768 32768 32768 x162.left.left.right y162.left.left.right = true := diagJoin (by decide +kernel) tiles162AACA_ok tiles162AACB_ok tiles162AACC_ok
theorem tiles162AA_ok : tiles162AA.ok sector162 0 0 65536 x162.left.left y162.left.left = true := diagJoin (by decide +kernel) tiles162AAA_ok tiles162AAB_ok tiles162AAC_ok
theorem tiles162A_ok : tiles162A.ok sector162 0 0 131072 x162.left y162.left = true := diagJoin (by decide +kernel) tiles162AA_ok tiles162AB_ok tiles162AC_ok
theorem tiles162_ok : tiles162.ok sector162 0 0 262144 x162 y162 = true := diagJoin (by decide +kernel) tiles162A_ok tiles162B_ok tiles162C_ok
end PerdewSunFx.Sub120
