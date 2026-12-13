import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk7
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk29
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk45
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk62
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk78
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk98
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk119
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk137
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk155

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x7_ok : x7.ok sub120Knots samples sector7.left 0 262144 = true := axisJoin x7 x7_head x7L_ok x7R_ok
theorem x23LR_ok : x23.left.right.ok sub120Knots samples sector23.left 65536 65536 = true := axisJoin x23.left.right x23LR_head x23LRL_ok x23LRR_ok
theorem x23L_ok : x23.left.ok sub120Knots samples sector23.left 0 131072 = true := axisJoin x23.left x23L_head x23LL_ok x23LR_ok
theorem x23_ok : x23.ok sub120Knots samples sector23.left 0 262144 = true := axisJoin x23 x23_head x23L_ok x23R_ok
theorem tiles23_ok : tiles23.ok sector23 0 0 262144 x23 y23 = true := diagJoin (by decide +kernel) tiles23A_ok tiles23B_ok tiles23C_ok
theorem x39LRL_ok : x39.left.right.left.ok sub120Knots samples sector39.left 65536 32768 = true := axisJoin x39.left.right.left x39LRL_head x39LRLL_ok x39LRLR_ok
theorem x39LRR_ok : x39.left.right.right.ok sub120Knots samples sector39.left 98304 32768 = true := axisJoin x39.left.right.right x39LRR_head x39LRRL_ok x39LRRR_ok
theorem x39LR_ok : x39.left.right.ok sub120Knots samples sector39.left 65536 65536 = true := axisJoin x39.left.right x39LR_head x39LRL_ok x39LRR_ok
theorem x39L_ok : x39.left.ok sub120Knots samples sector39.left 0 131072 = true := axisJoin x39.left x39L_head x39LL_ok x39LR_ok
theorem x39_ok : x39.ok sub120Knots samples sector39.left 0 262144 = true := axisJoin x39 x39_head x39L_ok x39R_ok
theorem tiles39AB_ok : tiles39AB.ok sector39 65536 0 65536 x39.left.right y39.left.left = true := fullJoin (by decide +kernel) tiles39ABA_ok tiles39ABB_ok tiles39ABC_ok tiles39ABD_ok
theorem tiles39A_ok : tiles39A.ok sector39 0 0 131072 x39.left y39.left = true := diagJoin (by decide +kernel) tiles39AA_ok tiles39AB_ok tiles39AC_ok
theorem tiles39_ok : tiles39.ok sector39 0 0 262144 x39 y39 = true := diagJoin (by decide +kernel) tiles39A_ok tiles39B_ok tiles39C_ok
theorem x55LL_ok : x55.left.left.ok sub120Knots samples sector55.left 0 65536 = true := axisJoin x55.left.left x55LL_head x55LLL_ok x55LLR_ok
theorem x55LRL_ok : x55.left.right.left.ok sub120Knots samples sector55.left 65536 32768 = true := axisJoin x55.left.right.left x55LRL_head x55LRLL_ok x55LRLR_ok
theorem x55LRR_ok : x55.left.right.right.ok sub120Knots samples sector55.left 98304 32768 = true := axisJoin x55.left.right.right x55LRR_head x55LRRL_ok x55LRRR_ok
theorem x55LR_ok : x55.left.right.ok sub120Knots samples sector55.left 65536 65536 = true := axisJoin x55.left.right x55LR_head x55LRL_ok x55LRR_ok
theorem x55L_ok : x55.left.ok sub120Knots samples sector55.left 0 131072 = true := axisJoin x55.left x55L_head x55LL_ok x55LR_ok
theorem x55_ok : x55.ok sub120Knots samples sector55.left 0 262144 = true := axisJoin x55 x55_head x55L_ok x55R_ok
theorem y55LLL_ok : y55.left.left.left.ok sub120Knots samples sector55.right 0 32768 = true := axisJoin y55.left.left.left y55LLL_head y55LLLL_ok y55LLLR_ok
theorem y55LL_ok : y55.left.left.ok sub120Knots samples sector55.right 0 65536 = true := axisJoin y55.left.left y55LL_head y55LLL_ok y55LLR_ok
theorem y55L_ok : y55.left.ok sub120Knots samples sector55.right 0 131072 = true := axisJoin y55.left y55L_head y55LL_ok y55LR_ok
theorem y55_ok : y55.ok sub120Knots samples sector55.right 0 262144 = true := axisJoin y55 y55_head y55L_ok y55R_ok
theorem tiles55AB_ok : tiles55AB.ok sector55 65536 0 65536 x55.left.right y55.left.left = true := fullJoin (by decide +kernel) tiles55ABA_ok tiles55ABB_ok tiles55ABC_ok tiles55ABD_ok
theorem tiles55A_ok : tiles55A.ok sector55 0 0 131072 x55.left y55.left = true := diagJoin (by decide +kernel) tiles55AA_ok tiles55AB_ok tiles55AC_ok
theorem tiles55_ok : tiles55.ok sector55 0 0 262144 x55 y55 = true := diagJoin (by decide +kernel) tiles55A_ok tiles55B_ok tiles55C_ok
theorem x71LLRL_ok : x71.left.left.right.left.ok sub120Knots samples sector71.left 32768 16384 = true := axisJoin x71.left.left.right.left x71LLRL_head x71LLRLL_ok x71LLRLR_ok
theorem x71LLR_ok : x71.left.left.right.ok sub120Knots samples sector71.left 32768 32768 = true := axisJoin x71.left.left.right x71LLR_head x71LLRL_ok x71LLRR_ok
theorem x71LL_ok : x71.left.left.ok sub120Knots samples sector71.left 0 65536 = true := axisJoin x71.left.left x71LL_head x71LLL_ok x71LLR_ok
theorem x71LRL_ok : x71.left.right.left.ok sub120Knots samples sector71.left 65536 32768 = true := axisJoin x71.left.right.left x71LRL_head x71LRLL_ok x71LRLR_ok
theorem x71LRR_ok : x71.left.right.right.ok sub120Knots samples sector71.left 98304 32768 = true := axisJoin x71.left.right.right x71LRR_head x71LRRL_ok x71LRRR_ok
theorem x71LR_ok : x71.left.right.ok sub120Knots samples sector71.left 65536 65536 = true := axisJoin x71.left.right x71LR_head x71LRL_ok x71LRR_ok
theorem x71L_ok : x71.left.ok sub120Knots samples sector71.left 0 131072 = true := axisJoin x71.left x71L_head x71LL_ok x71LR_ok
theorem x71_ok : x71.ok sub120Knots samples sector71.left 0 262144 = true := axisJoin x71 x71_head x71L_ok x71R_ok
theorem y71LLL_ok : y71.left.left.left.ok sub120Knots samples sector71.right 0 32768 = true := axisJoin y71.left.left.left y71LLL_head y71LLLL_ok y71LLLR_ok
theorem y71LL_ok : y71.left.left.ok sub120Knots samples sector71.right 0 65536 = true := axisJoin y71.left.left y71LL_head y71LLL_ok y71LLR_ok
theorem y71L_ok : y71.left.ok sub120Knots samples sector71.right 0 131072 = true := axisJoin y71.left y71L_head y71LL_ok y71LR_ok
theorem y71_ok : y71.ok sub120Knots samples sector71.right 0 262144 = true := axisJoin y71 y71_head y71L_ok y71R_ok
theorem tiles71AAB_ok : tiles71AAB.ok sector71 32768 0 32768 x71.left.left.right y71.left.left.left = true := fullJoin (by decide +kernel) tiles71AABA_ok tiles71AABB_ok tiles71AABC_ok tiles71AABD_ok
theorem tiles71AA_ok : tiles71AA.ok sector71 0 0 65536 x71.left.left y71.left.left = true := diagJoin (by decide +kernel) tiles71AAA_ok tiles71AAB_ok tiles71AAC_ok
theorem tiles71AB_ok : tiles71AB.ok sector71 65536 0 65536 x71.left.right y71.left.left = true := fullJoin (by decide +kernel) tiles71ABA_ok tiles71ABB_ok tiles71ABC_ok tiles71ABD_ok
theorem tiles71A_ok : tiles71A.ok sector71 0 0 131072 x71.left y71.left = true := diagJoin (by decide +kernel) tiles71AA_ok tiles71AB_ok tiles71AC_ok
theorem tiles71_ok : tiles71.ok sector71 0 0 262144 x71 y71 = true := diagJoin (by decide +kernel) tiles71A_ok tiles71B_ok tiles71C_ok
theorem x87LLLRR_ok : x87.left.left.left.right.right.ok sub120Knots samples sector87.left 24576 8192 = true := axisJoin x87.left.left.left.right.right x87LLLRR_head x87LLLRRL_ok x87LLLRRR_ok
theorem x87LLLR_ok : x87.left.left.left.right.ok sub120Knots samples sector87.left 16384 16384 = true := axisJoin x87.left.left.left.right x87LLLR_head x87LLLRL_ok x87LLLRR_ok
theorem x87LLL_ok : x87.left.left.left.ok sub120Knots samples sector87.left 0 32768 = true := axisJoin x87.left.left.left x87LLL_head x87LLLL_ok x87LLLR_ok
theorem x87LLRL_ok : x87.left.left.right.left.ok sub120Knots samples sector87.left 32768 16384 = true := axisJoin x87.left.left.right.left x87LLRL_head x87LLRLL_ok x87LLRLR_ok
theorem x87LLR_ok : x87.left.left.right.ok sub120Knots samples sector87.left 32768 32768 = true := axisJoin x87.left.left.right x87LLR_head x87LLRL_ok x87LLRR_ok
theorem x87LL_ok : x87.left.left.ok sub120Knots samples sector87.left 0 65536 = true := axisJoin x87.left.left x87LL_head x87LLL_ok x87LLR_ok
theorem x87LRLR_ok : x87.left.right.left.right.ok sub120Knots samples sector87.left 81920 16384 = true := axisJoin x87.left.right.left.right x87LRLR_head x87LRLRL_ok x87LRLRR_ok
theorem x87LRL_ok : x87.left.right.left.ok sub120Knots samples sector87.left 65536 32768 = true := axisJoin x87.left.right.left x87LRL_head x87LRLL_ok x87LRLR_ok
theorem x87LRRL_ok : x87.left.right.right.left.ok sub120Knots samples sector87.left 98304 16384 = true := axisJoin x87.left.right.right.left x87LRRL_head x87LRRLL_ok x87LRRLR_ok
theorem x87LRR_ok : x87.left.right.right.ok sub120Knots samples sector87.left 98304 32768 = true := axisJoin x87.left.right.right x87LRR_head x87LRRL_ok x87LRRR_ok
theorem x87LR_ok : x87.left.right.ok sub120Knots samples sector87.left 65536 65536 = true := axisJoin x87.left.right x87LR_head x87LRL_ok x87LRR_ok
theorem x87L_ok : x87.left.ok sub120Knots samples sector87.left 0 131072 = true := axisJoin x87.left x87L_head x87LL_ok x87LR_ok
theorem x87_ok : x87.ok sub120Knots samples sector87.left 0 262144 = true := axisJoin x87 x87_head x87L_ok x87R_ok
theorem y87LLLLR_ok : y87.left.left.left.left.right.ok sub120Knots samples sector87.right 8192 8192 = true := axisJoin y87.left.left.left.left.right y87LLLLR_head y87LLLLRL_ok y87LLLLRR_ok
theorem y87LLLL_ok : y87.left.left.left.left.ok sub120Knots samples sector87.right 0 16384 = true := axisJoin y87.left.left.left.left y87LLLL_head y87LLLLL_ok y87LLLLR_ok
theorem y87LLL_ok : y87.left.left.left.ok sub120Knots samples sector87.right 0 32768 = true := axisJoin y87.left.left.left y87LLL_head y87LLLL_ok y87LLLR_ok
theorem y87LL_ok : y87.left.left.ok sub120Knots samples sector87.right 0 65536 = true := axisJoin y87.left.left y87LL_head y87LLL_ok y87LLR_ok
theorem y87L_ok : y87.left.ok sub120Knots samples sector87.right 0 131072 = true := axisJoin y87.left y87L_head y87LL_ok y87LR_ok
theorem y87_ok : y87.ok sub120Knots samples sector87.right 0 262144 = true := axisJoin y87 y87_head y87L_ok y87R_ok
theorem tiles87AAB_ok : tiles87AAB.ok sector87 32768 0 32768 x87.left.left.right y87.left.left.left = true := fullJoin (by decide +kernel) tiles87AABA_ok tiles87AABB_ok tiles87AABC_ok tiles87AABD_ok
theorem tiles87AA_ok : tiles87AA.ok sector87 0 0 65536 x87.left.left y87.left.left = true := diagJoin (by decide +kernel) tiles87AAA_ok tiles87AAB_ok tiles87AAC_ok
theorem tiles87ABAD_ok : tiles87ABAD.ok sector87 81920 16384 16384 x87.left.right.left.right y87.left.left.left.right = true := fullJoin (by decide +kernel) tiles87ABADA_ok tiles87ABADB_ok tiles87ABADC_ok tiles87ABADD_ok
theorem tiles87ABA_ok : tiles87ABA.ok sector87 65536 0 32768 x87.left.right.left y87.left.left.left = true := fullJoin (by decide +kernel) tiles87ABAA_ok tiles87ABAB_ok tiles87ABAC_ok tiles87ABAD_ok
theorem tiles87ABD_ok : tiles87ABD.ok sector87 98304 32768 32768 x87.left.right.right y87.left.left.right = true := fullJoin (by decide +kernel) tiles87ABDA_ok tiles87ABDB_ok tiles87ABDC_ok tiles87ABDD_ok
theorem tiles87AB_ok : tiles87AB.ok sector87 65536 0 65536 x87.left.right y87.left.left = true := fullJoin (by decide +kernel) tiles87ABA_ok tiles87ABB_ok tiles87ABC_ok tiles87ABD_ok
theorem tiles87A_ok : tiles87A.ok sector87 0 0 131072 x87.left y87.left = true := diagJoin (by decide +kernel) tiles87AA_ok tiles87AB_ok tiles87AC_ok
theorem tiles87_ok : tiles87.ok sector87 0 0 262144 x87 y87 = true := diagJoin (by decide +kernel) tiles87A_ok tiles87B_ok tiles87C_ok
theorem x103LLLRLR_ok : x103.left.left.left.right.left.right.ok sub120Knots samples sector103.left 20480 4096 = true := axisJoin x103.left.left.left.right.left.right x103LLLRLR_head x103LLLRLRL_ok x103LLLRLRR_ok
theorem x103LLLRL_ok : x103.left.left.left.right.left.ok sub120Knots samples sector103.left 16384 8192 = true := axisJoin x103.left.left.left.right.left x103LLLRL_head x103LLLRLL_ok x103LLLRLR_ok
theorem x103LLLRRL_ok : x103.left.left.left.right.right.left.ok sub120Knots samples sector103.left 24576 4096 = true := axisJoin x103.left.left.left.right.right.left x103LLLRRL_head x103LLLRRLL_ok x103LLLRRLR_ok
theorem x103LLLRR_ok : x103.left.left.left.right.right.ok sub120Knots samples sector103.left 24576 8192 = true := axisJoin x103.left.left.left.right.right x103LLLRR_head x103LLLRRL_ok x103LLLRRR_ok
theorem x103LLLR_ok : x103.left.left.left.right.ok sub120Knots samples sector103.left 16384 16384 = true := axisJoin x103.left.left.left.right x103LLLR_head x103LLLRL_ok x103LLLRR_ok
theorem x103LLL_ok : x103.left.left.left.ok sub120Knots samples sector103.left 0 32768 = true := axisJoin x103.left.left.left x103LLL_head x103LLLL_ok x103LLLR_ok
theorem x103LLRL_ok : x103.left.left.right.left.ok sub120Knots samples sector103.left 32768 16384 = true := axisJoin x103.left.left.right.left x103LLRL_head x103LLRLL_ok x103LLRLR_ok
theorem x103LLRR_ok : x103.left.left.right.right.ok sub120Knots samples sector103.left 49152 16384 = true := axisJoin x103.left.left.right.right x103LLRR_head x103LLRRL_ok x103LLRRR_ok
theorem x103LLR_ok : x103.left.left.right.ok sub120Knots samples sector103.left 32768 32768 = true := axisJoin x103.left.left.right x103LLR_head x103LLRL_ok x103LLRR_ok
theorem x103LL_ok : x103.left.left.ok sub120Knots samples sector103.left 0 65536 = true := axisJoin x103.left.left x103LL_head x103LLL_ok x103LLR_ok
theorem x103LRLL_ok : x103.left.right.left.left.ok sub120Knots samples sector103.left 65536 16384 = true := axisJoin x103.left.right.left.left x103LRLL_head x103LRLLL_ok x103LRLLR_ok
theorem x103LRLR_ok : x103.left.right.left.right.ok sub120Knots samples sector103.left 81920 16384 = true := axisJoin x103.left.right.left.right x103LRLR_head x103LRLRL_ok x103LRLRR_ok
theorem x103LRL_ok : x103.left.right.left.ok sub120Knots samples sector103.left 65536 32768 = true := axisJoin x103.left.right.left x103LRL_head x103LRLL_ok x103LRLR_ok
theorem x103LRR_ok : x103.left.right.right.ok sub120Knots samples sector103.left 98304 32768 = true := axisJoin x103.left.right.right x103LRR_head x103LRRL_ok x103LRRR_ok
theorem x103LR_ok : x103.left.right.ok sub120Knots samples sector103.left 65536 65536 = true := axisJoin x103.left.right x103LR_head x103LRL_ok x103LRR_ok
theorem x103L_ok : x103.left.ok sub120Knots samples sector103.left 0 131072 = true := axisJoin x103.left x103L_head x103LL_ok x103LR_ok
theorem x103_ok : x103.ok sub120Knots samples sector103.left 0 262144 = true := axisJoin x103 x103_head x103L_ok x103R_ok
theorem y103LLLLRL_ok : y103.left.left.left.left.right.left.ok sub120Knots samples sector103.right 8192 4096 = true := axisJoin y103.left.left.left.left.right.left y103LLLLRL_head y103LLLLRLL_ok y103LLLLRLR_ok
theorem y103LLLLR_ok : y103.left.left.left.left.right.ok sub120Knots samples sector103.right 8192 8192 = true := axisJoin y103.left.left.left.left.right y103LLLLR_head y103LLLLRL_ok y103LLLLRR_ok
theorem y103LLLL_ok : y103.left.left.left.left.ok sub120Knots samples sector103.right 0 16384 = true := axisJoin y103.left.left.left.left y103LLLL_head y103LLLLL_ok y103LLLLR_ok
theorem y103LLLR_ok : y103.left.left.left.right.ok sub120Knots samples sector103.right 16384 16384 = true := axisJoin y103.left.left.left.right y103LLLR_head y103LLLRL_ok y103LLLRR_ok
theorem y103LLL_ok : y103.left.left.left.ok sub120Knots samples sector103.right 0 32768 = true := axisJoin y103.left.left.left y103LLL_head y103LLLL_ok y103LLLR_ok
theorem y103LLRL_ok : y103.left.left.right.left.ok sub120Knots samples sector103.right 32768 16384 = true := axisJoin y103.left.left.right.left y103LLRL_head y103LLRLL_ok y103LLRLR_ok
theorem y103LLR_ok : y103.left.left.right.ok sub120Knots samples sector103.right 32768 32768 = true := axisJoin y103.left.left.right y103LLR_head y103LLRL_ok y103LLRR_ok
theorem y103LL_ok : y103.left.left.ok sub120Knots samples sector103.right 0 65536 = true := axisJoin y103.left.left y103LL_head y103LLL_ok y103LLR_ok
theorem y103L_ok : y103.left.ok sub120Knots samples sector103.right 0 131072 = true := axisJoin y103.left y103L_head y103LL_ok y103LR_ok
theorem y103_ok : y103.ok sub120Knots samples sector103.right 0 262144 = true := axisJoin y103 y103_head y103L_ok y103R_ok
theorem tiles103AAAB_ok : tiles103AAAB.ok sector103 16384 0 16384 x103.left.left.left.right y103.left.left.left.left = true := fullJoin (by decide +kernel) tiles103AAABA_ok tiles103AAABB_ok tiles103AAABC_ok tiles103AAABD_ok
theorem tiles103AAA_ok : tiles103AAA.ok sector103 0 0 32768 x103.left.left.left y103.left.left.left = true := diagJoin (by decide +kernel) tiles103AAAA_ok tiles103AAAB_ok tiles103AAAC_ok
theorem tiles103AABD_ok : tiles103AABD.ok sector103 49152 16384 16384 x103.left.left.right.right y103.left.left.left.right = true := fullJoin (by decide +kernel) tiles103AABDA_ok tiles103AABDB_ok tiles103AABDC_ok tiles103AABDD_ok
theorem tiles103AAB_ok : tiles103AAB.ok sector103 32768 0 32768 x103.left.left.right y103.left.left.left = true := fullJoin (by decide +kernel) tiles103AABA_ok tiles103AABB_ok tiles103AABC_ok tiles103AABD_ok
theorem tiles103AA_ok : tiles103AA.ok sector103 0 0 65536 x103.left.left y103.left.left = true := diagJoin (by decide +kernel) tiles103AAA_ok tiles103AAB_ok tiles103AAC_ok
theorem tiles103ABAB_ok : tiles103ABAB.ok sector103 65536 16384 16384 x103.left.right.left.left y103.left.left.left.right = true := fullJoin (by decide +kernel) tiles103ABABA_ok tiles103ABABB_ok tiles103ABABC_ok tiles103ABABD_ok
theorem tiles103ABA_ok : tiles103ABA.ok sector103 65536 0 32768 x103.left.right.left y103.left.left.left = true := fullJoin (by decide +kernel) tiles103ABAA_ok tiles103ABAB_ok tiles103ABAC_ok tiles103ABAD_ok
theorem tiles103ABBC_ok : tiles103ABBC.ok sector103 81920 32768 16384 x103.left.right.left.right y103.left.left.right.left = true := fullJoin (by decide +kernel) tiles103ABBCA_ok tiles103ABBCB_ok tiles103ABBCC_ok tiles103ABBCD_ok
theorem tiles103ABB_ok : tiles103ABB.ok sector103 65536 32768 32768 x103.left.right.left y103.left.left.right = true := fullJoin (by decide +kernel) tiles103ABBA_ok tiles103ABBB_ok tiles103ABBC_ok tiles103ABBD_ok
theorem tiles103ABD_ok : tiles103ABD.ok sector103 98304 32768 32768 x103.left.right.right y103.left.left.right = true := fullJoin (by decide +kernel) tiles103ABDA_ok tiles103ABDB_ok tiles103ABDC_ok tiles103ABDD_ok
theorem tiles103AB_ok : tiles103AB.ok sector103 65536 0 65536 x103.left.right y103.left.left = true := fullJoin (by decide +kernel) tiles103ABA_ok tiles103ABB_ok tiles103ABC_ok tiles103ABD_ok
theorem tiles103A_ok : tiles103A.ok sector103 0 0 131072 x103.left y103.left = true := diagJoin (by decide +kernel) tiles103AA_ok tiles103AB_ok tiles103AC_ok
theorem tiles103_ok : tiles103.ok sector103 0 0 262144 x103 y103 = true := diagJoin (by decide +kernel) tiles103A_ok tiles103B_ok tiles103C_ok
theorem x119LLLRLL_ok : x119.left.left.left.right.left.left.ok sub120Knots samples sector119.left 16384 4096 = true := axisJoin x119.left.left.left.right.left.left x119LLLRLL_head x119LLLRLLL_ok x119LLLRLLR_ok
theorem x119LLLRL_ok : x119.left.left.left.right.left.ok sub120Knots samples sector119.left 16384 8192 = true := axisJoin x119.left.left.left.right.left x119LLLRL_head x119LLLRLL_ok x119LLLRLR_ok
theorem x119LLLR_ok : x119.left.left.left.right.ok sub120Knots samples sector119.left 16384 16384 = true := axisJoin x119.left.left.left.right x119LLLR_head x119LLLRL_ok x119LLLRR_ok
theorem x119LLL_ok : x119.left.left.left.ok sub120Knots samples sector119.left 0 32768 = true := axisJoin x119.left.left.left x119LLL_head x119LLLL_ok x119LLLR_ok
theorem x119LLRL_ok : x119.left.left.right.left.ok sub120Knots samples sector119.left 32768 16384 = true := axisJoin x119.left.left.right.left x119LLRL_head x119LLRLL_ok x119LLRLR_ok
theorem x119LLRR_ok : x119.left.left.right.right.ok sub120Knots samples sector119.left 49152 16384 = true := axisJoin x119.left.left.right.right x119LLRR_head x119LLRRL_ok x119LLRRR_ok
theorem x119LLR_ok : x119.left.left.right.ok sub120Knots samples sector119.left 32768 32768 = true := axisJoin x119.left.left.right x119LLR_head x119LLRL_ok x119LLRR_ok
theorem x119LL_ok : x119.left.left.ok sub120Knots samples sector119.left 0 65536 = true := axisJoin x119.left.left x119LL_head x119LLL_ok x119LLR_ok
theorem x119LRLL_ok : x119.left.right.left.left.ok sub120Knots samples sector119.left 65536 16384 = true := axisJoin x119.left.right.left.left x119LRLL_head x119LRLLL_ok x119LRLLR_ok
theorem x119LRLR_ok : x119.left.right.left.right.ok sub120Knots samples sector119.left 81920 16384 = true := axisJoin x119.left.right.left.right x119LRLR_head x119LRLRL_ok x119LRLRR_ok
theorem x119LRL_ok : x119.left.right.left.ok sub120Knots samples sector119.left 65536 32768 = true := axisJoin x119.left.right.left x119LRL_head x119LRLL_ok x119LRLR_ok
theorem x119LR_ok : x119.left.right.ok sub120Knots samples sector119.left 65536 65536 = true := axisJoin x119.left.right x119LR_head x119LRL_ok x119LRR_ok
theorem x119L_ok : x119.left.ok sub120Knots samples sector119.left 0 131072 = true := axisJoin x119.left x119L_head x119LL_ok x119LR_ok
theorem x119_ok : x119.ok sub120Knots samples sector119.left 0 262144 = true := axisJoin x119 x119_head x119L_ok x119R_ok
theorem y119LLLLRL_ok : y119.left.left.left.left.right.left.ok sub120Knots samples sector119.right 8192 4096 = true := axisJoin y119.left.left.left.left.right.left y119LLLLRL_head y119LLLLRLL_ok y119LLLLRLR_ok
theorem y119LLLLR_ok : y119.left.left.left.left.right.ok sub120Knots samples sector119.right 8192 8192 = true := axisJoin y119.left.left.left.left.right y119LLLLR_head y119LLLLRL_ok y119LLLLRR_ok
theorem y119LLLL_ok : y119.left.left.left.left.ok sub120Knots samples sector119.right 0 16384 = true := axisJoin y119.left.left.left.left y119LLLL_head y119LLLLL_ok y119LLLLR_ok
theorem y119LLLR_ok : y119.left.left.left.right.ok sub120Knots samples sector119.right 16384 16384 = true := axisJoin y119.left.left.left.right y119LLLR_head y119LLLRL_ok y119LLLRR_ok
theorem y119LLL_ok : y119.left.left.left.ok sub120Knots samples sector119.right 0 32768 = true := axisJoin y119.left.left.left y119LLL_head y119LLLL_ok y119LLLR_ok
theorem y119LLRL_ok : y119.left.left.right.left.ok sub120Knots samples sector119.right 32768 16384 = true := axisJoin y119.left.left.right.left y119LLRL_head y119LLRLL_ok y119LLRLR_ok
theorem y119LLR_ok : y119.left.left.right.ok sub120Knots samples sector119.right 32768 32768 = true := axisJoin y119.left.left.right y119LLR_head y119LLRL_ok y119LLRR_ok
theorem y119LL_ok : y119.left.left.ok sub120Knots samples sector119.right 0 65536 = true := axisJoin y119.left.left y119LL_head y119LLL_ok y119LLR_ok
theorem y119L_ok : y119.left.ok sub120Knots samples sector119.right 0 131072 = true := axisJoin y119.left y119L_head y119LL_ok y119LR_ok
theorem y119_ok : y119.ok sub120Knots samples sector119.right 0 262144 = true := axisJoin y119 y119_head y119L_ok y119R_ok
theorem tiles119AAABB_ok : tiles119AAABB.ok sector119 16384 8192 8192 x119.left.left.left.right.left y119.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles119AAABBA_ok tiles119AAABBB_ok tiles119AAABBC_ok tiles119AAABBD_ok
theorem tiles119AAAB_ok : tiles119AAAB.ok sector119 16384 0 16384 x119.left.left.left.right y119.left.left.left.left = true := fullJoin (by decide +kernel) tiles119AAABA_ok tiles119AAABB_ok tiles119AAABC_ok tiles119AAABD_ok
theorem tiles119AAA_ok : tiles119AAA.ok sector119 0 0 32768 x119.left.left.left y119.left.left.left = true := diagJoin (by decide +kernel) tiles119AAAA_ok tiles119AAAB_ok tiles119AAAC_ok
theorem tiles119AABB_ok : tiles119AABB.ok sector119 32768 16384 16384 x119.left.left.right.left y119.left.left.left.right = true := fullJoin (by decide +kernel) tiles119AABBA_ok tiles119AABBB_ok tiles119AABBC_ok tiles119AABBD_ok
theorem tiles119AABD_ok : tiles119AABD.ok sector119 49152 16384 16384 x119.left.left.right.right y119.left.left.left.right = true := fullJoin (by decide +kernel) tiles119AABDA_ok tiles119AABDB_ok tiles119AABDC_ok tiles119AABDD_ok
theorem tiles119AAB_ok : tiles119AAB.ok sector119 32768 0 32768 x119.left.left.right y119.left.left.left = true := fullJoin (by decide +kernel) tiles119AABA_ok tiles119AABB_ok tiles119AABC_ok tiles119AABD_ok
theorem tiles119AA_ok : tiles119AA.ok sector119 0 0 65536 x119.left.left y119.left.left = true := diagJoin (by decide +kernel) tiles119AAA_ok tiles119AAB_ok tiles119AAC_ok
theorem tiles119ABBA_ok : tiles119ABBA.ok sector119 65536 32768 16384 x119.left.right.left.left y119.left.left.right.left = true := fullJoin (by decide +kernel) tiles119ABBAA_ok tiles119ABBAB_ok tiles119ABBAC_ok tiles119ABBAD_ok
theorem tiles119ABB_ok : tiles119ABB.ok sector119 65536 32768 32768 x119.left.right.left y119.left.left.right = true := fullJoin (by decide +kernel) tiles119ABBA_ok tiles119ABBB_ok tiles119ABBC_ok tiles119ABBD_ok
theorem tiles119AB_ok : tiles119AB.ok sector119 65536 0 65536 x119.left.right y119.left.left = true := fullJoin (by decide +kernel) tiles119ABA_ok tiles119ABB_ok tiles119ABC_ok tiles119ABD_ok
theorem tiles119A_ok : tiles119A.ok sector119 0 0 131072 x119.left y119.left = true := diagJoin (by decide +kernel) tiles119AA_ok tiles119AB_ok tiles119AC_ok
theorem tiles119_ok : tiles119.ok sector119 0 0 262144 x119 y119 = true := diagJoin (by decide +kernel) tiles119A_ok tiles119B_ok tiles119C_ok
theorem x135LLLLRR_ok : x135.left.left.left.left.right.right.ok sub120Knots samples sector135.left 12288 4096 = true := axisJoin x135.left.left.left.left.right.right x135LLLLRR_head x135LLLLRRL_ok x135LLLLRRR_ok
theorem x135LLLLR_ok : x135.left.left.left.left.right.ok sub120Knots samples sector135.left 8192 8192 = true := axisJoin x135.left.left.left.left.right x135LLLLR_head x135LLLLRL_ok x135LLLLRR_ok
theorem x135LLLL_ok : x135.left.left.left.left.ok sub120Knots samples sector135.left 0 16384 = true := axisJoin x135.left.left.left.left x135LLLL_head x135LLLLL_ok x135LLLLR_ok
theorem x135LLLRL_ok : x135.left.left.left.right.left.ok sub120Knots samples sector135.left 16384 8192 = true := axisJoin x135.left.left.left.right.left x135LLLRL_head x135LLLRLL_ok x135LLLRLR_ok
theorem x135LLLR_ok : x135.left.left.left.right.ok sub120Knots samples sector135.left 16384 16384 = true := axisJoin x135.left.left.left.right x135LLLR_head x135LLLRL_ok x135LLLRR_ok
theorem x135LLL_ok : x135.left.left.left.ok sub120Knots samples sector135.left 0 32768 = true := axisJoin x135.left.left.left x135LLL_head x135LLLL_ok x135LLLR_ok
theorem x135LLRL_ok : x135.left.left.right.left.ok sub120Knots samples sector135.left 32768 16384 = true := axisJoin x135.left.left.right.left x135LLRL_head x135LLRLL_ok x135LLRLR_ok
theorem x135LLRR_ok : x135.left.left.right.right.ok sub120Knots samples sector135.left 49152 16384 = true := axisJoin x135.left.left.right.right x135LLRR_head x135LLRRL_ok x135LLRRR_ok
theorem x135LLR_ok : x135.left.left.right.ok sub120Knots samples sector135.left 32768 32768 = true := axisJoin x135.left.left.right x135LLR_head x135LLRL_ok x135LLRR_ok
theorem x135LL_ok : x135.left.left.ok sub120Knots samples sector135.left 0 65536 = true := axisJoin x135.left.left x135LL_head x135LLL_ok x135LLR_ok
theorem x135LRLL_ok : x135.left.right.left.left.ok sub120Knots samples sector135.left 65536 16384 = true := axisJoin x135.left.right.left.left x135LRLL_head x135LRLLL_ok x135LRLLR_ok
theorem x135LRL_ok : x135.left.right.left.ok sub120Knots samples sector135.left 65536 32768 = true := axisJoin x135.left.right.left x135LRL_head x135LRLL_ok x135LRLR_ok
theorem x135LR_ok : x135.left.right.ok sub120Knots samples sector135.left 65536 65536 = true := axisJoin x135.left.right x135LR_head x135LRL_ok x135LRR_ok
theorem x135L_ok : x135.left.ok sub120Knots samples sector135.left 0 131072 = true := axisJoin x135.left x135L_head x135LL_ok x135LR_ok
theorem x135_ok : x135.ok sub120Knots samples sector135.left 0 262144 = true := axisJoin x135 x135_head x135L_ok x135R_ok
theorem y135LLLLRL_ok : y135.left.left.left.left.right.left.ok sub120Knots samples sector135.right 8192 4096 = true := axisJoin y135.left.left.left.left.right.left y135LLLLRL_head y135LLLLRLL_ok y135LLLLRLR_ok
theorem y135LLLLR_ok : y135.left.left.left.left.right.ok sub120Knots samples sector135.right 8192 8192 = true := axisJoin y135.left.left.left.left.right y135LLLLR_head y135LLLLRL_ok y135LLLLRR_ok
theorem y135LLLL_ok : y135.left.left.left.left.ok sub120Knots samples sector135.right 0 16384 = true := axisJoin y135.left.left.left.left y135LLLL_head y135LLLLL_ok y135LLLLR_ok
theorem y135LLLR_ok : y135.left.left.left.right.ok sub120Knots samples sector135.right 16384 16384 = true := axisJoin y135.left.left.left.right y135LLLR_head y135LLLRL_ok y135LLLRR_ok
theorem y135LLL_ok : y135.left.left.left.ok sub120Knots samples sector135.right 0 32768 = true := axisJoin y135.left.left.left y135LLL_head y135LLLL_ok y135LLLR_ok
theorem y135LLRL_ok : y135.left.left.right.left.ok sub120Knots samples sector135.right 32768 16384 = true := axisJoin y135.left.left.right.left y135LLRL_head y135LLRLL_ok y135LLRLR_ok
theorem y135LLR_ok : y135.left.left.right.ok sub120Knots samples sector135.right 32768 32768 = true := axisJoin y135.left.left.right y135LLR_head y135LLRL_ok y135LLRR_ok
theorem y135LL_ok : y135.left.left.ok sub120Knots samples sector135.right 0 65536 = true := axisJoin y135.left.left y135LL_head y135LLL_ok y135LLR_ok
theorem y135L_ok : y135.left.ok sub120Knots samples sector135.right 0 131072 = true := axisJoin y135.left y135L_head y135LL_ok y135LR_ok
theorem y135_ok : y135.ok sub120Knots samples sector135.right 0 262144 = true := axisJoin y135 y135_head y135L_ok y135R_ok
theorem tiles135AAA_ok : tiles135AAA.ok sector135 0 0 32768 x135.left.left.left y135.left.left.left = true := diagJoin (by decide +kernel) tiles135AAAA_ok tiles135AAAB_ok tiles135AAAC_ok
theorem tiles135AABB_ok : tiles135AABB.ok sector135 32768 16384 16384 x135.left.left.right.left y135.left.left.left.right = true := fullJoin (by decide +kernel) tiles135AABBA_ok tiles135AABBB_ok tiles135AABBC_ok tiles135AABBD_ok
theorem tiles135AAB_ok : tiles135AAB.ok sector135 32768 0 32768 x135.left.left.right y135.left.left.left = true := fullJoin (by decide +kernel) tiles135AABA_ok tiles135AABB_ok tiles135AABC_ok tiles135AABD_ok
theorem tiles135AACB_ok : tiles135AACB.ok sector135 49152 32768 16384 x135.left.left.right.right y135.left.left.right.left = true := fullJoin (by decide +kernel) tiles135AACBA_ok tiles135AACBB_ok tiles135AACBC_ok tiles135AACBD_ok
theorem tiles135AAC_ok : tiles135AAC.ok sector135 32768 32768 32768 x135.left.left.right y135.left.left.right = true := diagJoin (by decide +kernel) tiles135AACA_ok tiles135AACB_ok tiles135AACC_ok
theorem tiles135AA_ok : tiles135AA.ok sector135 0 0 65536 x135.left.left y135.left.left = true := diagJoin (by decide +kernel) tiles135AAA_ok tiles135AAB_ok tiles135AAC_ok
theorem tiles135ABB_ok : tiles135ABB.ok sector135 65536 32768 32768 x135.left.right.left y135.left.left.right = true := fullJoin (by decide +kernel) tiles135ABBA_ok tiles135ABBB_ok tiles135ABBC_ok tiles135ABBD_ok
theorem tiles135AB_ok : tiles135AB.ok sector135 65536 0 65536 x135.left.right y135.left.left = true := fullJoin (by decide +kernel) tiles135ABA_ok tiles135ABB_ok tiles135ABC_ok tiles135ABD_ok
theorem tiles135A_ok : tiles135A.ok sector135 0 0 131072 x135.left y135.left = true := diagJoin (by decide +kernel) tiles135AA_ok tiles135AB_ok tiles135AC_ok
theorem tiles135_ok : tiles135.ok sector135 0 0 262144 x135 y135 = true := diagJoin (by decide +kernel) tiles135A_ok tiles135B_ok tiles135C_ok
theorem x151LLLLRRL_ok : x151.left.left.left.left.right.right.left.ok sub120Knots samples sector151.left 12288 2048 = true := axisJoin x151.left.left.left.left.right.right.left x151LLLLRRL_head x151LLLLRRLL_ok x151LLLLRRLR_ok
theorem x151LLLLRR_ok : x151.left.left.left.left.right.right.ok sub120Knots samples sector151.left 12288 4096 = true := axisJoin x151.left.left.left.left.right.right x151LLLLRR_head x151LLLLRRL_ok x151LLLLRRR_ok
theorem x151LLLLR_ok : x151.left.left.left.left.right.ok sub120Knots samples sector151.left 8192 8192 = true := axisJoin x151.left.left.left.left.right x151LLLLR_head x151LLLLRL_ok x151LLLLRR_ok
theorem x151LLLL_ok : x151.left.left.left.left.ok sub120Knots samples sector151.left 0 16384 = true := axisJoin x151.left.left.left.left x151LLLL_head x151LLLLL_ok x151LLLLR_ok
theorem x151LLLRL_ok : x151.left.left.left.right.left.ok sub120Knots samples sector151.left 16384 8192 = true := axisJoin x151.left.left.left.right.left x151LLLRL_head x151LLLRLL_ok x151LLLRLR_ok
theorem x151LLLR_ok : x151.left.left.left.right.ok sub120Knots samples sector151.left 16384 16384 = true := axisJoin x151.left.left.left.right x151LLLR_head x151LLLRL_ok x151LLLRR_ok
theorem x151LLL_ok : x151.left.left.left.ok sub120Knots samples sector151.left 0 32768 = true := axisJoin x151.left.left.left x151LLL_head x151LLLL_ok x151LLLR_ok
theorem x151LLRLR_ok : x151.left.left.right.left.right.ok sub120Knots samples sector151.left 40960 8192 = true := axisJoin x151.left.left.right.left.right x151LLRLR_head x151LLRLRL_ok x151LLRLRR_ok
theorem x151LLRL_ok : x151.left.left.right.left.ok sub120Knots samples sector151.left 32768 16384 = true := axisJoin x151.left.left.right.left x151LLRL_head x151LLRLL_ok x151LLRLR_ok
theorem x151LLRRL_ok : x151.left.left.right.right.left.ok sub120Knots samples sector151.left 49152 8192 = true := axisJoin x151.left.left.right.right.left x151LLRRL_head x151LLRRLL_ok x151LLRRLR_ok
theorem x151LLRR_ok : x151.left.left.right.right.ok sub120Knots samples sector151.left 49152 16384 = true := axisJoin x151.left.left.right.right x151LLRR_head x151LLRRL_ok x151LLRRR_ok
theorem x151LLR_ok : x151.left.left.right.ok sub120Knots samples sector151.left 32768 32768 = true := axisJoin x151.left.left.right x151LLR_head x151LLRL_ok x151LLRR_ok
theorem x151LL_ok : x151.left.left.ok sub120Knots samples sector151.left 0 65536 = true := axisJoin x151.left.left x151LL_head x151LLL_ok x151LLR_ok
theorem x151LRLLL_ok : x151.left.right.left.left.left.ok sub120Knots samples sector151.left 65536 8192 = true := axisJoin x151.left.right.left.left.left x151LRLLL_head x151LRLLLL_ok x151LRLLLR_ok
theorem x151LRLL_ok : x151.left.right.left.left.ok sub120Knots samples sector151.left 65536 16384 = true := axisJoin x151.left.right.left.left x151LRLL_head x151LRLLL_ok x151LRLLR_ok
theorem x151LRL_ok : x151.left.right.left.ok sub120Knots samples sector151.left 65536 32768 = true := axisJoin x151.left.right.left x151LRL_head x151LRLL_ok x151LRLR_ok
theorem x151LR_ok : x151.left.right.ok sub120Knots samples sector151.left 65536 65536 = true := axisJoin x151.left.right x151LR_head x151LRL_ok x151LRR_ok
theorem x151L_ok : x151.left.ok sub120Knots samples sector151.left 0 131072 = true := axisJoin x151.left x151L_head x151LL_ok x151LR_ok
theorem x151_ok : x151.ok sub120Knots samples sector151.left 0 262144 = true := axisJoin x151 x151_head x151L_ok x151R_ok
theorem y151LLLLRLR_ok : y151.left.left.left.left.right.left.right.ok sub120Knots samples sector151.right 10240 2048 = true := axisJoin y151.left.left.left.left.right.left.right y151LLLLRLR_head y151LLLLRLRL_ok y151LLLLRLRR_ok
theorem y151LLLLRL_ok : y151.left.left.left.left.right.left.ok sub120Knots samples sector151.right 8192 4096 = true := axisJoin y151.left.left.left.left.right.left y151LLLLRL_head y151LLLLRLL_ok y151LLLLRLR_ok
theorem y151LLLLR_ok : y151.left.left.left.left.right.ok sub120Knots samples sector151.right 8192 8192 = true := axisJoin y151.left.left.left.left.right y151LLLLR_head y151LLLLRL_ok y151LLLLRR_ok
theorem y151LLLL_ok : y151.left.left.left.left.ok sub120Knots samples sector151.right 0 16384 = true := axisJoin y151.left.left.left.left y151LLLL_head y151LLLLL_ok y151LLLLR_ok
theorem y151LLLRL_ok : y151.left.left.left.right.left.ok sub120Knots samples sector151.right 16384 8192 = true := axisJoin y151.left.left.left.right.left y151LLLRL_head y151LLLRLL_ok y151LLLRLR_ok
theorem y151LLLR_ok : y151.left.left.left.right.ok sub120Knots samples sector151.right 16384 16384 = true := axisJoin y151.left.left.left.right y151LLLR_head y151LLLRL_ok y151LLLRR_ok
theorem y151LLL_ok : y151.left.left.left.ok sub120Knots samples sector151.right 0 32768 = true := axisJoin y151.left.left.left y151LLL_head y151LLLL_ok y151LLLR_ok
theorem y151LLRLL_ok : y151.left.left.right.left.left.ok sub120Knots samples sector151.right 32768 8192 = true := axisJoin y151.left.left.right.left.left y151LLRLL_head y151LLRLLL_ok y151LLRLLR_ok
theorem y151LLRL_ok : y151.left.left.right.left.ok sub120Knots samples sector151.right 32768 16384 = true := axisJoin y151.left.left.right.left y151LLRL_head y151LLRLL_ok y151LLRLR_ok
theorem y151LLRRL_ok : y151.left.left.right.right.left.ok sub120Knots samples sector151.right 49152 8192 = true := axisJoin y151.left.left.right.right.left y151LLRRL_head y151LLRRLL_ok y151LLRRLR_ok
theorem y151LLRR_ok : y151.left.left.right.right.ok sub120Knots samples sector151.right 49152 16384 = true := axisJoin y151.left.left.right.right y151LLRR_head y151LLRRL_ok y151LLRRR_ok
theorem y151LLR_ok : y151.left.left.right.ok sub120Knots samples sector151.right 32768 32768 = true := axisJoin y151.left.left.right y151LLR_head y151LLRL_ok y151LLRR_ok
theorem y151LL_ok : y151.left.left.ok sub120Knots samples sector151.right 0 65536 = true := axisJoin y151.left.left y151LL_head y151LLL_ok y151LLR_ok
theorem y151L_ok : y151.left.ok sub120Knots samples sector151.right 0 131072 = true := axisJoin y151.left y151L_head y151LL_ok y151LR_ok
theorem y151_ok : y151.ok sub120Knots samples sector151.right 0 262144 = true := axisJoin y151 y151_head y151L_ok y151R_ok
theorem tiles151AAAACB_ok : tiles151AAAACB.ok sector151 12288 8192 4096 x151.left.left.left.left.right.right y151.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles151AAAACBA_ok tiles151AAAACBB_ok tiles151AAAACBC_ok tiles151AAAACBD_ok
theorem tiles151AAAAC_ok : tiles151AAAAC.ok sector151 8192 8192 8192 x151.left.left.left.left.right y151.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles151AAAACA_ok tiles151AAAACB_ok tiles151AAAACC_ok
theorem tiles151AAAA_ok : tiles151AAAA.ok sector151 0 0 16384 x151.left.left.left.left y151.left.left.left.left = true := diagJoin (by decide +kernel) tiles151AAAAA_ok tiles151AAAAB_ok tiles151AAAAC_ok
theorem tiles151AAAC_ok : tiles151AAAC.ok sector151 16384 16384 16384 x151.left.left.left.right y151.left.left.left.right = true := diagJoin (by decide +kernel) tiles151AAACA_ok tiles151AAACB_ok tiles151AAACC_ok
theorem tiles151AAA_ok : tiles151AAA.ok sector151 0 0 32768 x151.left.left.left y151.left.left.left = true := diagJoin (by decide +kernel) tiles151AAAA_ok tiles151AAAB_ok tiles151AAAC_ok
theorem tiles151AACA_ok : tiles151AACA.ok sector151 32768 32768 16384 x151.left.left.right.left y151.left.left.right.left = true := diagJoin (by decide +kernel) tiles151AACAA_ok tiles151AACAB_ok tiles151AACAC_ok
theorem tiles151AACB_ok : tiles151AACB.ok sector151 49152 32768 16384 x151.left.left.right.right y151.left.left.right.left = true := fullJoin (by decide +kernel) tiles151AACBA_ok tiles151AACBB_ok tiles151AACBC_ok tiles151AACBD_ok
theorem tiles151AAC_ok : tiles151AAC.ok sector151 32768 32768 32768 x151.left.left.right y151.left.left.right = true := diagJoin (by decide +kernel) tiles151AACA_ok tiles151AACB_ok tiles151AACC_ok
theorem tiles151AA_ok : tiles151AA.ok sector151 0 0 65536 x151.left.left y151.left.left = true := diagJoin (by decide +kernel) tiles151AAA_ok tiles151AAB_ok tiles151AAC_ok
theorem tiles151ABBB_ok : tiles151ABBB.ok sector151 65536 49152 16384 x151.left.right.left.left y151.left.left.right.right = true := fullJoin (by decide +kernel) tiles151ABBBA_ok tiles151ABBBB_ok tiles151ABBBC_ok tiles151ABBBD_ok
theorem tiles151ABB_ok : tiles151ABB.ok sector151 65536 32768 32768 x151.left.right.left y151.left.left.right = true := fullJoin (by decide +kernel) tiles151ABBA_ok tiles151ABBB_ok tiles151ABBC_ok tiles151ABBD_ok
theorem tiles151AB_ok : tiles151AB.ok sector151 65536 0 65536 x151.left.right y151.left.left = true := fullJoin (by decide +kernel) tiles151ABA_ok tiles151ABB_ok tiles151ABC_ok tiles151ABD_ok
theorem tiles151A_ok : tiles151A.ok sector151 0 0 131072 x151.left y151.left = true := diagJoin (by decide +kernel) tiles151AA_ok tiles151AB_ok tiles151AC_ok
theorem tiles151_ok : tiles151.ok sector151 0 0 262144 x151 y151 = true := diagJoin (by decide +kernel) tiles151A_ok tiles151B_ok tiles151C_ok
end PerdewSunFx.Sub120
