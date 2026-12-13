import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk11
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk26
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk42
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk58
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk75
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk91
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk107
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk123
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk138
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk152

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x11_ok : x11.ok sub120Knots samples sector11.left 0 262144 = true := axisJoin x11 x11_head x11L_ok x11R_ok
theorem x27LR_ok : x27.left.right.ok sub120Knots samples sector27.left 65536 65536 = true := axisJoin x27.left.right x27LR_head x27LRL_ok x27LRR_ok
theorem x27L_ok : x27.left.ok sub120Knots samples sector27.left 0 131072 = true := axisJoin x27.left x27L_head x27LL_ok x27LR_ok
theorem x27_ok : x27.ok sub120Knots samples sector27.left 0 262144 = true := axisJoin x27 x27_head x27L_ok x27R_ok
theorem tiles27_ok : tiles27.ok sector27 0 0 262144 x27 y27 = true := diagJoin (by decide +kernel) tiles27A_ok tiles27B_ok tiles27C_ok
theorem x43LRL_ok : x43.left.right.left.ok sub120Knots samples sector43.left 65536 32768 = true := axisJoin x43.left.right.left x43LRL_head x43LRLL_ok x43LRLR_ok
theorem x43LRR_ok : x43.left.right.right.ok sub120Knots samples sector43.left 98304 32768 = true := axisJoin x43.left.right.right x43LRR_head x43LRRL_ok x43LRRR_ok
theorem x43LR_ok : x43.left.right.ok sub120Knots samples sector43.left 65536 65536 = true := axisJoin x43.left.right x43LR_head x43LRL_ok x43LRR_ok
theorem x43L_ok : x43.left.ok sub120Knots samples sector43.left 0 131072 = true := axisJoin x43.left x43L_head x43LL_ok x43LR_ok
theorem x43_ok : x43.ok sub120Knots samples sector43.left 0 262144 = true := axisJoin x43 x43_head x43L_ok x43R_ok
theorem y43LLL_ok : y43.left.left.left.ok sub120Knots samples sector43.right 0 32768 = true := axisJoin y43.left.left.left y43LLL_head y43LLLL_ok y43LLLR_ok
theorem y43LL_ok : y43.left.left.ok sub120Knots samples sector43.right 0 65536 = true := axisJoin y43.left.left y43LL_head y43LLL_ok y43LLR_ok
theorem y43L_ok : y43.left.ok sub120Knots samples sector43.right 0 131072 = true := axisJoin y43.left y43L_head y43LL_ok y43LR_ok
theorem y43_ok : y43.ok sub120Knots samples sector43.right 0 262144 = true := axisJoin y43 y43_head y43L_ok y43R_ok
theorem tiles43AB_ok : tiles43AB.ok sector43 65536 0 65536 x43.left.right y43.left.left = true := fullJoin (by decide +kernel) tiles43ABA_ok tiles43ABB_ok tiles43ABC_ok tiles43ABD_ok
theorem tiles43A_ok : tiles43A.ok sector43 0 0 131072 x43.left y43.left = true := diagJoin (by decide +kernel) tiles43AA_ok tiles43AB_ok tiles43AC_ok
theorem tiles43_ok : tiles43.ok sector43 0 0 262144 x43 y43 = true := diagJoin (by decide +kernel) tiles43A_ok tiles43B_ok tiles43C_ok
theorem x59LLR_ok : x59.left.left.right.ok sub120Knots samples sector59.left 32768 32768 = true := axisJoin x59.left.left.right x59LLR_head x59LLRL_ok x59LLRR_ok
theorem x59LL_ok : x59.left.left.ok sub120Knots samples sector59.left 0 65536 = true := axisJoin x59.left.left x59LL_head x59LLL_ok x59LLR_ok
theorem x59LRL_ok : x59.left.right.left.ok sub120Knots samples sector59.left 65536 32768 = true := axisJoin x59.left.right.left x59LRL_head x59LRLL_ok x59LRLR_ok
theorem x59LRR_ok : x59.left.right.right.ok sub120Knots samples sector59.left 98304 32768 = true := axisJoin x59.left.right.right x59LRR_head x59LRRL_ok x59LRRR_ok
theorem x59LR_ok : x59.left.right.ok sub120Knots samples sector59.left 65536 65536 = true := axisJoin x59.left.right x59LR_head x59LRL_ok x59LRR_ok
theorem x59L_ok : x59.left.ok sub120Knots samples sector59.left 0 131072 = true := axisJoin x59.left x59L_head x59LL_ok x59LR_ok
theorem x59_ok : x59.ok sub120Knots samples sector59.left 0 262144 = true := axisJoin x59 x59_head x59L_ok x59R_ok
theorem y59LLL_ok : y59.left.left.left.ok sub120Knots samples sector59.right 0 32768 = true := axisJoin y59.left.left.left y59LLL_head y59LLLL_ok y59LLLR_ok
theorem y59LL_ok : y59.left.left.ok sub120Knots samples sector59.right 0 65536 = true := axisJoin y59.left.left y59LL_head y59LLL_ok y59LLR_ok
theorem y59L_ok : y59.left.ok sub120Knots samples sector59.right 0 131072 = true := axisJoin y59.left y59L_head y59LL_ok y59LR_ok
theorem y59_ok : y59.ok sub120Knots samples sector59.right 0 262144 = true := axisJoin y59 y59_head y59L_ok y59R_ok
theorem tiles59AB_ok : tiles59AB.ok sector59 65536 0 65536 x59.left.right y59.left.left = true := fullJoin (by decide +kernel) tiles59ABA_ok tiles59ABB_ok tiles59ABC_ok tiles59ABD_ok
theorem tiles59A_ok : tiles59A.ok sector59 0 0 131072 x59.left y59.left = true := diagJoin (by decide +kernel) tiles59AA_ok tiles59AB_ok tiles59AC_ok
theorem tiles59_ok : tiles59.ok sector59 0 0 262144 x59 y59 = true := diagJoin (by decide +kernel) tiles59A_ok tiles59B_ok tiles59C_ok
theorem x75LLRL_ok : x75.left.left.right.left.ok sub120Knots samples sector75.left 32768 16384 = true := axisJoin x75.left.left.right.left x75LLRL_head x75LLRLL_ok x75LLRLR_ok
theorem x75LLR_ok : x75.left.left.right.ok sub120Knots samples sector75.left 32768 32768 = true := axisJoin x75.left.left.right x75LLR_head x75LLRL_ok x75LLRR_ok
theorem x75LL_ok : x75.left.left.ok sub120Knots samples sector75.left 0 65536 = true := axisJoin x75.left.left x75LL_head x75LLL_ok x75LLR_ok
theorem x75LRLR_ok : x75.left.right.left.right.ok sub120Knots samples sector75.left 81920 16384 = true := axisJoin x75.left.right.left.right x75LRLR_head x75LRLRL_ok x75LRLRR_ok
theorem x75LRL_ok : x75.left.right.left.ok sub120Knots samples sector75.left 65536 32768 = true := axisJoin x75.left.right.left x75LRL_head x75LRLL_ok x75LRLR_ok
theorem x75LRRL_ok : x75.left.right.right.left.ok sub120Knots samples sector75.left 98304 16384 = true := axisJoin x75.left.right.right.left x75LRRL_head x75LRRLL_ok x75LRRLR_ok
theorem x75LRR_ok : x75.left.right.right.ok sub120Knots samples sector75.left 98304 32768 = true := axisJoin x75.left.right.right x75LRR_head x75LRRL_ok x75LRRR_ok
theorem x75LR_ok : x75.left.right.ok sub120Knots samples sector75.left 65536 65536 = true := axisJoin x75.left.right x75LR_head x75LRL_ok x75LRR_ok
theorem x75L_ok : x75.left.ok sub120Knots samples sector75.left 0 131072 = true := axisJoin x75.left x75L_head x75LL_ok x75LR_ok
theorem x75_ok : x75.ok sub120Knots samples sector75.left 0 262144 = true := axisJoin x75 x75_head x75L_ok x75R_ok
theorem y75LLLR_ok : y75.left.left.left.right.ok sub120Knots samples sector75.right 16384 16384 = true := axisJoin y75.left.left.left.right y75LLLR_head y75LLLRL_ok y75LLLRR_ok
theorem y75LLL_ok : y75.left.left.left.ok sub120Knots samples sector75.right 0 32768 = true := axisJoin y75.left.left.left y75LLL_head y75LLLL_ok y75LLLR_ok
theorem y75LL_ok : y75.left.left.ok sub120Knots samples sector75.right 0 65536 = true := axisJoin y75.left.left y75LL_head y75LLL_ok y75LLR_ok
theorem y75L_ok : y75.left.ok sub120Knots samples sector75.right 0 131072 = true := axisJoin y75.left y75L_head y75LL_ok y75LR_ok
theorem y75_ok : y75.ok sub120Knots samples sector75.right 0 262144 = true := axisJoin y75 y75_head y75L_ok y75R_ok
theorem tiles75AAB_ok : tiles75AAB.ok sector75 32768 0 32768 x75.left.left.right y75.left.left.left = true := fullJoin (by decide +kernel) tiles75AABA_ok tiles75AABB_ok tiles75AABC_ok tiles75AABD_ok
theorem tiles75AA_ok : tiles75AA.ok sector75 0 0 65536 x75.left.left y75.left.left = true := diagJoin (by decide +kernel) tiles75AAA_ok tiles75AAB_ok tiles75AAC_ok
theorem tiles75ABA_ok : tiles75ABA.ok sector75 65536 0 32768 x75.left.right.left y75.left.left.left = true := fullJoin (by decide +kernel) tiles75ABAA_ok tiles75ABAB_ok tiles75ABAC_ok tiles75ABAD_ok
theorem tiles75ABCB_ok : tiles75ABCB.ok sector75 98304 16384 16384 x75.left.right.right.left y75.left.left.left.right = true := fullJoin (by decide +kernel) tiles75ABCBA_ok tiles75ABCBB_ok tiles75ABCBC_ok tiles75ABCBD_ok
theorem tiles75ABC_ok : tiles75ABC.ok sector75 98304 0 32768 x75.left.right.right y75.left.left.left = true := fullJoin (by decide +kernel) tiles75ABCA_ok tiles75ABCB_ok tiles75ABCC_ok tiles75ABCD_ok
theorem tiles75AB_ok : tiles75AB.ok sector75 65536 0 65536 x75.left.right y75.left.left = true := fullJoin (by decide +kernel) tiles75ABA_ok tiles75ABB_ok tiles75ABC_ok tiles75ABD_ok
theorem tiles75A_ok : tiles75A.ok sector75 0 0 131072 x75.left y75.left = true := diagJoin (by decide +kernel) tiles75AA_ok tiles75AB_ok tiles75AC_ok
theorem tiles75_ok : tiles75.ok sector75 0 0 262144 x75 y75 = true := diagJoin (by decide +kernel) tiles75A_ok tiles75B_ok tiles75C_ok
theorem x91LLLRR_ok : x91.left.left.left.right.right.ok sub120Knots samples sector91.left 24576 8192 = true := axisJoin x91.left.left.left.right.right x91LLLRR_head x91LLLRRL_ok x91LLLRRR_ok
theorem x91LLLR_ok : x91.left.left.left.right.ok sub120Knots samples sector91.left 16384 16384 = true := axisJoin x91.left.left.left.right x91LLLR_head x91LLLRL_ok x91LLLRR_ok
theorem x91LLL_ok : x91.left.left.left.ok sub120Knots samples sector91.left 0 32768 = true := axisJoin x91.left.left.left x91LLL_head x91LLLL_ok x91LLLR_ok
theorem x91LLRL_ok : x91.left.left.right.left.ok sub120Knots samples sector91.left 32768 16384 = true := axisJoin x91.left.left.right.left x91LLRL_head x91LLRLL_ok x91LLRLR_ok
theorem x91LLRR_ok : x91.left.left.right.right.ok sub120Knots samples sector91.left 49152 16384 = true := axisJoin x91.left.left.right.right x91LLRR_head x91LLRRL_ok x91LLRRR_ok
theorem x91LLR_ok : x91.left.left.right.ok sub120Knots samples sector91.left 32768 32768 = true := axisJoin x91.left.left.right x91LLR_head x91LLRL_ok x91LLRR_ok
theorem x91LL_ok : x91.left.left.ok sub120Knots samples sector91.left 0 65536 = true := axisJoin x91.left.left x91LL_head x91LLL_ok x91LLR_ok
theorem x91LRLL_ok : x91.left.right.left.left.ok sub120Knots samples sector91.left 65536 16384 = true := axisJoin x91.left.right.left.left x91LRLL_head x91LRLLL_ok x91LRLLR_ok
theorem x91LRLR_ok : x91.left.right.left.right.ok sub120Knots samples sector91.left 81920 16384 = true := axisJoin x91.left.right.left.right x91LRLR_head x91LRLRL_ok x91LRLRR_ok
theorem x91LRL_ok : x91.left.right.left.ok sub120Knots samples sector91.left 65536 32768 = true := axisJoin x91.left.right.left x91LRL_head x91LRLL_ok x91LRLR_ok
theorem x91LRRL_ok : x91.left.right.right.left.ok sub120Knots samples sector91.left 98304 16384 = true := axisJoin x91.left.right.right.left x91LRRL_head x91LRRLL_ok x91LRRLR_ok
theorem x91LRR_ok : x91.left.right.right.ok sub120Knots samples sector91.left 98304 32768 = true := axisJoin x91.left.right.right x91LRR_head x91LRRL_ok x91LRRR_ok
theorem x91LR_ok : x91.left.right.ok sub120Knots samples sector91.left 65536 65536 = true := axisJoin x91.left.right x91LR_head x91LRL_ok x91LRR_ok
theorem x91L_ok : x91.left.ok sub120Knots samples sector91.left 0 131072 = true := axisJoin x91.left x91L_head x91LL_ok x91LR_ok
theorem x91_ok : x91.ok sub120Knots samples sector91.left 0 262144 = true := axisJoin x91 x91_head x91L_ok x91R_ok
theorem y91LLLLR_ok : y91.left.left.left.left.right.ok sub120Knots samples sector91.right 8192 8192 = true := axisJoin y91.left.left.left.left.right y91LLLLR_head y91LLLLRL_ok y91LLLLRR_ok
theorem y91LLLL_ok : y91.left.left.left.left.ok sub120Knots samples sector91.right 0 16384 = true := axisJoin y91.left.left.left.left y91LLLL_head y91LLLLL_ok y91LLLLR_ok
theorem y91LLLR_ok : y91.left.left.left.right.ok sub120Knots samples sector91.right 16384 16384 = true := axisJoin y91.left.left.left.right y91LLLR_head y91LLLRL_ok y91LLLRR_ok
theorem y91LLL_ok : y91.left.left.left.ok sub120Knots samples sector91.right 0 32768 = true := axisJoin y91.left.left.left y91LLL_head y91LLLL_ok y91LLLR_ok
theorem y91LL_ok : y91.left.left.ok sub120Knots samples sector91.right 0 65536 = true := axisJoin y91.left.left y91LL_head y91LLL_ok y91LLR_ok
theorem y91L_ok : y91.left.ok sub120Knots samples sector91.right 0 131072 = true := axisJoin y91.left y91L_head y91LL_ok y91LR_ok
theorem y91_ok : y91.ok sub120Knots samples sector91.right 0 262144 = true := axisJoin y91 y91_head y91L_ok y91R_ok
theorem tiles91AAAB_ok : tiles91AAAB.ok sector91 16384 0 16384 x91.left.left.left.right y91.left.left.left.left = true := fullJoin (by decide +kernel) tiles91AAABA_ok tiles91AAABB_ok tiles91AAABC_ok tiles91AAABD_ok
theorem tiles91AAA_ok : tiles91AAA.ok sector91 0 0 32768 x91.left.left.left y91.left.left.left = true := diagJoin (by decide +kernel) tiles91AAAA_ok tiles91AAAB_ok tiles91AAAC_ok
theorem tiles91AAB_ok : tiles91AAB.ok sector91 32768 0 32768 x91.left.left.right y91.left.left.left = true := fullJoin (by decide +kernel) tiles91AABA_ok tiles91AABB_ok tiles91AABC_ok tiles91AABD_ok
theorem tiles91AA_ok : tiles91AA.ok sector91 0 0 65536 x91.left.left y91.left.left = true := diagJoin (by decide +kernel) tiles91AAA_ok tiles91AAB_ok tiles91AAC_ok
theorem tiles91ABAD_ok : tiles91ABAD.ok sector91 81920 16384 16384 x91.left.right.left.right y91.left.left.left.right = true := fullJoin (by decide +kernel) tiles91ABADA_ok tiles91ABADB_ok tiles91ABADC_ok tiles91ABADD_ok
theorem tiles91ABA_ok : tiles91ABA.ok sector91 65536 0 32768 x91.left.right.left y91.left.left.left = true := fullJoin (by decide +kernel) tiles91ABAA_ok tiles91ABAB_ok tiles91ABAC_ok tiles91ABAD_ok
theorem tiles91ABDA_ok : tiles91ABDA.ok sector91 98304 32768 16384 x91.left.right.right.left y91.left.left.right.left = true := fullJoin (by decide +kernel) tiles91ABDAA_ok tiles91ABDAB_ok tiles91ABDAC_ok tiles91ABDAD_ok
theorem tiles91ABD_ok : tiles91ABD.ok sector91 98304 32768 32768 x91.left.right.right y91.left.left.right = true := fullJoin (by decide +kernel) tiles91ABDA_ok tiles91ABDB_ok tiles91ABDC_ok tiles91ABDD_ok
theorem tiles91AB_ok : tiles91AB.ok sector91 65536 0 65536 x91.left.right y91.left.left = true := fullJoin (by decide +kernel) tiles91ABA_ok tiles91ABB_ok tiles91ABC_ok tiles91ABD_ok
theorem tiles91A_ok : tiles91A.ok sector91 0 0 131072 x91.left y91.left = true := diagJoin (by decide +kernel) tiles91AA_ok tiles91AB_ok tiles91AC_ok
theorem tiles91_ok : tiles91.ok sector91 0 0 262144 x91 y91 = true := diagJoin (by decide +kernel) tiles91A_ok tiles91B_ok tiles91C_ok
theorem x107LLLRLR_ok : x107.left.left.left.right.left.right.ok sub120Knots samples sector107.left 20480 4096 = true := axisJoin x107.left.left.left.right.left.right x107LLLRLR_head x107LLLRLRL_ok x107LLLRLRR_ok
theorem x107LLLRL_ok : x107.left.left.left.right.left.ok sub120Knots samples sector107.left 16384 8192 = true := axisJoin x107.left.left.left.right.left x107LLLRL_head x107LLLRLL_ok x107LLLRLR_ok
theorem x107LLLRR_ok : x107.left.left.left.right.right.ok sub120Knots samples sector107.left 24576 8192 = true := axisJoin x107.left.left.left.right.right x107LLLRR_head x107LLLRRL_ok x107LLLRRR_ok
theorem x107LLLR_ok : x107.left.left.left.right.ok sub120Knots samples sector107.left 16384 16384 = true := axisJoin x107.left.left.left.right x107LLLR_head x107LLLRL_ok x107LLLRR_ok
theorem x107LLL_ok : x107.left.left.left.ok sub120Knots samples sector107.left 0 32768 = true := axisJoin x107.left.left.left x107LLL_head x107LLLL_ok x107LLLR_ok
theorem x107LLRL_ok : x107.left.left.right.left.ok sub120Knots samples sector107.left 32768 16384 = true := axisJoin x107.left.left.right.left x107LLRL_head x107LLRLL_ok x107LLRLR_ok
theorem x107LLRR_ok : x107.left.left.right.right.ok sub120Knots samples sector107.left 49152 16384 = true := axisJoin x107.left.left.right.right x107LLRR_head x107LLRRL_ok x107LLRRR_ok
theorem x107LLR_ok : x107.left.left.right.ok sub120Knots samples sector107.left 32768 32768 = true := axisJoin x107.left.left.right x107LLR_head x107LLRL_ok x107LLRR_ok
theorem x107LL_ok : x107.left.left.ok sub120Knots samples sector107.left 0 65536 = true := axisJoin x107.left.left x107LL_head x107LLL_ok x107LLR_ok
theorem x107LRLL_ok : x107.left.right.left.left.ok sub120Knots samples sector107.left 65536 16384 = true := axisJoin x107.left.right.left.left x107LRLL_head x107LRLLL_ok x107LRLLR_ok
theorem x107LRLR_ok : x107.left.right.left.right.ok sub120Knots samples sector107.left 81920 16384 = true := axisJoin x107.left.right.left.right x107LRLR_head x107LRLRL_ok x107LRLRR_ok
theorem x107LRL_ok : x107.left.right.left.ok sub120Knots samples sector107.left 65536 32768 = true := axisJoin x107.left.right.left x107LRL_head x107LRLL_ok x107LRLR_ok
theorem x107LRRL_ok : x107.left.right.right.left.ok sub120Knots samples sector107.left 98304 16384 = true := axisJoin x107.left.right.right.left x107LRRL_head x107LRRLL_ok x107LRRLR_ok
theorem x107LRR_ok : x107.left.right.right.ok sub120Knots samples sector107.left 98304 32768 = true := axisJoin x107.left.right.right x107LRR_head x107LRRL_ok x107LRRR_ok
theorem x107LR_ok : x107.left.right.ok sub120Knots samples sector107.left 65536 65536 = true := axisJoin x107.left.right x107LR_head x107LRL_ok x107LRR_ok
theorem x107L_ok : x107.left.ok sub120Knots samples sector107.left 0 131072 = true := axisJoin x107.left x107L_head x107LL_ok x107LR_ok
theorem x107_ok : x107.ok sub120Knots samples sector107.left 0 262144 = true := axisJoin x107 x107_head x107L_ok x107R_ok
theorem y107LLLLRL_ok : y107.left.left.left.left.right.left.ok sub120Knots samples sector107.right 8192 4096 = true := axisJoin y107.left.left.left.left.right.left y107LLLLRL_head y107LLLLRLL_ok y107LLLLRLR_ok
theorem y107LLLLR_ok : y107.left.left.left.left.right.ok sub120Knots samples sector107.right 8192 8192 = true := axisJoin y107.left.left.left.left.right y107LLLLR_head y107LLLLRL_ok y107LLLLRR_ok
theorem y107LLLL_ok : y107.left.left.left.left.ok sub120Knots samples sector107.right 0 16384 = true := axisJoin y107.left.left.left.left y107LLLL_head y107LLLLL_ok y107LLLLR_ok
theorem y107LLLR_ok : y107.left.left.left.right.ok sub120Knots samples sector107.right 16384 16384 = true := axisJoin y107.left.left.left.right y107LLLR_head y107LLLRL_ok y107LLLRR_ok
theorem y107LLL_ok : y107.left.left.left.ok sub120Knots samples sector107.right 0 32768 = true := axisJoin y107.left.left.left y107LLL_head y107LLLL_ok y107LLLR_ok
theorem y107LLRL_ok : y107.left.left.right.left.ok sub120Knots samples sector107.right 32768 16384 = true := axisJoin y107.left.left.right.left y107LLRL_head y107LLRLL_ok y107LLRLR_ok
theorem y107LLR_ok : y107.left.left.right.ok sub120Knots samples sector107.right 32768 32768 = true := axisJoin y107.left.left.right y107LLR_head y107LLRL_ok y107LLRR_ok
theorem y107LL_ok : y107.left.left.ok sub120Knots samples sector107.right 0 65536 = true := axisJoin y107.left.left y107LL_head y107LLL_ok y107LLR_ok
theorem y107L_ok : y107.left.ok sub120Knots samples sector107.right 0 131072 = true := axisJoin y107.left y107L_head y107LL_ok y107LR_ok
theorem y107_ok : y107.ok sub120Knots samples sector107.right 0 262144 = true := axisJoin y107 y107_head y107L_ok y107R_ok
theorem tiles107AAABB_ok : tiles107AAABB.ok sector107 16384 8192 8192 x107.left.left.left.right.left y107.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles107AAABBA_ok tiles107AAABBB_ok tiles107AAABBC_ok tiles107AAABBD_ok
theorem tiles107AAAB_ok : tiles107AAAB.ok sector107 16384 0 16384 x107.left.left.left.right y107.left.left.left.left = true := fullJoin (by decide +kernel) tiles107AAABA_ok tiles107AAABB_ok tiles107AAABC_ok tiles107AAABD_ok
theorem tiles107AAA_ok : tiles107AAA.ok sector107 0 0 32768 x107.left.left.left y107.left.left.left = true := diagJoin (by decide +kernel) tiles107AAAA_ok tiles107AAAB_ok tiles107AAAC_ok
theorem tiles107AABD_ok : tiles107AABD.ok sector107 49152 16384 16384 x107.left.left.right.right y107.left.left.left.right = true := fullJoin (by decide +kernel) tiles107AABDA_ok tiles107AABDB_ok tiles107AABDC_ok tiles107AABDD_ok
theorem tiles107AAB_ok : tiles107AAB.ok sector107 32768 0 32768 x107.left.left.right y107.left.left.left = true := fullJoin (by decide +kernel) tiles107AABA_ok tiles107AABB_ok tiles107AABC_ok tiles107AABD_ok
theorem tiles107AA_ok : tiles107AA.ok sector107 0 0 65536 x107.left.left y107.left.left = true := diagJoin (by decide +kernel) tiles107AAA_ok tiles107AAB_ok tiles107AAC_ok
theorem tiles107ABBC_ok : tiles107ABBC.ok sector107 81920 32768 16384 x107.left.right.left.right y107.left.left.right.left = true := fullJoin (by decide +kernel) tiles107ABBCA_ok tiles107ABBCB_ok tiles107ABBCC_ok tiles107ABBCD_ok
theorem tiles107ABB_ok : tiles107ABB.ok sector107 65536 32768 32768 x107.left.right.left y107.left.left.right = true := fullJoin (by decide +kernel) tiles107ABBA_ok tiles107ABBB_ok tiles107ABBC_ok tiles107ABBD_ok
theorem tiles107ABD_ok : tiles107ABD.ok sector107 98304 32768 32768 x107.left.right.right y107.left.left.right = true := fullJoin (by decide +kernel) tiles107ABDA_ok tiles107ABDB_ok tiles107ABDC_ok tiles107ABDD_ok
theorem tiles107AB_ok : tiles107AB.ok sector107 65536 0 65536 x107.left.right y107.left.left = true := fullJoin (by decide +kernel) tiles107ABA_ok tiles107ABB_ok tiles107ABC_ok tiles107ABD_ok
theorem tiles107A_ok : tiles107A.ok sector107 0 0 131072 x107.left y107.left = true := diagJoin (by decide +kernel) tiles107AA_ok tiles107AB_ok tiles107AC_ok
theorem tiles107_ok : tiles107.ok sector107 0 0 262144 x107 y107 = true := diagJoin (by decide +kernel) tiles107A_ok tiles107B_ok tiles107C_ok
theorem x123LLLRLL_ok : x123.left.left.left.right.left.left.ok sub120Knots samples sector123.left 16384 4096 = true := axisJoin x123.left.left.left.right.left.left x123LLLRLL_head x123LLLRLLL_ok x123LLLRLLR_ok
theorem x123LLLRL_ok : x123.left.left.left.right.left.ok sub120Knots samples sector123.left 16384 8192 = true := axisJoin x123.left.left.left.right.left x123LLLRL_head x123LLLRLL_ok x123LLLRLR_ok
theorem x123LLLR_ok : x123.left.left.left.right.ok sub120Knots samples sector123.left 16384 16384 = true := axisJoin x123.left.left.left.right x123LLLR_head x123LLLRL_ok x123LLLRR_ok
theorem x123LLL_ok : x123.left.left.left.ok sub120Knots samples sector123.left 0 32768 = true := axisJoin x123.left.left.left x123LLL_head x123LLLL_ok x123LLLR_ok
theorem x123LLRL_ok : x123.left.left.right.left.ok sub120Knots samples sector123.left 32768 16384 = true := axisJoin x123.left.left.right.left x123LLRL_head x123LLRLL_ok x123LLRLR_ok
theorem x123LLRR_ok : x123.left.left.right.right.ok sub120Knots samples sector123.left 49152 16384 = true := axisJoin x123.left.left.right.right x123LLRR_head x123LLRRL_ok x123LLRRR_ok
theorem x123LLR_ok : x123.left.left.right.ok sub120Knots samples sector123.left 32768 32768 = true := axisJoin x123.left.left.right x123LLR_head x123LLRL_ok x123LLRR_ok
theorem x123LL_ok : x123.left.left.ok sub120Knots samples sector123.left 0 65536 = true := axisJoin x123.left.left x123LL_head x123LLL_ok x123LLR_ok
theorem x123LRLLL_ok : x123.left.right.left.left.left.ok sub120Knots samples sector123.left 65536 8192 = true := axisJoin x123.left.right.left.left.left x123LRLLL_head x123LRLLLL_ok x123LRLLLR_ok
theorem x123LRLLR_ok : x123.left.right.left.left.right.ok sub120Knots samples sector123.left 73728 8192 = true := axisJoin x123.left.right.left.left.right x123LRLLR_head x123LRLLRL_ok x123LRLLRR_ok
theorem x123LRLL_ok : x123.left.right.left.left.ok sub120Knots samples sector123.left 65536 16384 = true := axisJoin x123.left.right.left.left x123LRLL_head x123LRLLL_ok x123LRLLR_ok
theorem x123LRLR_ok : x123.left.right.left.right.ok sub120Knots samples sector123.left 81920 16384 = true := axisJoin x123.left.right.left.right x123LRLR_head x123LRLRL_ok x123LRLRR_ok
theorem x123LRL_ok : x123.left.right.left.ok sub120Knots samples sector123.left 65536 32768 = true := axisJoin x123.left.right.left x123LRL_head x123LRLL_ok x123LRLR_ok
theorem x123LR_ok : x123.left.right.ok sub120Knots samples sector123.left 65536 65536 = true := axisJoin x123.left.right x123LR_head x123LRL_ok x123LRR_ok
theorem x123L_ok : x123.left.ok sub120Knots samples sector123.left 0 131072 = true := axisJoin x123.left x123L_head x123LL_ok x123LR_ok
theorem x123_ok : x123.ok sub120Knots samples sector123.left 0 262144 = true := axisJoin x123 x123_head x123L_ok x123R_ok
theorem y123LLLLRL_ok : y123.left.left.left.left.right.left.ok sub120Knots samples sector123.right 8192 4096 = true := axisJoin y123.left.left.left.left.right.left y123LLLLRL_head y123LLLLRLL_ok y123LLLLRLR_ok
theorem y123LLLLR_ok : y123.left.left.left.left.right.ok sub120Knots samples sector123.right 8192 8192 = true := axisJoin y123.left.left.left.left.right y123LLLLR_head y123LLLLRL_ok y123LLLLRR_ok
theorem y123LLLL_ok : y123.left.left.left.left.ok sub120Knots samples sector123.right 0 16384 = true := axisJoin y123.left.left.left.left y123LLLL_head y123LLLLL_ok y123LLLLR_ok
theorem y123LLLR_ok : y123.left.left.left.right.ok sub120Knots samples sector123.right 16384 16384 = true := axisJoin y123.left.left.left.right y123LLLR_head y123LLLRL_ok y123LLLRR_ok
theorem y123LLL_ok : y123.left.left.left.ok sub120Knots samples sector123.right 0 32768 = true := axisJoin y123.left.left.left y123LLL_head y123LLLL_ok y123LLLR_ok
theorem y123LLRLL_ok : y123.left.left.right.left.left.ok sub120Knots samples sector123.right 32768 8192 = true := axisJoin y123.left.left.right.left.left y123LLRLL_head y123LLRLLL_ok y123LLRLLR_ok
theorem y123LLRL_ok : y123.left.left.right.left.ok sub120Knots samples sector123.right 32768 16384 = true := axisJoin y123.left.left.right.left y123LLRL_head y123LLRLL_ok y123LLRLR_ok
theorem y123LLR_ok : y123.left.left.right.ok sub120Knots samples sector123.right 32768 32768 = true := axisJoin y123.left.left.right y123LLR_head y123LLRL_ok y123LLRR_ok
theorem y123LL_ok : y123.left.left.ok sub120Knots samples sector123.right 0 65536 = true := axisJoin y123.left.left y123LL_head y123LLL_ok y123LLR_ok
theorem y123L_ok : y123.left.ok sub120Knots samples sector123.right 0 131072 = true := axisJoin y123.left y123L_head y123LL_ok y123LR_ok
theorem y123_ok : y123.ok sub120Knots samples sector123.right 0 262144 = true := axisJoin y123 y123_head y123L_ok y123R_ok
theorem tiles123AAABB_ok : tiles123AAABB.ok sector123 16384 8192 8192 x123.left.left.left.right.left y123.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles123AAABBA_ok tiles123AAABBB_ok tiles123AAABBC_ok tiles123AAABBD_ok
theorem tiles123AAAB_ok : tiles123AAAB.ok sector123 16384 0 16384 x123.left.left.left.right y123.left.left.left.left = true := fullJoin (by decide +kernel) tiles123AAABA_ok tiles123AAABB_ok tiles123AAABC_ok tiles123AAABD_ok
theorem tiles123AAA_ok : tiles123AAA.ok sector123 0 0 32768 x123.left.left.left y123.left.left.left = true := diagJoin (by decide +kernel) tiles123AAAA_ok tiles123AAAB_ok tiles123AAAC_ok
theorem tiles123AABB_ok : tiles123AABB.ok sector123 32768 16384 16384 x123.left.left.right.left y123.left.left.left.right = true := fullJoin (by decide +kernel) tiles123AABBA_ok tiles123AABBB_ok tiles123AABBC_ok tiles123AABBD_ok
theorem tiles123AAB_ok : tiles123AAB.ok sector123 32768 0 32768 x123.left.left.right y123.left.left.left = true := fullJoin (by decide +kernel) tiles123AABA_ok tiles123AABB_ok tiles123AABC_ok tiles123AABD_ok
theorem tiles123AA_ok : tiles123AA.ok sector123 0 0 65536 x123.left.left y123.left.left = true := diagJoin (by decide +kernel) tiles123AAA_ok tiles123AAB_ok tiles123AAC_ok
theorem tiles123ABBA_ok : tiles123ABBA.ok sector123 65536 32768 16384 x123.left.right.left.left y123.left.left.right.left = true := fullJoin (by decide +kernel) tiles123ABBAA_ok tiles123ABBAB_ok tiles123ABBAC_ok tiles123ABBAD_ok
theorem tiles123ABB_ok : tiles123ABB.ok sector123 65536 32768 32768 x123.left.right.left y123.left.left.right = true := fullJoin (by decide +kernel) tiles123ABBA_ok tiles123ABBB_ok tiles123ABBC_ok tiles123ABBD_ok
theorem tiles123AB_ok : tiles123AB.ok sector123 65536 0 65536 x123.left.right y123.left.left = true := fullJoin (by decide +kernel) tiles123ABA_ok tiles123ABB_ok tiles123ABC_ok tiles123ABD_ok
theorem tiles123A_ok : tiles123A.ok sector123 0 0 131072 x123.left y123.left = true := diagJoin (by decide +kernel) tiles123AA_ok tiles123AB_ok tiles123AC_ok
theorem tiles123_ok : tiles123.ok sector123 0 0 262144 x123 y123 = true := diagJoin (by decide +kernel) tiles123A_ok tiles123B_ok tiles123C_ok
theorem x139LLLLRRR_ok : x139.left.left.left.left.right.right.right.ok sub120Knots samples sector139.left 14336 2048 = true := axisJoin x139.left.left.left.left.right.right.right x139LLLLRRR_head x139LLLLRRRL_ok x139LLLLRRRR_ok
theorem x139LLLLRR_ok : x139.left.left.left.left.right.right.ok sub120Knots samples sector139.left 12288 4096 = true := axisJoin x139.left.left.left.left.right.right x139LLLLRR_head x139LLLLRRL_ok x139LLLLRRR_ok
theorem x139LLLLR_ok : x139.left.left.left.left.right.ok sub120Knots samples sector139.left 8192 8192 = true := axisJoin x139.left.left.left.left.right x139LLLLR_head x139LLLLRL_ok x139LLLLRR_ok
theorem x139LLLL_ok : x139.left.left.left.left.ok sub120Knots samples sector139.left 0 16384 = true := axisJoin x139.left.left.left.left x139LLLL_head x139LLLLL_ok x139LLLLR_ok
theorem x139LLLRL_ok : x139.left.left.left.right.left.ok sub120Knots samples sector139.left 16384 8192 = true := axisJoin x139.left.left.left.right.left x139LLLRL_head x139LLLRLL_ok x139LLLRLR_ok
theorem x139LLLR_ok : x139.left.left.left.right.ok sub120Knots samples sector139.left 16384 16384 = true := axisJoin x139.left.left.left.right x139LLLR_head x139LLLRL_ok x139LLLRR_ok
theorem x139LLL_ok : x139.left.left.left.ok sub120Knots samples sector139.left 0 32768 = true := axisJoin x139.left.left.left x139LLL_head x139LLLL_ok x139LLLR_ok
theorem x139LLRL_ok : x139.left.left.right.left.ok sub120Knots samples sector139.left 32768 16384 = true := axisJoin x139.left.left.right.left x139LLRL_head x139LLRLL_ok x139LLRLR_ok
theorem x139LLRRR_ok : x139.left.left.right.right.right.ok sub120Knots samples sector139.left 57344 8192 = true := axisJoin x139.left.left.right.right.right x139LLRRR_head x139LLRRRL_ok x139LLRRRR_ok
theorem x139LLRR_ok : x139.left.left.right.right.ok sub120Knots samples sector139.left 49152 16384 = true := axisJoin x139.left.left.right.right x139LLRR_head x139LLRRL_ok x139LLRRR_ok
theorem x139LLR_ok : x139.left.left.right.ok sub120Knots samples sector139.left 32768 32768 = true := axisJoin x139.left.left.right x139LLR_head x139LLRL_ok x139LLRR_ok
theorem x139LL_ok : x139.left.left.ok sub120Knots samples sector139.left 0 65536 = true := axisJoin x139.left.left x139LL_head x139LLL_ok x139LLR_ok
theorem x139LRLL_ok : x139.left.right.left.left.ok sub120Knots samples sector139.left 65536 16384 = true := axisJoin x139.left.right.left.left x139LRLL_head x139LRLLL_ok x139LRLLR_ok
theorem x139LRL_ok : x139.left.right.left.ok sub120Knots samples sector139.left 65536 32768 = true := axisJoin x139.left.right.left x139LRL_head x139LRLL_ok x139LRLR_ok
theorem x139LR_ok : x139.left.right.ok sub120Knots samples sector139.left 65536 65536 = true := axisJoin x139.left.right x139LR_head x139LRL_ok x139LRR_ok
theorem x139L_ok : x139.left.ok sub120Knots samples sector139.left 0 131072 = true := axisJoin x139.left x139L_head x139LL_ok x139LR_ok
theorem x139_ok : x139.ok sub120Knots samples sector139.left 0 262144 = true := axisJoin x139 x139_head x139L_ok x139R_ok
theorem y139LLLLRLR_ok : y139.left.left.left.left.right.left.right.ok sub120Knots samples sector139.right 10240 2048 = true := axisJoin y139.left.left.left.left.right.left.right y139LLLLRLR_head y139LLLLRLRL_ok y139LLLLRLRR_ok
theorem y139LLLLRL_ok : y139.left.left.left.left.right.left.ok sub120Knots samples sector139.right 8192 4096 = true := axisJoin y139.left.left.left.left.right.left y139LLLLRL_head y139LLLLRLL_ok y139LLLLRLR_ok
theorem y139LLLLR_ok : y139.left.left.left.left.right.ok sub120Knots samples sector139.right 8192 8192 = true := axisJoin y139.left.left.left.left.right y139LLLLR_head y139LLLLRL_ok y139LLLLRR_ok
theorem y139LLLL_ok : y139.left.left.left.left.ok sub120Knots samples sector139.right 0 16384 = true := axisJoin y139.left.left.left.left y139LLLL_head y139LLLLL_ok y139LLLLR_ok
theorem y139LLLR_ok : y139.left.left.left.right.ok sub120Knots samples sector139.right 16384 16384 = true := axisJoin y139.left.left.left.right y139LLLR_head y139LLLRL_ok y139LLLRR_ok
theorem y139LLL_ok : y139.left.left.left.ok sub120Knots samples sector139.right 0 32768 = true := axisJoin y139.left.left.left y139LLL_head y139LLLL_ok y139LLLR_ok
theorem y139LLRL_ok : y139.left.left.right.left.ok sub120Knots samples sector139.right 32768 16384 = true := axisJoin y139.left.left.right.left y139LLRL_head y139LLRLL_ok y139LLRLR_ok
theorem y139LLRR_ok : y139.left.left.right.right.ok sub120Knots samples sector139.right 49152 16384 = true := axisJoin y139.left.left.right.right y139LLRR_head y139LLRRL_ok y139LLRRR_ok
theorem y139LLR_ok : y139.left.left.right.ok sub120Knots samples sector139.right 32768 32768 = true := axisJoin y139.left.left.right y139LLR_head y139LLRL_ok y139LLRR_ok
theorem y139LL_ok : y139.left.left.ok sub120Knots samples sector139.right 0 65536 = true := axisJoin y139.left.left y139LL_head y139LLL_ok y139LLR_ok
theorem y139L_ok : y139.left.ok sub120Knots samples sector139.right 0 131072 = true := axisJoin y139.left y139L_head y139LL_ok y139LR_ok
theorem y139_ok : y139.ok sub120Knots samples sector139.right 0 262144 = true := axisJoin y139 y139_head y139L_ok y139R_ok
theorem tiles139AAAACBD_ok : tiles139AAAACBD.ok sector139 14336 10240 2048 x139.left.left.left.left.right.right.right y139.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles139AAAACBDA_ok tiles139AAAACBDB_ok tiles139AAAACBDC_ok tiles139AAAACBDD_ok
theorem tiles139AAAACB_ok : tiles139AAAACB.ok sector139 12288 8192 4096 x139.left.left.left.left.right.right y139.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles139AAAACBA_ok tiles139AAAACBB_ok tiles139AAAACBC_ok tiles139AAAACBD_ok
theorem tiles139AAAAC_ok : tiles139AAAAC.ok sector139 8192 8192 8192 x139.left.left.left.left.right y139.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles139AAAACA_ok tiles139AAAACB_ok tiles139AAAACC_ok
theorem tiles139AAAA_ok : tiles139AAAA.ok sector139 0 0 16384 x139.left.left.left.left y139.left.left.left.left = true := diagJoin (by decide +kernel) tiles139AAAAA_ok tiles139AAAAB_ok tiles139AAAAC_ok
theorem tiles139AAA_ok : tiles139AAA.ok sector139 0 0 32768 x139.left.left.left y139.left.left.left = true := diagJoin (by decide +kernel) tiles139AAAA_ok tiles139AAAB_ok tiles139AAAC_ok
theorem tiles139AABB_ok : tiles139AABB.ok sector139 32768 16384 16384 x139.left.left.right.left y139.left.left.left.right = true := fullJoin (by decide +kernel) tiles139AABBA_ok tiles139AABBB_ok tiles139AABBC_ok tiles139AABBD_ok
theorem tiles139AAB_ok : tiles139AAB.ok sector139 32768 0 32768 x139.left.left.right y139.left.left.left = true := fullJoin (by decide +kernel) tiles139AABA_ok tiles139AABB_ok tiles139AABC_ok tiles139AABD_ok
theorem tiles139AACB_ok : tiles139AACB.ok sector139 49152 32768 16384 x139.left.left.right.right y139.left.left.right.left = true := fullJoin (by decide +kernel) tiles139AACBA_ok tiles139AACBB_ok tiles139AACBC_ok tiles139AACBD_ok
theorem tiles139AAC_ok : tiles139AAC.ok sector139 32768 32768 32768 x139.left.left.right y139.left.left.right = true := diagJoin (by decide +kernel) tiles139AACA_ok tiles139AACB_ok tiles139AACC_ok
theorem tiles139AA_ok : tiles139AA.ok sector139 0 0 65536 x139.left.left y139.left.left = true := diagJoin (by decide +kernel) tiles139AAA_ok tiles139AAB_ok tiles139AAC_ok
theorem tiles139ABBB_ok : tiles139ABBB.ok sector139 65536 49152 16384 x139.left.right.left.left y139.left.left.right.right = true := fullJoin (by decide +kernel) tiles139ABBBA_ok tiles139ABBBB_ok tiles139ABBBC_ok tiles139ABBBD_ok
theorem tiles139ABB_ok : tiles139ABB.ok sector139 65536 32768 32768 x139.left.right.left y139.left.left.right = true := fullJoin (by decide +kernel) tiles139ABBA_ok tiles139ABBB_ok tiles139ABBC_ok tiles139ABBD_ok
theorem tiles139AB_ok : tiles139AB.ok sector139 65536 0 65536 x139.left.right y139.left.left = true := fullJoin (by decide +kernel) tiles139ABA_ok tiles139ABB_ok tiles139ABC_ok tiles139ABD_ok
theorem tiles139A_ok : tiles139A.ok sector139 0 0 131072 x139.left y139.left = true := diagJoin (by decide +kernel) tiles139AA_ok tiles139AB_ok tiles139AC_ok
theorem tiles139_ok : tiles139.ok sector139 0 0 262144 x139 y139 = true := diagJoin (by decide +kernel) tiles139A_ok tiles139B_ok tiles139C_ok
theorem x155LLLLL_ok : x155.left.left.left.left.left.ok sub120Knots samples sector155.left 0 8192 = true := axisJoin x155.left.left.left.left.left x155LLLLL_head x155LLLLLL_ok x155LLLLLR_ok
theorem x155LLLLRRL_ok : x155.left.left.left.left.right.right.left.ok sub120Knots samples sector155.left 12288 2048 = true := axisJoin x155.left.left.left.left.right.right.left x155LLLLRRL_head x155LLLLRRLL_ok x155LLLLRRLR_ok
theorem x155LLLLRR_ok : x155.left.left.left.left.right.right.ok sub120Knots samples sector155.left 12288 4096 = true := axisJoin x155.left.left.left.left.right.right x155LLLLRR_head x155LLLLRRL_ok x155LLLLRRR_ok
theorem x155LLLLR_ok : x155.left.left.left.left.right.ok sub120Knots samples sector155.left 8192 8192 = true := axisJoin x155.left.left.left.left.right x155LLLLR_head x155LLLLRL_ok x155LLLLRR_ok
theorem x155LLLL_ok : x155.left.left.left.left.ok sub120Knots samples sector155.left 0 16384 = true := axisJoin x155.left.left.left.left x155LLLL_head x155LLLLL_ok x155LLLLR_ok
theorem x155LLLRL_ok : x155.left.left.left.right.left.ok sub120Knots samples sector155.left 16384 8192 = true := axisJoin x155.left.left.left.right.left x155LLLRL_head x155LLLRLL_ok x155LLLRLR_ok
theorem x155LLLR_ok : x155.left.left.left.right.ok sub120Knots samples sector155.left 16384 16384 = true := axisJoin x155.left.left.left.right x155LLLR_head x155LLLRL_ok x155LLLRR_ok
theorem x155LLL_ok : x155.left.left.left.ok sub120Knots samples sector155.left 0 32768 = true := axisJoin x155.left.left.left x155LLL_head x155LLLL_ok x155LLLR_ok
theorem x155LLRLR_ok : x155.left.left.right.left.right.ok sub120Knots samples sector155.left 40960 8192 = true := axisJoin x155.left.left.right.left.right x155LLRLR_head x155LLRLRL_ok x155LLRLRR_ok
theorem x155LLRL_ok : x155.left.left.right.left.ok sub120Knots samples sector155.left 32768 16384 = true := axisJoin x155.left.left.right.left x155LLRL_head x155LLRLL_ok x155LLRLR_ok
theorem x155LLRRR_ok : x155.left.left.right.right.right.ok sub120Knots samples sector155.left 57344 8192 = true := axisJoin x155.left.left.right.right.right x155LLRRR_head x155LLRRRL_ok x155LLRRRR_ok
theorem x155LLRR_ok : x155.left.left.right.right.ok sub120Knots samples sector155.left 49152 16384 = true := axisJoin x155.left.left.right.right x155LLRR_head x155LLRRL_ok x155LLRRR_ok
theorem x155LLR_ok : x155.left.left.right.ok sub120Knots samples sector155.left 32768 32768 = true := axisJoin x155.left.left.right x155LLR_head x155LLRL_ok x155LLRR_ok
theorem x155LL_ok : x155.left.left.ok sub120Knots samples sector155.left 0 65536 = true := axisJoin x155.left.left x155LL_head x155LLL_ok x155LLR_ok
theorem x155LRLL_ok : x155.left.right.left.left.ok sub120Knots samples sector155.left 65536 16384 = true := axisJoin x155.left.right.left.left x155LRLL_head x155LRLLL_ok x155LRLLR_ok
theorem x155LRL_ok : x155.left.right.left.ok sub120Knots samples sector155.left 65536 32768 = true := axisJoin x155.left.right.left x155LRL_head x155LRLL_ok x155LRLR_ok
theorem x155LR_ok : x155.left.right.ok sub120Knots samples sector155.left 65536 65536 = true := axisJoin x155.left.right x155LR_head x155LRL_ok x155LRR_ok
theorem x155L_ok : x155.left.ok sub120Knots samples sector155.left 0 131072 = true := axisJoin x155.left x155L_head x155LL_ok x155LR_ok
theorem x155_ok : x155.ok sub120Knots samples sector155.left 0 262144 = true := axisJoin x155 x155_head x155L_ok x155R_ok
theorem y155LLLLL_ok : y155.left.left.left.left.left.ok sub120Knots samples sector155.right 0 8192 = true := axisJoin y155.left.left.left.left.left y155LLLLL_head y155LLLLLL_ok y155LLLLLR_ok
theorem y155LLLLRLR_ok : y155.left.left.left.left.right.left.right.ok sub120Knots samples sector155.right 10240 2048 = true := axisJoin y155.left.left.left.left.right.left.right y155LLLLRLR_head y155LLLLRLRL_ok y155LLLLRLRR_ok
theorem y155LLLLRL_ok : y155.left.left.left.left.right.left.ok sub120Knots samples sector155.right 8192 4096 = true := axisJoin y155.left.left.left.left.right.left y155LLLLRL_head y155LLLLRLL_ok y155LLLLRLR_ok
theorem y155LLLLR_ok : y155.left.left.left.left.right.ok sub120Knots samples sector155.right 8192 8192 = true := axisJoin y155.left.left.left.left.right y155LLLLR_head y155LLLLRL_ok y155LLLLRR_ok
theorem y155LLLL_ok : y155.left.left.left.left.ok sub120Knots samples sector155.right 0 16384 = true := axisJoin y155.left.left.left.left y155LLLL_head y155LLLLL_ok y155LLLLR_ok
theorem y155LLLRL_ok : y155.left.left.left.right.left.ok sub120Knots samples sector155.right 16384 8192 = true := axisJoin y155.left.left.left.right.left y155LLLRL_head y155LLLRLL_ok y155LLLRLR_ok
theorem y155LLLR_ok : y155.left.left.left.right.ok sub120Knots samples sector155.right 16384 16384 = true := axisJoin y155.left.left.left.right y155LLLR_head y155LLLRL_ok y155LLLRR_ok
theorem y155LLL_ok : y155.left.left.left.ok sub120Knots samples sector155.right 0 32768 = true := axisJoin y155.left.left.left y155LLL_head y155LLLL_ok y155LLLR_ok
theorem y155LLRLL_ok : y155.left.left.right.left.left.ok sub120Knots samples sector155.right 32768 8192 = true := axisJoin y155.left.left.right.left.left y155LLRLL_head y155LLRLLL_ok y155LLRLLR_ok
theorem y155LLRL_ok : y155.left.left.right.left.ok sub120Knots samples sector155.right 32768 16384 = true := axisJoin y155.left.left.right.left y155LLRL_head y155LLRLL_ok y155LLRLR_ok
theorem y155LLRRL_ok : y155.left.left.right.right.left.ok sub120Knots samples sector155.right 49152 8192 = true := axisJoin y155.left.left.right.right.left y155LLRRL_head y155LLRRLL_ok y155LLRRLR_ok
theorem y155LLRR_ok : y155.left.left.right.right.ok sub120Knots samples sector155.right 49152 16384 = true := axisJoin y155.left.left.right.right y155LLRR_head y155LLRRL_ok y155LLRRR_ok
theorem y155LLR_ok : y155.left.left.right.ok sub120Knots samples sector155.right 32768 32768 = true := axisJoin y155.left.left.right y155LLR_head y155LLRL_ok y155LLRR_ok
theorem y155LL_ok : y155.left.left.ok sub120Knots samples sector155.right 0 65536 = true := axisJoin y155.left.left y155LL_head y155LLL_ok y155LLR_ok
theorem y155L_ok : y155.left.ok sub120Knots samples sector155.right 0 131072 = true := axisJoin y155.left y155L_head y155LL_ok y155LR_ok
theorem y155_ok : y155.ok sub120Knots samples sector155.right 0 262144 = true := axisJoin y155 y155_head y155L_ok y155R_ok
theorem tiles155AAAACBB_ok : tiles155AAAACBB.ok sector155 12288 10240 2048 x155.left.left.left.left.right.right.left y155.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles155AAAACBBA_ok tiles155AAAACBBB_ok tiles155AAAACBBC_ok tiles155AAAACBBD_ok
theorem tiles155AAAACB_ok : tiles155AAAACB.ok sector155 12288 8192 4096 x155.left.left.left.left.right.right y155.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles155AAAACBA_ok tiles155AAAACBB_ok tiles155AAAACBC_ok tiles155AAAACBD_ok
theorem tiles155AAAAC_ok : tiles155AAAAC.ok sector155 8192 8192 8192 x155.left.left.left.left.right y155.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles155AAAACA_ok tiles155AAAACB_ok tiles155AAAACC_ok
theorem tiles155AAAA_ok : tiles155AAAA.ok sector155 0 0 16384 x155.left.left.left.left y155.left.left.left.left = true := diagJoin (by decide +kernel) tiles155AAAAA_ok tiles155AAAAB_ok tiles155AAAAC_ok
theorem tiles155AAAC_ok : tiles155AAAC.ok sector155 16384 16384 16384 x155.left.left.left.right y155.left.left.left.right = true := diagJoin (by decide +kernel) tiles155AAACA_ok tiles155AAACB_ok tiles155AAACC_ok
theorem tiles155AAA_ok : tiles155AAA.ok sector155 0 0 32768 x155.left.left.left y155.left.left.left = true := diagJoin (by decide +kernel) tiles155AAAA_ok tiles155AAAB_ok tiles155AAAC_ok
theorem tiles155AACAB_ok : tiles155AACAB.ok sector155 40960 32768 8192 x155.left.left.right.left.right y155.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles155AACABA_ok tiles155AACABB_ok tiles155AACABC_ok tiles155AACABD_ok
theorem tiles155AACA_ok : tiles155AACA.ok sector155 32768 32768 16384 x155.left.left.right.left y155.left.left.right.left = true := diagJoin (by decide +kernel) tiles155AACAA_ok tiles155AACAB_ok tiles155AACAC_ok
theorem tiles155AACB_ok : tiles155AACB.ok sector155 49152 32768 16384 x155.left.left.right.right y155.left.left.right.left = true := fullJoin (by decide +kernel) tiles155AACBA_ok tiles155AACBB_ok tiles155AACBC_ok tiles155AACBD_ok
theorem tiles155AACC_ok : tiles155AACC.ok sector155 49152 49152 16384 x155.left.left.right.right y155.left.left.right.right = true := diagJoin (by decide +kernel) tiles155AACCA_ok tiles155AACCB_ok tiles155AACCC_ok
theorem tiles155AAC_ok : tiles155AAC.ok sector155 32768 32768 32768 x155.left.left.right y155.left.left.right = true := diagJoin (by decide +kernel) tiles155AACA_ok tiles155AACB_ok tiles155AACC_ok
theorem tiles155AA_ok : tiles155AA.ok sector155 0 0 65536 x155.left.left y155.left.left = true := diagJoin (by decide +kernel) tiles155AAA_ok tiles155AAB_ok tiles155AAC_ok
theorem tiles155ABBB_ok : tiles155ABBB.ok sector155 65536 49152 16384 x155.left.right.left.left y155.left.left.right.right = true := fullJoin (by decide +kernel) tiles155ABBBA_ok tiles155ABBBB_ok tiles155ABBBC_ok tiles155ABBBD_ok
theorem tiles155ABB_ok : tiles155ABB.ok sector155 65536 32768 32768 x155.left.right.left y155.left.left.right = true := fullJoin (by decide +kernel) tiles155ABBA_ok tiles155ABBB_ok tiles155ABBC_ok tiles155ABBD_ok
theorem tiles155AB_ok : tiles155AB.ok sector155 65536 0 65536 x155.left.right y155.left.left = true := fullJoin (by decide +kernel) tiles155ABA_ok tiles155ABB_ok tiles155ABC_ok tiles155ABD_ok
theorem tiles155A_ok : tiles155A.ok sector155 0 0 131072 x155.left y155.left = true := diagJoin (by decide +kernel) tiles155AA_ok tiles155AB_ok tiles155AC_ok
theorem tiles155_ok : tiles155.ok sector155 0 0 262144 x155 y155 = true := diagJoin (by decide +kernel) tiles155A_ok tiles155B_ok tiles155C_ok
end PerdewSunFx.Sub120
