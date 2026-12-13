import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk14
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk25
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk41
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk57
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk74
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk90
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk106
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk121
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk135
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk151

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x14_ok : x14.ok sub120Knots samples sector14.left 0 262144 = true := axisJoin x14 x14_head x14L_ok x14R_ok
theorem x30LR_ok : x30.left.right.ok sub120Knots samples sector30.left 65536 65536 = true := axisJoin x30.left.right x30LR_head x30LRL_ok x30LRR_ok
theorem x30L_ok : x30.left.ok sub120Knots samples sector30.left 0 131072 = true := axisJoin x30.left x30L_head x30LL_ok x30LR_ok
theorem x30_ok : x30.ok sub120Knots samples sector30.left 0 262144 = true := axisJoin x30 x30_head x30L_ok x30R_ok
theorem tiles30A_ok : tiles30A.ok sector30 0 0 131072 x30.left y30.left = true := diagJoin (by decide +kernel) tiles30AA_ok tiles30AB_ok tiles30AC_ok
theorem tiles30_ok : tiles30.ok sector30 0 0 262144 x30 y30 = true := diagJoin (by decide +kernel) tiles30A_ok tiles30B_ok tiles30C_ok
theorem x46LRL_ok : x46.left.right.left.ok sub120Knots samples sector46.left 65536 32768 = true := axisJoin x46.left.right.left x46LRL_head x46LRLL_ok x46LRLR_ok
theorem x46LRR_ok : x46.left.right.right.ok sub120Knots samples sector46.left 98304 32768 = true := axisJoin x46.left.right.right x46LRR_head x46LRRL_ok x46LRRR_ok
theorem x46LR_ok : x46.left.right.ok sub120Knots samples sector46.left 65536 65536 = true := axisJoin x46.left.right x46LR_head x46LRL_ok x46LRR_ok
theorem x46L_ok : x46.left.ok sub120Knots samples sector46.left 0 131072 = true := axisJoin x46.left x46L_head x46LL_ok x46LR_ok
theorem x46_ok : x46.ok sub120Knots samples sector46.left 0 262144 = true := axisJoin x46 x46_head x46L_ok x46R_ok
theorem y46LLL_ok : y46.left.left.left.ok sub120Knots samples sector46.right 0 32768 = true := axisJoin y46.left.left.left y46LLL_head y46LLLL_ok y46LLLR_ok
theorem y46LL_ok : y46.left.left.ok sub120Knots samples sector46.right 0 65536 = true := axisJoin y46.left.left y46LL_head y46LLL_ok y46LLR_ok
theorem y46L_ok : y46.left.ok sub120Knots samples sector46.right 0 131072 = true := axisJoin y46.left y46L_head y46LL_ok y46LR_ok
theorem y46_ok : y46.ok sub120Knots samples sector46.right 0 262144 = true := axisJoin y46 y46_head y46L_ok y46R_ok
theorem tiles46AB_ok : tiles46AB.ok sector46 65536 0 65536 x46.left.right y46.left.left = true := fullJoin (by decide +kernel) tiles46ABA_ok tiles46ABB_ok tiles46ABC_ok tiles46ABD_ok
theorem tiles46A_ok : tiles46A.ok sector46 0 0 131072 x46.left y46.left = true := diagJoin (by decide +kernel) tiles46AA_ok tiles46AB_ok tiles46AC_ok
theorem tiles46_ok : tiles46.ok sector46 0 0 262144 x46 y46 = true := diagJoin (by decide +kernel) tiles46A_ok tiles46B_ok tiles46C_ok
theorem x62LLR_ok : x62.left.left.right.ok sub120Knots samples sector62.left 32768 32768 = true := axisJoin x62.left.left.right x62LLR_head x62LLRL_ok x62LLRR_ok
theorem x62LL_ok : x62.left.left.ok sub120Knots samples sector62.left 0 65536 = true := axisJoin x62.left.left x62LL_head x62LLL_ok x62LLR_ok
theorem x62LRL_ok : x62.left.right.left.ok sub120Knots samples sector62.left 65536 32768 = true := axisJoin x62.left.right.left x62LRL_head x62LRLL_ok x62LRLR_ok
theorem x62LRR_ok : x62.left.right.right.ok sub120Knots samples sector62.left 98304 32768 = true := axisJoin x62.left.right.right x62LRR_head x62LRRL_ok x62LRRR_ok
theorem x62LR_ok : x62.left.right.ok sub120Knots samples sector62.left 65536 65536 = true := axisJoin x62.left.right x62LR_head x62LRL_ok x62LRR_ok
theorem x62L_ok : x62.left.ok sub120Knots samples sector62.left 0 131072 = true := axisJoin x62.left x62L_head x62LL_ok x62LR_ok
theorem x62_ok : x62.ok sub120Knots samples sector62.left 0 262144 = true := axisJoin x62 x62_head x62L_ok x62R_ok
theorem y62LLL_ok : y62.left.left.left.ok sub120Knots samples sector62.right 0 32768 = true := axisJoin y62.left.left.left y62LLL_head y62LLLL_ok y62LLLR_ok
theorem y62LL_ok : y62.left.left.ok sub120Knots samples sector62.right 0 65536 = true := axisJoin y62.left.left y62LL_head y62LLL_ok y62LLR_ok
theorem y62L_ok : y62.left.ok sub120Knots samples sector62.right 0 131072 = true := axisJoin y62.left y62L_head y62LL_ok y62LR_ok
theorem y62_ok : y62.ok sub120Knots samples sector62.right 0 262144 = true := axisJoin y62 y62_head y62L_ok y62R_ok
theorem tiles62AB_ok : tiles62AB.ok sector62 65536 0 65536 x62.left.right y62.left.left = true := fullJoin (by decide +kernel) tiles62ABA_ok tiles62ABB_ok tiles62ABC_ok tiles62ABD_ok
theorem tiles62A_ok : tiles62A.ok sector62 0 0 131072 x62.left y62.left = true := diagJoin (by decide +kernel) tiles62AA_ok tiles62AB_ok tiles62AC_ok
theorem tiles62_ok : tiles62.ok sector62 0 0 262144 x62 y62 = true := diagJoin (by decide +kernel) tiles62A_ok tiles62B_ok tiles62C_ok
theorem x78LLRL_ok : x78.left.left.right.left.ok sub120Knots samples sector78.left 32768 16384 = true := axisJoin x78.left.left.right.left x78LLRL_head x78LLRLL_ok x78LLRLR_ok
theorem x78LLR_ok : x78.left.left.right.ok sub120Knots samples sector78.left 32768 32768 = true := axisJoin x78.left.left.right x78LLR_head x78LLRL_ok x78LLRR_ok
theorem x78LL_ok : x78.left.left.ok sub120Knots samples sector78.left 0 65536 = true := axisJoin x78.left.left x78LL_head x78LLL_ok x78LLR_ok
theorem x78LRL_ok : x78.left.right.left.ok sub120Knots samples sector78.left 65536 32768 = true := axisJoin x78.left.right.left x78LRL_head x78LRLL_ok x78LRLR_ok
theorem x78LRRL_ok : x78.left.right.right.left.ok sub120Knots samples sector78.left 98304 16384 = true := axisJoin x78.left.right.right.left x78LRRL_head x78LRRLL_ok x78LRRLR_ok
theorem x78LRR_ok : x78.left.right.right.ok sub120Knots samples sector78.left 98304 32768 = true := axisJoin x78.left.right.right x78LRR_head x78LRRL_ok x78LRRR_ok
theorem x78LR_ok : x78.left.right.ok sub120Knots samples sector78.left 65536 65536 = true := axisJoin x78.left.right x78LR_head x78LRL_ok x78LRR_ok
theorem x78L_ok : x78.left.ok sub120Knots samples sector78.left 0 131072 = true := axisJoin x78.left x78L_head x78LL_ok x78LR_ok
theorem x78_ok : x78.ok sub120Knots samples sector78.left 0 262144 = true := axisJoin x78 x78_head x78L_ok x78R_ok
theorem y78LLLR_ok : y78.left.left.left.right.ok sub120Knots samples sector78.right 16384 16384 = true := axisJoin y78.left.left.left.right y78LLLR_head y78LLLRL_ok y78LLLRR_ok
theorem y78LLL_ok : y78.left.left.left.ok sub120Knots samples sector78.right 0 32768 = true := axisJoin y78.left.left.left y78LLL_head y78LLLL_ok y78LLLR_ok
theorem y78LL_ok : y78.left.left.ok sub120Knots samples sector78.right 0 65536 = true := axisJoin y78.left.left y78LL_head y78LLL_ok y78LLR_ok
theorem y78L_ok : y78.left.ok sub120Knots samples sector78.right 0 131072 = true := axisJoin y78.left y78L_head y78LL_ok y78LR_ok
theorem y78_ok : y78.ok sub120Knots samples sector78.right 0 262144 = true := axisJoin y78 y78_head y78L_ok y78R_ok
theorem tiles78AAB_ok : tiles78AAB.ok sector78 32768 0 32768 x78.left.left.right y78.left.left.left = true := fullJoin (by decide +kernel) tiles78AABA_ok tiles78AABB_ok tiles78AABC_ok tiles78AABD_ok
theorem tiles78AA_ok : tiles78AA.ok sector78 0 0 65536 x78.left.left y78.left.left = true := diagJoin (by decide +kernel) tiles78AAA_ok tiles78AAB_ok tiles78AAC_ok
theorem tiles78ABA_ok : tiles78ABA.ok sector78 65536 0 32768 x78.left.right.left y78.left.left.left = true := fullJoin (by decide +kernel) tiles78ABAA_ok tiles78ABAB_ok tiles78ABAC_ok tiles78ABAD_ok
theorem tiles78ABCB_ok : tiles78ABCB.ok sector78 98304 16384 16384 x78.left.right.right.left y78.left.left.left.right = true := fullJoin (by decide +kernel) tiles78ABCBA_ok tiles78ABCBB_ok tiles78ABCBC_ok tiles78ABCBD_ok
theorem tiles78ABC_ok : tiles78ABC.ok sector78 98304 0 32768 x78.left.right.right y78.left.left.left = true := fullJoin (by decide +kernel) tiles78ABCA_ok tiles78ABCB_ok tiles78ABCC_ok tiles78ABCD_ok
theorem tiles78AB_ok : tiles78AB.ok sector78 65536 0 65536 x78.left.right y78.left.left = true := fullJoin (by decide +kernel) tiles78ABA_ok tiles78ABB_ok tiles78ABC_ok tiles78ABD_ok
theorem tiles78A_ok : tiles78A.ok sector78 0 0 131072 x78.left y78.left = true := diagJoin (by decide +kernel) tiles78AA_ok tiles78AB_ok tiles78AC_ok
theorem tiles78_ok : tiles78.ok sector78 0 0 262144 x78 y78 = true := diagJoin (by decide +kernel) tiles78A_ok tiles78B_ok tiles78C_ok
theorem x94LLLRR_ok : x94.left.left.left.right.right.ok sub120Knots samples sector94.left 24576 8192 = true := axisJoin x94.left.left.left.right.right x94LLLRR_head x94LLLRRL_ok x94LLLRRR_ok
theorem x94LLLR_ok : x94.left.left.left.right.ok sub120Knots samples sector94.left 16384 16384 = true := axisJoin x94.left.left.left.right x94LLLR_head x94LLLRL_ok x94LLLRR_ok
theorem x94LLL_ok : x94.left.left.left.ok sub120Knots samples sector94.left 0 32768 = true := axisJoin x94.left.left.left x94LLL_head x94LLLL_ok x94LLLR_ok
theorem x94LLRL_ok : x94.left.left.right.left.ok sub120Knots samples sector94.left 32768 16384 = true := axisJoin x94.left.left.right.left x94LLRL_head x94LLRLL_ok x94LLRLR_ok
theorem x94LLR_ok : x94.left.left.right.ok sub120Knots samples sector94.left 32768 32768 = true := axisJoin x94.left.left.right x94LLR_head x94LLRL_ok x94LLRR_ok
theorem x94LL_ok : x94.left.left.ok sub120Knots samples sector94.left 0 65536 = true := axisJoin x94.left.left x94LL_head x94LLL_ok x94LLR_ok
theorem x94LRLL_ok : x94.left.right.left.left.ok sub120Knots samples sector94.left 65536 16384 = true := axisJoin x94.left.right.left.left x94LRLL_head x94LRLLL_ok x94LRLLR_ok
theorem x94LRLR_ok : x94.left.right.left.right.ok sub120Knots samples sector94.left 81920 16384 = true := axisJoin x94.left.right.left.right x94LRLR_head x94LRLRL_ok x94LRLRR_ok
theorem x94LRL_ok : x94.left.right.left.ok sub120Knots samples sector94.left 65536 32768 = true := axisJoin x94.left.right.left x94LRL_head x94LRLL_ok x94LRLR_ok
theorem x94LRRL_ok : x94.left.right.right.left.ok sub120Knots samples sector94.left 98304 16384 = true := axisJoin x94.left.right.right.left x94LRRL_head x94LRRLL_ok x94LRRLR_ok
theorem x94LRR_ok : x94.left.right.right.ok sub120Knots samples sector94.left 98304 32768 = true := axisJoin x94.left.right.right x94LRR_head x94LRRL_ok x94LRRR_ok
theorem x94LR_ok : x94.left.right.ok sub120Knots samples sector94.left 65536 65536 = true := axisJoin x94.left.right x94LR_head x94LRL_ok x94LRR_ok
theorem x94L_ok : x94.left.ok sub120Knots samples sector94.left 0 131072 = true := axisJoin x94.left x94L_head x94LL_ok x94LR_ok
theorem x94_ok : x94.ok sub120Knots samples sector94.left 0 262144 = true := axisJoin x94 x94_head x94L_ok x94R_ok
theorem y94LLLLR_ok : y94.left.left.left.left.right.ok sub120Knots samples sector94.right 8192 8192 = true := axisJoin y94.left.left.left.left.right y94LLLLR_head y94LLLLRL_ok y94LLLLRR_ok
theorem y94LLLL_ok : y94.left.left.left.left.ok sub120Knots samples sector94.right 0 16384 = true := axisJoin y94.left.left.left.left y94LLLL_head y94LLLLL_ok y94LLLLR_ok
theorem y94LLLR_ok : y94.left.left.left.right.ok sub120Knots samples sector94.right 16384 16384 = true := axisJoin y94.left.left.left.right y94LLLR_head y94LLLRL_ok y94LLLRR_ok
theorem y94LLL_ok : y94.left.left.left.ok sub120Knots samples sector94.right 0 32768 = true := axisJoin y94.left.left.left y94LLL_head y94LLLL_ok y94LLLR_ok
theorem y94LL_ok : y94.left.left.ok sub120Knots samples sector94.right 0 65536 = true := axisJoin y94.left.left y94LL_head y94LLL_ok y94LLR_ok
theorem y94L_ok : y94.left.ok sub120Knots samples sector94.right 0 131072 = true := axisJoin y94.left y94L_head y94LL_ok y94LR_ok
theorem y94_ok : y94.ok sub120Knots samples sector94.right 0 262144 = true := axisJoin y94 y94_head y94L_ok y94R_ok
theorem tiles94AAAB_ok : tiles94AAAB.ok sector94 16384 0 16384 x94.left.left.left.right y94.left.left.left.left = true := fullJoin (by decide +kernel) tiles94AAABA_ok tiles94AAABB_ok tiles94AAABC_ok tiles94AAABD_ok
theorem tiles94AAA_ok : tiles94AAA.ok sector94 0 0 32768 x94.left.left.left y94.left.left.left = true := diagJoin (by decide +kernel) tiles94AAAA_ok tiles94AAAB_ok tiles94AAAC_ok
theorem tiles94AAB_ok : tiles94AAB.ok sector94 32768 0 32768 x94.left.left.right y94.left.left.left = true := fullJoin (by decide +kernel) tiles94AABA_ok tiles94AABB_ok tiles94AABC_ok tiles94AABD_ok
theorem tiles94AA_ok : tiles94AA.ok sector94 0 0 65536 x94.left.left y94.left.left = true := diagJoin (by decide +kernel) tiles94AAA_ok tiles94AAB_ok tiles94AAC_ok
theorem tiles94ABAB_ok : tiles94ABAB.ok sector94 65536 16384 16384 x94.left.right.left.left y94.left.left.left.right = true := fullJoin (by decide +kernel) tiles94ABABA_ok tiles94ABABB_ok tiles94ABABC_ok tiles94ABABD_ok
theorem tiles94ABA_ok : tiles94ABA.ok sector94 65536 0 32768 x94.left.right.left y94.left.left.left = true := fullJoin (by decide +kernel) tiles94ABAA_ok tiles94ABAB_ok tiles94ABAC_ok tiles94ABAD_ok
theorem tiles94ABD_ok : tiles94ABD.ok sector94 98304 32768 32768 x94.left.right.right y94.left.left.right = true := fullJoin (by decide +kernel) tiles94ABDA_ok tiles94ABDB_ok tiles94ABDC_ok tiles94ABDD_ok
theorem tiles94AB_ok : tiles94AB.ok sector94 65536 0 65536 x94.left.right y94.left.left = true := fullJoin (by decide +kernel) tiles94ABA_ok tiles94ABB_ok tiles94ABC_ok tiles94ABD_ok
theorem tiles94A_ok : tiles94A.ok sector94 0 0 131072 x94.left y94.left = true := diagJoin (by decide +kernel) tiles94AA_ok tiles94AB_ok tiles94AC_ok
theorem tiles94_ok : tiles94.ok sector94 0 0 262144 x94 y94 = true := diagJoin (by decide +kernel) tiles94A_ok tiles94B_ok tiles94C_ok
theorem x110LLLRLR_ok : x110.left.left.left.right.left.right.ok sub120Knots samples sector110.left 20480 4096 = true := axisJoin x110.left.left.left.right.left.right x110LLLRLR_head x110LLLRLRL_ok x110LLLRLRR_ok
theorem x110LLLRL_ok : x110.left.left.left.right.left.ok sub120Knots samples sector110.left 16384 8192 = true := axisJoin x110.left.left.left.right.left x110LLLRL_head x110LLLRLL_ok x110LLLRLR_ok
theorem x110LLLR_ok : x110.left.left.left.right.ok sub120Knots samples sector110.left 16384 16384 = true := axisJoin x110.left.left.left.right x110LLLR_head x110LLLRL_ok x110LLLRR_ok
theorem x110LLL_ok : x110.left.left.left.ok sub120Knots samples sector110.left 0 32768 = true := axisJoin x110.left.left.left x110LLL_head x110LLLL_ok x110LLLR_ok
theorem x110LLRL_ok : x110.left.left.right.left.ok sub120Knots samples sector110.left 32768 16384 = true := axisJoin x110.left.left.right.left x110LLRL_head x110LLRLL_ok x110LLRLR_ok
theorem x110LLRR_ok : x110.left.left.right.right.ok sub120Knots samples sector110.left 49152 16384 = true := axisJoin x110.left.left.right.right x110LLRR_head x110LLRRL_ok x110LLRRR_ok
theorem x110LLR_ok : x110.left.left.right.ok sub120Knots samples sector110.left 32768 32768 = true := axisJoin x110.left.left.right x110LLR_head x110LLRL_ok x110LLRR_ok
theorem x110LL_ok : x110.left.left.ok sub120Knots samples sector110.left 0 65536 = true := axisJoin x110.left.left x110LL_head x110LLL_ok x110LLR_ok
theorem x110LRLL_ok : x110.left.right.left.left.ok sub120Knots samples sector110.left 65536 16384 = true := axisJoin x110.left.right.left.left x110LRLL_head x110LRLLL_ok x110LRLLR_ok
theorem x110LRLRR_ok : x110.left.right.left.right.right.ok sub120Knots samples sector110.left 90112 8192 = true := axisJoin x110.left.right.left.right.right x110LRLRR_head x110LRLRRL_ok x110LRLRRR_ok
theorem x110LRLR_ok : x110.left.right.left.right.ok sub120Knots samples sector110.left 81920 16384 = true := axisJoin x110.left.right.left.right x110LRLR_head x110LRLRL_ok x110LRLRR_ok
theorem x110LRL_ok : x110.left.right.left.ok sub120Knots samples sector110.left 65536 32768 = true := axisJoin x110.left.right.left x110LRL_head x110LRLL_ok x110LRLR_ok
theorem x110LRR_ok : x110.left.right.right.ok sub120Knots samples sector110.left 98304 32768 = true := axisJoin x110.left.right.right x110LRR_head x110LRRL_ok x110LRRR_ok
theorem x110LR_ok : x110.left.right.ok sub120Knots samples sector110.left 65536 65536 = true := axisJoin x110.left.right x110LR_head x110LRL_ok x110LRR_ok
theorem x110L_ok : x110.left.ok sub120Knots samples sector110.left 0 131072 = true := axisJoin x110.left x110L_head x110LL_ok x110LR_ok
theorem x110_ok : x110.ok sub120Knots samples sector110.left 0 262144 = true := axisJoin x110 x110_head x110L_ok x110R_ok
theorem y110LLLLRL_ok : y110.left.left.left.left.right.left.ok sub120Knots samples sector110.right 8192 4096 = true := axisJoin y110.left.left.left.left.right.left y110LLLLRL_head y110LLLLRLL_ok y110LLLLRLR_ok
theorem y110LLLLR_ok : y110.left.left.left.left.right.ok sub120Knots samples sector110.right 8192 8192 = true := axisJoin y110.left.left.left.left.right y110LLLLR_head y110LLLLRL_ok y110LLLLRR_ok
theorem y110LLLL_ok : y110.left.left.left.left.ok sub120Knots samples sector110.right 0 16384 = true := axisJoin y110.left.left.left.left y110LLLL_head y110LLLLL_ok y110LLLLR_ok
theorem y110LLLR_ok : y110.left.left.left.right.ok sub120Knots samples sector110.right 16384 16384 = true := axisJoin y110.left.left.left.right y110LLLR_head y110LLLRL_ok y110LLLRR_ok
theorem y110LLL_ok : y110.left.left.left.ok sub120Knots samples sector110.right 0 32768 = true := axisJoin y110.left.left.left y110LLL_head y110LLLL_ok y110LLLR_ok
theorem y110LLRLR_ok : y110.left.left.right.left.right.ok sub120Knots samples sector110.right 40960 8192 = true := axisJoin y110.left.left.right.left.right y110LLRLR_head y110LLRLRL_ok y110LLRLRR_ok
theorem y110LLRL_ok : y110.left.left.right.left.ok sub120Knots samples sector110.right 32768 16384 = true := axisJoin y110.left.left.right.left y110LLRL_head y110LLRLL_ok y110LLRLR_ok
theorem y110LLR_ok : y110.left.left.right.ok sub120Knots samples sector110.right 32768 32768 = true := axisJoin y110.left.left.right y110LLR_head y110LLRL_ok y110LLRR_ok
theorem y110LL_ok : y110.left.left.ok sub120Knots samples sector110.right 0 65536 = true := axisJoin y110.left.left y110LL_head y110LLL_ok y110LLR_ok
theorem y110L_ok : y110.left.ok sub120Knots samples sector110.right 0 131072 = true := axisJoin y110.left y110L_head y110LL_ok y110LR_ok
theorem y110_ok : y110.ok sub120Knots samples sector110.right 0 262144 = true := axisJoin y110 y110_head y110L_ok y110R_ok
theorem tiles110AAABBC_ok : tiles110AAABBC.ok sector110 20480 8192 4096 x110.left.left.left.right.left.right y110.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles110AAABBCA_ok tiles110AAABBCB_ok tiles110AAABBCC_ok tiles110AAABBCD_ok
theorem tiles110AAABB_ok : tiles110AAABB.ok sector110 16384 8192 8192 x110.left.left.left.right.left y110.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles110AAABBA_ok tiles110AAABBB_ok tiles110AAABBC_ok tiles110AAABBD_ok
theorem tiles110AAAB_ok : tiles110AAAB.ok sector110 16384 0 16384 x110.left.left.left.right y110.left.left.left.left = true := fullJoin (by decide +kernel) tiles110AAABA_ok tiles110AAABB_ok tiles110AAABC_ok tiles110AAABD_ok
theorem tiles110AAA_ok : tiles110AAA.ok sector110 0 0 32768 x110.left.left.left y110.left.left.left = true := diagJoin (by decide +kernel) tiles110AAAA_ok tiles110AAAB_ok tiles110AAAC_ok
theorem tiles110AABB_ok : tiles110AABB.ok sector110 32768 16384 16384 x110.left.left.right.left y110.left.left.left.right = true := fullJoin (by decide +kernel) tiles110AABBA_ok tiles110AABBB_ok tiles110AABBC_ok tiles110AABBD_ok
theorem tiles110AABD_ok : tiles110AABD.ok sector110 49152 16384 16384 x110.left.left.right.right y110.left.left.left.right = true := fullJoin (by decide +kernel) tiles110AABDA_ok tiles110AABDB_ok tiles110AABDC_ok tiles110AABDD_ok
theorem tiles110AAB_ok : tiles110AAB.ok sector110 32768 0 32768 x110.left.left.right y110.left.left.left = true := fullJoin (by decide +kernel) tiles110AABA_ok tiles110AABB_ok tiles110AABC_ok tiles110AABD_ok
theorem tiles110AA_ok : tiles110AA.ok sector110 0 0 65536 x110.left.left y110.left.left = true := diagJoin (by decide +kernel) tiles110AAA_ok tiles110AAB_ok tiles110AAC_ok
theorem tiles110ABBA_ok : tiles110ABBA.ok sector110 65536 32768 16384 x110.left.right.left.left y110.left.left.right.left = true := fullJoin (by decide +kernel) tiles110ABBAA_ok tiles110ABBAB_ok tiles110ABBAC_ok tiles110ABBAD_ok
theorem tiles110ABBCD_ok : tiles110ABBCD.ok sector110 90112 40960 8192 x110.left.right.left.right.right y110.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles110ABBCDA_ok tiles110ABBCDB_ok tiles110ABBCDC_ok tiles110ABBCDD_ok
theorem tiles110ABBC_ok : tiles110ABBC.ok sector110 81920 32768 16384 x110.left.right.left.right y110.left.left.right.left = true := fullJoin (by decide +kernel) tiles110ABBCA_ok tiles110ABBCB_ok tiles110ABBCC_ok tiles110ABBCD_ok
theorem tiles110ABB_ok : tiles110ABB.ok sector110 65536 32768 32768 x110.left.right.left y110.left.left.right = true := fullJoin (by decide +kernel) tiles110ABBA_ok tiles110ABBB_ok tiles110ABBC_ok tiles110ABBD_ok
theorem tiles110ABD_ok : tiles110ABD.ok sector110 98304 32768 32768 x110.left.right.right y110.left.left.right = true := fullJoin (by decide +kernel) tiles110ABDA_ok tiles110ABDB_ok tiles110ABDC_ok tiles110ABDD_ok
theorem tiles110AB_ok : tiles110AB.ok sector110 65536 0 65536 x110.left.right y110.left.left = true := fullJoin (by decide +kernel) tiles110ABA_ok tiles110ABB_ok tiles110ABC_ok tiles110ABD_ok
theorem tiles110A_ok : tiles110A.ok sector110 0 0 131072 x110.left y110.left = true := diagJoin (by decide +kernel) tiles110AA_ok tiles110AB_ok tiles110AC_ok
theorem tiles110_ok : tiles110.ok sector110 0 0 262144 x110 y110 = true := diagJoin (by decide +kernel) tiles110A_ok tiles110B_ok tiles110C_ok
theorem x126LLLRLL_ok : x126.left.left.left.right.left.left.ok sub120Knots samples sector126.left 16384 4096 = true := axisJoin x126.left.left.left.right.left.left x126LLLRLL_head x126LLLRLLL_ok x126LLLRLLR_ok
theorem x126LLLRL_ok : x126.left.left.left.right.left.ok sub120Knots samples sector126.left 16384 8192 = true := axisJoin x126.left.left.left.right.left x126LLLRL_head x126LLLRLL_ok x126LLLRLR_ok
theorem x126LLLR_ok : x126.left.left.left.right.ok sub120Knots samples sector126.left 16384 16384 = true := axisJoin x126.left.left.left.right x126LLLR_head x126LLLRL_ok x126LLLRR_ok
theorem x126LLL_ok : x126.left.left.left.ok sub120Knots samples sector126.left 0 32768 = true := axisJoin x126.left.left.left x126LLL_head x126LLLL_ok x126LLLR_ok
theorem x126LLRL_ok : x126.left.left.right.left.ok sub120Knots samples sector126.left 32768 16384 = true := axisJoin x126.left.left.right.left x126LLRL_head x126LLRLL_ok x126LLRLR_ok
theorem x126LLRR_ok : x126.left.left.right.right.ok sub120Knots samples sector126.left 49152 16384 = true := axisJoin x126.left.left.right.right x126LLRR_head x126LLRRL_ok x126LLRRR_ok
theorem x126LLR_ok : x126.left.left.right.ok sub120Knots samples sector126.left 32768 32768 = true := axisJoin x126.left.left.right x126LLR_head x126LLRL_ok x126LLRR_ok
theorem x126LL_ok : x126.left.left.ok sub120Knots samples sector126.left 0 65536 = true := axisJoin x126.left.left x126LL_head x126LLL_ok x126LLR_ok
theorem x126LRLL_ok : x126.left.right.left.left.ok sub120Knots samples sector126.left 65536 16384 = true := axisJoin x126.left.right.left.left x126LRLL_head x126LRLLL_ok x126LRLLR_ok
theorem x126LRLR_ok : x126.left.right.left.right.ok sub120Knots samples sector126.left 81920 16384 = true := axisJoin x126.left.right.left.right x126LRLR_head x126LRLRL_ok x126LRLRR_ok
theorem x126LRL_ok : x126.left.right.left.ok sub120Knots samples sector126.left 65536 32768 = true := axisJoin x126.left.right.left x126LRL_head x126LRLL_ok x126LRLR_ok
theorem x126LR_ok : x126.left.right.ok sub120Knots samples sector126.left 65536 65536 = true := axisJoin x126.left.right x126LR_head x126LRL_ok x126LRR_ok
theorem x126L_ok : x126.left.ok sub120Knots samples sector126.left 0 131072 = true := axisJoin x126.left x126L_head x126LL_ok x126LR_ok
theorem x126_ok : x126.ok sub120Knots samples sector126.left 0 262144 = true := axisJoin x126 x126_head x126L_ok x126R_ok
theorem y126LLLLRL_ok : y126.left.left.left.left.right.left.ok sub120Knots samples sector126.right 8192 4096 = true := axisJoin y126.left.left.left.left.right.left y126LLLLRL_head y126LLLLRLL_ok y126LLLLRLR_ok
theorem y126LLLLR_ok : y126.left.left.left.left.right.ok sub120Knots samples sector126.right 8192 8192 = true := axisJoin y126.left.left.left.left.right y126LLLLR_head y126LLLLRL_ok y126LLLLRR_ok
theorem y126LLLL_ok : y126.left.left.left.left.ok sub120Knots samples sector126.right 0 16384 = true := axisJoin y126.left.left.left.left y126LLLL_head y126LLLLL_ok y126LLLLR_ok
theorem y126LLLR_ok : y126.left.left.left.right.ok sub120Knots samples sector126.right 16384 16384 = true := axisJoin y126.left.left.left.right y126LLLR_head y126LLLRL_ok y126LLLRR_ok
theorem y126LLL_ok : y126.left.left.left.ok sub120Knots samples sector126.right 0 32768 = true := axisJoin y126.left.left.left y126LLL_head y126LLLL_ok y126LLLR_ok
theorem y126LLRL_ok : y126.left.left.right.left.ok sub120Knots samples sector126.right 32768 16384 = true := axisJoin y126.left.left.right.left y126LLRL_head y126LLRLL_ok y126LLRLR_ok
theorem y126LLR_ok : y126.left.left.right.ok sub120Knots samples sector126.right 32768 32768 = true := axisJoin y126.left.left.right y126LLR_head y126LLRL_ok y126LLRR_ok
theorem y126LL_ok : y126.left.left.ok sub120Knots samples sector126.right 0 65536 = true := axisJoin y126.left.left y126LL_head y126LLL_ok y126LLR_ok
theorem y126L_ok : y126.left.ok sub120Knots samples sector126.right 0 131072 = true := axisJoin y126.left y126L_head y126LL_ok y126LR_ok
theorem y126_ok : y126.ok sub120Knots samples sector126.right 0 262144 = true := axisJoin y126 y126_head y126L_ok y126R_ok
theorem tiles126AAABB_ok : tiles126AAABB.ok sector126 16384 8192 8192 x126.left.left.left.right.left y126.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles126AAABBA_ok tiles126AAABBB_ok tiles126AAABBC_ok tiles126AAABBD_ok
theorem tiles126AAAB_ok : tiles126AAAB.ok sector126 16384 0 16384 x126.left.left.left.right y126.left.left.left.left = true := fullJoin (by decide +kernel) tiles126AAABA_ok tiles126AAABB_ok tiles126AAABC_ok tiles126AAABD_ok
theorem tiles126AAA_ok : tiles126AAA.ok sector126 0 0 32768 x126.left.left.left y126.left.left.left = true := diagJoin (by decide +kernel) tiles126AAAA_ok tiles126AAAB_ok tiles126AAAC_ok
theorem tiles126AABB_ok : tiles126AABB.ok sector126 32768 16384 16384 x126.left.left.right.left y126.left.left.left.right = true := fullJoin (by decide +kernel) tiles126AABBA_ok tiles126AABBB_ok tiles126AABBC_ok tiles126AABBD_ok
theorem tiles126AAB_ok : tiles126AAB.ok sector126 32768 0 32768 x126.left.left.right y126.left.left.left = true := fullJoin (by decide +kernel) tiles126AABA_ok tiles126AABB_ok tiles126AABC_ok tiles126AABD_ok
theorem tiles126AA_ok : tiles126AA.ok sector126 0 0 65536 x126.left.left y126.left.left = true := diagJoin (by decide +kernel) tiles126AAA_ok tiles126AAB_ok tiles126AAC_ok
theorem tiles126ABBA_ok : tiles126ABBA.ok sector126 65536 32768 16384 x126.left.right.left.left y126.left.left.right.left = true := fullJoin (by decide +kernel) tiles126ABBAA_ok tiles126ABBAB_ok tiles126ABBAC_ok tiles126ABBAD_ok
theorem tiles126ABB_ok : tiles126ABB.ok sector126 65536 32768 32768 x126.left.right.left y126.left.left.right = true := fullJoin (by decide +kernel) tiles126ABBA_ok tiles126ABBB_ok tiles126ABBC_ok tiles126ABBD_ok
theorem tiles126AB_ok : tiles126AB.ok sector126 65536 0 65536 x126.left.right y126.left.left = true := fullJoin (by decide +kernel) tiles126ABA_ok tiles126ABB_ok tiles126ABC_ok tiles126ABD_ok
theorem tiles126A_ok : tiles126A.ok sector126 0 0 131072 x126.left y126.left = true := diagJoin (by decide +kernel) tiles126AA_ok tiles126AB_ok tiles126AC_ok
theorem tiles126_ok : tiles126.ok sector126 0 0 262144 x126 y126 = true := diagJoin (by decide +kernel) tiles126A_ok tiles126B_ok tiles126C_ok
theorem x142LLLLRRR_ok : x142.left.left.left.left.right.right.right.ok sub120Knots samples sector142.left 14336 2048 = true := axisJoin x142.left.left.left.left.right.right.right x142LLLLRRR_head x142LLLLRRRL_ok x142LLLLRRRR_ok
theorem x142LLLLRR_ok : x142.left.left.left.left.right.right.ok sub120Knots samples sector142.left 12288 4096 = true := axisJoin x142.left.left.left.left.right.right x142LLLLRR_head x142LLLLRRL_ok x142LLLLRRR_ok
theorem x142LLLLR_ok : x142.left.left.left.left.right.ok sub120Knots samples sector142.left 8192 8192 = true := axisJoin x142.left.left.left.left.right x142LLLLR_head x142LLLLRL_ok x142LLLLRR_ok
theorem x142LLLL_ok : x142.left.left.left.left.ok sub120Knots samples sector142.left 0 16384 = true := axisJoin x142.left.left.left.left x142LLLL_head x142LLLLL_ok x142LLLLR_ok
theorem x142LLLR_ok : x142.left.left.left.right.ok sub120Knots samples sector142.left 16384 16384 = true := axisJoin x142.left.left.left.right x142LLLR_head x142LLLRL_ok x142LLLRR_ok
theorem x142LLL_ok : x142.left.left.left.ok sub120Knots samples sector142.left 0 32768 = true := axisJoin x142.left.left.left x142LLL_head x142LLLL_ok x142LLLR_ok
theorem x142LLRLR_ok : x142.left.left.right.left.right.ok sub120Knots samples sector142.left 40960 8192 = true := axisJoin x142.left.left.right.left.right x142LLRLR_head x142LLRLRL_ok x142LLRLRR_ok
theorem x142LLRL_ok : x142.left.left.right.left.ok sub120Knots samples sector142.left 32768 16384 = true := axisJoin x142.left.left.right.left x142LLRL_head x142LLRLL_ok x142LLRLR_ok
theorem x142LLRR_ok : x142.left.left.right.right.ok sub120Knots samples sector142.left 49152 16384 = true := axisJoin x142.left.left.right.right x142LLRR_head x142LLRRL_ok x142LLRRR_ok
theorem x142LLR_ok : x142.left.left.right.ok sub120Knots samples sector142.left 32768 32768 = true := axisJoin x142.left.left.right x142LLR_head x142LLRL_ok x142LLRR_ok
theorem x142LL_ok : x142.left.left.ok sub120Knots samples sector142.left 0 65536 = true := axisJoin x142.left.left x142LL_head x142LLL_ok x142LLR_ok
theorem x142LRLL_ok : x142.left.right.left.left.ok sub120Knots samples sector142.left 65536 16384 = true := axisJoin x142.left.right.left.left x142LRLL_head x142LRLLL_ok x142LRLLR_ok
theorem x142LRL_ok : x142.left.right.left.ok sub120Knots samples sector142.left 65536 32768 = true := axisJoin x142.left.right.left x142LRL_head x142LRLL_ok x142LRLR_ok
theorem x142LR_ok : x142.left.right.ok sub120Knots samples sector142.left 65536 65536 = true := axisJoin x142.left.right x142LR_head x142LRL_ok x142LRR_ok
theorem x142L_ok : x142.left.ok sub120Knots samples sector142.left 0 131072 = true := axisJoin x142.left x142L_head x142LL_ok x142LR_ok
theorem x142_ok : x142.ok sub120Knots samples sector142.left 0 262144 = true := axisJoin x142 x142_head x142L_ok x142R_ok
theorem y142LLLLRLR_ok : y142.left.left.left.left.right.left.right.ok sub120Knots samples sector142.right 10240 2048 = true := axisJoin y142.left.left.left.left.right.left.right y142LLLLRLR_head y142LLLLRLRL_ok y142LLLLRLRR_ok
theorem y142LLLLRL_ok : y142.left.left.left.left.right.left.ok sub120Knots samples sector142.right 8192 4096 = true := axisJoin y142.left.left.left.left.right.left y142LLLLRL_head y142LLLLRLL_ok y142LLLLRLR_ok
theorem y142LLLLR_ok : y142.left.left.left.left.right.ok sub120Knots samples sector142.right 8192 8192 = true := axisJoin y142.left.left.left.left.right y142LLLLR_head y142LLLLRL_ok y142LLLLRR_ok
theorem y142LLLL_ok : y142.left.left.left.left.ok sub120Knots samples sector142.right 0 16384 = true := axisJoin y142.left.left.left.left y142LLLL_head y142LLLLL_ok y142LLLLR_ok
theorem y142LLLR_ok : y142.left.left.left.right.ok sub120Knots samples sector142.right 16384 16384 = true := axisJoin y142.left.left.left.right y142LLLR_head y142LLLRL_ok y142LLLRR_ok
theorem y142LLL_ok : y142.left.left.left.ok sub120Knots samples sector142.right 0 32768 = true := axisJoin y142.left.left.left y142LLL_head y142LLLL_ok y142LLLR_ok
theorem y142LLRL_ok : y142.left.left.right.left.ok sub120Knots samples sector142.right 32768 16384 = true := axisJoin y142.left.left.right.left y142LLRL_head y142LLRLL_ok y142LLRLR_ok
theorem y142LLRR_ok : y142.left.left.right.right.ok sub120Knots samples sector142.right 49152 16384 = true := axisJoin y142.left.left.right.right y142LLRR_head y142LLRRL_ok y142LLRRR_ok
theorem y142LLR_ok : y142.left.left.right.ok sub120Knots samples sector142.right 32768 32768 = true := axisJoin y142.left.left.right y142LLR_head y142LLRL_ok y142LLRR_ok
theorem y142LL_ok : y142.left.left.ok sub120Knots samples sector142.right 0 65536 = true := axisJoin y142.left.left y142LL_head y142LLL_ok y142LLR_ok
theorem y142L_ok : y142.left.ok sub120Knots samples sector142.right 0 131072 = true := axisJoin y142.left y142L_head y142LL_ok y142LR_ok
theorem y142_ok : y142.ok sub120Knots samples sector142.right 0 262144 = true := axisJoin y142 y142_head y142L_ok y142R_ok
theorem tiles142AAAACB_ok : tiles142AAAACB.ok sector142 12288 8192 4096 x142.left.left.left.left.right.right y142.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles142AAAACBA_ok tiles142AAAACBB_ok tiles142AAAACBC_ok tiles142AAAACBD_ok
theorem tiles142AAAAC_ok : tiles142AAAAC.ok sector142 8192 8192 8192 x142.left.left.left.left.right y142.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles142AAAACA_ok tiles142AAAACB_ok tiles142AAAACC_ok
theorem tiles142AAAA_ok : tiles142AAAA.ok sector142 0 0 16384 x142.left.left.left.left y142.left.left.left.left = true := diagJoin (by decide +kernel) tiles142AAAAA_ok tiles142AAAAB_ok tiles142AAAAC_ok
theorem tiles142AAA_ok : tiles142AAA.ok sector142 0 0 32768 x142.left.left.left y142.left.left.left = true := diagJoin (by decide +kernel) tiles142AAAA_ok tiles142AAAB_ok tiles142AAAC_ok
theorem tiles142AABB_ok : tiles142AABB.ok sector142 32768 16384 16384 x142.left.left.right.left y142.left.left.left.right = true := fullJoin (by decide +kernel) tiles142AABBA_ok tiles142AABBB_ok tiles142AABBC_ok tiles142AABBD_ok
theorem tiles142AAB_ok : tiles142AAB.ok sector142 32768 0 32768 x142.left.left.right y142.left.left.left = true := fullJoin (by decide +kernel) tiles142AABA_ok tiles142AABB_ok tiles142AABC_ok tiles142AABD_ok
theorem tiles142AACB_ok : tiles142AACB.ok sector142 49152 32768 16384 x142.left.left.right.right y142.left.left.right.left = true := fullJoin (by decide +kernel) tiles142AACBA_ok tiles142AACBB_ok tiles142AACBC_ok tiles142AACBD_ok
theorem tiles142AAC_ok : tiles142AAC.ok sector142 32768 32768 32768 x142.left.left.right y142.left.left.right = true := diagJoin (by decide +kernel) tiles142AACA_ok tiles142AACB_ok tiles142AACC_ok
theorem tiles142AA_ok : tiles142AA.ok sector142 0 0 65536 x142.left.left y142.left.left = true := diagJoin (by decide +kernel) tiles142AAA_ok tiles142AAB_ok tiles142AAC_ok
theorem tiles142ABBB_ok : tiles142ABBB.ok sector142 65536 49152 16384 x142.left.right.left.left y142.left.left.right.right = true := fullJoin (by decide +kernel) tiles142ABBBA_ok tiles142ABBBB_ok tiles142ABBBC_ok tiles142ABBBD_ok
theorem tiles142ABB_ok : tiles142ABB.ok sector142 65536 32768 32768 x142.left.right.left y142.left.left.right = true := fullJoin (by decide +kernel) tiles142ABBA_ok tiles142ABBB_ok tiles142ABBC_ok tiles142ABBD_ok
theorem tiles142AB_ok : tiles142AB.ok sector142 65536 0 65536 x142.left.right y142.left.left = true := fullJoin (by decide +kernel) tiles142ABA_ok tiles142ABB_ok tiles142ABC_ok tiles142ABD_ok
theorem tiles142A_ok : tiles142A.ok sector142 0 0 131072 x142.left y142.left = true := diagJoin (by decide +kernel) tiles142AA_ok tiles142AB_ok tiles142AC_ok
theorem tiles142_ok : tiles142.ok sector142 0 0 262144 x142 y142 = true := diagJoin (by decide +kernel) tiles142A_ok tiles142B_ok tiles142C_ok
theorem x158LLLLLL_ok : x158.left.left.left.left.left.left.ok sub120Knots samples sector158.left 0 4096 = true := axisJoin x158.left.left.left.left.left.left x158LLLLLL_head x158LLLLLLL_ok x158LLLLLLR_ok
theorem x158LLLLL_ok : x158.left.left.left.left.left.ok sub120Knots samples sector158.left 0 8192 = true := axisJoin x158.left.left.left.left.left x158LLLLL_head x158LLLLLL_ok x158LLLLLR_ok
theorem x158LLLLRRL_ok : x158.left.left.left.left.right.right.left.ok sub120Knots samples sector158.left 12288 2048 = true := axisJoin x158.left.left.left.left.right.right.left x158LLLLRRL_head x158LLLLRRLL_ok x158LLLLRRLR_ok
theorem x158LLLLRR_ok : x158.left.left.left.left.right.right.ok sub120Knots samples sector158.left 12288 4096 = true := axisJoin x158.left.left.left.left.right.right x158LLLLRR_head x158LLLLRRL_ok x158LLLLRRR_ok
theorem x158LLLLR_ok : x158.left.left.left.left.right.ok sub120Knots samples sector158.left 8192 8192 = true := axisJoin x158.left.left.left.left.right x158LLLLR_head x158LLLLRL_ok x158LLLLRR_ok
theorem x158LLLL_ok : x158.left.left.left.left.ok sub120Knots samples sector158.left 0 16384 = true := axisJoin x158.left.left.left.left x158LLLL_head x158LLLLL_ok x158LLLLR_ok
theorem x158LLLRLR_ok : x158.left.left.left.right.left.right.ok sub120Knots samples sector158.left 20480 4096 = true := axisJoin x158.left.left.left.right.left.right x158LLLRLR_head x158LLLRLRL_ok x158LLLRLRR_ok
theorem x158LLLRL_ok : x158.left.left.left.right.left.ok sub120Knots samples sector158.left 16384 8192 = true := axisJoin x158.left.left.left.right.left x158LLLRL_head x158LLLRLL_ok x158LLLRLR_ok
theorem x158LLLRR_ok : x158.left.left.left.right.right.ok sub120Knots samples sector158.left 24576 8192 = true := axisJoin x158.left.left.left.right.right x158LLLRR_head x158LLLRRL_ok x158LLLRRR_ok
theorem x158LLLR_ok : x158.left.left.left.right.ok sub120Knots samples sector158.left 16384 16384 = true := axisJoin x158.left.left.left.right x158LLLR_head x158LLLRL_ok x158LLLRR_ok
theorem x158LLL_ok : x158.left.left.left.ok sub120Knots samples sector158.left 0 32768 = true := axisJoin x158.left.left.left x158LLL_head x158LLLL_ok x158LLLR_ok
theorem x158LLRLR_ok : x158.left.left.right.left.right.ok sub120Knots samples sector158.left 40960 8192 = true := axisJoin x158.left.left.right.left.right x158LLRLR_head x158LLRLRL_ok x158LLRLRR_ok
theorem x158LLRL_ok : x158.left.left.right.left.ok sub120Knots samples sector158.left 32768 16384 = true := axisJoin x158.left.left.right.left x158LLRL_head x158LLRLL_ok x158LLRLR_ok
theorem x158LLRR_ok : x158.left.left.right.right.ok sub120Knots samples sector158.left 49152 16384 = true := axisJoin x158.left.left.right.right x158LLRR_head x158LLRRL_ok x158LLRRR_ok
theorem x158LLR_ok : x158.left.left.right.ok sub120Knots samples sector158.left 32768 32768 = true := axisJoin x158.left.left.right x158LLR_head x158LLRL_ok x158LLRR_ok
theorem x158LL_ok : x158.left.left.ok sub120Knots samples sector158.left 0 65536 = true := axisJoin x158.left.left x158LL_head x158LLL_ok x158LLR_ok
theorem x158LRLL_ok : x158.left.right.left.left.ok sub120Knots samples sector158.left 65536 16384 = true := axisJoin x158.left.right.left.left x158LRLL_head x158LRLLL_ok x158LRLLR_ok
theorem x158LRL_ok : x158.left.right.left.ok sub120Knots samples sector158.left 65536 32768 = true := axisJoin x158.left.right.left x158LRL_head x158LRLL_ok x158LRLR_ok
theorem x158LR_ok : x158.left.right.ok sub120Knots samples sector158.left 65536 65536 = true := axisJoin x158.left.right x158LR_head x158LRL_ok x158LRR_ok
theorem x158L_ok : x158.left.ok sub120Knots samples sector158.left 0 131072 = true := axisJoin x158.left x158L_head x158LL_ok x158LR_ok
theorem x158_ok : x158.ok sub120Knots samples sector158.left 0 262144 = true := axisJoin x158 x158_head x158L_ok x158R_ok
theorem y158LLLLLL_ok : y158.left.left.left.left.left.left.ok sub120Knots samples sector158.right 0 4096 = true := axisJoin y158.left.left.left.left.left.left y158LLLLLL_head y158LLLLLLL_ok y158LLLLLLR_ok
theorem y158LLLLL_ok : y158.left.left.left.left.left.ok sub120Knots samples sector158.right 0 8192 = true := axisJoin y158.left.left.left.left.left y158LLLLL_head y158LLLLLL_ok y158LLLLLR_ok
theorem y158LLLLRLR_ok : y158.left.left.left.left.right.left.right.ok sub120Knots samples sector158.right 10240 2048 = true := axisJoin y158.left.left.left.left.right.left.right y158LLLLRLR_head y158LLLLRLRL_ok y158LLLLRLRR_ok
theorem y158LLLLRL_ok : y158.left.left.left.left.right.left.ok sub120Knots samples sector158.right 8192 4096 = true := axisJoin y158.left.left.left.left.right.left y158LLLLRL_head y158LLLLRLL_ok y158LLLLRLR_ok
theorem y158LLLLR_ok : y158.left.left.left.left.right.ok sub120Knots samples sector158.right 8192 8192 = true := axisJoin y158.left.left.left.left.right y158LLLLR_head y158LLLLRL_ok y158LLLLRR_ok
theorem y158LLLL_ok : y158.left.left.left.left.ok sub120Knots samples sector158.right 0 16384 = true := axisJoin y158.left.left.left.left y158LLLL_head y158LLLLL_ok y158LLLLR_ok
theorem y158LLLRLL_ok : y158.left.left.left.right.left.left.ok sub120Knots samples sector158.right 16384 4096 = true := axisJoin y158.left.left.left.right.left.left y158LLLRLL_head y158LLLRLLL_ok y158LLLRLLR_ok
theorem y158LLLRL_ok : y158.left.left.left.right.left.ok sub120Knots samples sector158.right 16384 8192 = true := axisJoin y158.left.left.left.right.left y158LLLRL_head y158LLLRLL_ok y158LLLRLR_ok
theorem y158LLLRR_ok : y158.left.left.left.right.right.ok sub120Knots samples sector158.right 24576 8192 = true := axisJoin y158.left.left.left.right.right y158LLLRR_head y158LLLRRL_ok y158LLLRRR_ok
theorem y158LLLR_ok : y158.left.left.left.right.ok sub120Knots samples sector158.right 16384 16384 = true := axisJoin y158.left.left.left.right y158LLLR_head y158LLLRL_ok y158LLLRR_ok
theorem y158LLL_ok : y158.left.left.left.ok sub120Knots samples sector158.right 0 32768 = true := axisJoin y158.left.left.left y158LLL_head y158LLLL_ok y158LLLR_ok
theorem y158LLRLL_ok : y158.left.left.right.left.left.ok sub120Knots samples sector158.right 32768 8192 = true := axisJoin y158.left.left.right.left.left y158LLRLL_head y158LLRLLL_ok y158LLRLLR_ok
theorem y158LLRLR_ok : y158.left.left.right.left.right.ok sub120Knots samples sector158.right 40960 8192 = true := axisJoin y158.left.left.right.left.right y158LLRLR_head y158LLRLRL_ok y158LLRLRR_ok
theorem y158LLRL_ok : y158.left.left.right.left.ok sub120Knots samples sector158.right 32768 16384 = true := axisJoin y158.left.left.right.left y158LLRL_head y158LLRLL_ok y158LLRLR_ok
theorem y158LLRR_ok : y158.left.left.right.right.ok sub120Knots samples sector158.right 49152 16384 = true := axisJoin y158.left.left.right.right y158LLRR_head y158LLRRL_ok y158LLRRR_ok
theorem y158LLR_ok : y158.left.left.right.ok sub120Knots samples sector158.right 32768 32768 = true := axisJoin y158.left.left.right y158LLR_head y158LLRL_ok y158LLRR_ok
theorem y158LL_ok : y158.left.left.ok sub120Knots samples sector158.right 0 65536 = true := axisJoin y158.left.left y158LL_head y158LLL_ok y158LLR_ok
theorem y158L_ok : y158.left.ok sub120Knots samples sector158.right 0 131072 = true := axisJoin y158.left y158L_head y158LL_ok y158LR_ok
theorem y158_ok : y158.ok sub120Knots samples sector158.right 0 262144 = true := axisJoin y158 y158_head y158L_ok y158R_ok
theorem tiles158AAAACBB_ok : tiles158AAAACBB.ok sector158 12288 10240 2048 x158.left.left.left.left.right.right.left y158.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles158AAAACBBA_ok tiles158AAAACBBB_ok tiles158AAAACBBC_ok tiles158AAAACBBD_ok
theorem tiles158AAAACB_ok : tiles158AAAACB.ok sector158 12288 8192 4096 x158.left.left.left.left.right.right y158.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles158AAAACBA_ok tiles158AAAACBB_ok tiles158AAAACBC_ok tiles158AAAACBD_ok
theorem tiles158AAAAC_ok : tiles158AAAAC.ok sector158 8192 8192 8192 x158.left.left.left.left.right y158.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles158AAAACA_ok tiles158AAAACB_ok tiles158AAAACC_ok
theorem tiles158AAAA_ok : tiles158AAAA.ok sector158 0 0 16384 x158.left.left.left.left y158.left.left.left.left = true := diagJoin (by decide +kernel) tiles158AAAAA_ok tiles158AAAAB_ok tiles158AAAAC_ok
theorem tiles158AAACA_ok : tiles158AAACA.ok sector158 16384 16384 8192 x158.left.left.left.right.left y158.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles158AAACAA_ok tiles158AAACAB_ok tiles158AAACAC_ok
theorem tiles158AAAC_ok : tiles158AAAC.ok sector158 16384 16384 16384 x158.left.left.left.right y158.left.left.left.right = true := diagJoin (by decide +kernel) tiles158AAACA_ok tiles158AAACB_ok tiles158AAACC_ok
theorem tiles158AAA_ok : tiles158AAA.ok sector158 0 0 32768 x158.left.left.left y158.left.left.left = true := diagJoin (by decide +kernel) tiles158AAAA_ok tiles158AAAB_ok tiles158AAAC_ok
theorem tiles158AACA_ok : tiles158AACA.ok sector158 32768 32768 16384 x158.left.left.right.left y158.left.left.right.left = true := diagJoin (by decide +kernel) tiles158AACAA_ok tiles158AACAB_ok tiles158AACAC_ok
theorem tiles158AACC_ok : tiles158AACC.ok sector158 49152 49152 16384 x158.left.left.right.right y158.left.left.right.right = true := diagJoin (by decide +kernel) tiles158AACCA_ok tiles158AACCB_ok tiles158AACCC_ok
theorem tiles158AAC_ok : tiles158AAC.ok sector158 32768 32768 32768 x158.left.left.right y158.left.left.right = true := diagJoin (by decide +kernel) tiles158AACA_ok tiles158AACB_ok tiles158AACC_ok
theorem tiles158AA_ok : tiles158AA.ok sector158 0 0 65536 x158.left.left y158.left.left = true := diagJoin (by decide +kernel) tiles158AAA_ok tiles158AAB_ok tiles158AAC_ok
theorem tiles158ABBB_ok : tiles158ABBB.ok sector158 65536 49152 16384 x158.left.right.left.left y158.left.left.right.right = true := fullJoin (by decide +kernel) tiles158ABBBA_ok tiles158ABBBB_ok tiles158ABBBC_ok tiles158ABBBD_ok
theorem tiles158ABB_ok : tiles158ABB.ok sector158 65536 32768 32768 x158.left.right.left y158.left.left.right = true := fullJoin (by decide +kernel) tiles158ABBA_ok tiles158ABBB_ok tiles158ABBC_ok tiles158ABBD_ok
theorem tiles158AB_ok : tiles158AB.ok sector158 65536 0 65536 x158.left.right y158.left.left = true := fullJoin (by decide +kernel) tiles158ABA_ok tiles158ABB_ok tiles158ABC_ok tiles158ABD_ok
theorem tiles158A_ok : tiles158A.ok sector158 0 0 131072 x158.left y158.left = true := diagJoin (by decide +kernel) tiles158AA_ok tiles158AB_ok tiles158AC_ok
theorem tiles158_ok : tiles158.ok sector158 0 0 262144 x158 y158 = true := diagJoin (by decide +kernel) tiles158A_ok tiles158B_ok tiles158C_ok
end PerdewSunFx.Sub120
