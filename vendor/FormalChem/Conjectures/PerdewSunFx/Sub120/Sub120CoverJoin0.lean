import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk0
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk18
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk34
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk50
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk66
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk82
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk95
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk111
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk127
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk143
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk159

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x16_ok : x16.ok sub120Knots samples sector16.left 0 262144 = true := axisJoin x16 x16_head x16L_ok x16R_ok
theorem tiles16_ok : tiles16.ok sector16 0 0 262144 x16 y16 = true := diagJoin (by decide +kernel) tiles16A_ok tiles16B_ok tiles16C_ok
theorem x32LR_ok : x32.left.right.ok sub120Knots samples sector32.left 65536 65536 = true := axisJoin x32.left.right x32LR_head x32LRL_ok x32LRR_ok
theorem x32L_ok : x32.left.ok sub120Knots samples sector32.left 0 131072 = true := axisJoin x32.left x32L_head x32LL_ok x32LR_ok
theorem x32_ok : x32.ok sub120Knots samples sector32.left 0 262144 = true := axisJoin x32 x32_head x32L_ok x32R_ok
theorem tiles32AB_ok : tiles32AB.ok sector32 65536 0 65536 x32.left.right y32.left.left = true := fullJoin (by decide +kernel) tiles32ABA_ok tiles32ABB_ok tiles32ABC_ok tiles32ABD_ok
theorem tiles32A_ok : tiles32A.ok sector32 0 0 131072 x32.left y32.left = true := diagJoin (by decide +kernel) tiles32AA_ok tiles32AB_ok tiles32AC_ok
theorem tiles32_ok : tiles32.ok sector32 0 0 262144 x32 y32 = true := diagJoin (by decide +kernel) tiles32A_ok tiles32B_ok tiles32C_ok
theorem x48LRL_ok : x48.left.right.left.ok sub120Knots samples sector48.left 65536 32768 = true := axisJoin x48.left.right.left x48LRL_head x48LRLL_ok x48LRLR_ok
theorem x48LRR_ok : x48.left.right.right.ok sub120Knots samples sector48.left 98304 32768 = true := axisJoin x48.left.right.right x48LRR_head x48LRRL_ok x48LRRR_ok
theorem x48LR_ok : x48.left.right.ok sub120Knots samples sector48.left 65536 65536 = true := axisJoin x48.left.right x48LR_head x48LRL_ok x48LRR_ok
theorem x48L_ok : x48.left.ok sub120Knots samples sector48.left 0 131072 = true := axisJoin x48.left x48L_head x48LL_ok x48LR_ok
theorem x48_ok : x48.ok sub120Knots samples sector48.left 0 262144 = true := axisJoin x48 x48_head x48L_ok x48R_ok
theorem y48LLL_ok : y48.left.left.left.ok sub120Knots samples sector48.right 0 32768 = true := axisJoin y48.left.left.left y48LLL_head y48LLLL_ok y48LLLR_ok
theorem y48LL_ok : y48.left.left.ok sub120Knots samples sector48.right 0 65536 = true := axisJoin y48.left.left y48LL_head y48LLL_ok y48LLR_ok
theorem y48L_ok : y48.left.ok sub120Knots samples sector48.right 0 131072 = true := axisJoin y48.left y48L_head y48LL_ok y48LR_ok
theorem y48_ok : y48.ok sub120Knots samples sector48.right 0 262144 = true := axisJoin y48 y48_head y48L_ok y48R_ok
theorem tiles48AB_ok : tiles48AB.ok sector48 65536 0 65536 x48.left.right y48.left.left = true := fullJoin (by decide +kernel) tiles48ABA_ok tiles48ABB_ok tiles48ABC_ok tiles48ABD_ok
theorem tiles48A_ok : tiles48A.ok sector48 0 0 131072 x48.left y48.left = true := diagJoin (by decide +kernel) tiles48AA_ok tiles48AB_ok tiles48AC_ok
theorem tiles48_ok : tiles48.ok sector48 0 0 262144 x48 y48 = true := diagJoin (by decide +kernel) tiles48A_ok tiles48B_ok tiles48C_ok
theorem x64LLR_ok : x64.left.left.right.ok sub120Knots samples sector64.left 32768 32768 = true := axisJoin x64.left.left.right x64LLR_head x64LLRL_ok x64LLRR_ok
theorem x64LL_ok : x64.left.left.ok sub120Knots samples sector64.left 0 65536 = true := axisJoin x64.left.left x64LL_head x64LLL_ok x64LLR_ok
theorem x64LRL_ok : x64.left.right.left.ok sub120Knots samples sector64.left 65536 32768 = true := axisJoin x64.left.right.left x64LRL_head x64LRLL_ok x64LRLR_ok
theorem x64LRR_ok : x64.left.right.right.ok sub120Knots samples sector64.left 98304 32768 = true := axisJoin x64.left.right.right x64LRR_head x64LRRL_ok x64LRRR_ok
theorem x64LR_ok : x64.left.right.ok sub120Knots samples sector64.left 65536 65536 = true := axisJoin x64.left.right x64LR_head x64LRL_ok x64LRR_ok
theorem x64L_ok : x64.left.ok sub120Knots samples sector64.left 0 131072 = true := axisJoin x64.left x64L_head x64LL_ok x64LR_ok
theorem x64_ok : x64.ok sub120Knots samples sector64.left 0 262144 = true := axisJoin x64 x64_head x64L_ok x64R_ok
theorem y64LLL_ok : y64.left.left.left.ok sub120Knots samples sector64.right 0 32768 = true := axisJoin y64.left.left.left y64LLL_head y64LLLL_ok y64LLLR_ok
theorem y64LL_ok : y64.left.left.ok sub120Knots samples sector64.right 0 65536 = true := axisJoin y64.left.left y64LL_head y64LLL_ok y64LLR_ok
theorem y64L_ok : y64.left.ok sub120Knots samples sector64.right 0 131072 = true := axisJoin y64.left y64L_head y64LL_ok y64LR_ok
theorem y64_ok : y64.ok sub120Knots samples sector64.right 0 262144 = true := axisJoin y64 y64_head y64L_ok y64R_ok
theorem tiles64ABA_ok : tiles64ABA.ok sector64 65536 0 32768 x64.left.right.left y64.left.left.left = true := fullJoin (by decide +kernel) tiles64ABAA_ok tiles64ABAB_ok tiles64ABAC_ok tiles64ABAD_ok
theorem tiles64AB_ok : tiles64AB.ok sector64 65536 0 65536 x64.left.right y64.left.left = true := fullJoin (by decide +kernel) tiles64ABA_ok tiles64ABB_ok tiles64ABC_ok tiles64ABD_ok
theorem tiles64A_ok : tiles64A.ok sector64 0 0 131072 x64.left y64.left = true := diagJoin (by decide +kernel) tiles64AA_ok tiles64AB_ok tiles64AC_ok
theorem tiles64_ok : tiles64.ok sector64 0 0 262144 x64 y64 = true := diagJoin (by decide +kernel) tiles64A_ok tiles64B_ok tiles64C_ok
theorem x80LLRL_ok : x80.left.left.right.left.ok sub120Knots samples sector80.left 32768 16384 = true := axisJoin x80.left.left.right.left x80LLRL_head x80LLRLL_ok x80LLRLR_ok
theorem x80LLR_ok : x80.left.left.right.ok sub120Knots samples sector80.left 32768 32768 = true := axisJoin x80.left.left.right x80LLR_head x80LLRL_ok x80LLRR_ok
theorem x80LL_ok : x80.left.left.ok sub120Knots samples sector80.left 0 65536 = true := axisJoin x80.left.left x80LL_head x80LLL_ok x80LLR_ok
theorem x80LRLR_ok : x80.left.right.left.right.ok sub120Knots samples sector80.left 81920 16384 = true := axisJoin x80.left.right.left.right x80LRLR_head x80LRLRL_ok x80LRLRR_ok
theorem x80LRL_ok : x80.left.right.left.ok sub120Knots samples sector80.left 65536 32768 = true := axisJoin x80.left.right.left x80LRL_head x80LRLL_ok x80LRLR_ok
theorem x80LRRL_ok : x80.left.right.right.left.ok sub120Knots samples sector80.left 98304 16384 = true := axisJoin x80.left.right.right.left x80LRRL_head x80LRRLL_ok x80LRRLR_ok
theorem x80LRR_ok : x80.left.right.right.ok sub120Knots samples sector80.left 98304 32768 = true := axisJoin x80.left.right.right x80LRR_head x80LRRL_ok x80LRRR_ok
theorem x80LR_ok : x80.left.right.ok sub120Knots samples sector80.left 65536 65536 = true := axisJoin x80.left.right x80LR_head x80LRL_ok x80LRR_ok
theorem x80L_ok : x80.left.ok sub120Knots samples sector80.left 0 131072 = true := axisJoin x80.left x80L_head x80LL_ok x80LR_ok
theorem x80_ok : x80.ok sub120Knots samples sector80.left 0 262144 = true := axisJoin x80 x80_head x80L_ok x80R_ok
theorem y80LLLR_ok : y80.left.left.left.right.ok sub120Knots samples sector80.right 16384 16384 = true := axisJoin y80.left.left.left.right y80LLLR_head y80LLLRL_ok y80LLLRR_ok
theorem y80LLL_ok : y80.left.left.left.ok sub120Knots samples sector80.right 0 32768 = true := axisJoin y80.left.left.left y80LLL_head y80LLLL_ok y80LLLR_ok
theorem y80LL_ok : y80.left.left.ok sub120Knots samples sector80.right 0 65536 = true := axisJoin y80.left.left y80LL_head y80LLL_ok y80LLR_ok
theorem y80L_ok : y80.left.ok sub120Knots samples sector80.right 0 131072 = true := axisJoin y80.left y80L_head y80LL_ok y80LR_ok
theorem y80_ok : y80.ok sub120Knots samples sector80.right 0 262144 = true := axisJoin y80 y80_head y80L_ok y80R_ok
theorem tiles80AAB_ok : tiles80AAB.ok sector80 32768 0 32768 x80.left.left.right y80.left.left.left = true := fullJoin (by decide +kernel) tiles80AABA_ok tiles80AABB_ok tiles80AABC_ok tiles80AABD_ok
theorem tiles80AA_ok : tiles80AA.ok sector80 0 0 65536 x80.left.left y80.left.left = true := diagJoin (by decide +kernel) tiles80AAA_ok tiles80AAB_ok tiles80AAC_ok
theorem tiles80ABA_ok : tiles80ABA.ok sector80 65536 0 32768 x80.left.right.left y80.left.left.left = true := fullJoin (by decide +kernel) tiles80ABAA_ok tiles80ABAB_ok tiles80ABAC_ok tiles80ABAD_ok
theorem tiles80ABCB_ok : tiles80ABCB.ok sector80 98304 16384 16384 x80.left.right.right.left y80.left.left.left.right = true := fullJoin (by decide +kernel) tiles80ABCBA_ok tiles80ABCBB_ok tiles80ABCBC_ok tiles80ABCBD_ok
theorem tiles80ABC_ok : tiles80ABC.ok sector80 98304 0 32768 x80.left.right.right y80.left.left.left = true := fullJoin (by decide +kernel) tiles80ABCA_ok tiles80ABCB_ok tiles80ABCC_ok tiles80ABCD_ok
theorem tiles80AB_ok : tiles80AB.ok sector80 65536 0 65536 x80.left.right y80.left.left = true := fullJoin (by decide +kernel) tiles80ABA_ok tiles80ABB_ok tiles80ABC_ok tiles80ABD_ok
theorem tiles80A_ok : tiles80A.ok sector80 0 0 131072 x80.left y80.left = true := diagJoin (by decide +kernel) tiles80AA_ok tiles80AB_ok tiles80AC_ok
theorem tiles80_ok : tiles80.ok sector80 0 0 262144 x80 y80 = true := diagJoin (by decide +kernel) tiles80A_ok tiles80B_ok tiles80C_ok
theorem x96LLLRRL_ok : x96.left.left.left.right.right.left.ok sub120Knots samples sector96.left 24576 4096 = true := axisJoin x96.left.left.left.right.right.left x96LLLRRL_head x96LLLRRLL_ok x96LLLRRLR_ok
theorem x96LLLRR_ok : x96.left.left.left.right.right.ok sub120Knots samples sector96.left 24576 8192 = true := axisJoin x96.left.left.left.right.right x96LLLRR_head x96LLLRRL_ok x96LLLRRR_ok
theorem x96LLLR_ok : x96.left.left.left.right.ok sub120Knots samples sector96.left 16384 16384 = true := axisJoin x96.left.left.left.right x96LLLR_head x96LLLRL_ok x96LLLRR_ok
theorem x96LLL_ok : x96.left.left.left.ok sub120Knots samples sector96.left 0 32768 = true := axisJoin x96.left.left.left x96LLL_head x96LLLL_ok x96LLLR_ok
theorem x96LLRL_ok : x96.left.left.right.left.ok sub120Knots samples sector96.left 32768 16384 = true := axisJoin x96.left.left.right.left x96LLRL_head x96LLRLL_ok x96LLRLR_ok
theorem x96LLRR_ok : x96.left.left.right.right.ok sub120Knots samples sector96.left 49152 16384 = true := axisJoin x96.left.left.right.right x96LLRR_head x96LLRRL_ok x96LLRRR_ok
theorem x96LLR_ok : x96.left.left.right.ok sub120Knots samples sector96.left 32768 32768 = true := axisJoin x96.left.left.right x96LLR_head x96LLRL_ok x96LLRR_ok
theorem x96LL_ok : x96.left.left.ok sub120Knots samples sector96.left 0 65536 = true := axisJoin x96.left.left x96LL_head x96LLL_ok x96LLR_ok
theorem x96LRLL_ok : x96.left.right.left.left.ok sub120Knots samples sector96.left 65536 16384 = true := axisJoin x96.left.right.left.left x96LRLL_head x96LRLLL_ok x96LRLLR_ok
theorem x96LRLR_ok : x96.left.right.left.right.ok sub120Knots samples sector96.left 81920 16384 = true := axisJoin x96.left.right.left.right x96LRLR_head x96LRLRL_ok x96LRLRR_ok
theorem x96LRL_ok : x96.left.right.left.ok sub120Knots samples sector96.left 65536 32768 = true := axisJoin x96.left.right.left x96LRL_head x96LRLL_ok x96LRLR_ok
theorem x96LRRL_ok : x96.left.right.right.left.ok sub120Knots samples sector96.left 98304 16384 = true := axisJoin x96.left.right.right.left x96LRRL_head x96LRRLL_ok x96LRRLR_ok
theorem x96LRR_ok : x96.left.right.right.ok sub120Knots samples sector96.left 98304 32768 = true := axisJoin x96.left.right.right x96LRR_head x96LRRL_ok x96LRRR_ok
theorem x96LR_ok : x96.left.right.ok sub120Knots samples sector96.left 65536 65536 = true := axisJoin x96.left.right x96LR_head x96LRL_ok x96LRR_ok
theorem x96L_ok : x96.left.ok sub120Knots samples sector96.left 0 131072 = true := axisJoin x96.left x96L_head x96LL_ok x96LR_ok
theorem x96_ok : x96.ok sub120Knots samples sector96.left 0 262144 = true := axisJoin x96 x96_head x96L_ok x96R_ok
theorem y96LLLLR_ok : y96.left.left.left.left.right.ok sub120Knots samples sector96.right 8192 8192 = true := axisJoin y96.left.left.left.left.right y96LLLLR_head y96LLLLRL_ok y96LLLLRR_ok
theorem y96LLLL_ok : y96.left.left.left.left.ok sub120Knots samples sector96.right 0 16384 = true := axisJoin y96.left.left.left.left y96LLLL_head y96LLLLL_ok y96LLLLR_ok
theorem y96LLLR_ok : y96.left.left.left.right.ok sub120Knots samples sector96.right 16384 16384 = true := axisJoin y96.left.left.left.right y96LLLR_head y96LLLRL_ok y96LLLRR_ok
theorem y96LLL_ok : y96.left.left.left.ok sub120Knots samples sector96.right 0 32768 = true := axisJoin y96.left.left.left y96LLL_head y96LLLL_ok y96LLLR_ok
theorem y96LL_ok : y96.left.left.ok sub120Knots samples sector96.right 0 65536 = true := axisJoin y96.left.left y96LL_head y96LLL_ok y96LLR_ok
theorem y96L_ok : y96.left.ok sub120Knots samples sector96.right 0 131072 = true := axisJoin y96.left y96L_head y96LL_ok y96LR_ok
theorem y96_ok : y96.ok sub120Knots samples sector96.right 0 262144 = true := axisJoin y96 y96_head y96L_ok y96R_ok
theorem tiles96AAAB_ok : tiles96AAAB.ok sector96 16384 0 16384 x96.left.left.left.right y96.left.left.left.left = true := fullJoin (by decide +kernel) tiles96AAABA_ok tiles96AAABB_ok tiles96AAABC_ok tiles96AAABD_ok
theorem tiles96AAA_ok : tiles96AAA.ok sector96 0 0 32768 x96.left.left.left y96.left.left.left = true := diagJoin (by decide +kernel) tiles96AAAA_ok tiles96AAAB_ok tiles96AAAC_ok
theorem tiles96AAB_ok : tiles96AAB.ok sector96 32768 0 32768 x96.left.left.right y96.left.left.left = true := fullJoin (by decide +kernel) tiles96AABA_ok tiles96AABB_ok tiles96AABC_ok tiles96AABD_ok
theorem tiles96AA_ok : tiles96AA.ok sector96 0 0 65536 x96.left.left y96.left.left = true := diagJoin (by decide +kernel) tiles96AAA_ok tiles96AAB_ok tiles96AAC_ok
theorem tiles96ABAB_ok : tiles96ABAB.ok sector96 65536 16384 16384 x96.left.right.left.left y96.left.left.left.right = true := fullJoin (by decide +kernel) tiles96ABABA_ok tiles96ABABB_ok tiles96ABABC_ok tiles96ABABD_ok
theorem tiles96ABA_ok : tiles96ABA.ok sector96 65536 0 32768 x96.left.right.left y96.left.left.left = true := fullJoin (by decide +kernel) tiles96ABAA_ok tiles96ABAB_ok tiles96ABAC_ok tiles96ABAD_ok
theorem tiles96ABD_ok : tiles96ABD.ok sector96 98304 32768 32768 x96.left.right.right y96.left.left.right = true := fullJoin (by decide +kernel) tiles96ABDA_ok tiles96ABDB_ok tiles96ABDC_ok tiles96ABDD_ok
theorem tiles96AB_ok : tiles96AB.ok sector96 65536 0 65536 x96.left.right y96.left.left = true := fullJoin (by decide +kernel) tiles96ABA_ok tiles96ABB_ok tiles96ABC_ok tiles96ABD_ok
theorem tiles96A_ok : tiles96A.ok sector96 0 0 131072 x96.left y96.left = true := diagJoin (by decide +kernel) tiles96AA_ok tiles96AB_ok tiles96AC_ok
theorem tiles96_ok : tiles96.ok sector96 0 0 262144 x96 y96 = true := diagJoin (by decide +kernel) tiles96A_ok tiles96B_ok tiles96C_ok
theorem x112LLLRLR_ok : x112.left.left.left.right.left.right.ok sub120Knots samples sector112.left 20480 4096 = true := axisJoin x112.left.left.left.right.left.right x112LLLRLR_head x112LLLRLRL_ok x112LLLRLRR_ok
theorem x112LLLRL_ok : x112.left.left.left.right.left.ok sub120Knots samples sector112.left 16384 8192 = true := axisJoin x112.left.left.left.right.left x112LLLRL_head x112LLLRLL_ok x112LLLRLR_ok
theorem x112LLLR_ok : x112.left.left.left.right.ok sub120Knots samples sector112.left 16384 16384 = true := axisJoin x112.left.left.left.right x112LLLR_head x112LLLRL_ok x112LLLRR_ok
theorem x112LLL_ok : x112.left.left.left.ok sub120Knots samples sector112.left 0 32768 = true := axisJoin x112.left.left.left x112LLL_head x112LLLL_ok x112LLLR_ok
theorem x112LLRL_ok : x112.left.left.right.left.ok sub120Knots samples sector112.left 32768 16384 = true := axisJoin x112.left.left.right.left x112LLRL_head x112LLRLL_ok x112LLRLR_ok
theorem x112LLRR_ok : x112.left.left.right.right.ok sub120Knots samples sector112.left 49152 16384 = true := axisJoin x112.left.left.right.right x112LLRR_head x112LLRRL_ok x112LLRRR_ok
theorem x112LLR_ok : x112.left.left.right.ok sub120Knots samples sector112.left 32768 32768 = true := axisJoin x112.left.left.right x112LLR_head x112LLRL_ok x112LLRR_ok
theorem x112LL_ok : x112.left.left.ok sub120Knots samples sector112.left 0 65536 = true := axisJoin x112.left.left x112LL_head x112LLL_ok x112LLR_ok
theorem x112LRLL_ok : x112.left.right.left.left.ok sub120Knots samples sector112.left 65536 16384 = true := axisJoin x112.left.right.left.left x112LRLL_head x112LRLLL_ok x112LRLLR_ok
theorem x112LRLR_ok : x112.left.right.left.right.ok sub120Knots samples sector112.left 81920 16384 = true := axisJoin x112.left.right.left.right x112LRLR_head x112LRLRL_ok x112LRLRR_ok
theorem x112LRL_ok : x112.left.right.left.ok sub120Knots samples sector112.left 65536 32768 = true := axisJoin x112.left.right.left x112LRL_head x112LRLL_ok x112LRLR_ok
theorem x112LRR_ok : x112.left.right.right.ok sub120Knots samples sector112.left 98304 32768 = true := axisJoin x112.left.right.right x112LRR_head x112LRRL_ok x112LRRR_ok
theorem x112LR_ok : x112.left.right.ok sub120Knots samples sector112.left 65536 65536 = true := axisJoin x112.left.right x112LR_head x112LRL_ok x112LRR_ok
theorem x112L_ok : x112.left.ok sub120Knots samples sector112.left 0 131072 = true := axisJoin x112.left x112L_head x112LL_ok x112LR_ok
theorem x112_ok : x112.ok sub120Knots samples sector112.left 0 262144 = true := axisJoin x112 x112_head x112L_ok x112R_ok
theorem y112LLLLRL_ok : y112.left.left.left.left.right.left.ok sub120Knots samples sector112.right 8192 4096 = true := axisJoin y112.left.left.left.left.right.left y112LLLLRL_head y112LLLLRLL_ok y112LLLLRLR_ok
theorem y112LLLLR_ok : y112.left.left.left.left.right.ok sub120Knots samples sector112.right 8192 8192 = true := axisJoin y112.left.left.left.left.right y112LLLLR_head y112LLLLRL_ok y112LLLLRR_ok
theorem y112LLLL_ok : y112.left.left.left.left.ok sub120Knots samples sector112.right 0 16384 = true := axisJoin y112.left.left.left.left y112LLLL_head y112LLLLL_ok y112LLLLR_ok
theorem y112LLLR_ok : y112.left.left.left.right.ok sub120Knots samples sector112.right 16384 16384 = true := axisJoin y112.left.left.left.right y112LLLR_head y112LLLRL_ok y112LLLRR_ok
theorem y112LLL_ok : y112.left.left.left.ok sub120Knots samples sector112.right 0 32768 = true := axisJoin y112.left.left.left y112LLL_head y112LLLL_ok y112LLLR_ok
theorem y112LLRL_ok : y112.left.left.right.left.ok sub120Knots samples sector112.right 32768 16384 = true := axisJoin y112.left.left.right.left y112LLRL_head y112LLRLL_ok y112LLRLR_ok
theorem y112LLR_ok : y112.left.left.right.ok sub120Knots samples sector112.right 32768 32768 = true := axisJoin y112.left.left.right y112LLR_head y112LLRL_ok y112LLRR_ok
theorem y112LL_ok : y112.left.left.ok sub120Knots samples sector112.right 0 65536 = true := axisJoin y112.left.left y112LL_head y112LLL_ok y112LLR_ok
theorem y112L_ok : y112.left.ok sub120Knots samples sector112.right 0 131072 = true := axisJoin y112.left y112L_head y112LL_ok y112LR_ok
theorem y112_ok : y112.ok sub120Knots samples sector112.right 0 262144 = true := axisJoin y112 y112_head y112L_ok y112R_ok
theorem tiles112AAABB_ok : tiles112AAABB.ok sector112 16384 8192 8192 x112.left.left.left.right.left y112.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles112AAABBA_ok tiles112AAABBB_ok tiles112AAABBC_ok tiles112AAABBD_ok
theorem tiles112AAAB_ok : tiles112AAAB.ok sector112 16384 0 16384 x112.left.left.left.right y112.left.left.left.left = true := fullJoin (by decide +kernel) tiles112AAABA_ok tiles112AAABB_ok tiles112AAABC_ok tiles112AAABD_ok
theorem tiles112AAA_ok : tiles112AAA.ok sector112 0 0 32768 x112.left.left.left y112.left.left.left = true := diagJoin (by decide +kernel) tiles112AAAA_ok tiles112AAAB_ok tiles112AAAC_ok
theorem tiles112AABB_ok : tiles112AABB.ok sector112 32768 16384 16384 x112.left.left.right.left y112.left.left.left.right = true := fullJoin (by decide +kernel) tiles112AABBA_ok tiles112AABBB_ok tiles112AABBC_ok tiles112AABBD_ok
theorem tiles112AABD_ok : tiles112AABD.ok sector112 49152 16384 16384 x112.left.left.right.right y112.left.left.left.right = true := fullJoin (by decide +kernel) tiles112AABDA_ok tiles112AABDB_ok tiles112AABDC_ok tiles112AABDD_ok
theorem tiles112AAB_ok : tiles112AAB.ok sector112 32768 0 32768 x112.left.left.right y112.left.left.left = true := fullJoin (by decide +kernel) tiles112AABA_ok tiles112AABB_ok tiles112AABC_ok tiles112AABD_ok
theorem tiles112AA_ok : tiles112AA.ok sector112 0 0 65536 x112.left.left y112.left.left = true := diagJoin (by decide +kernel) tiles112AAA_ok tiles112AAB_ok tiles112AAC_ok
theorem tiles112ABBA_ok : tiles112ABBA.ok sector112 65536 32768 16384 x112.left.right.left.left y112.left.left.right.left = true := fullJoin (by decide +kernel) tiles112ABBAA_ok tiles112ABBAB_ok tiles112ABBAC_ok tiles112ABBAD_ok
theorem tiles112ABBC_ok : tiles112ABBC.ok sector112 81920 32768 16384 x112.left.right.left.right y112.left.left.right.left = true := fullJoin (by decide +kernel) tiles112ABBCA_ok tiles112ABBCB_ok tiles112ABBCC_ok tiles112ABBCD_ok
theorem tiles112ABB_ok : tiles112ABB.ok sector112 65536 32768 32768 x112.left.right.left y112.left.left.right = true := fullJoin (by decide +kernel) tiles112ABBA_ok tiles112ABBB_ok tiles112ABBC_ok tiles112ABBD_ok
theorem tiles112AB_ok : tiles112AB.ok sector112 65536 0 65536 x112.left.right y112.left.left = true := fullJoin (by decide +kernel) tiles112ABA_ok tiles112ABB_ok tiles112ABC_ok tiles112ABD_ok
theorem tiles112A_ok : tiles112A.ok sector112 0 0 131072 x112.left y112.left = true := diagJoin (by decide +kernel) tiles112AA_ok tiles112AB_ok tiles112AC_ok
theorem tiles112_ok : tiles112.ok sector112 0 0 262144 x112 y112 = true := diagJoin (by decide +kernel) tiles112A_ok tiles112B_ok tiles112C_ok
theorem x128LLLRLL_ok : x128.left.left.left.right.left.left.ok sub120Knots samples sector128.left 16384 4096 = true := axisJoin x128.left.left.left.right.left.left x128LLLRLL_head x128LLLRLLL_ok x128LLLRLLR_ok
theorem x128LLLRL_ok : x128.left.left.left.right.left.ok sub120Knots samples sector128.left 16384 8192 = true := axisJoin x128.left.left.left.right.left x128LLLRL_head x128LLLRLL_ok x128LLLRLR_ok
theorem x128LLLR_ok : x128.left.left.left.right.ok sub120Knots samples sector128.left 16384 16384 = true := axisJoin x128.left.left.left.right x128LLLR_head x128LLLRL_ok x128LLLRR_ok
theorem x128LLL_ok : x128.left.left.left.ok sub120Knots samples sector128.left 0 32768 = true := axisJoin x128.left.left.left x128LLL_head x128LLLL_ok x128LLLR_ok
theorem x128LLRL_ok : x128.left.left.right.left.ok sub120Knots samples sector128.left 32768 16384 = true := axisJoin x128.left.left.right.left x128LLRL_head x128LLRLL_ok x128LLRLR_ok
theorem x128LLRR_ok : x128.left.left.right.right.ok sub120Knots samples sector128.left 49152 16384 = true := axisJoin x128.left.left.right.right x128LLRR_head x128LLRRL_ok x128LLRRR_ok
theorem x128LLR_ok : x128.left.left.right.ok sub120Knots samples sector128.left 32768 32768 = true := axisJoin x128.left.left.right x128LLR_head x128LLRL_ok x128LLRR_ok
theorem x128LL_ok : x128.left.left.ok sub120Knots samples sector128.left 0 65536 = true := axisJoin x128.left.left x128LL_head x128LLL_ok x128LLR_ok
theorem x128LRLLL_ok : x128.left.right.left.left.left.ok sub120Knots samples sector128.left 65536 8192 = true := axisJoin x128.left.right.left.left.left x128LRLLL_head x128LRLLLL_ok x128LRLLLR_ok
theorem x128LRLL_ok : x128.left.right.left.left.ok sub120Knots samples sector128.left 65536 16384 = true := axisJoin x128.left.right.left.left x128LRLL_head x128LRLLL_ok x128LRLLR_ok
theorem x128LRL_ok : x128.left.right.left.ok sub120Knots samples sector128.left 65536 32768 = true := axisJoin x128.left.right.left x128LRL_head x128LRLL_ok x128LRLR_ok
theorem x128LR_ok : x128.left.right.ok sub120Knots samples sector128.left 65536 65536 = true := axisJoin x128.left.right x128LR_head x128LRL_ok x128LRR_ok
theorem x128L_ok : x128.left.ok sub120Knots samples sector128.left 0 131072 = true := axisJoin x128.left x128L_head x128LL_ok x128LR_ok
theorem x128_ok : x128.ok sub120Knots samples sector128.left 0 262144 = true := axisJoin x128 x128_head x128L_ok x128R_ok
theorem y128LLLLRL_ok : y128.left.left.left.left.right.left.ok sub120Knots samples sector128.right 8192 4096 = true := axisJoin y128.left.left.left.left.right.left y128LLLLRL_head y128LLLLRLL_ok y128LLLLRLR_ok
theorem y128LLLLR_ok : y128.left.left.left.left.right.ok sub120Knots samples sector128.right 8192 8192 = true := axisJoin y128.left.left.left.left.right y128LLLLR_head y128LLLLRL_ok y128LLLLRR_ok
theorem y128LLLL_ok : y128.left.left.left.left.ok sub120Knots samples sector128.right 0 16384 = true := axisJoin y128.left.left.left.left y128LLLL_head y128LLLLL_ok y128LLLLR_ok
theorem y128LLLR_ok : y128.left.left.left.right.ok sub120Knots samples sector128.right 16384 16384 = true := axisJoin y128.left.left.left.right y128LLLR_head y128LLLRL_ok y128LLLRR_ok
theorem y128LLL_ok : y128.left.left.left.ok sub120Knots samples sector128.right 0 32768 = true := axisJoin y128.left.left.left y128LLL_head y128LLLL_ok y128LLLR_ok
theorem y128LLRL_ok : y128.left.left.right.left.ok sub120Knots samples sector128.right 32768 16384 = true := axisJoin y128.left.left.right.left y128LLRL_head y128LLRLL_ok y128LLRLR_ok
theorem y128LLR_ok : y128.left.left.right.ok sub120Knots samples sector128.right 32768 32768 = true := axisJoin y128.left.left.right y128LLR_head y128LLRL_ok y128LLRR_ok
theorem y128LL_ok : y128.left.left.ok sub120Knots samples sector128.right 0 65536 = true := axisJoin y128.left.left y128LL_head y128LLL_ok y128LLR_ok
theorem y128L_ok : y128.left.ok sub120Knots samples sector128.right 0 131072 = true := axisJoin y128.left y128L_head y128LL_ok y128LR_ok
theorem y128_ok : y128.ok sub120Knots samples sector128.right 0 262144 = true := axisJoin y128 y128_head y128L_ok y128R_ok
theorem tiles128AAABB_ok : tiles128AAABB.ok sector128 16384 8192 8192 x128.left.left.left.right.left y128.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles128AAABBA_ok tiles128AAABBB_ok tiles128AAABBC_ok tiles128AAABBD_ok
theorem tiles128AAAB_ok : tiles128AAAB.ok sector128 16384 0 16384 x128.left.left.left.right y128.left.left.left.left = true := fullJoin (by decide +kernel) tiles128AAABA_ok tiles128AAABB_ok tiles128AAABC_ok tiles128AAABD_ok
theorem tiles128AAA_ok : tiles128AAA.ok sector128 0 0 32768 x128.left.left.left y128.left.left.left = true := diagJoin (by decide +kernel) tiles128AAAA_ok tiles128AAAB_ok tiles128AAAC_ok
theorem tiles128AABB_ok : tiles128AABB.ok sector128 32768 16384 16384 x128.left.left.right.left y128.left.left.left.right = true := fullJoin (by decide +kernel) tiles128AABBA_ok tiles128AABBB_ok tiles128AABBC_ok tiles128AABBD_ok
theorem tiles128AAB_ok : tiles128AAB.ok sector128 32768 0 32768 x128.left.left.right y128.left.left.left = true := fullJoin (by decide +kernel) tiles128AABA_ok tiles128AABB_ok tiles128AABC_ok tiles128AABD_ok
theorem tiles128AA_ok : tiles128AA.ok sector128 0 0 65536 x128.left.left y128.left.left = true := diagJoin (by decide +kernel) tiles128AAA_ok tiles128AAB_ok tiles128AAC_ok
theorem tiles128ABBA_ok : tiles128ABBA.ok sector128 65536 32768 16384 x128.left.right.left.left y128.left.left.right.left = true := fullJoin (by decide +kernel) tiles128ABBAA_ok tiles128ABBAB_ok tiles128ABBAC_ok tiles128ABBAD_ok
theorem tiles128ABB_ok : tiles128ABB.ok sector128 65536 32768 32768 x128.left.right.left y128.left.left.right = true := fullJoin (by decide +kernel) tiles128ABBA_ok tiles128ABBB_ok tiles128ABBC_ok tiles128ABBD_ok
theorem tiles128AB_ok : tiles128AB.ok sector128 65536 0 65536 x128.left.right y128.left.left = true := fullJoin (by decide +kernel) tiles128ABA_ok tiles128ABB_ok tiles128ABC_ok tiles128ABD_ok
theorem tiles128A_ok : tiles128A.ok sector128 0 0 131072 x128.left y128.left = true := diagJoin (by decide +kernel) tiles128AA_ok tiles128AB_ok tiles128AC_ok
theorem tiles128_ok : tiles128.ok sector128 0 0 262144 x128 y128 = true := diagJoin (by decide +kernel) tiles128A_ok tiles128B_ok tiles128C_ok
theorem x144LLLLRRR_ok : x144.left.left.left.left.right.right.right.ok sub120Knots samples sector144.left 14336 2048 = true := axisJoin x144.left.left.left.left.right.right.right x144LLLLRRR_head x144LLLLRRRL_ok x144LLLLRRRR_ok
theorem x144LLLLRR_ok : x144.left.left.left.left.right.right.ok sub120Knots samples sector144.left 12288 4096 = true := axisJoin x144.left.left.left.left.right.right x144LLLLRR_head x144LLLLRRL_ok x144LLLLRRR_ok
theorem x144LLLLR_ok : x144.left.left.left.left.right.ok sub120Knots samples sector144.left 8192 8192 = true := axisJoin x144.left.left.left.left.right x144LLLLR_head x144LLLLRL_ok x144LLLLRR_ok
theorem x144LLLL_ok : x144.left.left.left.left.ok sub120Knots samples sector144.left 0 16384 = true := axisJoin x144.left.left.left.left x144LLLL_head x144LLLLL_ok x144LLLLR_ok
theorem x144LLLRL_ok : x144.left.left.left.right.left.ok sub120Knots samples sector144.left 16384 8192 = true := axisJoin x144.left.left.left.right.left x144LLLRL_head x144LLLRLL_ok x144LLLRLR_ok
theorem x144LLLR_ok : x144.left.left.left.right.ok sub120Knots samples sector144.left 16384 16384 = true := axisJoin x144.left.left.left.right x144LLLR_head x144LLLRL_ok x144LLLRR_ok
theorem x144LLL_ok : x144.left.left.left.ok sub120Knots samples sector144.left 0 32768 = true := axisJoin x144.left.left.left x144LLL_head x144LLLL_ok x144LLLR_ok
theorem x144LLRLR_ok : x144.left.left.right.left.right.ok sub120Knots samples sector144.left 40960 8192 = true := axisJoin x144.left.left.right.left.right x144LLRLR_head x144LLRLRL_ok x144LLRLRR_ok
theorem x144LLRL_ok : x144.left.left.right.left.ok sub120Knots samples sector144.left 32768 16384 = true := axisJoin x144.left.left.right.left x144LLRL_head x144LLRLL_ok x144LLRLR_ok
theorem x144LLRR_ok : x144.left.left.right.right.ok sub120Knots samples sector144.left 49152 16384 = true := axisJoin x144.left.left.right.right x144LLRR_head x144LLRRL_ok x144LLRRR_ok
theorem x144LLR_ok : x144.left.left.right.ok sub120Knots samples sector144.left 32768 32768 = true := axisJoin x144.left.left.right x144LLR_head x144LLRL_ok x144LLRR_ok
theorem x144LL_ok : x144.left.left.ok sub120Knots samples sector144.left 0 65536 = true := axisJoin x144.left.left x144LL_head x144LLL_ok x144LLR_ok
theorem x144LRLLL_ok : x144.left.right.left.left.left.ok sub120Knots samples sector144.left 65536 8192 = true := axisJoin x144.left.right.left.left.left x144LRLLL_head x144LRLLLL_ok x144LRLLLR_ok
theorem x144LRLL_ok : x144.left.right.left.left.ok sub120Knots samples sector144.left 65536 16384 = true := axisJoin x144.left.right.left.left x144LRLL_head x144LRLLL_ok x144LRLLR_ok
theorem x144LRL_ok : x144.left.right.left.ok sub120Knots samples sector144.left 65536 32768 = true := axisJoin x144.left.right.left x144LRL_head x144LRLL_ok x144LRLR_ok
theorem x144LR_ok : x144.left.right.ok sub120Knots samples sector144.left 65536 65536 = true := axisJoin x144.left.right x144LR_head x144LRL_ok x144LRR_ok
theorem x144L_ok : x144.left.ok sub120Knots samples sector144.left 0 131072 = true := axisJoin x144.left x144L_head x144LL_ok x144LR_ok
theorem x144_ok : x144.ok sub120Knots samples sector144.left 0 262144 = true := axisJoin x144 x144_head x144L_ok x144R_ok
theorem y144LLLLRLR_ok : y144.left.left.left.left.right.left.right.ok sub120Knots samples sector144.right 10240 2048 = true := axisJoin y144.left.left.left.left.right.left.right y144LLLLRLR_head y144LLLLRLRL_ok y144LLLLRLRR_ok
theorem y144LLLLRL_ok : y144.left.left.left.left.right.left.ok sub120Knots samples sector144.right 8192 4096 = true := axisJoin y144.left.left.left.left.right.left y144LLLLRL_head y144LLLLRLL_ok y144LLLLRLR_ok
theorem y144LLLLR_ok : y144.left.left.left.left.right.ok sub120Knots samples sector144.right 8192 8192 = true := axisJoin y144.left.left.left.left.right y144LLLLR_head y144LLLLRL_ok y144LLLLRR_ok
theorem y144LLLL_ok : y144.left.left.left.left.ok sub120Knots samples sector144.right 0 16384 = true := axisJoin y144.left.left.left.left y144LLLL_head y144LLLLL_ok y144LLLLR_ok
theorem y144LLLR_ok : y144.left.left.left.right.ok sub120Knots samples sector144.right 16384 16384 = true := axisJoin y144.left.left.left.right y144LLLR_head y144LLLRL_ok y144LLLRR_ok
theorem y144LLL_ok : y144.left.left.left.ok sub120Knots samples sector144.right 0 32768 = true := axisJoin y144.left.left.left y144LLL_head y144LLLL_ok y144LLLR_ok
theorem y144LLRL_ok : y144.left.left.right.left.ok sub120Knots samples sector144.right 32768 16384 = true := axisJoin y144.left.left.right.left y144LLRL_head y144LLRLL_ok y144LLRLR_ok
theorem y144LLRR_ok : y144.left.left.right.right.ok sub120Knots samples sector144.right 49152 16384 = true := axisJoin y144.left.left.right.right y144LLRR_head y144LLRRL_ok y144LLRRR_ok
theorem y144LLR_ok : y144.left.left.right.ok sub120Knots samples sector144.right 32768 32768 = true := axisJoin y144.left.left.right y144LLR_head y144LLRL_ok y144LLRR_ok
theorem y144LL_ok : y144.left.left.ok sub120Knots samples sector144.right 0 65536 = true := axisJoin y144.left.left y144LL_head y144LLL_ok y144LLR_ok
theorem y144L_ok : y144.left.ok sub120Knots samples sector144.right 0 131072 = true := axisJoin y144.left y144L_head y144LL_ok y144LR_ok
theorem y144_ok : y144.ok sub120Knots samples sector144.right 0 262144 = true := axisJoin y144 y144_head y144L_ok y144R_ok
theorem tiles144AAAACBD_ok : tiles144AAAACBD.ok sector144 14336 10240 2048 x144.left.left.left.left.right.right.right y144.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles144AAAACBDA_ok tiles144AAAACBDB_ok tiles144AAAACBDC_ok tiles144AAAACBDD_ok
theorem tiles144AAAACB_ok : tiles144AAAACB.ok sector144 12288 8192 4096 x144.left.left.left.left.right.right y144.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles144AAAACBA_ok tiles144AAAACBB_ok tiles144AAAACBC_ok tiles144AAAACBD_ok
theorem tiles144AAAAC_ok : tiles144AAAAC.ok sector144 8192 8192 8192 x144.left.left.left.left.right y144.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles144AAAACA_ok tiles144AAAACB_ok tiles144AAAACC_ok
theorem tiles144AAAA_ok : tiles144AAAA.ok sector144 0 0 16384 x144.left.left.left.left y144.left.left.left.left = true := diagJoin (by decide +kernel) tiles144AAAAA_ok tiles144AAAAB_ok tiles144AAAAC_ok
theorem tiles144AAAC_ok : tiles144AAAC.ok sector144 16384 16384 16384 x144.left.left.left.right y144.left.left.left.right = true := diagJoin (by decide +kernel) tiles144AAACA_ok tiles144AAACB_ok tiles144AAACC_ok
theorem tiles144AAA_ok : tiles144AAA.ok sector144 0 0 32768 x144.left.left.left y144.left.left.left = true := diagJoin (by decide +kernel) tiles144AAAA_ok tiles144AAAB_ok tiles144AAAC_ok
theorem tiles144AABB_ok : tiles144AABB.ok sector144 32768 16384 16384 x144.left.left.right.left y144.left.left.left.right = true := fullJoin (by decide +kernel) tiles144AABBA_ok tiles144AABBB_ok tiles144AABBC_ok tiles144AABBD_ok
theorem tiles144AAB_ok : tiles144AAB.ok sector144 32768 0 32768 x144.left.left.right y144.left.left.left = true := fullJoin (by decide +kernel) tiles144AABA_ok tiles144AABB_ok tiles144AABC_ok tiles144AABD_ok
theorem tiles144AACB_ok : tiles144AACB.ok sector144 49152 32768 16384 x144.left.left.right.right y144.left.left.right.left = true := fullJoin (by decide +kernel) tiles144AACBA_ok tiles144AACBB_ok tiles144AACBC_ok tiles144AACBD_ok
theorem tiles144AAC_ok : tiles144AAC.ok sector144 32768 32768 32768 x144.left.left.right y144.left.left.right = true := diagJoin (by decide +kernel) tiles144AACA_ok tiles144AACB_ok tiles144AACC_ok
theorem tiles144AA_ok : tiles144AA.ok sector144 0 0 65536 x144.left.left y144.left.left = true := diagJoin (by decide +kernel) tiles144AAA_ok tiles144AAB_ok tiles144AAC_ok
theorem tiles144ABBBA_ok : tiles144ABBBA.ok sector144 65536 49152 8192 x144.left.right.left.left.left y144.left.left.right.right.left = true := fullJoin (by decide +kernel) tiles144ABBBAA_ok tiles144ABBBAB_ok tiles144ABBBAC_ok tiles144ABBBAD_ok
theorem tiles144ABBB_ok : tiles144ABBB.ok sector144 65536 49152 16384 x144.left.right.left.left y144.left.left.right.right = true := fullJoin (by decide +kernel) tiles144ABBBA_ok tiles144ABBBB_ok tiles144ABBBC_ok tiles144ABBBD_ok
theorem tiles144ABB_ok : tiles144ABB.ok sector144 65536 32768 32768 x144.left.right.left y144.left.left.right = true := fullJoin (by decide +kernel) tiles144ABBA_ok tiles144ABBB_ok tiles144ABBC_ok tiles144ABBD_ok
theorem tiles144AB_ok : tiles144AB.ok sector144 65536 0 65536 x144.left.right y144.left.left = true := fullJoin (by decide +kernel) tiles144ABA_ok tiles144ABB_ok tiles144ABC_ok tiles144ABD_ok
theorem tiles144A_ok : tiles144A.ok sector144 0 0 131072 x144.left y144.left = true := diagJoin (by decide +kernel) tiles144AA_ok tiles144AB_ok tiles144AC_ok
theorem tiles144_ok : tiles144.ok sector144 0 0 262144 x144 y144 = true := diagJoin (by decide +kernel) tiles144A_ok tiles144B_ok tiles144C_ok
theorem x160LLLLLLL_ok : x160.left.left.left.left.left.left.left.ok sub120Knots samples sector160.left 0 2048 = true := axisJoin x160.left.left.left.left.left.left.left x160LLLLLLL_head x160LLLLLLLL_ok x160LLLLLLLR_ok
theorem x160LLLLLL_ok : x160.left.left.left.left.left.left.ok sub120Knots samples sector160.left 0 4096 = true := axisJoin x160.left.left.left.left.left.left x160LLLLLL_head x160LLLLLLL_ok x160LLLLLLR_ok
theorem x160LLLLL_ok : x160.left.left.left.left.left.ok sub120Knots samples sector160.left 0 8192 = true := axisJoin x160.left.left.left.left.left x160LLLLL_head x160LLLLLL_ok x160LLLLLR_ok
theorem x160LLLLRLR_ok : x160.left.left.left.left.right.left.right.ok sub120Knots samples sector160.left 10240 2048 = true := axisJoin x160.left.left.left.left.right.left.right x160LLLLRLR_head x160LLLLRLRL_ok x160LLLLRLRR_ok
theorem x160LLLLRL_ok : x160.left.left.left.left.right.left.ok sub120Knots samples sector160.left 8192 4096 = true := axisJoin x160.left.left.left.left.right.left x160LLLLRL_head x160LLLLRLL_ok x160LLLLRLR_ok
theorem x160LLLLRRL_ok : x160.left.left.left.left.right.right.left.ok sub120Knots samples sector160.left 12288 2048 = true := axisJoin x160.left.left.left.left.right.right.left x160LLLLRRL_head x160LLLLRRLL_ok x160LLLLRRLR_ok
theorem x160LLLLRR_ok : x160.left.left.left.left.right.right.ok sub120Knots samples sector160.left 12288 4096 = true := axisJoin x160.left.left.left.left.right.right x160LLLLRR_head x160LLLLRRL_ok x160LLLLRRR_ok
theorem x160LLLLR_ok : x160.left.left.left.left.right.ok sub120Knots samples sector160.left 8192 8192 = true := axisJoin x160.left.left.left.left.right x160LLLLR_head x160LLLLRL_ok x160LLLLRR_ok
theorem x160LLLL_ok : x160.left.left.left.left.ok sub120Knots samples sector160.left 0 16384 = true := axisJoin x160.left.left.left.left x160LLLL_head x160LLLLL_ok x160LLLLR_ok
theorem x160LLLRL_ok : x160.left.left.left.right.left.ok sub120Knots samples sector160.left 16384 8192 = true := axisJoin x160.left.left.left.right.left x160LLLRL_head x160LLLRLL_ok x160LLLRLR_ok
theorem x160LLLRR_ok : x160.left.left.left.right.right.ok sub120Knots samples sector160.left 24576 8192 = true := axisJoin x160.left.left.left.right.right x160LLLRR_head x160LLLRRL_ok x160LLLRRR_ok
theorem x160LLLR_ok : x160.left.left.left.right.ok sub120Knots samples sector160.left 16384 16384 = true := axisJoin x160.left.left.left.right x160LLLR_head x160LLLRL_ok x160LLLRR_ok
theorem x160LLL_ok : x160.left.left.left.ok sub120Knots samples sector160.left 0 32768 = true := axisJoin x160.left.left.left x160LLL_head x160LLLL_ok x160LLLR_ok
theorem x160LLRLL_ok : x160.left.left.right.left.left.ok sub120Knots samples sector160.left 32768 8192 = true := axisJoin x160.left.left.right.left.left x160LLRLL_head x160LLRLLL_ok x160LLRLLR_ok
theorem x160LLRL_ok : x160.left.left.right.left.ok sub120Knots samples sector160.left 32768 16384 = true := axisJoin x160.left.left.right.left x160LLRL_head x160LLRLL_ok x160LLRLR_ok
theorem x160LLRR_ok : x160.left.left.right.right.ok sub120Knots samples sector160.left 49152 16384 = true := axisJoin x160.left.left.right.right x160LLRR_head x160LLRRL_ok x160LLRRR_ok
theorem x160LLR_ok : x160.left.left.right.ok sub120Knots samples sector160.left 32768 32768 = true := axisJoin x160.left.left.right x160LLR_head x160LLRL_ok x160LLRR_ok
theorem x160LL_ok : x160.left.left.ok sub120Knots samples sector160.left 0 65536 = true := axisJoin x160.left.left x160LL_head x160LLL_ok x160LLR_ok
theorem x160LRLLL_ok : x160.left.right.left.left.left.ok sub120Knots samples sector160.left 65536 8192 = true := axisJoin x160.left.right.left.left.left x160LRLLL_head x160LRLLLL_ok x160LRLLLR_ok
theorem x160LRLL_ok : x160.left.right.left.left.ok sub120Knots samples sector160.left 65536 16384 = true := axisJoin x160.left.right.left.left x160LRLL_head x160LRLLL_ok x160LRLLR_ok
theorem x160LRL_ok : x160.left.right.left.ok sub120Knots samples sector160.left 65536 32768 = true := axisJoin x160.left.right.left x160LRL_head x160LRLL_ok x160LRLR_ok
theorem x160LR_ok : x160.left.right.ok sub120Knots samples sector160.left 65536 65536 = true := axisJoin x160.left.right x160LR_head x160LRL_ok x160LRR_ok
theorem x160L_ok : x160.left.ok sub120Knots samples sector160.left 0 131072 = true := axisJoin x160.left x160L_head x160LL_ok x160LR_ok
theorem x160_ok : x160.ok sub120Knots samples sector160.left 0 262144 = true := axisJoin x160 x160_head x160L_ok x160R_ok
theorem y160LLLLLLL_ok : y160.left.left.left.left.left.left.left.ok sub120Knots samples sector160.right 0 2048 = true := axisJoin y160.left.left.left.left.left.left.left y160LLLLLLL_head y160LLLLLLLL_ok y160LLLLLLLR_ok
theorem y160LLLLLL_ok : y160.left.left.left.left.left.left.ok sub120Knots samples sector160.right 0 4096 = true := axisJoin y160.left.left.left.left.left.left y160LLLLLL_head y160LLLLLLL_ok y160LLLLLLR_ok
theorem y160LLLLL_ok : y160.left.left.left.left.left.ok sub120Knots samples sector160.right 0 8192 = true := axisJoin y160.left.left.left.left.left y160LLLLL_head y160LLLLLL_ok y160LLLLLR_ok
theorem y160LLLLRLR_ok : y160.left.left.left.left.right.left.right.ok sub120Knots samples sector160.right 10240 2048 = true := axisJoin y160.left.left.left.left.right.left.right y160LLLLRLR_head y160LLLLRLRL_ok y160LLLLRLRR_ok
theorem y160LLLLRL_ok : y160.left.left.left.left.right.left.ok sub120Knots samples sector160.right 8192 4096 = true := axisJoin y160.left.left.left.left.right.left y160LLLLRL_head y160LLLLRLL_ok y160LLLLRLR_ok
theorem y160LLLLRR_ok : y160.left.left.left.left.right.right.ok sub120Knots samples sector160.right 12288 4096 = true := axisJoin y160.left.left.left.left.right.right y160LLLLRR_head y160LLLLRRL_ok y160LLLLRRR_ok
theorem y160LLLLR_ok : y160.left.left.left.left.right.ok sub120Knots samples sector160.right 8192 8192 = true := axisJoin y160.left.left.left.left.right y160LLLLR_head y160LLLLRL_ok y160LLLLRR_ok
theorem y160LLLL_ok : y160.left.left.left.left.ok sub120Knots samples sector160.right 0 16384 = true := axisJoin y160.left.left.left.left y160LLLL_head y160LLLLL_ok y160LLLLR_ok
theorem y160LLLRL_ok : y160.left.left.left.right.left.ok sub120Knots samples sector160.right 16384 8192 = true := axisJoin y160.left.left.left.right.left y160LLLRL_head y160LLLRLL_ok y160LLLRLR_ok
theorem y160LLLRR_ok : y160.left.left.left.right.right.ok sub120Knots samples sector160.right 24576 8192 = true := axisJoin y160.left.left.left.right.right y160LLLRR_head y160LLLRRL_ok y160LLLRRR_ok
theorem y160LLLR_ok : y160.left.left.left.right.ok sub120Knots samples sector160.right 16384 16384 = true := axisJoin y160.left.left.left.right y160LLLR_head y160LLLRL_ok y160LLLRR_ok
theorem y160LLL_ok : y160.left.left.left.ok sub120Knots samples sector160.right 0 32768 = true := axisJoin y160.left.left.left y160LLL_head y160LLLL_ok y160LLLR_ok
theorem y160LLRL_ok : y160.left.left.right.left.ok sub120Knots samples sector160.right 32768 16384 = true := axisJoin y160.left.left.right.left y160LLRL_head y160LLRLL_ok y160LLRLR_ok
theorem y160LLRR_ok : y160.left.left.right.right.ok sub120Knots samples sector160.right 49152 16384 = true := axisJoin y160.left.left.right.right y160LLRR_head y160LLRRL_ok y160LLRRR_ok
theorem y160LLR_ok : y160.left.left.right.ok sub120Knots samples sector160.right 32768 32768 = true := axisJoin y160.left.left.right y160LLR_head y160LLRL_ok y160LLRR_ok
theorem y160LL_ok : y160.left.left.ok sub120Knots samples sector160.right 0 65536 = true := axisJoin y160.left.left y160LL_head y160LLL_ok y160LLR_ok
theorem y160L_ok : y160.left.ok sub120Knots samples sector160.right 0 131072 = true := axisJoin y160.left y160L_head y160LL_ok y160LR_ok
theorem y160_ok : y160.ok sub120Knots samples sector160.right 0 262144 = true := axisJoin y160 y160_head y160L_ok y160R_ok
theorem tiles160AAAAC_ok : tiles160AAAAC.ok sector160 8192 8192 8192 x160.left.left.left.left.right y160.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles160AAAACA_ok tiles160AAAACB_ok tiles160AAAACC_ok
theorem tiles160AAAA_ok : tiles160AAAA.ok sector160 0 0 16384 x160.left.left.left.left y160.left.left.left.left = true := diagJoin (by decide +kernel) tiles160AAAAA_ok tiles160AAAAB_ok tiles160AAAAC_ok
theorem tiles160AAACA_ok : tiles160AAACA.ok sector160 16384 16384 8192 x160.left.left.left.right.left y160.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles160AAACAA_ok tiles160AAACAB_ok tiles160AAACAC_ok
theorem tiles160AAAC_ok : tiles160AAAC.ok sector160 16384 16384 16384 x160.left.left.left.right y160.left.left.left.right = true := diagJoin (by decide +kernel) tiles160AAACA_ok tiles160AAACB_ok tiles160AAACC_ok
theorem tiles160AAA_ok : tiles160AAA.ok sector160 0 0 32768 x160.left.left.left y160.left.left.left = true := diagJoin (by decide +kernel) tiles160AAAA_ok tiles160AAAB_ok tiles160AAAC_ok
theorem tiles160AACA_ok : tiles160AACA.ok sector160 32768 32768 16384 x160.left.left.right.left y160.left.left.right.left = true := diagJoin (by decide +kernel) tiles160AACAA_ok tiles160AACAB_ok tiles160AACAC_ok
theorem tiles160AACC_ok : tiles160AACC.ok sector160 49152 49152 16384 x160.left.left.right.right y160.left.left.right.right = true := diagJoin (by decide +kernel) tiles160AACCA_ok tiles160AACCB_ok tiles160AACCC_ok
theorem tiles160AAC_ok : tiles160AAC.ok sector160 32768 32768 32768 x160.left.left.right y160.left.left.right = true := diagJoin (by decide +kernel) tiles160AACA_ok tiles160AACB_ok tiles160AACC_ok
theorem tiles160AA_ok : tiles160AA.ok sector160 0 0 65536 x160.left.left y160.left.left = true := diagJoin (by decide +kernel) tiles160AAA_ok tiles160AAB_ok tiles160AAC_ok
theorem tiles160A_ok : tiles160A.ok sector160 0 0 131072 x160.left y160.left = true := diagJoin (by decide +kernel) tiles160AA_ok tiles160AB_ok tiles160AC_ok
theorem tiles160_ok : tiles160.ok sector160 0 0 262144 x160 y160 = true := diagJoin (by decide +kernel) tiles160A_ok tiles160B_ok tiles160C_ok
end PerdewSunFx.Sub120
