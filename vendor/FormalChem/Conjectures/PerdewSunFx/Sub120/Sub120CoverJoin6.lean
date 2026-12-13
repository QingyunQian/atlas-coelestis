import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk6
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk16
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk32
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk48
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk60
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk73
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk83
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk93
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk109
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk125
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk134
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk148

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x6_ok : x6.ok sub120Knots samples sector6.left 0 262144 = true := axisJoin x6 x6_head x6L_ok x6R_ok
theorem x22L_ok : x22.left.ok sub120Knots samples sector22.left 0 131072 = true := axisJoin x22.left x22L_head x22LL_ok x22LR_ok
theorem x22_ok : x22.ok sub120Knots samples sector22.left 0 262144 = true := axisJoin x22 x22_head x22L_ok x22R_ok
theorem tiles22_ok : tiles22.ok sector22 0 0 262144 x22 y22 = true := diagJoin (by decide +kernel) tiles22A_ok tiles22B_ok tiles22C_ok
theorem x38LRL_ok : x38.left.right.left.ok sub120Knots samples sector38.left 65536 32768 = true := axisJoin x38.left.right.left x38LRL_head x38LRLL_ok x38LRLR_ok
theorem x38LR_ok : x38.left.right.ok sub120Knots samples sector38.left 65536 65536 = true := axisJoin x38.left.right x38LR_head x38LRL_ok x38LRR_ok
theorem x38L_ok : x38.left.ok sub120Knots samples sector38.left 0 131072 = true := axisJoin x38.left x38L_head x38LL_ok x38LR_ok
theorem x38_ok : x38.ok sub120Knots samples sector38.left 0 262144 = true := axisJoin x38 x38_head x38L_ok x38R_ok
theorem tiles38AB_ok : tiles38AB.ok sector38 65536 0 65536 x38.left.right y38.left.left = true := fullJoin (by decide +kernel) tiles38ABA_ok tiles38ABB_ok tiles38ABC_ok tiles38ABD_ok
theorem tiles38A_ok : tiles38A.ok sector38 0 0 131072 x38.left y38.left = true := diagJoin (by decide +kernel) tiles38AA_ok tiles38AB_ok tiles38AC_ok
theorem tiles38_ok : tiles38.ok sector38 0 0 262144 x38 y38 = true := diagJoin (by decide +kernel) tiles38A_ok tiles38B_ok tiles38C_ok
theorem x54LLR_ok : x54.left.left.right.ok sub120Knots samples sector54.left 32768 32768 = true := axisJoin x54.left.left.right x54LLR_head x54LLRL_ok x54LLRR_ok
theorem x54LL_ok : x54.left.left.ok sub120Knots samples sector54.left 0 65536 = true := axisJoin x54.left.left x54LL_head x54LLL_ok x54LLR_ok
theorem x54LRL_ok : x54.left.right.left.ok sub120Knots samples sector54.left 65536 32768 = true := axisJoin x54.left.right.left x54LRL_head x54LRLL_ok x54LRLR_ok
theorem x54LRR_ok : x54.left.right.right.ok sub120Knots samples sector54.left 98304 32768 = true := axisJoin x54.left.right.right x54LRR_head x54LRRL_ok x54LRRR_ok
theorem x54LR_ok : x54.left.right.ok sub120Knots samples sector54.left 65536 65536 = true := axisJoin x54.left.right x54LR_head x54LRL_ok x54LRR_ok
theorem x54L_ok : x54.left.ok sub120Knots samples sector54.left 0 131072 = true := axisJoin x54.left x54L_head x54LL_ok x54LR_ok
theorem x54_ok : x54.ok sub120Knots samples sector54.left 0 262144 = true := axisJoin x54 x54_head x54L_ok x54R_ok
theorem y54LLL_ok : y54.left.left.left.ok sub120Knots samples sector54.right 0 32768 = true := axisJoin y54.left.left.left y54LLL_head y54LLLL_ok y54LLLR_ok
theorem y54LL_ok : y54.left.left.ok sub120Knots samples sector54.right 0 65536 = true := axisJoin y54.left.left y54LL_head y54LLL_ok y54LLR_ok
theorem y54L_ok : y54.left.ok sub120Knots samples sector54.right 0 131072 = true := axisJoin y54.left y54L_head y54LL_ok y54LR_ok
theorem y54_ok : y54.ok sub120Knots samples sector54.right 0 262144 = true := axisJoin y54 y54_head y54L_ok y54R_ok
theorem tiles54AB_ok : tiles54AB.ok sector54 65536 0 65536 x54.left.right y54.left.left = true := fullJoin (by decide +kernel) tiles54ABA_ok tiles54ABB_ok tiles54ABC_ok tiles54ABD_ok
theorem tiles54A_ok : tiles54A.ok sector54 0 0 131072 x54.left y54.left = true := diagJoin (by decide +kernel) tiles54AA_ok tiles54AB_ok tiles54AC_ok
theorem tiles54_ok : tiles54.ok sector54 0 0 262144 x54 y54 = true := diagJoin (by decide +kernel) tiles54A_ok tiles54B_ok tiles54C_ok
theorem x70LLRL_ok : x70.left.left.right.left.ok sub120Knots samples sector70.left 32768 16384 = true := axisJoin x70.left.left.right.left x70LLRL_head x70LLRLL_ok x70LLRLR_ok
theorem x70LLR_ok : x70.left.left.right.ok sub120Knots samples sector70.left 32768 32768 = true := axisJoin x70.left.left.right x70LLR_head x70LLRL_ok x70LLRR_ok
theorem x70LL_ok : x70.left.left.ok sub120Knots samples sector70.left 0 65536 = true := axisJoin x70.left.left x70LL_head x70LLL_ok x70LLR_ok
theorem x70LRL_ok : x70.left.right.left.ok sub120Knots samples sector70.left 65536 32768 = true := axisJoin x70.left.right.left x70LRL_head x70LRLL_ok x70LRLR_ok
theorem x70LRR_ok : x70.left.right.right.ok sub120Knots samples sector70.left 98304 32768 = true := axisJoin x70.left.right.right x70LRR_head x70LRRL_ok x70LRRR_ok
theorem x70LR_ok : x70.left.right.ok sub120Knots samples sector70.left 65536 65536 = true := axisJoin x70.left.right x70LR_head x70LRL_ok x70LRR_ok
theorem x70L_ok : x70.left.ok sub120Knots samples sector70.left 0 131072 = true := axisJoin x70.left x70L_head x70LL_ok x70LR_ok
theorem x70_ok : x70.ok sub120Knots samples sector70.left 0 262144 = true := axisJoin x70 x70_head x70L_ok x70R_ok
theorem y70LLL_ok : y70.left.left.left.ok sub120Knots samples sector70.right 0 32768 = true := axisJoin y70.left.left.left y70LLL_head y70LLLL_ok y70LLLR_ok
theorem y70LL_ok : y70.left.left.ok sub120Knots samples sector70.right 0 65536 = true := axisJoin y70.left.left y70LL_head y70LLL_ok y70LLR_ok
theorem y70L_ok : y70.left.ok sub120Knots samples sector70.right 0 131072 = true := axisJoin y70.left y70L_head y70LL_ok y70LR_ok
theorem y70_ok : y70.ok sub120Knots samples sector70.right 0 262144 = true := axisJoin y70 y70_head y70L_ok y70R_ok
theorem tiles70AAB_ok : tiles70AAB.ok sector70 32768 0 32768 x70.left.left.right y70.left.left.left = true := fullJoin (by decide +kernel) tiles70AABA_ok tiles70AABB_ok tiles70AABC_ok tiles70AABD_ok
theorem tiles70AA_ok : tiles70AA.ok sector70 0 0 65536 x70.left.left y70.left.left = true := diagJoin (by decide +kernel) tiles70AAA_ok tiles70AAB_ok tiles70AAC_ok
theorem tiles70ABC_ok : tiles70ABC.ok sector70 98304 0 32768 x70.left.right.right y70.left.left.left = true := fullJoin (by decide +kernel) tiles70ABCA_ok tiles70ABCB_ok tiles70ABCC_ok tiles70ABCD_ok
theorem tiles70AB_ok : tiles70AB.ok sector70 65536 0 65536 x70.left.right y70.left.left = true := fullJoin (by decide +kernel) tiles70ABA_ok tiles70ABB_ok tiles70ABC_ok tiles70ABD_ok
theorem tiles70A_ok : tiles70A.ok sector70 0 0 131072 x70.left y70.left = true := diagJoin (by decide +kernel) tiles70AA_ok tiles70AB_ok tiles70AC_ok
theorem tiles70_ok : tiles70.ok sector70 0 0 262144 x70 y70 = true := diagJoin (by decide +kernel) tiles70A_ok tiles70B_ok tiles70C_ok
theorem x86LLL_ok : x86.left.left.left.ok sub120Knots samples sector86.left 0 32768 = true := axisJoin x86.left.left.left x86LLL_head x86LLLL_ok x86LLLR_ok
theorem x86LLRL_ok : x86.left.left.right.left.ok sub120Knots samples sector86.left 32768 16384 = true := axisJoin x86.left.left.right.left x86LLRL_head x86LLRLL_ok x86LLRLR_ok
theorem x86LLR_ok : x86.left.left.right.ok sub120Knots samples sector86.left 32768 32768 = true := axisJoin x86.left.left.right x86LLR_head x86LLRL_ok x86LLRR_ok
theorem x86LL_ok : x86.left.left.ok sub120Knots samples sector86.left 0 65536 = true := axisJoin x86.left.left x86LL_head x86LLL_ok x86LLR_ok
theorem x86LRLR_ok : x86.left.right.left.right.ok sub120Knots samples sector86.left 81920 16384 = true := axisJoin x86.left.right.left.right x86LRLR_head x86LRLRL_ok x86LRLRR_ok
theorem x86LRL_ok : x86.left.right.left.ok sub120Knots samples sector86.left 65536 32768 = true := axisJoin x86.left.right.left x86LRL_head x86LRLL_ok x86LRLR_ok
theorem x86LRRL_ok : x86.left.right.right.left.ok sub120Knots samples sector86.left 98304 16384 = true := axisJoin x86.left.right.right.left x86LRRL_head x86LRRLL_ok x86LRRLR_ok
theorem x86LRR_ok : x86.left.right.right.ok sub120Knots samples sector86.left 98304 32768 = true := axisJoin x86.left.right.right x86LRR_head x86LRRL_ok x86LRRR_ok
theorem x86LR_ok : x86.left.right.ok sub120Knots samples sector86.left 65536 65536 = true := axisJoin x86.left.right x86LR_head x86LRL_ok x86LRR_ok
theorem x86L_ok : x86.left.ok sub120Knots samples sector86.left 0 131072 = true := axisJoin x86.left x86L_head x86LL_ok x86LR_ok
theorem x86_ok : x86.ok sub120Knots samples sector86.left 0 262144 = true := axisJoin x86 x86_head x86L_ok x86R_ok
theorem y86LLLL_ok : y86.left.left.left.left.ok sub120Knots samples sector86.right 0 16384 = true := axisJoin y86.left.left.left.left y86LLLL_head y86LLLLL_ok y86LLLLR_ok
theorem y86LLL_ok : y86.left.left.left.ok sub120Knots samples sector86.right 0 32768 = true := axisJoin y86.left.left.left y86LLL_head y86LLLL_ok y86LLLR_ok
theorem y86LL_ok : y86.left.left.ok sub120Knots samples sector86.right 0 65536 = true := axisJoin y86.left.left y86LL_head y86LLL_ok y86LLR_ok
theorem y86L_ok : y86.left.ok sub120Knots samples sector86.right 0 131072 = true := axisJoin y86.left y86L_head y86LL_ok y86LR_ok
theorem y86_ok : y86.ok sub120Knots samples sector86.right 0 262144 = true := axisJoin y86 y86_head y86L_ok y86R_ok
theorem tiles86AAB_ok : tiles86AAB.ok sector86 32768 0 32768 x86.left.left.right y86.left.left.left = true := fullJoin (by decide +kernel) tiles86AABA_ok tiles86AABB_ok tiles86AABC_ok tiles86AABD_ok
theorem tiles86AA_ok : tiles86AA.ok sector86 0 0 65536 x86.left.left y86.left.left = true := diagJoin (by decide +kernel) tiles86AAA_ok tiles86AAB_ok tiles86AAC_ok
theorem tiles86ABA_ok : tiles86ABA.ok sector86 65536 0 32768 x86.left.right.left y86.left.left.left = true := fullJoin (by decide +kernel) tiles86ABAA_ok tiles86ABAB_ok tiles86ABAC_ok tiles86ABAD_ok
theorem tiles86ABD_ok : tiles86ABD.ok sector86 98304 32768 32768 x86.left.right.right y86.left.left.right = true := fullJoin (by decide +kernel) tiles86ABDA_ok tiles86ABDB_ok tiles86ABDC_ok tiles86ABDD_ok
theorem tiles86AB_ok : tiles86AB.ok sector86 65536 0 65536 x86.left.right y86.left.left = true := fullJoin (by decide +kernel) tiles86ABA_ok tiles86ABB_ok tiles86ABC_ok tiles86ABD_ok
theorem tiles86A_ok : tiles86A.ok sector86 0 0 131072 x86.left y86.left = true := diagJoin (by decide +kernel) tiles86AA_ok tiles86AB_ok tiles86AC_ok
theorem tiles86_ok : tiles86.ok sector86 0 0 262144 x86 y86 = true := diagJoin (by decide +kernel) tiles86A_ok tiles86B_ok tiles86C_ok
theorem x102LLLRLR_ok : x102.left.left.left.right.left.right.ok sub120Knots samples sector102.left 20480 4096 = true := axisJoin x102.left.left.left.right.left.right x102LLLRLR_head x102LLLRLRL_ok x102LLLRLRR_ok
theorem x102LLLRL_ok : x102.left.left.left.right.left.ok sub120Knots samples sector102.left 16384 8192 = true := axisJoin x102.left.left.left.right.left x102LLLRL_head x102LLLRLL_ok x102LLLRLR_ok
theorem x102LLLRRL_ok : x102.left.left.left.right.right.left.ok sub120Knots samples sector102.left 24576 4096 = true := axisJoin x102.left.left.left.right.right.left x102LLLRRL_head x102LLLRRLL_ok x102LLLRRLR_ok
theorem x102LLLRR_ok : x102.left.left.left.right.right.ok sub120Knots samples sector102.left 24576 8192 = true := axisJoin x102.left.left.left.right.right x102LLLRR_head x102LLLRRL_ok x102LLLRRR_ok
theorem x102LLLR_ok : x102.left.left.left.right.ok sub120Knots samples sector102.left 16384 16384 = true := axisJoin x102.left.left.left.right x102LLLR_head x102LLLRL_ok x102LLLRR_ok
theorem x102LLL_ok : x102.left.left.left.ok sub120Knots samples sector102.left 0 32768 = true := axisJoin x102.left.left.left x102LLL_head x102LLLL_ok x102LLLR_ok
theorem x102LLRL_ok : x102.left.left.right.left.ok sub120Knots samples sector102.left 32768 16384 = true := axisJoin x102.left.left.right.left x102LLRL_head x102LLRLL_ok x102LLRLR_ok
theorem x102LLRR_ok : x102.left.left.right.right.ok sub120Knots samples sector102.left 49152 16384 = true := axisJoin x102.left.left.right.right x102LLRR_head x102LLRRL_ok x102LLRRR_ok
theorem x102LLR_ok : x102.left.left.right.ok sub120Knots samples sector102.left 32768 32768 = true := axisJoin x102.left.left.right x102LLR_head x102LLRL_ok x102LLRR_ok
theorem x102LL_ok : x102.left.left.ok sub120Knots samples sector102.left 0 65536 = true := axisJoin x102.left.left x102LL_head x102LLL_ok x102LLR_ok
theorem x102LRLL_ok : x102.left.right.left.left.ok sub120Knots samples sector102.left 65536 16384 = true := axisJoin x102.left.right.left.left x102LRLL_head x102LRLLL_ok x102LRLLR_ok
theorem x102LRLR_ok : x102.left.right.left.right.ok sub120Knots samples sector102.left 81920 16384 = true := axisJoin x102.left.right.left.right x102LRLR_head x102LRLRL_ok x102LRLRR_ok
theorem x102LRL_ok : x102.left.right.left.ok sub120Knots samples sector102.left 65536 32768 = true := axisJoin x102.left.right.left x102LRL_head x102LRLL_ok x102LRLR_ok
theorem x102LRR_ok : x102.left.right.right.ok sub120Knots samples sector102.left 98304 32768 = true := axisJoin x102.left.right.right x102LRR_head x102LRRL_ok x102LRRR_ok
theorem x102LR_ok : x102.left.right.ok sub120Knots samples sector102.left 65536 65536 = true := axisJoin x102.left.right x102LR_head x102LRL_ok x102LRR_ok
theorem x102L_ok : x102.left.ok sub120Knots samples sector102.left 0 131072 = true := axisJoin x102.left x102L_head x102LL_ok x102LR_ok
theorem x102_ok : x102.ok sub120Knots samples sector102.left 0 262144 = true := axisJoin x102 x102_head x102L_ok x102R_ok
theorem y102LLLLRL_ok : y102.left.left.left.left.right.left.ok sub120Knots samples sector102.right 8192 4096 = true := axisJoin y102.left.left.left.left.right.left y102LLLLRL_head y102LLLLRLL_ok y102LLLLRLR_ok
theorem y102LLLLR_ok : y102.left.left.left.left.right.ok sub120Knots samples sector102.right 8192 8192 = true := axisJoin y102.left.left.left.left.right y102LLLLR_head y102LLLLRL_ok y102LLLLRR_ok
theorem y102LLLL_ok : y102.left.left.left.left.ok sub120Knots samples sector102.right 0 16384 = true := axisJoin y102.left.left.left.left y102LLLL_head y102LLLLL_ok y102LLLLR_ok
theorem y102LLLR_ok : y102.left.left.left.right.ok sub120Knots samples sector102.right 16384 16384 = true := axisJoin y102.left.left.left.right y102LLLR_head y102LLLRL_ok y102LLLRR_ok
theorem y102LLL_ok : y102.left.left.left.ok sub120Knots samples sector102.right 0 32768 = true := axisJoin y102.left.left.left y102LLL_head y102LLLL_ok y102LLLR_ok
theorem y102LLRL_ok : y102.left.left.right.left.ok sub120Knots samples sector102.right 32768 16384 = true := axisJoin y102.left.left.right.left y102LLRL_head y102LLRLL_ok y102LLRLR_ok
theorem y102LLR_ok : y102.left.left.right.ok sub120Knots samples sector102.right 32768 32768 = true := axisJoin y102.left.left.right y102LLR_head y102LLRL_ok y102LLRR_ok
theorem y102LL_ok : y102.left.left.ok sub120Knots samples sector102.right 0 65536 = true := axisJoin y102.left.left y102LL_head y102LLL_ok y102LLR_ok
theorem y102L_ok : y102.left.ok sub120Knots samples sector102.right 0 131072 = true := axisJoin y102.left y102L_head y102LL_ok y102LR_ok
theorem y102_ok : y102.ok sub120Knots samples sector102.right 0 262144 = true := axisJoin y102 y102_head y102L_ok y102R_ok
theorem tiles102AAAB_ok : tiles102AAAB.ok sector102 16384 0 16384 x102.left.left.left.right y102.left.left.left.left = true := fullJoin (by decide +kernel) tiles102AAABA_ok tiles102AAABB_ok tiles102AAABC_ok tiles102AAABD_ok
theorem tiles102AAA_ok : tiles102AAA.ok sector102 0 0 32768 x102.left.left.left y102.left.left.left = true := diagJoin (by decide +kernel) tiles102AAAA_ok tiles102AAAB_ok tiles102AAAC_ok
theorem tiles102AABD_ok : tiles102AABD.ok sector102 49152 16384 16384 x102.left.left.right.right y102.left.left.left.right = true := fullJoin (by decide +kernel) tiles102AABDA_ok tiles102AABDB_ok tiles102AABDC_ok tiles102AABDD_ok
theorem tiles102AAB_ok : tiles102AAB.ok sector102 32768 0 32768 x102.left.left.right y102.left.left.left = true := fullJoin (by decide +kernel) tiles102AABA_ok tiles102AABB_ok tiles102AABC_ok tiles102AABD_ok
theorem tiles102AA_ok : tiles102AA.ok sector102 0 0 65536 x102.left.left y102.left.left = true := diagJoin (by decide +kernel) tiles102AAA_ok tiles102AAB_ok tiles102AAC_ok
theorem tiles102ABAB_ok : tiles102ABAB.ok sector102 65536 16384 16384 x102.left.right.left.left y102.left.left.left.right = true := fullJoin (by decide +kernel) tiles102ABABA_ok tiles102ABABB_ok tiles102ABABC_ok tiles102ABABD_ok
theorem tiles102ABA_ok : tiles102ABA.ok sector102 65536 0 32768 x102.left.right.left y102.left.left.left = true := fullJoin (by decide +kernel) tiles102ABAA_ok tiles102ABAB_ok tiles102ABAC_ok tiles102ABAD_ok
theorem tiles102ABBC_ok : tiles102ABBC.ok sector102 81920 32768 16384 x102.left.right.left.right y102.left.left.right.left = true := fullJoin (by decide +kernel) tiles102ABBCA_ok tiles102ABBCB_ok tiles102ABBCC_ok tiles102ABBCD_ok
theorem tiles102ABB_ok : tiles102ABB.ok sector102 65536 32768 32768 x102.left.right.left y102.left.left.right = true := fullJoin (by decide +kernel) tiles102ABBA_ok tiles102ABBB_ok tiles102ABBC_ok tiles102ABBD_ok
theorem tiles102ABDA_ok : tiles102ABDA.ok sector102 98304 32768 16384 x102.left.right.right.left y102.left.left.right.left = true := fullJoin (by decide +kernel) tiles102ABDAA_ok tiles102ABDAB_ok tiles102ABDAC_ok tiles102ABDAD_ok
theorem tiles102ABD_ok : tiles102ABD.ok sector102 98304 32768 32768 x102.left.right.right y102.left.left.right = true := fullJoin (by decide +kernel) tiles102ABDA_ok tiles102ABDB_ok tiles102ABDC_ok tiles102ABDD_ok
theorem tiles102AB_ok : tiles102AB.ok sector102 65536 0 65536 x102.left.right y102.left.left = true := fullJoin (by decide +kernel) tiles102ABA_ok tiles102ABB_ok tiles102ABC_ok tiles102ABD_ok
theorem tiles102A_ok : tiles102A.ok sector102 0 0 131072 x102.left y102.left = true := diagJoin (by decide +kernel) tiles102AA_ok tiles102AB_ok tiles102AC_ok
theorem tiles102_ok : tiles102.ok sector102 0 0 262144 x102 y102 = true := diagJoin (by decide +kernel) tiles102A_ok tiles102B_ok tiles102C_ok
theorem x118LLLRLL_ok : x118.left.left.left.right.left.left.ok sub120Knots samples sector118.left 16384 4096 = true := axisJoin x118.left.left.left.right.left.left x118LLLRLL_head x118LLLRLLL_ok x118LLLRLLR_ok
theorem x118LLLRL_ok : x118.left.left.left.right.left.ok sub120Knots samples sector118.left 16384 8192 = true := axisJoin x118.left.left.left.right.left x118LLLRL_head x118LLLRLL_ok x118LLLRLR_ok
theorem x118LLLR_ok : x118.left.left.left.right.ok sub120Knots samples sector118.left 16384 16384 = true := axisJoin x118.left.left.left.right x118LLLR_head x118LLLRL_ok x118LLLRR_ok
theorem x118LLL_ok : x118.left.left.left.ok sub120Knots samples sector118.left 0 32768 = true := axisJoin x118.left.left.left x118LLL_head x118LLLL_ok x118LLLR_ok
theorem x118LLRL_ok : x118.left.left.right.left.ok sub120Knots samples sector118.left 32768 16384 = true := axisJoin x118.left.left.right.left x118LLRL_head x118LLRLL_ok x118LLRLR_ok
theorem x118LLRR_ok : x118.left.left.right.right.ok sub120Knots samples sector118.left 49152 16384 = true := axisJoin x118.left.left.right.right x118LLRR_head x118LLRRL_ok x118LLRRR_ok
theorem x118LLR_ok : x118.left.left.right.ok sub120Knots samples sector118.left 32768 32768 = true := axisJoin x118.left.left.right x118LLR_head x118LLRL_ok x118LLRR_ok
theorem x118LL_ok : x118.left.left.ok sub120Knots samples sector118.left 0 65536 = true := axisJoin x118.left.left x118LL_head x118LLL_ok x118LLR_ok
theorem x118LRLL_ok : x118.left.right.left.left.ok sub120Knots samples sector118.left 65536 16384 = true := axisJoin x118.left.right.left.left x118LRLL_head x118LRLLL_ok x118LRLLR_ok
theorem x118LRLR_ok : x118.left.right.left.right.ok sub120Knots samples sector118.left 81920 16384 = true := axisJoin x118.left.right.left.right x118LRLR_head x118LRLRL_ok x118LRLRR_ok
theorem x118LRL_ok : x118.left.right.left.ok sub120Knots samples sector118.left 65536 32768 = true := axisJoin x118.left.right.left x118LRL_head x118LRLL_ok x118LRLR_ok
theorem x118LR_ok : x118.left.right.ok sub120Knots samples sector118.left 65536 65536 = true := axisJoin x118.left.right x118LR_head x118LRL_ok x118LRR_ok
theorem x118L_ok : x118.left.ok sub120Knots samples sector118.left 0 131072 = true := axisJoin x118.left x118L_head x118LL_ok x118LR_ok
theorem x118_ok : x118.ok sub120Knots samples sector118.left 0 262144 = true := axisJoin x118 x118_head x118L_ok x118R_ok
theorem y118LLLLRL_ok : y118.left.left.left.left.right.left.ok sub120Knots samples sector118.right 8192 4096 = true := axisJoin y118.left.left.left.left.right.left y118LLLLRL_head y118LLLLRLL_ok y118LLLLRLR_ok
theorem y118LLLLR_ok : y118.left.left.left.left.right.ok sub120Knots samples sector118.right 8192 8192 = true := axisJoin y118.left.left.left.left.right y118LLLLR_head y118LLLLRL_ok y118LLLLRR_ok
theorem y118LLLL_ok : y118.left.left.left.left.ok sub120Knots samples sector118.right 0 16384 = true := axisJoin y118.left.left.left.left y118LLLL_head y118LLLLL_ok y118LLLLR_ok
theorem y118LLLR_ok : y118.left.left.left.right.ok sub120Knots samples sector118.right 16384 16384 = true := axisJoin y118.left.left.left.right y118LLLR_head y118LLLRL_ok y118LLLRR_ok
theorem y118LLL_ok : y118.left.left.left.ok sub120Knots samples sector118.right 0 32768 = true := axisJoin y118.left.left.left y118LLL_head y118LLLL_ok y118LLLR_ok
theorem y118LLRL_ok : y118.left.left.right.left.ok sub120Knots samples sector118.right 32768 16384 = true := axisJoin y118.left.left.right.left y118LLRL_head y118LLRLL_ok y118LLRLR_ok
theorem y118LLR_ok : y118.left.left.right.ok sub120Knots samples sector118.right 32768 32768 = true := axisJoin y118.left.left.right y118LLR_head y118LLRL_ok y118LLRR_ok
theorem y118LL_ok : y118.left.left.ok sub120Knots samples sector118.right 0 65536 = true := axisJoin y118.left.left y118LL_head y118LLL_ok y118LLR_ok
theorem y118L_ok : y118.left.ok sub120Knots samples sector118.right 0 131072 = true := axisJoin y118.left y118L_head y118LL_ok y118LR_ok
theorem y118_ok : y118.ok sub120Knots samples sector118.right 0 262144 = true := axisJoin y118 y118_head y118L_ok y118R_ok
theorem tiles118AAABB_ok : tiles118AAABB.ok sector118 16384 8192 8192 x118.left.left.left.right.left y118.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles118AAABBA_ok tiles118AAABBB_ok tiles118AAABBC_ok tiles118AAABBD_ok
theorem tiles118AAAB_ok : tiles118AAAB.ok sector118 16384 0 16384 x118.left.left.left.right y118.left.left.left.left = true := fullJoin (by decide +kernel) tiles118AAABA_ok tiles118AAABB_ok tiles118AAABC_ok tiles118AAABD_ok
theorem tiles118AAA_ok : tiles118AAA.ok sector118 0 0 32768 x118.left.left.left y118.left.left.left = true := diagJoin (by decide +kernel) tiles118AAAA_ok tiles118AAAB_ok tiles118AAAC_ok
theorem tiles118AABB_ok : tiles118AABB.ok sector118 32768 16384 16384 x118.left.left.right.left y118.left.left.left.right = true := fullJoin (by decide +kernel) tiles118AABBA_ok tiles118AABBB_ok tiles118AABBC_ok tiles118AABBD_ok
theorem tiles118AAB_ok : tiles118AAB.ok sector118 32768 0 32768 x118.left.left.right y118.left.left.left = true := fullJoin (by decide +kernel) tiles118AABA_ok tiles118AABB_ok tiles118AABC_ok tiles118AABD_ok
theorem tiles118AA_ok : tiles118AA.ok sector118 0 0 65536 x118.left.left y118.left.left = true := diagJoin (by decide +kernel) tiles118AAA_ok tiles118AAB_ok tiles118AAC_ok
theorem tiles118ABBA_ok : tiles118ABBA.ok sector118 65536 32768 16384 x118.left.right.left.left y118.left.left.right.left = true := fullJoin (by decide +kernel) tiles118ABBAA_ok tiles118ABBAB_ok tiles118ABBAC_ok tiles118ABBAD_ok
theorem tiles118ABBC_ok : tiles118ABBC.ok sector118 81920 32768 16384 x118.left.right.left.right y118.left.left.right.left = true := fullJoin (by decide +kernel) tiles118ABBCA_ok tiles118ABBCB_ok tiles118ABBCC_ok tiles118ABBCD_ok
theorem tiles118ABB_ok : tiles118ABB.ok sector118 65536 32768 32768 x118.left.right.left y118.left.left.right = true := fullJoin (by decide +kernel) tiles118ABBA_ok tiles118ABBB_ok tiles118ABBC_ok tiles118ABBD_ok
theorem tiles118AB_ok : tiles118AB.ok sector118 65536 0 65536 x118.left.right y118.left.left = true := fullJoin (by decide +kernel) tiles118ABA_ok tiles118ABB_ok tiles118ABC_ok tiles118ABD_ok
theorem tiles118A_ok : tiles118A.ok sector118 0 0 131072 x118.left y118.left = true := diagJoin (by decide +kernel) tiles118AA_ok tiles118AB_ok tiles118AC_ok
theorem tiles118_ok : tiles118.ok sector118 0 0 262144 x118 y118 = true := diagJoin (by decide +kernel) tiles118A_ok tiles118B_ok tiles118C_ok
theorem x134LLLLRRR_ok : x134.left.left.left.left.right.right.right.ok sub120Knots samples sector134.left 14336 2048 = true := axisJoin x134.left.left.left.left.right.right.right x134LLLLRRR_head x134LLLLRRRL_ok x134LLLLRRRR_ok
theorem x134LLLLRR_ok : x134.left.left.left.left.right.right.ok sub120Knots samples sector134.left 12288 4096 = true := axisJoin x134.left.left.left.left.right.right x134LLLLRR_head x134LLLLRRL_ok x134LLLLRRR_ok
theorem x134LLLLR_ok : x134.left.left.left.left.right.ok sub120Knots samples sector134.left 8192 8192 = true := axisJoin x134.left.left.left.left.right x134LLLLR_head x134LLLLRL_ok x134LLLLRR_ok
theorem x134LLLL_ok : x134.left.left.left.left.ok sub120Knots samples sector134.left 0 16384 = true := axisJoin x134.left.left.left.left x134LLLL_head x134LLLLL_ok x134LLLLR_ok
theorem x134LLLRLL_ok : x134.left.left.left.right.left.left.ok sub120Knots samples sector134.left 16384 4096 = true := axisJoin x134.left.left.left.right.left.left x134LLLRLL_head x134LLLRLLL_ok x134LLLRLLR_ok
theorem x134LLLRL_ok : x134.left.left.left.right.left.ok sub120Knots samples sector134.left 16384 8192 = true := axisJoin x134.left.left.left.right.left x134LLLRL_head x134LLLRLL_ok x134LLLRLR_ok
theorem x134LLLR_ok : x134.left.left.left.right.ok sub120Knots samples sector134.left 16384 16384 = true := axisJoin x134.left.left.left.right x134LLLR_head x134LLLRL_ok x134LLLRR_ok
theorem x134LLL_ok : x134.left.left.left.ok sub120Knots samples sector134.left 0 32768 = true := axisJoin x134.left.left.left x134LLL_head x134LLLL_ok x134LLLR_ok
theorem x134LLRL_ok : x134.left.left.right.left.ok sub120Knots samples sector134.left 32768 16384 = true := axisJoin x134.left.left.right.left x134LLRL_head x134LLRLL_ok x134LLRLR_ok
theorem x134LLRR_ok : x134.left.left.right.right.ok sub120Knots samples sector134.left 49152 16384 = true := axisJoin x134.left.left.right.right x134LLRR_head x134LLRRL_ok x134LLRRR_ok
theorem x134LLR_ok : x134.left.left.right.ok sub120Knots samples sector134.left 32768 32768 = true := axisJoin x134.left.left.right x134LLR_head x134LLRL_ok x134LLRR_ok
theorem x134LL_ok : x134.left.left.ok sub120Knots samples sector134.left 0 65536 = true := axisJoin x134.left.left x134LL_head x134LLL_ok x134LLR_ok
theorem x134LRLL_ok : x134.left.right.left.left.ok sub120Knots samples sector134.left 65536 16384 = true := axisJoin x134.left.right.left.left x134LRLL_head x134LRLLL_ok x134LRLLR_ok
theorem x134LRL_ok : x134.left.right.left.ok sub120Knots samples sector134.left 65536 32768 = true := axisJoin x134.left.right.left x134LRL_head x134LRLL_ok x134LRLR_ok
theorem x134LR_ok : x134.left.right.ok sub120Knots samples sector134.left 65536 65536 = true := axisJoin x134.left.right x134LR_head x134LRL_ok x134LRR_ok
theorem x134L_ok : x134.left.ok sub120Knots samples sector134.left 0 131072 = true := axisJoin x134.left x134L_head x134LL_ok x134LR_ok
theorem x134_ok : x134.ok sub120Knots samples sector134.left 0 262144 = true := axisJoin x134 x134_head x134L_ok x134R_ok
theorem y134LLLLRL_ok : y134.left.left.left.left.right.left.ok sub120Knots samples sector134.right 8192 4096 = true := axisJoin y134.left.left.left.left.right.left y134LLLLRL_head y134LLLLRLL_ok y134LLLLRLR_ok
theorem y134LLLLR_ok : y134.left.left.left.left.right.ok sub120Knots samples sector134.right 8192 8192 = true := axisJoin y134.left.left.left.left.right y134LLLLR_head y134LLLLRL_ok y134LLLLRR_ok
theorem y134LLLL_ok : y134.left.left.left.left.ok sub120Knots samples sector134.right 0 16384 = true := axisJoin y134.left.left.left.left y134LLLL_head y134LLLLL_ok y134LLLLR_ok
theorem y134LLLR_ok : y134.left.left.left.right.ok sub120Knots samples sector134.right 16384 16384 = true := axisJoin y134.left.left.left.right y134LLLR_head y134LLLRL_ok y134LLLRR_ok
theorem y134LLL_ok : y134.left.left.left.ok sub120Knots samples sector134.right 0 32768 = true := axisJoin y134.left.left.left y134LLL_head y134LLLL_ok y134LLLR_ok
theorem y134LLRL_ok : y134.left.left.right.left.ok sub120Knots samples sector134.right 32768 16384 = true := axisJoin y134.left.left.right.left y134LLRL_head y134LLRLL_ok y134LLRLR_ok
theorem y134LLR_ok : y134.left.left.right.ok sub120Knots samples sector134.right 32768 32768 = true := axisJoin y134.left.left.right y134LLR_head y134LLRL_ok y134LLRR_ok
theorem y134LL_ok : y134.left.left.ok sub120Knots samples sector134.right 0 65536 = true := axisJoin y134.left.left y134LL_head y134LLL_ok y134LLR_ok
theorem y134L_ok : y134.left.ok sub120Knots samples sector134.right 0 131072 = true := axisJoin y134.left y134L_head y134LL_ok y134LR_ok
theorem y134_ok : y134.ok sub120Knots samples sector134.right 0 262144 = true := axisJoin y134 y134_head y134L_ok y134R_ok
theorem tiles134AAAA_ok : tiles134AAAA.ok sector134 0 0 16384 x134.left.left.left.left y134.left.left.left.left = true := diagJoin (by decide +kernel) tiles134AAAAA_ok tiles134AAAAB_ok tiles134AAAAC_ok
theorem tiles134AAAB_ok : tiles134AAAB.ok sector134 16384 0 16384 x134.left.left.left.right y134.left.left.left.left = true := fullJoin (by decide +kernel) tiles134AAABA_ok tiles134AAABB_ok tiles134AAABC_ok tiles134AAABD_ok
theorem tiles134AAA_ok : tiles134AAA.ok sector134 0 0 32768 x134.left.left.left y134.left.left.left = true := diagJoin (by decide +kernel) tiles134AAAA_ok tiles134AAAB_ok tiles134AAAC_ok
theorem tiles134AABB_ok : tiles134AABB.ok sector134 32768 16384 16384 x134.left.left.right.left y134.left.left.left.right = true := fullJoin (by decide +kernel) tiles134AABBA_ok tiles134AABBB_ok tiles134AABBC_ok tiles134AABBD_ok
theorem tiles134AAB_ok : tiles134AAB.ok sector134 32768 0 32768 x134.left.left.right y134.left.left.left = true := fullJoin (by decide +kernel) tiles134AABA_ok tiles134AABB_ok tiles134AABC_ok tiles134AABD_ok
theorem tiles134AACB_ok : tiles134AACB.ok sector134 49152 32768 16384 x134.left.left.right.right y134.left.left.right.left = true := fullJoin (by decide +kernel) tiles134AACBA_ok tiles134AACBB_ok tiles134AACBC_ok tiles134AACBD_ok
theorem tiles134AAC_ok : tiles134AAC.ok sector134 32768 32768 32768 x134.left.left.right y134.left.left.right = true := diagJoin (by decide +kernel) tiles134AACA_ok tiles134AACB_ok tiles134AACC_ok
theorem tiles134AA_ok : tiles134AA.ok sector134 0 0 65536 x134.left.left y134.left.left = true := diagJoin (by decide +kernel) tiles134AAA_ok tiles134AAB_ok tiles134AAC_ok
theorem tiles134ABB_ok : tiles134ABB.ok sector134 65536 32768 32768 x134.left.right.left y134.left.left.right = true := fullJoin (by decide +kernel) tiles134ABBA_ok tiles134ABBB_ok tiles134ABBC_ok tiles134ABBD_ok
theorem tiles134AB_ok : tiles134AB.ok sector134 65536 0 65536 x134.left.right y134.left.left = true := fullJoin (by decide +kernel) tiles134ABA_ok tiles134ABB_ok tiles134ABC_ok tiles134ABD_ok
theorem tiles134A_ok : tiles134A.ok sector134 0 0 131072 x134.left y134.left = true := diagJoin (by decide +kernel) tiles134AA_ok tiles134AB_ok tiles134AC_ok
theorem tiles134_ok : tiles134.ok sector134 0 0 262144 x134 y134 = true := diagJoin (by decide +kernel) tiles134A_ok tiles134B_ok tiles134C_ok
theorem x150LLLLRRL_ok : x150.left.left.left.left.right.right.left.ok sub120Knots samples sector150.left 12288 2048 = true := axisJoin x150.left.left.left.left.right.right.left x150LLLLRRL_head x150LLLLRRLL_ok x150LLLLRRLR_ok
theorem x150LLLLRRR_ok : x150.left.left.left.left.right.right.right.ok sub120Knots samples sector150.left 14336 2048 = true := axisJoin x150.left.left.left.left.right.right.right x150LLLLRRR_head x150LLLLRRRL_ok x150LLLLRRRR_ok
theorem x150LLLLRR_ok : x150.left.left.left.left.right.right.ok sub120Knots samples sector150.left 12288 4096 = true := axisJoin x150.left.left.left.left.right.right x150LLLLRR_head x150LLLLRRL_ok x150LLLLRRR_ok
theorem x150LLLLR_ok : x150.left.left.left.left.right.ok sub120Knots samples sector150.left 8192 8192 = true := axisJoin x150.left.left.left.left.right x150LLLLR_head x150LLLLRL_ok x150LLLLRR_ok
theorem x150LLLL_ok : x150.left.left.left.left.ok sub120Knots samples sector150.left 0 16384 = true := axisJoin x150.left.left.left.left x150LLLL_head x150LLLLL_ok x150LLLLR_ok
theorem x150LLLRL_ok : x150.left.left.left.right.left.ok sub120Knots samples sector150.left 16384 8192 = true := axisJoin x150.left.left.left.right.left x150LLLRL_head x150LLLRLL_ok x150LLLRLR_ok
theorem x150LLLR_ok : x150.left.left.left.right.ok sub120Knots samples sector150.left 16384 16384 = true := axisJoin x150.left.left.left.right x150LLLR_head x150LLLRL_ok x150LLLRR_ok
theorem x150LLL_ok : x150.left.left.left.ok sub120Knots samples sector150.left 0 32768 = true := axisJoin x150.left.left.left x150LLL_head x150LLLL_ok x150LLLR_ok
theorem x150LLRL_ok : x150.left.left.right.left.ok sub120Knots samples sector150.left 32768 16384 = true := axisJoin x150.left.left.right.left x150LLRL_head x150LLRLL_ok x150LLRLR_ok
theorem x150LLRR_ok : x150.left.left.right.right.ok sub120Knots samples sector150.left 49152 16384 = true := axisJoin x150.left.left.right.right x150LLRR_head x150LLRRL_ok x150LLRRR_ok
theorem x150LLR_ok : x150.left.left.right.ok sub120Knots samples sector150.left 32768 32768 = true := axisJoin x150.left.left.right x150LLR_head x150LLRL_ok x150LLRR_ok
theorem x150LL_ok : x150.left.left.ok sub120Knots samples sector150.left 0 65536 = true := axisJoin x150.left.left x150LL_head x150LLL_ok x150LLR_ok
theorem x150LRLL_ok : x150.left.right.left.left.ok sub120Knots samples sector150.left 65536 16384 = true := axisJoin x150.left.right.left.left x150LRLL_head x150LRLLL_ok x150LRLLR_ok
theorem x150LRL_ok : x150.left.right.left.ok sub120Knots samples sector150.left 65536 32768 = true := axisJoin x150.left.right.left x150LRL_head x150LRLL_ok x150LRLR_ok
theorem x150LR_ok : x150.left.right.ok sub120Knots samples sector150.left 65536 65536 = true := axisJoin x150.left.right x150LR_head x150LRL_ok x150LRR_ok
theorem x150L_ok : x150.left.ok sub120Knots samples sector150.left 0 131072 = true := axisJoin x150.left x150L_head x150LL_ok x150LR_ok
theorem x150_ok : x150.ok sub120Knots samples sector150.left 0 262144 = true := axisJoin x150 x150_head x150L_ok x150R_ok
theorem y150LLLLRLR_ok : y150.left.left.left.left.right.left.right.ok sub120Knots samples sector150.right 10240 2048 = true := axisJoin y150.left.left.left.left.right.left.right y150LLLLRLR_head y150LLLLRLRL_ok y150LLLLRLRR_ok
theorem y150LLLLRL_ok : y150.left.left.left.left.right.left.ok sub120Knots samples sector150.right 8192 4096 = true := axisJoin y150.left.left.left.left.right.left y150LLLLRL_head y150LLLLRLL_ok y150LLLLRLR_ok
theorem y150LLLLR_ok : y150.left.left.left.left.right.ok sub120Knots samples sector150.right 8192 8192 = true := axisJoin y150.left.left.left.left.right y150LLLLR_head y150LLLLRL_ok y150LLLLRR_ok
theorem y150LLLL_ok : y150.left.left.left.left.ok sub120Knots samples sector150.right 0 16384 = true := axisJoin y150.left.left.left.left y150LLLL_head y150LLLLL_ok y150LLLLR_ok
theorem y150LLLR_ok : y150.left.left.left.right.ok sub120Knots samples sector150.right 16384 16384 = true := axisJoin y150.left.left.left.right y150LLLR_head y150LLLRL_ok y150LLLRR_ok
theorem y150LLL_ok : y150.left.left.left.ok sub120Knots samples sector150.right 0 32768 = true := axisJoin y150.left.left.left y150LLL_head y150LLLL_ok y150LLLR_ok
theorem y150LLRL_ok : y150.left.left.right.left.ok sub120Knots samples sector150.right 32768 16384 = true := axisJoin y150.left.left.right.left y150LLRL_head y150LLRLL_ok y150LLRLR_ok
theorem y150LLRR_ok : y150.left.left.right.right.ok sub120Knots samples sector150.right 49152 16384 = true := axisJoin y150.left.left.right.right y150LLRR_head y150LLRRL_ok y150LLRRR_ok
theorem y150LLR_ok : y150.left.left.right.ok sub120Knots samples sector150.right 32768 32768 = true := axisJoin y150.left.left.right y150LLR_head y150LLRL_ok y150LLRR_ok
theorem y150LL_ok : y150.left.left.ok sub120Knots samples sector150.right 0 65536 = true := axisJoin y150.left.left y150LL_head y150LLL_ok y150LLR_ok
theorem y150L_ok : y150.left.ok sub120Knots samples sector150.right 0 131072 = true := axisJoin y150.left y150L_head y150LL_ok y150LR_ok
theorem y150_ok : y150.ok sub120Knots samples sector150.right 0 262144 = true := axisJoin y150 y150_head y150L_ok y150R_ok
theorem tiles150AAAACB_ok : tiles150AAAACB.ok sector150 12288 8192 4096 x150.left.left.left.left.right.right y150.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles150AAAACBA_ok tiles150AAAACBB_ok tiles150AAAACBC_ok tiles150AAAACBD_ok
theorem tiles150AAAAC_ok : tiles150AAAAC.ok sector150 8192 8192 8192 x150.left.left.left.left.right y150.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles150AAAACA_ok tiles150AAAACB_ok tiles150AAAACC_ok
theorem tiles150AAAA_ok : tiles150AAAA.ok sector150 0 0 16384 x150.left.left.left.left y150.left.left.left.left = true := diagJoin (by decide +kernel) tiles150AAAAA_ok tiles150AAAAB_ok tiles150AAAAC_ok
theorem tiles150AAAC_ok : tiles150AAAC.ok sector150 16384 16384 16384 x150.left.left.left.right y150.left.left.left.right = true := diagJoin (by decide +kernel) tiles150AAACA_ok tiles150AAACB_ok tiles150AAACC_ok
theorem tiles150AAA_ok : tiles150AAA.ok sector150 0 0 32768 x150.left.left.left y150.left.left.left = true := diagJoin (by decide +kernel) tiles150AAAA_ok tiles150AAAB_ok tiles150AAAC_ok
theorem tiles150AACB_ok : tiles150AACB.ok sector150 49152 32768 16384 x150.left.left.right.right y150.left.left.right.left = true := fullJoin (by decide +kernel) tiles150AACBA_ok tiles150AACBB_ok tiles150AACBC_ok tiles150AACBD_ok
theorem tiles150AAC_ok : tiles150AAC.ok sector150 32768 32768 32768 x150.left.left.right y150.left.left.right = true := diagJoin (by decide +kernel) tiles150AACA_ok tiles150AACB_ok tiles150AACC_ok
theorem tiles150AA_ok : tiles150AA.ok sector150 0 0 65536 x150.left.left y150.left.left = true := diagJoin (by decide +kernel) tiles150AAA_ok tiles150AAB_ok tiles150AAC_ok
theorem tiles150ABBB_ok : tiles150ABBB.ok sector150 65536 49152 16384 x150.left.right.left.left y150.left.left.right.right = true := fullJoin (by decide +kernel) tiles150ABBBA_ok tiles150ABBBB_ok tiles150ABBBC_ok tiles150ABBBD_ok
theorem tiles150ABB_ok : tiles150ABB.ok sector150 65536 32768 32768 x150.left.right.left y150.left.left.right = true := fullJoin (by decide +kernel) tiles150ABBA_ok tiles150ABBB_ok tiles150ABBC_ok tiles150ABBD_ok
theorem tiles150AB_ok : tiles150AB.ok sector150 65536 0 65536 x150.left.right y150.left.left = true := fullJoin (by decide +kernel) tiles150ABA_ok tiles150ABB_ok tiles150ABC_ok tiles150ABD_ok
theorem tiles150A_ok : tiles150A.ok sector150 0 0 131072 x150.left y150.left = true := diagJoin (by decide +kernel) tiles150AA_ok tiles150AB_ok tiles150AC_ok
theorem tiles150_ok : tiles150.ok sector150 0 0 262144 x150 y150 = true := diagJoin (by decide +kernel) tiles150A_ok tiles150B_ok tiles150C_ok
theorem x166LLLLLLL_ok : x166.left.left.left.left.left.left.left.ok sub120Knots samples sector166.left 0 2048 = true := axisJoin x166.left.left.left.left.left.left.left x166LLLLLLL_head x166LLLLLLLL_ok x166LLLLLLLR_ok
theorem x166LLLLLLR_ok : x166.left.left.left.left.left.left.right.ok sub120Knots samples sector166.left 2048 2048 = true := axisJoin x166.left.left.left.left.left.left.right x166LLLLLLR_head x166LLLLLLRL_ok x166LLLLLLRR_ok
theorem x166LLLLLL_ok : x166.left.left.left.left.left.left.ok sub120Knots samples sector166.left 0 4096 = true := axisJoin x166.left.left.left.left.left.left x166LLLLLL_head x166LLLLLLL_ok x166LLLLLLR_ok
theorem x166LLLLLRL_ok : x166.left.left.left.left.left.right.left.ok sub120Knots samples sector166.left 4096 2048 = true := axisJoin x166.left.left.left.left.left.right.left x166LLLLLRL_head x166LLLLLRLL_ok x166LLLLLRLR_ok
theorem x166LLLLLRR_ok : x166.left.left.left.left.left.right.right.ok sub120Knots samples sector166.left 6144 2048 = true := axisJoin x166.left.left.left.left.left.right.right x166LLLLLRR_head x166LLLLLRRL_ok x166LLLLLRRR_ok
theorem x166LLLLLR_ok : x166.left.left.left.left.left.right.ok sub120Knots samples sector166.left 4096 4096 = true := axisJoin x166.left.left.left.left.left.right x166LLLLLR_head x166LLLLLRL_ok x166LLLLLRR_ok
theorem x166LLLLL_ok : x166.left.left.left.left.left.ok sub120Knots samples sector166.left 0 8192 = true := axisJoin x166.left.left.left.left.left x166LLLLL_head x166LLLLLL_ok x166LLLLLR_ok
theorem x166LLLLRL_ok : x166.left.left.left.left.right.left.ok sub120Knots samples sector166.left 8192 4096 = true := axisJoin x166.left.left.left.left.right.left x166LLLLRL_head x166LLLLRLL_ok x166LLLLRLR_ok
theorem x166LLLLRR_ok : x166.left.left.left.left.right.right.ok sub120Knots samples sector166.left 12288 4096 = true := axisJoin x166.left.left.left.left.right.right x166LLLLRR_head x166LLLLRRL_ok x166LLLLRRR_ok
theorem x166LLLLR_ok : x166.left.left.left.left.right.ok sub120Knots samples sector166.left 8192 8192 = true := axisJoin x166.left.left.left.left.right x166LLLLR_head x166LLLLRL_ok x166LLLLRR_ok
theorem x166LLLL_ok : x166.left.left.left.left.ok sub120Knots samples sector166.left 0 16384 = true := axisJoin x166.left.left.left.left x166LLLL_head x166LLLLL_ok x166LLLLR_ok
theorem x166LLLRLL_ok : x166.left.left.left.right.left.left.ok sub120Knots samples sector166.left 16384 4096 = true := axisJoin x166.left.left.left.right.left.left x166LLLRLL_head x166LLLRLLL_ok x166LLLRLLR_ok
theorem x166LLLRL_ok : x166.left.left.left.right.left.ok sub120Knots samples sector166.left 16384 8192 = true := axisJoin x166.left.left.left.right.left x166LLLRL_head x166LLLRLL_ok x166LLLRLR_ok
theorem x166LLLRR_ok : x166.left.left.left.right.right.ok sub120Knots samples sector166.left 24576 8192 = true := axisJoin x166.left.left.left.right.right x166LLLRR_head x166LLLRRL_ok x166LLLRRR_ok
theorem x166LLLR_ok : x166.left.left.left.right.ok sub120Knots samples sector166.left 16384 16384 = true := axisJoin x166.left.left.left.right x166LLLR_head x166LLLRL_ok x166LLLRR_ok
theorem x166LLL_ok : x166.left.left.left.ok sub120Knots samples sector166.left 0 32768 = true := axisJoin x166.left.left.left x166LLL_head x166LLLL_ok x166LLLR_ok
theorem x166LLRLL_ok : x166.left.left.right.left.left.ok sub120Knots samples sector166.left 32768 8192 = true := axisJoin x166.left.left.right.left.left x166LLRLL_head x166LLRLLL_ok x166LLRLLR_ok
theorem x166LLRLR_ok : x166.left.left.right.left.right.ok sub120Knots samples sector166.left 40960 8192 = true := axisJoin x166.left.left.right.left.right x166LLRLR_head x166LLRLRL_ok x166LLRLRR_ok
theorem x166LLRL_ok : x166.left.left.right.left.ok sub120Knots samples sector166.left 32768 16384 = true := axisJoin x166.left.left.right.left x166LLRL_head x166LLRLL_ok x166LLRLR_ok
theorem x166LLRR_ok : x166.left.left.right.right.ok sub120Knots samples sector166.left 49152 16384 = true := axisJoin x166.left.left.right.right x166LLRR_head x166LLRRL_ok x166LLRRR_ok
theorem x166LLR_ok : x166.left.left.right.ok sub120Knots samples sector166.left 32768 32768 = true := axisJoin x166.left.left.right x166LLR_head x166LLRL_ok x166LLRR_ok
theorem x166LL_ok : x166.left.left.ok sub120Knots samples sector166.left 0 65536 = true := axisJoin x166.left.left x166LL_head x166LLL_ok x166LLR_ok
theorem x166LRLL_ok : x166.left.right.left.left.ok sub120Knots samples sector166.left 65536 16384 = true := axisJoin x166.left.right.left.left x166LRLL_head x166LRLLL_ok x166LRLLR_ok
theorem x166LRL_ok : x166.left.right.left.ok sub120Knots samples sector166.left 65536 32768 = true := axisJoin x166.left.right.left x166LRL_head x166LRLL_ok x166LRLR_ok
theorem x166LR_ok : x166.left.right.ok sub120Knots samples sector166.left 65536 65536 = true := axisJoin x166.left.right x166LR_head x166LRL_ok x166LRR_ok
theorem x166L_ok : x166.left.ok sub120Knots samples sector166.left 0 131072 = true := axisJoin x166.left x166L_head x166LL_ok x166LR_ok
theorem x166_ok : x166.ok sub120Knots samples sector166.left 0 262144 = true := axisJoin x166 x166_head x166L_ok x166R_ok
theorem y166LLLLLLL_ok : y166.left.left.left.left.left.left.left.ok sub120Knots samples sector166.right 0 2048 = true := axisJoin y166.left.left.left.left.left.left.left y166LLLLLLL_head y166LLLLLLLL_ok y166LLLLLLLR_ok
theorem y166LLLLLLR_ok : y166.left.left.left.left.left.left.right.ok sub120Knots samples sector166.right 2048 2048 = true := axisJoin y166.left.left.left.left.left.left.right y166LLLLLLR_head y166LLLLLLRL_ok y166LLLLLLRR_ok
theorem y166LLLLLL_ok : y166.left.left.left.left.left.left.ok sub120Knots samples sector166.right 0 4096 = true := axisJoin y166.left.left.left.left.left.left y166LLLLLL_head y166LLLLLLL_ok y166LLLLLLR_ok
theorem y166LLLLLRL_ok : y166.left.left.left.left.left.right.left.ok sub120Knots samples sector166.right 4096 2048 = true := axisJoin y166.left.left.left.left.left.right.left y166LLLLLRL_head y166LLLLLRLL_ok y166LLLLLRLR_ok
theorem y166LLLLLRR_ok : y166.left.left.left.left.left.right.right.ok sub120Knots samples sector166.right 6144 2048 = true := axisJoin y166.left.left.left.left.left.right.right y166LLLLLRR_head y166LLLLLRRL_ok y166LLLLLRRR_ok
theorem y166LLLLLR_ok : y166.left.left.left.left.left.right.ok sub120Knots samples sector166.right 4096 4096 = true := axisJoin y166.left.left.left.left.left.right y166LLLLLR_head y166LLLLLRL_ok y166LLLLLRR_ok
theorem y166LLLLL_ok : y166.left.left.left.left.left.ok sub120Knots samples sector166.right 0 8192 = true := axisJoin y166.left.left.left.left.left y166LLLLL_head y166LLLLLL_ok y166LLLLLR_ok
theorem y166LLLLRL_ok : y166.left.left.left.left.right.left.ok sub120Knots samples sector166.right 8192 4096 = true := axisJoin y166.left.left.left.left.right.left y166LLLLRL_head y166LLLLRLL_ok y166LLLLRLR_ok
theorem y166LLLLRR_ok : y166.left.left.left.left.right.right.ok sub120Knots samples sector166.right 12288 4096 = true := axisJoin y166.left.left.left.left.right.right y166LLLLRR_head y166LLLLRRL_ok y166LLLLRRR_ok
theorem y166LLLLR_ok : y166.left.left.left.left.right.ok sub120Knots samples sector166.right 8192 8192 = true := axisJoin y166.left.left.left.left.right y166LLLLR_head y166LLLLRL_ok y166LLLLRR_ok
theorem y166LLLL_ok : y166.left.left.left.left.ok sub120Knots samples sector166.right 0 16384 = true := axisJoin y166.left.left.left.left y166LLLL_head y166LLLLL_ok y166LLLLR_ok
theorem y166LLLRLL_ok : y166.left.left.left.right.left.left.ok sub120Knots samples sector166.right 16384 4096 = true := axisJoin y166.left.left.left.right.left.left y166LLLRLL_head y166LLLRLLL_ok y166LLLRLLR_ok
theorem y166LLLRL_ok : y166.left.left.left.right.left.ok sub120Knots samples sector166.right 16384 8192 = true := axisJoin y166.left.left.left.right.left y166LLLRL_head y166LLLRLL_ok y166LLLRLR_ok
theorem y166LLLRR_ok : y166.left.left.left.right.right.ok sub120Knots samples sector166.right 24576 8192 = true := axisJoin y166.left.left.left.right.right y166LLLRR_head y166LLLRRL_ok y166LLLRRR_ok
theorem y166LLLR_ok : y166.left.left.left.right.ok sub120Knots samples sector166.right 16384 16384 = true := axisJoin y166.left.left.left.right y166LLLR_head y166LLLRL_ok y166LLLRR_ok
theorem y166LLL_ok : y166.left.left.left.ok sub120Knots samples sector166.right 0 32768 = true := axisJoin y166.left.left.left y166LLL_head y166LLLL_ok y166LLLR_ok
theorem y166LLRLL_ok : y166.left.left.right.left.left.ok sub120Knots samples sector166.right 32768 8192 = true := axisJoin y166.left.left.right.left.left y166LLRLL_head y166LLRLLL_ok y166LLRLLR_ok
theorem y166LLRLR_ok : y166.left.left.right.left.right.ok sub120Knots samples sector166.right 40960 8192 = true := axisJoin y166.left.left.right.left.right y166LLRLR_head y166LLRLRL_ok y166LLRLRR_ok
theorem y166LLRL_ok : y166.left.left.right.left.ok sub120Knots samples sector166.right 32768 16384 = true := axisJoin y166.left.left.right.left y166LLRL_head y166LLRLL_ok y166LLRLR_ok
theorem y166LLRR_ok : y166.left.left.right.right.ok sub120Knots samples sector166.right 49152 16384 = true := axisJoin y166.left.left.right.right y166LLRR_head y166LLRRL_ok y166LLRRR_ok
theorem y166LLR_ok : y166.left.left.right.ok sub120Knots samples sector166.right 32768 32768 = true := axisJoin y166.left.left.right y166LLR_head y166LLRL_ok y166LLRR_ok
theorem y166LL_ok : y166.left.left.ok sub120Knots samples sector166.right 0 65536 = true := axisJoin y166.left.left y166LL_head y166LLL_ok y166LLR_ok
theorem y166LRL_ok : y166.left.right.left.ok sub120Knots samples sector166.right 65536 32768 = true := axisJoin y166.left.right.left y166LRL_head y166LRLL_ok y166LRLR_ok
theorem y166LR_ok : y166.left.right.ok sub120Knots samples sector166.right 65536 65536 = true := axisJoin y166.left.right y166LR_head y166LRL_ok y166LRR_ok
theorem y166L_ok : y166.left.ok sub120Knots samples sector166.right 0 131072 = true := axisJoin y166.left y166L_head y166LL_ok y166LR_ok
theorem y166_ok : y166.ok sub120Knots samples sector166.right 0 262144 = true := axisJoin y166 y166_head y166L_ok y166R_ok
theorem tiles166AAAAAA_ok : tiles166AAAAAA.ok sector166 0 0 4096 x166.left.left.left.left.left.left y166.left.left.left.left.left.left = true := diagJoin (by decide +kernel) tiles166AAAAAAA_ok tiles166AAAAAAB_ok tiles166AAAAAAC_ok
theorem tiles166AAAAAC_ok : tiles166AAAAAC.ok sector166 4096 4096 4096 x166.left.left.left.left.left.right y166.left.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles166AAAAACA_ok tiles166AAAAACB_ok tiles166AAAAACC_ok
theorem tiles166AAAAA_ok : tiles166AAAAA.ok sector166 0 0 8192 x166.left.left.left.left.left y166.left.left.left.left.left = true := diagJoin (by decide +kernel) tiles166AAAAAA_ok tiles166AAAAAB_ok tiles166AAAAAC_ok
theorem tiles166AAAACA_ok : tiles166AAAACA.ok sector166 8192 8192 4096 x166.left.left.left.left.right.left y166.left.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles166AAAACAA_ok tiles166AAAACAB_ok tiles166AAAACAC_ok
theorem tiles166AAAAC_ok : tiles166AAAAC.ok sector166 8192 8192 8192 x166.left.left.left.left.right y166.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles166AAAACA_ok tiles166AAAACB_ok tiles166AAAACC_ok
theorem tiles166AAAA_ok : tiles166AAAA.ok sector166 0 0 16384 x166.left.left.left.left y166.left.left.left.left = true := diagJoin (by decide +kernel) tiles166AAAAA_ok tiles166AAAAB_ok tiles166AAAAC_ok
theorem tiles166AAACA_ok : tiles166AAACA.ok sector166 16384 16384 8192 x166.left.left.left.right.left y166.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles166AAACAA_ok tiles166AAACAB_ok tiles166AAACAC_ok
theorem tiles166AAAC_ok : tiles166AAAC.ok sector166 16384 16384 16384 x166.left.left.left.right y166.left.left.left.right = true := diagJoin (by decide +kernel) tiles166AAACA_ok tiles166AAACB_ok tiles166AAACC_ok
theorem tiles166AAA_ok : tiles166AAA.ok sector166 0 0 32768 x166.left.left.left y166.left.left.left = true := diagJoin (by decide +kernel) tiles166AAAA_ok tiles166AAAB_ok tiles166AAAC_ok
theorem tiles166AACAA_ok : tiles166AACAA.ok sector166 32768 32768 8192 x166.left.left.right.left.left y166.left.left.right.left.left = true := diagJoin (by decide +kernel) tiles166AACAAA_ok tiles166AACAAB_ok tiles166AACAAC_ok
theorem tiles166AACACA_ok : tiles166AACACA.ok sector166 40960 40960 4096 x166.left.left.right.left.right.left y166.left.left.right.left.right.left = true := diagJoin (by decide +kernel) tiles166AACACAA_ok tiles166AACACAB_ok tiles166AACACAC_ok
theorem tiles166AACAC_ok : tiles166AACAC.ok sector166 40960 40960 8192 x166.left.left.right.left.right y166.left.left.right.left.right = true := diagJoin (by decide +kernel) tiles166AACACA_ok tiles166AACACB_ok tiles166AACACC_ok
theorem tiles166AACA_ok : tiles166AACA.ok sector166 32768 32768 16384 x166.left.left.right.left y166.left.left.right.left = true := diagJoin (by decide +kernel) tiles166AACAA_ok tiles166AACAB_ok tiles166AACAC_ok
theorem tiles166AACC_ok : tiles166AACC.ok sector166 49152 49152 16384 x166.left.left.right.right y166.left.left.right.right = true := diagJoin (by decide +kernel) tiles166AACCA_ok tiles166AACCB_ok tiles166AACCC_ok
theorem tiles166AAC_ok : tiles166AAC.ok sector166 32768 32768 32768 x166.left.left.right y166.left.left.right = true := diagJoin (by decide +kernel) tiles166AACA_ok tiles166AACB_ok tiles166AACC_ok
theorem tiles166AA_ok : tiles166AA.ok sector166 0 0 65536 x166.left.left y166.left.left = true := diagJoin (by decide +kernel) tiles166AAA_ok tiles166AAB_ok tiles166AAC_ok
theorem tiles166AC_ok : tiles166AC.ok sector166 65536 65536 65536 x166.left.right y166.left.right = true := diagJoin (by decide +kernel) tiles166ACA_ok tiles166ACB_ok tiles166ACC_ok
theorem tiles166A_ok : tiles166A.ok sector166 0 0 131072 x166.left y166.left = true := diagJoin (by decide +kernel) tiles166AA_ok tiles166AB_ok tiles166AC_ok
theorem tiles166_ok : tiles166.ok sector166 0 0 262144 x166 y166 = true := diagJoin (by decide +kernel) tiles166A_ok tiles166B_ok tiles166C_ok
end PerdewSunFx.Sub120
