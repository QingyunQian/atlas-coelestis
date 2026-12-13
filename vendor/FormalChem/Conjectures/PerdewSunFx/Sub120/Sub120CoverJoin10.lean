import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk10
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk30
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk46
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk63
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk79
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk102
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk120
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk140
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk156

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x10_ok : x10.ok sub120Knots samples sector10.left 0 262144 = true := axisJoin x10 x10_head x10L_ok x10R_ok
theorem x26LR_ok : x26.left.right.ok sub120Knots samples sector26.left 65536 65536 = true := axisJoin x26.left.right x26LR_head x26LRL_ok x26LRR_ok
theorem x26L_ok : x26.left.ok sub120Knots samples sector26.left 0 131072 = true := axisJoin x26.left x26L_head x26LL_ok x26LR_ok
theorem x26_ok : x26.ok sub120Knots samples sector26.left 0 262144 = true := axisJoin x26 x26_head x26L_ok x26R_ok
theorem tiles26_ok : tiles26.ok sector26 0 0 262144 x26 y26 = true := diagJoin (by decide +kernel) tiles26A_ok tiles26B_ok tiles26C_ok
theorem x42LRR_ok : x42.left.right.right.ok sub120Knots samples sector42.left 98304 32768 = true := axisJoin x42.left.right.right x42LRR_head x42LRRL_ok x42LRRR_ok
theorem x42LR_ok : x42.left.right.ok sub120Knots samples sector42.left 65536 65536 = true := axisJoin x42.left.right x42LR_head x42LRL_ok x42LRR_ok
theorem x42L_ok : x42.left.ok sub120Knots samples sector42.left 0 131072 = true := axisJoin x42.left x42L_head x42LL_ok x42LR_ok
theorem x42_ok : x42.ok sub120Knots samples sector42.left 0 262144 = true := axisJoin x42 x42_head x42L_ok x42R_ok
theorem tiles42AB_ok : tiles42AB.ok sector42 65536 0 65536 x42.left.right y42.left.left = true := fullJoin (by decide +kernel) tiles42ABA_ok tiles42ABB_ok tiles42ABC_ok tiles42ABD_ok
theorem tiles42A_ok : tiles42A.ok sector42 0 0 131072 x42.left y42.left = true := diagJoin (by decide +kernel) tiles42AA_ok tiles42AB_ok tiles42AC_ok
theorem tiles42_ok : tiles42.ok sector42 0 0 262144 x42 y42 = true := diagJoin (by decide +kernel) tiles42A_ok tiles42B_ok tiles42C_ok
theorem x58LLR_ok : x58.left.left.right.ok sub120Knots samples sector58.left 32768 32768 = true := axisJoin x58.left.left.right x58LLR_head x58LLRL_ok x58LLRR_ok
theorem x58LL_ok : x58.left.left.ok sub120Knots samples sector58.left 0 65536 = true := axisJoin x58.left.left x58LL_head x58LLL_ok x58LLR_ok
theorem x58LRL_ok : x58.left.right.left.ok sub120Knots samples sector58.left 65536 32768 = true := axisJoin x58.left.right.left x58LRL_head x58LRLL_ok x58LRLR_ok
theorem x58LRR_ok : x58.left.right.right.ok sub120Knots samples sector58.left 98304 32768 = true := axisJoin x58.left.right.right x58LRR_head x58LRRL_ok x58LRRR_ok
theorem x58LR_ok : x58.left.right.ok sub120Knots samples sector58.left 65536 65536 = true := axisJoin x58.left.right x58LR_head x58LRL_ok x58LRR_ok
theorem x58L_ok : x58.left.ok sub120Knots samples sector58.left 0 131072 = true := axisJoin x58.left x58L_head x58LL_ok x58LR_ok
theorem x58_ok : x58.ok sub120Knots samples sector58.left 0 262144 = true := axisJoin x58 x58_head x58L_ok x58R_ok
theorem y58LLL_ok : y58.left.left.left.ok sub120Knots samples sector58.right 0 32768 = true := axisJoin y58.left.left.left y58LLL_head y58LLLL_ok y58LLLR_ok
theorem y58LL_ok : y58.left.left.ok sub120Knots samples sector58.right 0 65536 = true := axisJoin y58.left.left y58LL_head y58LLL_ok y58LLR_ok
theorem y58L_ok : y58.left.ok sub120Knots samples sector58.right 0 131072 = true := axisJoin y58.left y58L_head y58LL_ok y58LR_ok
theorem y58_ok : y58.ok sub120Knots samples sector58.right 0 262144 = true := axisJoin y58 y58_head y58L_ok y58R_ok
theorem tiles58AB_ok : tiles58AB.ok sector58 65536 0 65536 x58.left.right y58.left.left = true := fullJoin (by decide +kernel) tiles58ABA_ok tiles58ABB_ok tiles58ABC_ok tiles58ABD_ok
theorem tiles58A_ok : tiles58A.ok sector58 0 0 131072 x58.left y58.left = true := diagJoin (by decide +kernel) tiles58AA_ok tiles58AB_ok tiles58AC_ok
theorem tiles58_ok : tiles58.ok sector58 0 0 262144 x58 y58 = true := diagJoin (by decide +kernel) tiles58A_ok tiles58B_ok tiles58C_ok
theorem x74LLR_ok : x74.left.left.right.ok sub120Knots samples sector74.left 32768 32768 = true := axisJoin x74.left.left.right x74LLR_head x74LLRL_ok x74LLRR_ok
theorem x74LL_ok : x74.left.left.ok sub120Knots samples sector74.left 0 65536 = true := axisJoin x74.left.left x74LL_head x74LLL_ok x74LLR_ok
theorem x74LRL_ok : x74.left.right.left.ok sub120Knots samples sector74.left 65536 32768 = true := axisJoin x74.left.right.left x74LRL_head x74LRLL_ok x74LRLR_ok
theorem x74LRR_ok : x74.left.right.right.ok sub120Knots samples sector74.left 98304 32768 = true := axisJoin x74.left.right.right x74LRR_head x74LRRL_ok x74LRRR_ok
theorem x74LR_ok : x74.left.right.ok sub120Knots samples sector74.left 65536 65536 = true := axisJoin x74.left.right x74LR_head x74LRL_ok x74LRR_ok
theorem x74L_ok : x74.left.ok sub120Knots samples sector74.left 0 131072 = true := axisJoin x74.left x74L_head x74LL_ok x74LR_ok
theorem x74_ok : x74.ok sub120Knots samples sector74.left 0 262144 = true := axisJoin x74 x74_head x74L_ok x74R_ok
theorem y74LLL_ok : y74.left.left.left.ok sub120Knots samples sector74.right 0 32768 = true := axisJoin y74.left.left.left y74LLL_head y74LLLL_ok y74LLLR_ok
theorem y74LL_ok : y74.left.left.ok sub120Knots samples sector74.right 0 65536 = true := axisJoin y74.left.left y74LL_head y74LLL_ok y74LLR_ok
theorem y74L_ok : y74.left.ok sub120Knots samples sector74.right 0 131072 = true := axisJoin y74.left y74L_head y74LL_ok y74LR_ok
theorem y74_ok : y74.ok sub120Knots samples sector74.right 0 262144 = true := axisJoin y74 y74_head y74L_ok y74R_ok
theorem tiles74AAB_ok : tiles74AAB.ok sector74 32768 0 32768 x74.left.left.right y74.left.left.left = true := fullJoin (by decide +kernel) tiles74AABA_ok tiles74AABB_ok tiles74AABC_ok tiles74AABD_ok
theorem tiles74AA_ok : tiles74AA.ok sector74 0 0 65536 x74.left.left y74.left.left = true := diagJoin (by decide +kernel) tiles74AAA_ok tiles74AAB_ok tiles74AAC_ok
theorem tiles74ABC_ok : tiles74ABC.ok sector74 98304 0 32768 x74.left.right.right y74.left.left.left = true := fullJoin (by decide +kernel) tiles74ABCA_ok tiles74ABCB_ok tiles74ABCC_ok tiles74ABCD_ok
theorem tiles74AB_ok : tiles74AB.ok sector74 65536 0 65536 x74.left.right y74.left.left = true := fullJoin (by decide +kernel) tiles74ABA_ok tiles74ABB_ok tiles74ABC_ok tiles74ABD_ok
theorem tiles74A_ok : tiles74A.ok sector74 0 0 131072 x74.left y74.left = true := diagJoin (by decide +kernel) tiles74AA_ok tiles74AB_ok tiles74AC_ok
theorem tiles74_ok : tiles74.ok sector74 0 0 262144 x74 y74 = true := diagJoin (by decide +kernel) tiles74A_ok tiles74B_ok tiles74C_ok
theorem x90LLLRR_ok : x90.left.left.left.right.right.ok sub120Knots samples sector90.left 24576 8192 = true := axisJoin x90.left.left.left.right.right x90LLLRR_head x90LLLRRL_ok x90LLLRRR_ok
theorem x90LLLR_ok : x90.left.left.left.right.ok sub120Knots samples sector90.left 16384 16384 = true := axisJoin x90.left.left.left.right x90LLLR_head x90LLLRL_ok x90LLLRR_ok
theorem x90LLL_ok : x90.left.left.left.ok sub120Knots samples sector90.left 0 32768 = true := axisJoin x90.left.left.left x90LLL_head x90LLLL_ok x90LLLR_ok
theorem x90LLRL_ok : x90.left.left.right.left.ok sub120Knots samples sector90.left 32768 16384 = true := axisJoin x90.left.left.right.left x90LLRL_head x90LLRLL_ok x90LLRLR_ok
theorem x90LLR_ok : x90.left.left.right.ok sub120Knots samples sector90.left 32768 32768 = true := axisJoin x90.left.left.right x90LLR_head x90LLRL_ok x90LLRR_ok
theorem x90LL_ok : x90.left.left.ok sub120Knots samples sector90.left 0 65536 = true := axisJoin x90.left.left x90LL_head x90LLL_ok x90LLR_ok
theorem x90LRLL_ok : x90.left.right.left.left.ok sub120Knots samples sector90.left 65536 16384 = true := axisJoin x90.left.right.left.left x90LRLL_head x90LRLLL_ok x90LRLLR_ok
theorem x90LRLR_ok : x90.left.right.left.right.ok sub120Knots samples sector90.left 81920 16384 = true := axisJoin x90.left.right.left.right x90LRLR_head x90LRLRL_ok x90LRLRR_ok
theorem x90LRL_ok : x90.left.right.left.ok sub120Knots samples sector90.left 65536 32768 = true := axisJoin x90.left.right.left x90LRL_head x90LRLL_ok x90LRLR_ok
theorem x90LRRLR_ok : x90.left.right.right.left.right.ok sub120Knots samples sector90.left 106496 8192 = true := axisJoin x90.left.right.right.left.right x90LRRLR_head x90LRRLRL_ok x90LRRLRR_ok
theorem x90LRRL_ok : x90.left.right.right.left.ok sub120Knots samples sector90.left 98304 16384 = true := axisJoin x90.left.right.right.left x90LRRL_head x90LRRLL_ok x90LRRLR_ok
theorem x90LRR_ok : x90.left.right.right.ok sub120Knots samples sector90.left 98304 32768 = true := axisJoin x90.left.right.right x90LRR_head x90LRRL_ok x90LRRR_ok
theorem x90LR_ok : x90.left.right.ok sub120Knots samples sector90.left 65536 65536 = true := axisJoin x90.left.right x90LR_head x90LRL_ok x90LRR_ok
theorem x90L_ok : x90.left.ok sub120Knots samples sector90.left 0 131072 = true := axisJoin x90.left x90L_head x90LL_ok x90LR_ok
theorem x90_ok : x90.ok sub120Knots samples sector90.left 0 262144 = true := axisJoin x90 x90_head x90L_ok x90R_ok
theorem y90LLLLR_ok : y90.left.left.left.left.right.ok sub120Knots samples sector90.right 8192 8192 = true := axisJoin y90.left.left.left.left.right y90LLLLR_head y90LLLLRL_ok y90LLLLRR_ok
theorem y90LLLL_ok : y90.left.left.left.left.ok sub120Knots samples sector90.right 0 16384 = true := axisJoin y90.left.left.left.left y90LLLL_head y90LLLLL_ok y90LLLLR_ok
theorem y90LLLR_ok : y90.left.left.left.right.ok sub120Knots samples sector90.right 16384 16384 = true := axisJoin y90.left.left.left.right y90LLLR_head y90LLLRL_ok y90LLLRR_ok
theorem y90LLL_ok : y90.left.left.left.ok sub120Knots samples sector90.right 0 32768 = true := axisJoin y90.left.left.left y90LLL_head y90LLLL_ok y90LLLR_ok
theorem y90LL_ok : y90.left.left.ok sub120Knots samples sector90.right 0 65536 = true := axisJoin y90.left.left y90LL_head y90LLL_ok y90LLR_ok
theorem y90L_ok : y90.left.ok sub120Knots samples sector90.right 0 131072 = true := axisJoin y90.left y90L_head y90LL_ok y90LR_ok
theorem y90_ok : y90.ok sub120Knots samples sector90.right 0 262144 = true := axisJoin y90 y90_head y90L_ok y90R_ok
theorem tiles90AAB_ok : tiles90AAB.ok sector90 32768 0 32768 x90.left.left.right y90.left.left.left = true := fullJoin (by decide +kernel) tiles90AABA_ok tiles90AABB_ok tiles90AABC_ok tiles90AABD_ok
theorem tiles90AA_ok : tiles90AA.ok sector90 0 0 65536 x90.left.left y90.left.left = true := diagJoin (by decide +kernel) tiles90AAA_ok tiles90AAB_ok tiles90AAC_ok
theorem tiles90ABAD_ok : tiles90ABAD.ok sector90 81920 16384 16384 x90.left.right.left.right y90.left.left.left.right = true := fullJoin (by decide +kernel) tiles90ABADA_ok tiles90ABADB_ok tiles90ABADC_ok tiles90ABADD_ok
theorem tiles90ABA_ok : tiles90ABA.ok sector90 65536 0 32768 x90.left.right.left y90.left.left.left = true := fullJoin (by decide +kernel) tiles90ABAA_ok tiles90ABAB_ok tiles90ABAC_ok tiles90ABAD_ok
theorem tiles90ABDA_ok : tiles90ABDA.ok sector90 98304 32768 16384 x90.left.right.right.left y90.left.left.right.left = true := fullJoin (by decide +kernel) tiles90ABDAA_ok tiles90ABDAB_ok tiles90ABDAC_ok tiles90ABDAD_ok
theorem tiles90ABD_ok : tiles90ABD.ok sector90 98304 32768 32768 x90.left.right.right y90.left.left.right = true := fullJoin (by decide +kernel) tiles90ABDA_ok tiles90ABDB_ok tiles90ABDC_ok tiles90ABDD_ok
theorem tiles90AB_ok : tiles90AB.ok sector90 65536 0 65536 x90.left.right y90.left.left = true := fullJoin (by decide +kernel) tiles90ABA_ok tiles90ABB_ok tiles90ABC_ok tiles90ABD_ok
theorem tiles90A_ok : tiles90A.ok sector90 0 0 131072 x90.left y90.left = true := diagJoin (by decide +kernel) tiles90AA_ok tiles90AB_ok tiles90AC_ok
theorem tiles90_ok : tiles90.ok sector90 0 0 262144 x90 y90 = true := diagJoin (by decide +kernel) tiles90A_ok tiles90B_ok tiles90C_ok
theorem x106LLLRLR_ok : x106.left.left.left.right.left.right.ok sub120Knots samples sector106.left 20480 4096 = true := axisJoin x106.left.left.left.right.left.right x106LLLRLR_head x106LLLRLRL_ok x106LLLRLRR_ok
theorem x106LLLRL_ok : x106.left.left.left.right.left.ok sub120Knots samples sector106.left 16384 8192 = true := axisJoin x106.left.left.left.right.left x106LLLRL_head x106LLLRLL_ok x106LLLRLR_ok
theorem x106LLLRR_ok : x106.left.left.left.right.right.ok sub120Knots samples sector106.left 24576 8192 = true := axisJoin x106.left.left.left.right.right x106LLLRR_head x106LLLRRL_ok x106LLLRRR_ok
theorem x106LLLR_ok : x106.left.left.left.right.ok sub120Knots samples sector106.left 16384 16384 = true := axisJoin x106.left.left.left.right x106LLLR_head x106LLLRL_ok x106LLLRR_ok
theorem x106LLL_ok : x106.left.left.left.ok sub120Knots samples sector106.left 0 32768 = true := axisJoin x106.left.left.left x106LLL_head x106LLLL_ok x106LLLR_ok
theorem x106LLRL_ok : x106.left.left.right.left.ok sub120Knots samples sector106.left 32768 16384 = true := axisJoin x106.left.left.right.left x106LLRL_head x106LLRLL_ok x106LLRLR_ok
theorem x106LLRR_ok : x106.left.left.right.right.ok sub120Knots samples sector106.left 49152 16384 = true := axisJoin x106.left.left.right.right x106LLRR_head x106LLRRL_ok x106LLRRR_ok
theorem x106LLR_ok : x106.left.left.right.ok sub120Knots samples sector106.left 32768 32768 = true := axisJoin x106.left.left.right x106LLR_head x106LLRL_ok x106LLRR_ok
theorem x106LL_ok : x106.left.left.ok sub120Knots samples sector106.left 0 65536 = true := axisJoin x106.left.left x106LL_head x106LLL_ok x106LLR_ok
theorem x106LRLL_ok : x106.left.right.left.left.ok sub120Knots samples sector106.left 65536 16384 = true := axisJoin x106.left.right.left.left x106LRLL_head x106LRLLL_ok x106LRLLR_ok
theorem x106LRLR_ok : x106.left.right.left.right.ok sub120Knots samples sector106.left 81920 16384 = true := axisJoin x106.left.right.left.right x106LRLR_head x106LRLRL_ok x106LRLRR_ok
theorem x106LRL_ok : x106.left.right.left.ok sub120Knots samples sector106.left 65536 32768 = true := axisJoin x106.left.right.left x106LRL_head x106LRLL_ok x106LRLR_ok
theorem x106LRR_ok : x106.left.right.right.ok sub120Knots samples sector106.left 98304 32768 = true := axisJoin x106.left.right.right x106LRR_head x106LRRL_ok x106LRRR_ok
theorem x106LR_ok : x106.left.right.ok sub120Knots samples sector106.left 65536 65536 = true := axisJoin x106.left.right x106LR_head x106LRL_ok x106LRR_ok
theorem x106L_ok : x106.left.ok sub120Knots samples sector106.left 0 131072 = true := axisJoin x106.left x106L_head x106LL_ok x106LR_ok
theorem x106_ok : x106.ok sub120Knots samples sector106.left 0 262144 = true := axisJoin x106 x106_head x106L_ok x106R_ok
theorem y106LLLLRL_ok : y106.left.left.left.left.right.left.ok sub120Knots samples sector106.right 8192 4096 = true := axisJoin y106.left.left.left.left.right.left y106LLLLRL_head y106LLLLRLL_ok y106LLLLRLR_ok
theorem y106LLLLR_ok : y106.left.left.left.left.right.ok sub120Knots samples sector106.right 8192 8192 = true := axisJoin y106.left.left.left.left.right y106LLLLR_head y106LLLLRL_ok y106LLLLRR_ok
theorem y106LLLL_ok : y106.left.left.left.left.ok sub120Knots samples sector106.right 0 16384 = true := axisJoin y106.left.left.left.left y106LLLL_head y106LLLLL_ok y106LLLLR_ok
theorem y106LLLR_ok : y106.left.left.left.right.ok sub120Knots samples sector106.right 16384 16384 = true := axisJoin y106.left.left.left.right y106LLLR_head y106LLLRL_ok y106LLLRR_ok
theorem y106LLL_ok : y106.left.left.left.ok sub120Knots samples sector106.right 0 32768 = true := axisJoin y106.left.left.left y106LLL_head y106LLLL_ok y106LLLR_ok
theorem y106LLRL_ok : y106.left.left.right.left.ok sub120Knots samples sector106.right 32768 16384 = true := axisJoin y106.left.left.right.left y106LLRL_head y106LLRLL_ok y106LLRLR_ok
theorem y106LLR_ok : y106.left.left.right.ok sub120Knots samples sector106.right 32768 32768 = true := axisJoin y106.left.left.right y106LLR_head y106LLRL_ok y106LLRR_ok
theorem y106LL_ok : y106.left.left.ok sub120Knots samples sector106.right 0 65536 = true := axisJoin y106.left.left y106LL_head y106LLL_ok y106LLR_ok
theorem y106L_ok : y106.left.ok sub120Knots samples sector106.right 0 131072 = true := axisJoin y106.left y106L_head y106LL_ok y106LR_ok
theorem y106_ok : y106.ok sub120Knots samples sector106.right 0 262144 = true := axisJoin y106 y106_head y106L_ok y106R_ok
theorem tiles106AAAB_ok : tiles106AAAB.ok sector106 16384 0 16384 x106.left.left.left.right y106.left.left.left.left = true := fullJoin (by decide +kernel) tiles106AAABA_ok tiles106AAABB_ok tiles106AAABC_ok tiles106AAABD_ok
theorem tiles106AAA_ok : tiles106AAA.ok sector106 0 0 32768 x106.left.left.left y106.left.left.left = true := diagJoin (by decide +kernel) tiles106AAAA_ok tiles106AAAB_ok tiles106AAAC_ok
theorem tiles106AABD_ok : tiles106AABD.ok sector106 49152 16384 16384 x106.left.left.right.right y106.left.left.left.right = true := fullJoin (by decide +kernel) tiles106AABDA_ok tiles106AABDB_ok tiles106AABDC_ok tiles106AABDD_ok
theorem tiles106AAB_ok : tiles106AAB.ok sector106 32768 0 32768 x106.left.left.right y106.left.left.left = true := fullJoin (by decide +kernel) tiles106AABA_ok tiles106AABB_ok tiles106AABC_ok tiles106AABD_ok
theorem tiles106AA_ok : tiles106AA.ok sector106 0 0 65536 x106.left.left y106.left.left = true := diagJoin (by decide +kernel) tiles106AAA_ok tiles106AAB_ok tiles106AAC_ok
theorem tiles106ABBC_ok : tiles106ABBC.ok sector106 81920 32768 16384 x106.left.right.left.right y106.left.left.right.left = true := fullJoin (by decide +kernel) tiles106ABBCA_ok tiles106ABBCB_ok tiles106ABBCC_ok tiles106ABBCD_ok
theorem tiles106ABB_ok : tiles106ABB.ok sector106 65536 32768 32768 x106.left.right.left y106.left.left.right = true := fullJoin (by decide +kernel) tiles106ABBA_ok tiles106ABBB_ok tiles106ABBC_ok tiles106ABBD_ok
theorem tiles106ABD_ok : tiles106ABD.ok sector106 98304 32768 32768 x106.left.right.right y106.left.left.right = true := fullJoin (by decide +kernel) tiles106ABDA_ok tiles106ABDB_ok tiles106ABDC_ok tiles106ABDD_ok
theorem tiles106AB_ok : tiles106AB.ok sector106 65536 0 65536 x106.left.right y106.left.left = true := fullJoin (by decide +kernel) tiles106ABA_ok tiles106ABB_ok tiles106ABC_ok tiles106ABD_ok
theorem tiles106A_ok : tiles106A.ok sector106 0 0 131072 x106.left y106.left = true := diagJoin (by decide +kernel) tiles106AA_ok tiles106AB_ok tiles106AC_ok
theorem tiles106_ok : tiles106.ok sector106 0 0 262144 x106 y106 = true := diagJoin (by decide +kernel) tiles106A_ok tiles106B_ok tiles106C_ok
theorem x122LLLRLL_ok : x122.left.left.left.right.left.left.ok sub120Knots samples sector122.left 16384 4096 = true := axisJoin x122.left.left.left.right.left.left x122LLLRLL_head x122LLLRLLL_ok x122LLLRLLR_ok
theorem x122LLLRL_ok : x122.left.left.left.right.left.ok sub120Knots samples sector122.left 16384 8192 = true := axisJoin x122.left.left.left.right.left x122LLLRL_head x122LLLRLL_ok x122LLLRLR_ok
theorem x122LLLR_ok : x122.left.left.left.right.ok sub120Knots samples sector122.left 16384 16384 = true := axisJoin x122.left.left.left.right x122LLLR_head x122LLLRL_ok x122LLLRR_ok
theorem x122LLL_ok : x122.left.left.left.ok sub120Knots samples sector122.left 0 32768 = true := axisJoin x122.left.left.left x122LLL_head x122LLLL_ok x122LLLR_ok
theorem x122LLRL_ok : x122.left.left.right.left.ok sub120Knots samples sector122.left 32768 16384 = true := axisJoin x122.left.left.right.left x122LLRL_head x122LLRLL_ok x122LLRLR_ok
theorem x122LLRR_ok : x122.left.left.right.right.ok sub120Knots samples sector122.left 49152 16384 = true := axisJoin x122.left.left.right.right x122LLRR_head x122LLRRL_ok x122LLRRR_ok
theorem x122LLR_ok : x122.left.left.right.ok sub120Knots samples sector122.left 32768 32768 = true := axisJoin x122.left.left.right x122LLR_head x122LLRL_ok x122LLRR_ok
theorem x122LL_ok : x122.left.left.ok sub120Knots samples sector122.left 0 65536 = true := axisJoin x122.left.left x122LL_head x122LLL_ok x122LLR_ok
theorem x122LRLL_ok : x122.left.right.left.left.ok sub120Knots samples sector122.left 65536 16384 = true := axisJoin x122.left.right.left.left x122LRLL_head x122LRLLL_ok x122LRLLR_ok
theorem x122LRLR_ok : x122.left.right.left.right.ok sub120Knots samples sector122.left 81920 16384 = true := axisJoin x122.left.right.left.right x122LRLR_head x122LRLRL_ok x122LRLRR_ok
theorem x122LRL_ok : x122.left.right.left.ok sub120Knots samples sector122.left 65536 32768 = true := axisJoin x122.left.right.left x122LRL_head x122LRLL_ok x122LRLR_ok
theorem x122LR_ok : x122.left.right.ok sub120Knots samples sector122.left 65536 65536 = true := axisJoin x122.left.right x122LR_head x122LRL_ok x122LRR_ok
theorem x122L_ok : x122.left.ok sub120Knots samples sector122.left 0 131072 = true := axisJoin x122.left x122L_head x122LL_ok x122LR_ok
theorem x122_ok : x122.ok sub120Knots samples sector122.left 0 262144 = true := axisJoin x122 x122_head x122L_ok x122R_ok
theorem y122LLLLRL_ok : y122.left.left.left.left.right.left.ok sub120Knots samples sector122.right 8192 4096 = true := axisJoin y122.left.left.left.left.right.left y122LLLLRL_head y122LLLLRLL_ok y122LLLLRLR_ok
theorem y122LLLLR_ok : y122.left.left.left.left.right.ok sub120Knots samples sector122.right 8192 8192 = true := axisJoin y122.left.left.left.left.right y122LLLLR_head y122LLLLRL_ok y122LLLLRR_ok
theorem y122LLLL_ok : y122.left.left.left.left.ok sub120Knots samples sector122.right 0 16384 = true := axisJoin y122.left.left.left.left y122LLLL_head y122LLLLL_ok y122LLLLR_ok
theorem y122LLLR_ok : y122.left.left.left.right.ok sub120Knots samples sector122.right 16384 16384 = true := axisJoin y122.left.left.left.right y122LLLR_head y122LLLRL_ok y122LLLRR_ok
theorem y122LLL_ok : y122.left.left.left.ok sub120Knots samples sector122.right 0 32768 = true := axisJoin y122.left.left.left y122LLL_head y122LLLL_ok y122LLLR_ok
theorem y122LLRL_ok : y122.left.left.right.left.ok sub120Knots samples sector122.right 32768 16384 = true := axisJoin y122.left.left.right.left y122LLRL_head y122LLRLL_ok y122LLRLR_ok
theorem y122LLR_ok : y122.left.left.right.ok sub120Knots samples sector122.right 32768 32768 = true := axisJoin y122.left.left.right y122LLR_head y122LLRL_ok y122LLRR_ok
theorem y122LL_ok : y122.left.left.ok sub120Knots samples sector122.right 0 65536 = true := axisJoin y122.left.left y122LL_head y122LLL_ok y122LLR_ok
theorem y122L_ok : y122.left.ok sub120Knots samples sector122.right 0 131072 = true := axisJoin y122.left y122L_head y122LL_ok y122LR_ok
theorem y122_ok : y122.ok sub120Knots samples sector122.right 0 262144 = true := axisJoin y122 y122_head y122L_ok y122R_ok
theorem tiles122AAABB_ok : tiles122AAABB.ok sector122 16384 8192 8192 x122.left.left.left.right.left y122.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles122AAABBA_ok tiles122AAABBB_ok tiles122AAABBC_ok tiles122AAABBD_ok
theorem tiles122AAAB_ok : tiles122AAAB.ok sector122 16384 0 16384 x122.left.left.left.right y122.left.left.left.left = true := fullJoin (by decide +kernel) tiles122AAABA_ok tiles122AAABB_ok tiles122AAABC_ok tiles122AAABD_ok
theorem tiles122AAA_ok : tiles122AAA.ok sector122 0 0 32768 x122.left.left.left y122.left.left.left = true := diagJoin (by decide +kernel) tiles122AAAA_ok tiles122AAAB_ok tiles122AAAC_ok
theorem tiles122AABB_ok : tiles122AABB.ok sector122 32768 16384 16384 x122.left.left.right.left y122.left.left.left.right = true := fullJoin (by decide +kernel) tiles122AABBA_ok tiles122AABBB_ok tiles122AABBC_ok tiles122AABBD_ok
theorem tiles122AAB_ok : tiles122AAB.ok sector122 32768 0 32768 x122.left.left.right y122.left.left.left = true := fullJoin (by decide +kernel) tiles122AABA_ok tiles122AABB_ok tiles122AABC_ok tiles122AABD_ok
theorem tiles122AA_ok : tiles122AA.ok sector122 0 0 65536 x122.left.left y122.left.left = true := diagJoin (by decide +kernel) tiles122AAA_ok tiles122AAB_ok tiles122AAC_ok
theorem tiles122ABBA_ok : tiles122ABBA.ok sector122 65536 32768 16384 x122.left.right.left.left y122.left.left.right.left = true := fullJoin (by decide +kernel) tiles122ABBAA_ok tiles122ABBAB_ok tiles122ABBAC_ok tiles122ABBAD_ok
theorem tiles122ABB_ok : tiles122ABB.ok sector122 65536 32768 32768 x122.left.right.left y122.left.left.right = true := fullJoin (by decide +kernel) tiles122ABBA_ok tiles122ABBB_ok tiles122ABBC_ok tiles122ABBD_ok
theorem tiles122AB_ok : tiles122AB.ok sector122 65536 0 65536 x122.left.right y122.left.left = true := fullJoin (by decide +kernel) tiles122ABA_ok tiles122ABB_ok tiles122ABC_ok tiles122ABD_ok
theorem tiles122A_ok : tiles122A.ok sector122 0 0 131072 x122.left y122.left = true := diagJoin (by decide +kernel) tiles122AA_ok tiles122AB_ok tiles122AC_ok
theorem tiles122_ok : tiles122.ok sector122 0 0 262144 x122 y122 = true := diagJoin (by decide +kernel) tiles122A_ok tiles122B_ok tiles122C_ok
theorem x138LLLLRRR_ok : x138.left.left.left.left.right.right.right.ok sub120Knots samples sector138.left 14336 2048 = true := axisJoin x138.left.left.left.left.right.right.right x138LLLLRRR_head x138LLLLRRRL_ok x138LLLLRRRR_ok
theorem x138LLLLRR_ok : x138.left.left.left.left.right.right.ok sub120Knots samples sector138.left 12288 4096 = true := axisJoin x138.left.left.left.left.right.right x138LLLLRR_head x138LLLLRRL_ok x138LLLLRRR_ok
theorem x138LLLLR_ok : x138.left.left.left.left.right.ok sub120Knots samples sector138.left 8192 8192 = true := axisJoin x138.left.left.left.left.right x138LLLLR_head x138LLLLRL_ok x138LLLLRR_ok
theorem x138LLLL_ok : x138.left.left.left.left.ok sub120Knots samples sector138.left 0 16384 = true := axisJoin x138.left.left.left.left x138LLLL_head x138LLLLL_ok x138LLLLR_ok
theorem x138LLLRL_ok : x138.left.left.left.right.left.ok sub120Knots samples sector138.left 16384 8192 = true := axisJoin x138.left.left.left.right.left x138LLLRL_head x138LLLRLL_ok x138LLLRLR_ok
theorem x138LLLR_ok : x138.left.left.left.right.ok sub120Knots samples sector138.left 16384 16384 = true := axisJoin x138.left.left.left.right x138LLLR_head x138LLLRL_ok x138LLLRR_ok
theorem x138LLL_ok : x138.left.left.left.ok sub120Knots samples sector138.left 0 32768 = true := axisJoin x138.left.left.left x138LLL_head x138LLLL_ok x138LLLR_ok
theorem x138LLRL_ok : x138.left.left.right.left.ok sub120Knots samples sector138.left 32768 16384 = true := axisJoin x138.left.left.right.left x138LLRL_head x138LLRLL_ok x138LLRLR_ok
theorem x138LLRR_ok : x138.left.left.right.right.ok sub120Knots samples sector138.left 49152 16384 = true := axisJoin x138.left.left.right.right x138LLRR_head x138LLRRL_ok x138LLRRR_ok
theorem x138LLR_ok : x138.left.left.right.ok sub120Knots samples sector138.left 32768 32768 = true := axisJoin x138.left.left.right x138LLR_head x138LLRL_ok x138LLRR_ok
theorem x138LL_ok : x138.left.left.ok sub120Knots samples sector138.left 0 65536 = true := axisJoin x138.left.left x138LL_head x138LLL_ok x138LLR_ok
theorem x138LRLL_ok : x138.left.right.left.left.ok sub120Knots samples sector138.left 65536 16384 = true := axisJoin x138.left.right.left.left x138LRLL_head x138LRLLL_ok x138LRLLR_ok
theorem x138LRL_ok : x138.left.right.left.ok sub120Knots samples sector138.left 65536 32768 = true := axisJoin x138.left.right.left x138LRL_head x138LRLL_ok x138LRLR_ok
theorem x138LR_ok : x138.left.right.ok sub120Knots samples sector138.left 65536 65536 = true := axisJoin x138.left.right x138LR_head x138LRL_ok x138LRR_ok
theorem x138L_ok : x138.left.ok sub120Knots samples sector138.left 0 131072 = true := axisJoin x138.left x138L_head x138LL_ok x138LR_ok
theorem x138_ok : x138.ok sub120Knots samples sector138.left 0 262144 = true := axisJoin x138 x138_head x138L_ok x138R_ok
theorem y138LLLLRLR_ok : y138.left.left.left.left.right.left.right.ok sub120Knots samples sector138.right 10240 2048 = true := axisJoin y138.left.left.left.left.right.left.right y138LLLLRLR_head y138LLLLRLRL_ok y138LLLLRLRR_ok
theorem y138LLLLRL_ok : y138.left.left.left.left.right.left.ok sub120Knots samples sector138.right 8192 4096 = true := axisJoin y138.left.left.left.left.right.left y138LLLLRL_head y138LLLLRLL_ok y138LLLLRLR_ok
theorem y138LLLLR_ok : y138.left.left.left.left.right.ok sub120Knots samples sector138.right 8192 8192 = true := axisJoin y138.left.left.left.left.right y138LLLLR_head y138LLLLRL_ok y138LLLLRR_ok
theorem y138LLLL_ok : y138.left.left.left.left.ok sub120Knots samples sector138.right 0 16384 = true := axisJoin y138.left.left.left.left y138LLLL_head y138LLLLL_ok y138LLLLR_ok
theorem y138LLLR_ok : y138.left.left.left.right.ok sub120Knots samples sector138.right 16384 16384 = true := axisJoin y138.left.left.left.right y138LLLR_head y138LLLRL_ok y138LLLRR_ok
theorem y138LLL_ok : y138.left.left.left.ok sub120Knots samples sector138.right 0 32768 = true := axisJoin y138.left.left.left y138LLL_head y138LLLL_ok y138LLLR_ok
theorem y138LLRL_ok : y138.left.left.right.left.ok sub120Knots samples sector138.right 32768 16384 = true := axisJoin y138.left.left.right.left y138LLRL_head y138LLRLL_ok y138LLRLR_ok
theorem y138LLRR_ok : y138.left.left.right.right.ok sub120Knots samples sector138.right 49152 16384 = true := axisJoin y138.left.left.right.right y138LLRR_head y138LLRRL_ok y138LLRRR_ok
theorem y138LLR_ok : y138.left.left.right.ok sub120Knots samples sector138.right 32768 32768 = true := axisJoin y138.left.left.right y138LLR_head y138LLRL_ok y138LLRR_ok
theorem y138LL_ok : y138.left.left.ok sub120Knots samples sector138.right 0 65536 = true := axisJoin y138.left.left y138LL_head y138LLL_ok y138LLR_ok
theorem y138L_ok : y138.left.ok sub120Knots samples sector138.right 0 131072 = true := axisJoin y138.left y138L_head y138LL_ok y138LR_ok
theorem y138_ok : y138.ok sub120Knots samples sector138.right 0 262144 = true := axisJoin y138 y138_head y138L_ok y138R_ok
theorem tiles138AAAACB_ok : tiles138AAAACB.ok sector138 12288 8192 4096 x138.left.left.left.left.right.right y138.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles138AAAACBA_ok tiles138AAAACBB_ok tiles138AAAACBC_ok tiles138AAAACBD_ok
theorem tiles138AAAAC_ok : tiles138AAAAC.ok sector138 8192 8192 8192 x138.left.left.left.left.right y138.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles138AAAACA_ok tiles138AAAACB_ok tiles138AAAACC_ok
theorem tiles138AAAA_ok : tiles138AAAA.ok sector138 0 0 16384 x138.left.left.left.left y138.left.left.left.left = true := diagJoin (by decide +kernel) tiles138AAAAA_ok tiles138AAAAB_ok tiles138AAAAC_ok
theorem tiles138AAA_ok : tiles138AAA.ok sector138 0 0 32768 x138.left.left.left y138.left.left.left = true := diagJoin (by decide +kernel) tiles138AAAA_ok tiles138AAAB_ok tiles138AAAC_ok
theorem tiles138AABB_ok : tiles138AABB.ok sector138 32768 16384 16384 x138.left.left.right.left y138.left.left.left.right = true := fullJoin (by decide +kernel) tiles138AABBA_ok tiles138AABBB_ok tiles138AABBC_ok tiles138AABBD_ok
theorem tiles138AAB_ok : tiles138AAB.ok sector138 32768 0 32768 x138.left.left.right y138.left.left.left = true := fullJoin (by decide +kernel) tiles138AABA_ok tiles138AABB_ok tiles138AABC_ok tiles138AABD_ok
theorem tiles138AACB_ok : tiles138AACB.ok sector138 49152 32768 16384 x138.left.left.right.right y138.left.left.right.left = true := fullJoin (by decide +kernel) tiles138AACBA_ok tiles138AACBB_ok tiles138AACBC_ok tiles138AACBD_ok
theorem tiles138AAC_ok : tiles138AAC.ok sector138 32768 32768 32768 x138.left.left.right y138.left.left.right = true := diagJoin (by decide +kernel) tiles138AACA_ok tiles138AACB_ok tiles138AACC_ok
theorem tiles138AA_ok : tiles138AA.ok sector138 0 0 65536 x138.left.left y138.left.left = true := diagJoin (by decide +kernel) tiles138AAA_ok tiles138AAB_ok tiles138AAC_ok
theorem tiles138ABB_ok : tiles138ABB.ok sector138 65536 32768 32768 x138.left.right.left y138.left.left.right = true := fullJoin (by decide +kernel) tiles138ABBA_ok tiles138ABBB_ok tiles138ABBC_ok tiles138ABBD_ok
theorem tiles138AB_ok : tiles138AB.ok sector138 65536 0 65536 x138.left.right y138.left.left = true := fullJoin (by decide +kernel) tiles138ABA_ok tiles138ABB_ok tiles138ABC_ok tiles138ABD_ok
theorem tiles138A_ok : tiles138A.ok sector138 0 0 131072 x138.left y138.left = true := diagJoin (by decide +kernel) tiles138AA_ok tiles138AB_ok tiles138AC_ok
theorem tiles138_ok : tiles138.ok sector138 0 0 262144 x138 y138 = true := diagJoin (by decide +kernel) tiles138A_ok tiles138B_ok tiles138C_ok
theorem x154LLLLL_ok : x154.left.left.left.left.left.ok sub120Knots samples sector154.left 0 8192 = true := axisJoin x154.left.left.left.left.left x154LLLLL_head x154LLLLLL_ok x154LLLLLR_ok
theorem x154LLLLRRL_ok : x154.left.left.left.left.right.right.left.ok sub120Knots samples sector154.left 12288 2048 = true := axisJoin x154.left.left.left.left.right.right.left x154LLLLRRL_head x154LLLLRRLL_ok x154LLLLRRLR_ok
theorem x154LLLLRR_ok : x154.left.left.left.left.right.right.ok sub120Knots samples sector154.left 12288 4096 = true := axisJoin x154.left.left.left.left.right.right x154LLLLRR_head x154LLLLRRL_ok x154LLLLRRR_ok
theorem x154LLLLR_ok : x154.left.left.left.left.right.ok sub120Knots samples sector154.left 8192 8192 = true := axisJoin x154.left.left.left.left.right x154LLLLR_head x154LLLLRL_ok x154LLLLRR_ok
theorem x154LLLL_ok : x154.left.left.left.left.ok sub120Knots samples sector154.left 0 16384 = true := axisJoin x154.left.left.left.left x154LLLL_head x154LLLLL_ok x154LLLLR_ok
theorem x154LLLRL_ok : x154.left.left.left.right.left.ok sub120Knots samples sector154.left 16384 8192 = true := axisJoin x154.left.left.left.right.left x154LLLRL_head x154LLLRLL_ok x154LLLRLR_ok
theorem x154LLLR_ok : x154.left.left.left.right.ok sub120Knots samples sector154.left 16384 16384 = true := axisJoin x154.left.left.left.right x154LLLR_head x154LLLRL_ok x154LLLRR_ok
theorem x154LLL_ok : x154.left.left.left.ok sub120Knots samples sector154.left 0 32768 = true := axisJoin x154.left.left.left x154LLL_head x154LLLL_ok x154LLLR_ok
theorem x154LLRLR_ok : x154.left.left.right.left.right.ok sub120Knots samples sector154.left 40960 8192 = true := axisJoin x154.left.left.right.left.right x154LLRLR_head x154LLRLRL_ok x154LLRLRR_ok
theorem x154LLRL_ok : x154.left.left.right.left.ok sub120Knots samples sector154.left 32768 16384 = true := axisJoin x154.left.left.right.left x154LLRL_head x154LLRLL_ok x154LLRLR_ok
theorem x154LLRR_ok : x154.left.left.right.right.ok sub120Knots samples sector154.left 49152 16384 = true := axisJoin x154.left.left.right.right x154LLRR_head x154LLRRL_ok x154LLRRR_ok
theorem x154LLR_ok : x154.left.left.right.ok sub120Knots samples sector154.left 32768 32768 = true := axisJoin x154.left.left.right x154LLR_head x154LLRL_ok x154LLRR_ok
theorem x154LL_ok : x154.left.left.ok sub120Knots samples sector154.left 0 65536 = true := axisJoin x154.left.left x154LL_head x154LLL_ok x154LLR_ok
theorem x154LRLL_ok : x154.left.right.left.left.ok sub120Knots samples sector154.left 65536 16384 = true := axisJoin x154.left.right.left.left x154LRLL_head x154LRLLL_ok x154LRLLR_ok
theorem x154LRL_ok : x154.left.right.left.ok sub120Knots samples sector154.left 65536 32768 = true := axisJoin x154.left.right.left x154LRL_head x154LRLL_ok x154LRLR_ok
theorem x154LR_ok : x154.left.right.ok sub120Knots samples sector154.left 65536 65536 = true := axisJoin x154.left.right x154LR_head x154LRL_ok x154LRR_ok
theorem x154L_ok : x154.left.ok sub120Knots samples sector154.left 0 131072 = true := axisJoin x154.left x154L_head x154LL_ok x154LR_ok
theorem x154_ok : x154.ok sub120Knots samples sector154.left 0 262144 = true := axisJoin x154 x154_head x154L_ok x154R_ok
theorem y154LLLLL_ok : y154.left.left.left.left.left.ok sub120Knots samples sector154.right 0 8192 = true := axisJoin y154.left.left.left.left.left y154LLLLL_head y154LLLLLL_ok y154LLLLLR_ok
theorem y154LLLLRLR_ok : y154.left.left.left.left.right.left.right.ok sub120Knots samples sector154.right 10240 2048 = true := axisJoin y154.left.left.left.left.right.left.right y154LLLLRLR_head y154LLLLRLRL_ok y154LLLLRLRR_ok
theorem y154LLLLRL_ok : y154.left.left.left.left.right.left.ok sub120Knots samples sector154.right 8192 4096 = true := axisJoin y154.left.left.left.left.right.left y154LLLLRL_head y154LLLLRLL_ok y154LLLLRLR_ok
theorem y154LLLLR_ok : y154.left.left.left.left.right.ok sub120Knots samples sector154.right 8192 8192 = true := axisJoin y154.left.left.left.left.right y154LLLLR_head y154LLLLRL_ok y154LLLLRR_ok
theorem y154LLLL_ok : y154.left.left.left.left.ok sub120Knots samples sector154.right 0 16384 = true := axisJoin y154.left.left.left.left y154LLLL_head y154LLLLL_ok y154LLLLR_ok
theorem y154LLLRL_ok : y154.left.left.left.right.left.ok sub120Knots samples sector154.right 16384 8192 = true := axisJoin y154.left.left.left.right.left y154LLLRL_head y154LLLRLL_ok y154LLLRLR_ok
theorem y154LLLR_ok : y154.left.left.left.right.ok sub120Knots samples sector154.right 16384 16384 = true := axisJoin y154.left.left.left.right y154LLLR_head y154LLLRL_ok y154LLLRR_ok
theorem y154LLL_ok : y154.left.left.left.ok sub120Knots samples sector154.right 0 32768 = true := axisJoin y154.left.left.left y154LLL_head y154LLLL_ok y154LLLR_ok
theorem y154LLRL_ok : y154.left.left.right.left.ok sub120Knots samples sector154.right 32768 16384 = true := axisJoin y154.left.left.right.left y154LLRL_head y154LLRLL_ok y154LLRLR_ok
theorem y154LLRR_ok : y154.left.left.right.right.ok sub120Knots samples sector154.right 49152 16384 = true := axisJoin y154.left.left.right.right y154LLRR_head y154LLRRL_ok y154LLRRR_ok
theorem y154LLR_ok : y154.left.left.right.ok sub120Knots samples sector154.right 32768 32768 = true := axisJoin y154.left.left.right y154LLR_head y154LLRL_ok y154LLRR_ok
theorem y154LL_ok : y154.left.left.ok sub120Knots samples sector154.right 0 65536 = true := axisJoin y154.left.left y154LL_head y154LLL_ok y154LLR_ok
theorem y154L_ok : y154.left.ok sub120Knots samples sector154.right 0 131072 = true := axisJoin y154.left y154L_head y154LL_ok y154LR_ok
theorem y154_ok : y154.ok sub120Knots samples sector154.right 0 262144 = true := axisJoin y154 y154_head y154L_ok y154R_ok
theorem tiles154AAAAC_ok : tiles154AAAAC.ok sector154 8192 8192 8192 x154.left.left.left.left.right y154.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles154AAAACA_ok tiles154AAAACB_ok tiles154AAAACC_ok
theorem tiles154AAAA_ok : tiles154AAAA.ok sector154 0 0 16384 x154.left.left.left.left y154.left.left.left.left = true := diagJoin (by decide +kernel) tiles154AAAAA_ok tiles154AAAAB_ok tiles154AAAAC_ok
theorem tiles154AAAC_ok : tiles154AAAC.ok sector154 16384 16384 16384 x154.left.left.left.right y154.left.left.left.right = true := diagJoin (by decide +kernel) tiles154AAACA_ok tiles154AAACB_ok tiles154AAACC_ok
theorem tiles154AAA_ok : tiles154AAA.ok sector154 0 0 32768 x154.left.left.left y154.left.left.left = true := diagJoin (by decide +kernel) tiles154AAAA_ok tiles154AAAB_ok tiles154AAAC_ok
theorem tiles154AACA_ok : tiles154AACA.ok sector154 32768 32768 16384 x154.left.left.right.left y154.left.left.right.left = true := diagJoin (by decide +kernel) tiles154AACAA_ok tiles154AACAB_ok tiles154AACAC_ok
theorem tiles154AAC_ok : tiles154AAC.ok sector154 32768 32768 32768 x154.left.left.right y154.left.left.right = true := diagJoin (by decide +kernel) tiles154AACA_ok tiles154AACB_ok tiles154AACC_ok
theorem tiles154AA_ok : tiles154AA.ok sector154 0 0 65536 x154.left.left y154.left.left = true := diagJoin (by decide +kernel) tiles154AAA_ok tiles154AAB_ok tiles154AAC_ok
theorem tiles154ABBB_ok : tiles154ABBB.ok sector154 65536 49152 16384 x154.left.right.left.left y154.left.left.right.right = true := fullJoin (by decide +kernel) tiles154ABBBA_ok tiles154ABBBB_ok tiles154ABBBC_ok tiles154ABBBD_ok
theorem tiles154ABB_ok : tiles154ABB.ok sector154 65536 32768 32768 x154.left.right.left y154.left.left.right = true := fullJoin (by decide +kernel) tiles154ABBA_ok tiles154ABBB_ok tiles154ABBC_ok tiles154ABBD_ok
theorem tiles154AB_ok : tiles154AB.ok sector154 65536 0 65536 x154.left.right y154.left.left = true := fullJoin (by decide +kernel) tiles154ABA_ok tiles154ABB_ok tiles154ABC_ok tiles154ABD_ok
theorem tiles154A_ok : tiles154A.ok sector154 0 0 131072 x154.left y154.left = true := diagJoin (by decide +kernel) tiles154AA_ok tiles154AB_ok tiles154AC_ok
theorem tiles154_ok : tiles154.ok sector154 0 0 262144 x154 y154 = true := diagJoin (by decide +kernel) tiles154A_ok tiles154B_ok tiles154C_ok
end PerdewSunFx.Sub120
