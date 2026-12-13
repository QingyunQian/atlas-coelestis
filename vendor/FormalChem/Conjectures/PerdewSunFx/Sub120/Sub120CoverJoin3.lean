import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk3
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk17
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk33
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk49
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk65
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk81
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk94
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk110
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk126
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk142
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk158

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x19L_ok : x19.left.ok sub120Knots samples sector19.left 0 131072 = true := axisJoin x19.left x19L_head x19LL_ok x19LR_ok
theorem x19_ok : x19.ok sub120Knots samples sector19.left 0 262144 = true := axisJoin x19 x19_head x19L_ok x19R_ok
theorem tiles19_ok : tiles19.ok sector19 0 0 262144 x19 y19 = true := diagJoin (by decide +kernel) tiles19A_ok tiles19B_ok tiles19C_ok
theorem x35LR_ok : x35.left.right.ok sub120Knots samples sector35.left 65536 65536 = true := axisJoin x35.left.right x35LR_head x35LRL_ok x35LRR_ok
theorem x35L_ok : x35.left.ok sub120Knots samples sector35.left 0 131072 = true := axisJoin x35.left x35L_head x35LL_ok x35LR_ok
theorem x35_ok : x35.ok sub120Knots samples sector35.left 0 262144 = true := axisJoin x35 x35_head x35L_ok x35R_ok
theorem tiles35AB_ok : tiles35AB.ok sector35 65536 0 65536 x35.left.right y35.left.left = true := fullJoin (by decide +kernel) tiles35ABA_ok tiles35ABB_ok tiles35ABC_ok tiles35ABD_ok
theorem tiles35A_ok : tiles35A.ok sector35 0 0 131072 x35.left y35.left = true := diagJoin (by decide +kernel) tiles35AA_ok tiles35AB_ok tiles35AC_ok
theorem tiles35_ok : tiles35.ok sector35 0 0 262144 x35 y35 = true := diagJoin (by decide +kernel) tiles35A_ok tiles35B_ok tiles35C_ok
theorem x51LL_ok : x51.left.left.ok sub120Knots samples sector51.left 0 65536 = true := axisJoin x51.left.left x51LL_head x51LLL_ok x51LLR_ok
theorem x51LRL_ok : x51.left.right.left.ok sub120Knots samples sector51.left 65536 32768 = true := axisJoin x51.left.right.left x51LRL_head x51LRLL_ok x51LRLR_ok
theorem x51LRR_ok : x51.left.right.right.ok sub120Knots samples sector51.left 98304 32768 = true := axisJoin x51.left.right.right x51LRR_head x51LRRL_ok x51LRRR_ok
theorem x51LR_ok : x51.left.right.ok sub120Knots samples sector51.left 65536 65536 = true := axisJoin x51.left.right x51LR_head x51LRL_ok x51LRR_ok
theorem x51L_ok : x51.left.ok sub120Knots samples sector51.left 0 131072 = true := axisJoin x51.left x51L_head x51LL_ok x51LR_ok
theorem x51_ok : x51.ok sub120Knots samples sector51.left 0 262144 = true := axisJoin x51 x51_head x51L_ok x51R_ok
theorem y51LLL_ok : y51.left.left.left.ok sub120Knots samples sector51.right 0 32768 = true := axisJoin y51.left.left.left y51LLL_head y51LLLL_ok y51LLLR_ok
theorem y51LL_ok : y51.left.left.ok sub120Knots samples sector51.right 0 65536 = true := axisJoin y51.left.left y51LL_head y51LLL_ok y51LLR_ok
theorem y51L_ok : y51.left.ok sub120Knots samples sector51.right 0 131072 = true := axisJoin y51.left y51L_head y51LL_ok y51LR_ok
theorem y51_ok : y51.ok sub120Knots samples sector51.right 0 262144 = true := axisJoin y51 y51_head y51L_ok y51R_ok
theorem tiles51AB_ok : tiles51AB.ok sector51 65536 0 65536 x51.left.right y51.left.left = true := fullJoin (by decide +kernel) tiles51ABA_ok tiles51ABB_ok tiles51ABC_ok tiles51ABD_ok
theorem tiles51A_ok : tiles51A.ok sector51 0 0 131072 x51.left y51.left = true := diagJoin (by decide +kernel) tiles51AA_ok tiles51AB_ok tiles51AC_ok
theorem tiles51_ok : tiles51.ok sector51 0 0 262144 x51 y51 = true := diagJoin (by decide +kernel) tiles51A_ok tiles51B_ok tiles51C_ok
theorem x67LLR_ok : x67.left.left.right.ok sub120Knots samples sector67.left 32768 32768 = true := axisJoin x67.left.left.right x67LLR_head x67LLRL_ok x67LLRR_ok
theorem x67LL_ok : x67.left.left.ok sub120Knots samples sector67.left 0 65536 = true := axisJoin x67.left.left x67LL_head x67LLL_ok x67LLR_ok
theorem x67LRL_ok : x67.left.right.left.ok sub120Knots samples sector67.left 65536 32768 = true := axisJoin x67.left.right.left x67LRL_head x67LRLL_ok x67LRLR_ok
theorem x67LRR_ok : x67.left.right.right.ok sub120Knots samples sector67.left 98304 32768 = true := axisJoin x67.left.right.right x67LRR_head x67LRRL_ok x67LRRR_ok
theorem x67LR_ok : x67.left.right.ok sub120Knots samples sector67.left 65536 65536 = true := axisJoin x67.left.right x67LR_head x67LRL_ok x67LRR_ok
theorem x67L_ok : x67.left.ok sub120Knots samples sector67.left 0 131072 = true := axisJoin x67.left x67L_head x67LL_ok x67LR_ok
theorem x67_ok : x67.ok sub120Knots samples sector67.left 0 262144 = true := axisJoin x67 x67_head x67L_ok x67R_ok
theorem y67LLL_ok : y67.left.left.left.ok sub120Knots samples sector67.right 0 32768 = true := axisJoin y67.left.left.left y67LLL_head y67LLLL_ok y67LLLR_ok
theorem y67LL_ok : y67.left.left.ok sub120Knots samples sector67.right 0 65536 = true := axisJoin y67.left.left y67LL_head y67LLL_ok y67LLR_ok
theorem y67L_ok : y67.left.ok sub120Knots samples sector67.right 0 131072 = true := axisJoin y67.left y67L_head y67LL_ok y67LR_ok
theorem y67_ok : y67.ok sub120Knots samples sector67.right 0 262144 = true := axisJoin y67 y67_head y67L_ok y67R_ok
theorem tiles67AA_ok : tiles67AA.ok sector67 0 0 65536 x67.left.left y67.left.left = true := diagJoin (by decide +kernel) tiles67AAA_ok tiles67AAB_ok tiles67AAC_ok
theorem tiles67AB_ok : tiles67AB.ok sector67 65536 0 65536 x67.left.right y67.left.left = true := fullJoin (by decide +kernel) tiles67ABA_ok tiles67ABB_ok tiles67ABC_ok tiles67ABD_ok
theorem tiles67A_ok : tiles67A.ok sector67 0 0 131072 x67.left y67.left = true := diagJoin (by decide +kernel) tiles67AA_ok tiles67AB_ok tiles67AC_ok
theorem tiles67_ok : tiles67.ok sector67 0 0 262144 x67 y67 = true := diagJoin (by decide +kernel) tiles67A_ok tiles67B_ok tiles67C_ok
theorem x83LLRL_ok : x83.left.left.right.left.ok sub120Knots samples sector83.left 32768 16384 = true := axisJoin x83.left.left.right.left x83LLRL_head x83LLRLL_ok x83LLRLR_ok
theorem x83LLR_ok : x83.left.left.right.ok sub120Knots samples sector83.left 32768 32768 = true := axisJoin x83.left.left.right x83LLR_head x83LLRL_ok x83LLRR_ok
theorem x83LL_ok : x83.left.left.ok sub120Knots samples sector83.left 0 65536 = true := axisJoin x83.left.left x83LL_head x83LLL_ok x83LLR_ok
theorem x83LRLR_ok : x83.left.right.left.right.ok sub120Knots samples sector83.left 81920 16384 = true := axisJoin x83.left.right.left.right x83LRLR_head x83LRLRL_ok x83LRLRR_ok
theorem x83LRL_ok : x83.left.right.left.ok sub120Knots samples sector83.left 65536 32768 = true := axisJoin x83.left.right.left x83LRL_head x83LRLL_ok x83LRLR_ok
theorem x83LRRL_ok : x83.left.right.right.left.ok sub120Knots samples sector83.left 98304 16384 = true := axisJoin x83.left.right.right.left x83LRRL_head x83LRRLL_ok x83LRRLR_ok
theorem x83LRR_ok : x83.left.right.right.ok sub120Knots samples sector83.left 98304 32768 = true := axisJoin x83.left.right.right x83LRR_head x83LRRL_ok x83LRRR_ok
theorem x83LR_ok : x83.left.right.ok sub120Knots samples sector83.left 65536 65536 = true := axisJoin x83.left.right x83LR_head x83LRL_ok x83LRR_ok
theorem x83L_ok : x83.left.ok sub120Knots samples sector83.left 0 131072 = true := axisJoin x83.left x83L_head x83LL_ok x83LR_ok
theorem x83_ok : x83.ok sub120Knots samples sector83.left 0 262144 = true := axisJoin x83 x83_head x83L_ok x83R_ok
theorem y83LLL_ok : y83.left.left.left.ok sub120Knots samples sector83.right 0 32768 = true := axisJoin y83.left.left.left y83LLL_head y83LLLL_ok y83LLLR_ok
theorem y83LL_ok : y83.left.left.ok sub120Knots samples sector83.right 0 65536 = true := axisJoin y83.left.left y83LL_head y83LLL_ok y83LLR_ok
theorem y83L_ok : y83.left.ok sub120Knots samples sector83.right 0 131072 = true := axisJoin y83.left y83L_head y83LL_ok y83LR_ok
theorem y83_ok : y83.ok sub120Knots samples sector83.right 0 262144 = true := axisJoin y83 y83_head y83L_ok y83R_ok
theorem tiles83AAB_ok : tiles83AAB.ok sector83 32768 0 32768 x83.left.left.right y83.left.left.left = true := fullJoin (by decide +kernel) tiles83AABA_ok tiles83AABB_ok tiles83AABC_ok tiles83AABD_ok
theorem tiles83AA_ok : tiles83AA.ok sector83 0 0 65536 x83.left.left y83.left.left = true := diagJoin (by decide +kernel) tiles83AAA_ok tiles83AAB_ok tiles83AAC_ok
theorem tiles83ABAD_ok : tiles83ABAD.ok sector83 81920 16384 16384 x83.left.right.left.right y83.left.left.left.right = true := fullJoin (by decide +kernel) tiles83ABADA_ok tiles83ABADB_ok tiles83ABADC_ok tiles83ABADD_ok
theorem tiles83ABA_ok : tiles83ABA.ok sector83 65536 0 32768 x83.left.right.left y83.left.left.left = true := fullJoin (by decide +kernel) tiles83ABAA_ok tiles83ABAB_ok tiles83ABAC_ok tiles83ABAD_ok
theorem tiles83AB_ok : tiles83AB.ok sector83 65536 0 65536 x83.left.right y83.left.left = true := fullJoin (by decide +kernel) tiles83ABA_ok tiles83ABB_ok tiles83ABC_ok tiles83ABD_ok
theorem tiles83A_ok : tiles83A.ok sector83 0 0 131072 x83.left y83.left = true := diagJoin (by decide +kernel) tiles83AA_ok tiles83AB_ok tiles83AC_ok
theorem tiles83_ok : tiles83.ok sector83 0 0 262144 x83 y83 = true := diagJoin (by decide +kernel) tiles83A_ok tiles83B_ok tiles83C_ok
theorem x99LLLRRL_ok : x99.left.left.left.right.right.left.ok sub120Knots samples sector99.left 24576 4096 = true := axisJoin x99.left.left.left.right.right.left x99LLLRRL_head x99LLLRRLL_ok x99LLLRRLR_ok
theorem x99LLLRR_ok : x99.left.left.left.right.right.ok sub120Knots samples sector99.left 24576 8192 = true := axisJoin x99.left.left.left.right.right x99LLLRR_head x99LLLRRL_ok x99LLLRRR_ok
theorem x99LLLR_ok : x99.left.left.left.right.ok sub120Knots samples sector99.left 16384 16384 = true := axisJoin x99.left.left.left.right x99LLLR_head x99LLLRL_ok x99LLLRR_ok
theorem x99LLL_ok : x99.left.left.left.ok sub120Knots samples sector99.left 0 32768 = true := axisJoin x99.left.left.left x99LLL_head x99LLLL_ok x99LLLR_ok
theorem x99LLRL_ok : x99.left.left.right.left.ok sub120Knots samples sector99.left 32768 16384 = true := axisJoin x99.left.left.right.left x99LLRL_head x99LLRLL_ok x99LLRLR_ok
theorem x99LLRR_ok : x99.left.left.right.right.ok sub120Knots samples sector99.left 49152 16384 = true := axisJoin x99.left.left.right.right x99LLRR_head x99LLRRL_ok x99LLRRR_ok
theorem x99LLR_ok : x99.left.left.right.ok sub120Knots samples sector99.left 32768 32768 = true := axisJoin x99.left.left.right x99LLR_head x99LLRL_ok x99LLRR_ok
theorem x99LL_ok : x99.left.left.ok sub120Knots samples sector99.left 0 65536 = true := axisJoin x99.left.left x99LL_head x99LLL_ok x99LLR_ok
theorem x99LRLL_ok : x99.left.right.left.left.ok sub120Knots samples sector99.left 65536 16384 = true := axisJoin x99.left.right.left.left x99LRLL_head x99LRLLL_ok x99LRLLR_ok
theorem x99LRLR_ok : x99.left.right.left.right.ok sub120Knots samples sector99.left 81920 16384 = true := axisJoin x99.left.right.left.right x99LRLR_head x99LRLRL_ok x99LRLRR_ok
theorem x99LRL_ok : x99.left.right.left.ok sub120Knots samples sector99.left 65536 32768 = true := axisJoin x99.left.right.left x99LRL_head x99LRLL_ok x99LRLR_ok
theorem x99LRRLL_ok : x99.left.right.right.left.left.ok sub120Knots samples sector99.left 98304 8192 = true := axisJoin x99.left.right.right.left.left x99LRRLL_head x99LRRLLL_ok x99LRRLLR_ok
theorem x99LRRL_ok : x99.left.right.right.left.ok sub120Knots samples sector99.left 98304 16384 = true := axisJoin x99.left.right.right.left x99LRRL_head x99LRRLL_ok x99LRRLR_ok
theorem x99LRR_ok : x99.left.right.right.ok sub120Knots samples sector99.left 98304 32768 = true := axisJoin x99.left.right.right x99LRR_head x99LRRL_ok x99LRRR_ok
theorem x99LR_ok : x99.left.right.ok sub120Knots samples sector99.left 65536 65536 = true := axisJoin x99.left.right x99LR_head x99LRL_ok x99LRR_ok
theorem x99L_ok : x99.left.ok sub120Knots samples sector99.left 0 131072 = true := axisJoin x99.left x99L_head x99LL_ok x99LR_ok
theorem x99_ok : x99.ok sub120Knots samples sector99.left 0 262144 = true := axisJoin x99 x99_head x99L_ok x99R_ok
theorem y99LLLLRL_ok : y99.left.left.left.left.right.left.ok sub120Knots samples sector99.right 8192 4096 = true := axisJoin y99.left.left.left.left.right.left y99LLLLRL_head y99LLLLRLL_ok y99LLLLRLR_ok
theorem y99LLLLR_ok : y99.left.left.left.left.right.ok sub120Knots samples sector99.right 8192 8192 = true := axisJoin y99.left.left.left.left.right y99LLLLR_head y99LLLLRL_ok y99LLLLRR_ok
theorem y99LLLL_ok : y99.left.left.left.left.ok sub120Knots samples sector99.right 0 16384 = true := axisJoin y99.left.left.left.left y99LLLL_head y99LLLLL_ok y99LLLLR_ok
theorem y99LLLR_ok : y99.left.left.left.right.ok sub120Knots samples sector99.right 16384 16384 = true := axisJoin y99.left.left.left.right y99LLLR_head y99LLLRL_ok y99LLLRR_ok
theorem y99LLL_ok : y99.left.left.left.ok sub120Knots samples sector99.right 0 32768 = true := axisJoin y99.left.left.left y99LLL_head y99LLLL_ok y99LLLR_ok
theorem y99LLRL_ok : y99.left.left.right.left.ok sub120Knots samples sector99.right 32768 16384 = true := axisJoin y99.left.left.right.left y99LLRL_head y99LLRLL_ok y99LLRLR_ok
theorem y99LLR_ok : y99.left.left.right.ok sub120Knots samples sector99.right 32768 32768 = true := axisJoin y99.left.left.right y99LLR_head y99LLRL_ok y99LLRR_ok
theorem y99LL_ok : y99.left.left.ok sub120Knots samples sector99.right 0 65536 = true := axisJoin y99.left.left y99LL_head y99LLL_ok y99LLR_ok
theorem y99L_ok : y99.left.ok sub120Knots samples sector99.right 0 131072 = true := axisJoin y99.left y99L_head y99LL_ok y99LR_ok
theorem y99_ok : y99.ok sub120Knots samples sector99.right 0 262144 = true := axisJoin y99 y99_head y99L_ok y99R_ok
theorem tiles99AAABD_ok : tiles99AAABD.ok sector99 24576 8192 8192 x99.left.left.left.right.right y99.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles99AAABDA_ok tiles99AAABDB_ok tiles99AAABDC_ok tiles99AAABDD_ok
theorem tiles99AAAB_ok : tiles99AAAB.ok sector99 16384 0 16384 x99.left.left.left.right y99.left.left.left.left = true := fullJoin (by decide +kernel) tiles99AAABA_ok tiles99AAABB_ok tiles99AAABC_ok tiles99AAABD_ok
theorem tiles99AAA_ok : tiles99AAA.ok sector99 0 0 32768 x99.left.left.left y99.left.left.left = true := diagJoin (by decide +kernel) tiles99AAAA_ok tiles99AAAB_ok tiles99AAAC_ok
theorem tiles99AABD_ok : tiles99AABD.ok sector99 49152 16384 16384 x99.left.left.right.right y99.left.left.left.right = true := fullJoin (by decide +kernel) tiles99AABDA_ok tiles99AABDB_ok tiles99AABDC_ok tiles99AABDD_ok
theorem tiles99AAB_ok : tiles99AAB.ok sector99 32768 0 32768 x99.left.left.right y99.left.left.left = true := fullJoin (by decide +kernel) tiles99AABA_ok tiles99AABB_ok tiles99AABC_ok tiles99AABD_ok
theorem tiles99AA_ok : tiles99AA.ok sector99 0 0 65536 x99.left.left y99.left.left = true := diagJoin (by decide +kernel) tiles99AAA_ok tiles99AAB_ok tiles99AAC_ok
theorem tiles99ABAB_ok : tiles99ABAB.ok sector99 65536 16384 16384 x99.left.right.left.left y99.left.left.left.right = true := fullJoin (by decide +kernel) tiles99ABABA_ok tiles99ABABB_ok tiles99ABABC_ok tiles99ABABD_ok
theorem tiles99ABA_ok : tiles99ABA.ok sector99 65536 0 32768 x99.left.right.left y99.left.left.left = true := fullJoin (by decide +kernel) tiles99ABAA_ok tiles99ABAB_ok tiles99ABAC_ok tiles99ABAD_ok
theorem tiles99ABBC_ok : tiles99ABBC.ok sector99 81920 32768 16384 x99.left.right.left.right y99.left.left.right.left = true := fullJoin (by decide +kernel) tiles99ABBCA_ok tiles99ABBCB_ok tiles99ABBCC_ok tiles99ABBCD_ok
theorem tiles99ABB_ok : tiles99ABB.ok sector99 65536 32768 32768 x99.left.right.left y99.left.left.right = true := fullJoin (by decide +kernel) tiles99ABBA_ok tiles99ABBB_ok tiles99ABBC_ok tiles99ABBD_ok
theorem tiles99ABDA_ok : tiles99ABDA.ok sector99 98304 32768 16384 x99.left.right.right.left y99.left.left.right.left = true := fullJoin (by decide +kernel) tiles99ABDAA_ok tiles99ABDAB_ok tiles99ABDAC_ok tiles99ABDAD_ok
theorem tiles99ABD_ok : tiles99ABD.ok sector99 98304 32768 32768 x99.left.right.right y99.left.left.right = true := fullJoin (by decide +kernel) tiles99ABDA_ok tiles99ABDB_ok tiles99ABDC_ok tiles99ABDD_ok
theorem tiles99AB_ok : tiles99AB.ok sector99 65536 0 65536 x99.left.right y99.left.left = true := fullJoin (by decide +kernel) tiles99ABA_ok tiles99ABB_ok tiles99ABC_ok tiles99ABD_ok
theorem tiles99A_ok : tiles99A.ok sector99 0 0 131072 x99.left y99.left = true := diagJoin (by decide +kernel) tiles99AA_ok tiles99AB_ok tiles99AC_ok
theorem tiles99_ok : tiles99.ok sector99 0 0 262144 x99 y99 = true := diagJoin (by decide +kernel) tiles99A_ok tiles99B_ok tiles99C_ok
theorem x115LLLRLR_ok : x115.left.left.left.right.left.right.ok sub120Knots samples sector115.left 20480 4096 = true := axisJoin x115.left.left.left.right.left.right x115LLLRLR_head x115LLLRLRL_ok x115LLLRLRR_ok
theorem x115LLLRL_ok : x115.left.left.left.right.left.ok sub120Knots samples sector115.left 16384 8192 = true := axisJoin x115.left.left.left.right.left x115LLLRL_head x115LLLRLL_ok x115LLLRLR_ok
theorem x115LLLR_ok : x115.left.left.left.right.ok sub120Knots samples sector115.left 16384 16384 = true := axisJoin x115.left.left.left.right x115LLLR_head x115LLLRL_ok x115LLLRR_ok
theorem x115LLL_ok : x115.left.left.left.ok sub120Knots samples sector115.left 0 32768 = true := axisJoin x115.left.left.left x115LLL_head x115LLLL_ok x115LLLR_ok
theorem x115LLRL_ok : x115.left.left.right.left.ok sub120Knots samples sector115.left 32768 16384 = true := axisJoin x115.left.left.right.left x115LLRL_head x115LLRLL_ok x115LLRLR_ok
theorem x115LLRR_ok : x115.left.left.right.right.ok sub120Knots samples sector115.left 49152 16384 = true := axisJoin x115.left.left.right.right x115LLRR_head x115LLRRL_ok x115LLRRR_ok
theorem x115LLR_ok : x115.left.left.right.ok sub120Knots samples sector115.left 32768 32768 = true := axisJoin x115.left.left.right x115LLR_head x115LLRL_ok x115LLRR_ok
theorem x115LL_ok : x115.left.left.ok sub120Knots samples sector115.left 0 65536 = true := axisJoin x115.left.left x115LL_head x115LLL_ok x115LLR_ok
theorem x115LRLL_ok : x115.left.right.left.left.ok sub120Knots samples sector115.left 65536 16384 = true := axisJoin x115.left.right.left.left x115LRLL_head x115LRLLL_ok x115LRLLR_ok
theorem x115LRLR_ok : x115.left.right.left.right.ok sub120Knots samples sector115.left 81920 16384 = true := axisJoin x115.left.right.left.right x115LRLR_head x115LRLRL_ok x115LRLRR_ok
theorem x115LRL_ok : x115.left.right.left.ok sub120Knots samples sector115.left 65536 32768 = true := axisJoin x115.left.right.left x115LRL_head x115LRLL_ok x115LRLR_ok
theorem x115LR_ok : x115.left.right.ok sub120Knots samples sector115.left 65536 65536 = true := axisJoin x115.left.right x115LR_head x115LRL_ok x115LRR_ok
theorem x115L_ok : x115.left.ok sub120Knots samples sector115.left 0 131072 = true := axisJoin x115.left x115L_head x115LL_ok x115LR_ok
theorem x115_ok : x115.ok sub120Knots samples sector115.left 0 262144 = true := axisJoin x115 x115_head x115L_ok x115R_ok
theorem y115LLLLRL_ok : y115.left.left.left.left.right.left.ok sub120Knots samples sector115.right 8192 4096 = true := axisJoin y115.left.left.left.left.right.left y115LLLLRL_head y115LLLLRLL_ok y115LLLLRLR_ok
theorem y115LLLLR_ok : y115.left.left.left.left.right.ok sub120Knots samples sector115.right 8192 8192 = true := axisJoin y115.left.left.left.left.right y115LLLLR_head y115LLLLRL_ok y115LLLLRR_ok
theorem y115LLLL_ok : y115.left.left.left.left.ok sub120Knots samples sector115.right 0 16384 = true := axisJoin y115.left.left.left.left y115LLLL_head y115LLLLL_ok y115LLLLR_ok
theorem y115LLLR_ok : y115.left.left.left.right.ok sub120Knots samples sector115.right 16384 16384 = true := axisJoin y115.left.left.left.right y115LLLR_head y115LLLRL_ok y115LLLRR_ok
theorem y115LLL_ok : y115.left.left.left.ok sub120Knots samples sector115.right 0 32768 = true := axisJoin y115.left.left.left y115LLL_head y115LLLL_ok y115LLLR_ok
theorem y115LLRL_ok : y115.left.left.right.left.ok sub120Knots samples sector115.right 32768 16384 = true := axisJoin y115.left.left.right.left y115LLRL_head y115LLRLL_ok y115LLRLR_ok
theorem y115LLR_ok : y115.left.left.right.ok sub120Knots samples sector115.right 32768 32768 = true := axisJoin y115.left.left.right y115LLR_head y115LLRL_ok y115LLRR_ok
theorem y115LL_ok : y115.left.left.ok sub120Knots samples sector115.right 0 65536 = true := axisJoin y115.left.left y115LL_head y115LLL_ok y115LLR_ok
theorem y115L_ok : y115.left.ok sub120Knots samples sector115.right 0 131072 = true := axisJoin y115.left y115L_head y115LL_ok y115LR_ok
theorem y115_ok : y115.ok sub120Knots samples sector115.right 0 262144 = true := axisJoin y115 y115_head y115L_ok y115R_ok
theorem tiles115AAAB_ok : tiles115AAAB.ok sector115 16384 0 16384 x115.left.left.left.right y115.left.left.left.left = true := fullJoin (by decide +kernel) tiles115AAABA_ok tiles115AAABB_ok tiles115AAABC_ok tiles115AAABD_ok
theorem tiles115AAA_ok : tiles115AAA.ok sector115 0 0 32768 x115.left.left.left y115.left.left.left = true := diagJoin (by decide +kernel) tiles115AAAA_ok tiles115AAAB_ok tiles115AAAC_ok
theorem tiles115AABD_ok : tiles115AABD.ok sector115 49152 16384 16384 x115.left.left.right.right y115.left.left.left.right = true := fullJoin (by decide +kernel) tiles115AABDA_ok tiles115AABDB_ok tiles115AABDC_ok tiles115AABDD_ok
theorem tiles115AAB_ok : tiles115AAB.ok sector115 32768 0 32768 x115.left.left.right y115.left.left.left = true := fullJoin (by decide +kernel) tiles115AABA_ok tiles115AABB_ok tiles115AABC_ok tiles115AABD_ok
theorem tiles115AA_ok : tiles115AA.ok sector115 0 0 65536 x115.left.left y115.left.left = true := diagJoin (by decide +kernel) tiles115AAA_ok tiles115AAB_ok tiles115AAC_ok
theorem tiles115ABBA_ok : tiles115ABBA.ok sector115 65536 32768 16384 x115.left.right.left.left y115.left.left.right.left = true := fullJoin (by decide +kernel) tiles115ABBAA_ok tiles115ABBAB_ok tiles115ABBAC_ok tiles115ABBAD_ok
theorem tiles115ABBC_ok : tiles115ABBC.ok sector115 81920 32768 16384 x115.left.right.left.right y115.left.left.right.left = true := fullJoin (by decide +kernel) tiles115ABBCA_ok tiles115ABBCB_ok tiles115ABBCC_ok tiles115ABBCD_ok
theorem tiles115ABB_ok : tiles115ABB.ok sector115 65536 32768 32768 x115.left.right.left y115.left.left.right = true := fullJoin (by decide +kernel) tiles115ABBA_ok tiles115ABBB_ok tiles115ABBC_ok tiles115ABBD_ok
theorem tiles115AB_ok : tiles115AB.ok sector115 65536 0 65536 x115.left.right y115.left.left = true := fullJoin (by decide +kernel) tiles115ABA_ok tiles115ABB_ok tiles115ABC_ok tiles115ABD_ok
theorem tiles115A_ok : tiles115A.ok sector115 0 0 131072 x115.left y115.left = true := diagJoin (by decide +kernel) tiles115AA_ok tiles115AB_ok tiles115AC_ok
theorem tiles115_ok : tiles115.ok sector115 0 0 262144 x115 y115 = true := diagJoin (by decide +kernel) tiles115A_ok tiles115B_ok tiles115C_ok
theorem x131LLLL_ok : x131.left.left.left.left.ok sub120Knots samples sector131.left 0 16384 = true := axisJoin x131.left.left.left.left x131LLLL_head x131LLLLL_ok x131LLLLR_ok
theorem x131LLLRLL_ok : x131.left.left.left.right.left.left.ok sub120Knots samples sector131.left 16384 4096 = true := axisJoin x131.left.left.left.right.left.left x131LLLRLL_head x131LLLRLLL_ok x131LLLRLLR_ok
theorem x131LLLRL_ok : x131.left.left.left.right.left.ok sub120Knots samples sector131.left 16384 8192 = true := axisJoin x131.left.left.left.right.left x131LLLRL_head x131LLLRLL_ok x131LLLRLR_ok
theorem x131LLLR_ok : x131.left.left.left.right.ok sub120Knots samples sector131.left 16384 16384 = true := axisJoin x131.left.left.left.right x131LLLR_head x131LLLRL_ok x131LLLRR_ok
theorem x131LLL_ok : x131.left.left.left.ok sub120Knots samples sector131.left 0 32768 = true := axisJoin x131.left.left.left x131LLL_head x131LLLL_ok x131LLLR_ok
theorem x131LLRL_ok : x131.left.left.right.left.ok sub120Knots samples sector131.left 32768 16384 = true := axisJoin x131.left.left.right.left x131LLRL_head x131LLRLL_ok x131LLRLR_ok
theorem x131LLRR_ok : x131.left.left.right.right.ok sub120Knots samples sector131.left 49152 16384 = true := axisJoin x131.left.left.right.right x131LLRR_head x131LLRRL_ok x131LLRRR_ok
theorem x131LLR_ok : x131.left.left.right.ok sub120Knots samples sector131.left 32768 32768 = true := axisJoin x131.left.left.right x131LLR_head x131LLRL_ok x131LLRR_ok
theorem x131LL_ok : x131.left.left.ok sub120Knots samples sector131.left 0 65536 = true := axisJoin x131.left.left x131LL_head x131LLL_ok x131LLR_ok
theorem x131LRLL_ok : x131.left.right.left.left.ok sub120Knots samples sector131.left 65536 16384 = true := axisJoin x131.left.right.left.left x131LRLL_head x131LRLLL_ok x131LRLLR_ok
theorem x131LRL_ok : x131.left.right.left.ok sub120Knots samples sector131.left 65536 32768 = true := axisJoin x131.left.right.left x131LRL_head x131LRLL_ok x131LRLR_ok
theorem x131LR_ok : x131.left.right.ok sub120Knots samples sector131.left 65536 65536 = true := axisJoin x131.left.right x131LR_head x131LRL_ok x131LRR_ok
theorem x131L_ok : x131.left.ok sub120Knots samples sector131.left 0 131072 = true := axisJoin x131.left x131L_head x131LL_ok x131LR_ok
theorem x131_ok : x131.ok sub120Knots samples sector131.left 0 262144 = true := axisJoin x131 x131_head x131L_ok x131R_ok
theorem y131LLLLRL_ok : y131.left.left.left.left.right.left.ok sub120Knots samples sector131.right 8192 4096 = true := axisJoin y131.left.left.left.left.right.left y131LLLLRL_head y131LLLLRLL_ok y131LLLLRLR_ok
theorem y131LLLLR_ok : y131.left.left.left.left.right.ok sub120Knots samples sector131.right 8192 8192 = true := axisJoin y131.left.left.left.left.right y131LLLLR_head y131LLLLRL_ok y131LLLLRR_ok
theorem y131LLLL_ok : y131.left.left.left.left.ok sub120Knots samples sector131.right 0 16384 = true := axisJoin y131.left.left.left.left y131LLLL_head y131LLLLL_ok y131LLLLR_ok
theorem y131LLLR_ok : y131.left.left.left.right.ok sub120Knots samples sector131.right 16384 16384 = true := axisJoin y131.left.left.left.right y131LLLR_head y131LLLRL_ok y131LLLRR_ok
theorem y131LLL_ok : y131.left.left.left.ok sub120Knots samples sector131.right 0 32768 = true := axisJoin y131.left.left.left y131LLL_head y131LLLL_ok y131LLLR_ok
theorem y131LLRL_ok : y131.left.left.right.left.ok sub120Knots samples sector131.right 32768 16384 = true := axisJoin y131.left.left.right.left y131LLRL_head y131LLRLL_ok y131LLRLR_ok
theorem y131LLR_ok : y131.left.left.right.ok sub120Knots samples sector131.right 32768 32768 = true := axisJoin y131.left.left.right y131LLR_head y131LLRL_ok y131LLRR_ok
theorem y131LL_ok : y131.left.left.ok sub120Knots samples sector131.right 0 65536 = true := axisJoin y131.left.left y131LL_head y131LLL_ok y131LLR_ok
theorem y131L_ok : y131.left.ok sub120Knots samples sector131.right 0 131072 = true := axisJoin y131.left y131L_head y131LL_ok y131LR_ok
theorem y131_ok : y131.ok sub120Knots samples sector131.right 0 262144 = true := axisJoin y131 y131_head y131L_ok y131R_ok
theorem tiles131AAABB_ok : tiles131AAABB.ok sector131 16384 8192 8192 x131.left.left.left.right.left y131.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles131AAABBA_ok tiles131AAABBB_ok tiles131AAABBC_ok tiles131AAABBD_ok
theorem tiles131AAAB_ok : tiles131AAAB.ok sector131 16384 0 16384 x131.left.left.left.right y131.left.left.left.left = true := fullJoin (by decide +kernel) tiles131AAABA_ok tiles131AAABB_ok tiles131AAABC_ok tiles131AAABD_ok
theorem tiles131AAA_ok : tiles131AAA.ok sector131 0 0 32768 x131.left.left.left y131.left.left.left = true := diagJoin (by decide +kernel) tiles131AAAA_ok tiles131AAAB_ok tiles131AAAC_ok
theorem tiles131AABB_ok : tiles131AABB.ok sector131 32768 16384 16384 x131.left.left.right.left y131.left.left.left.right = true := fullJoin (by decide +kernel) tiles131AABBA_ok tiles131AABBB_ok tiles131AABBC_ok tiles131AABBD_ok
theorem tiles131AAB_ok : tiles131AAB.ok sector131 32768 0 32768 x131.left.left.right y131.left.left.left = true := fullJoin (by decide +kernel) tiles131AABA_ok tiles131AABB_ok tiles131AABC_ok tiles131AABD_ok
theorem tiles131AACB_ok : tiles131AACB.ok sector131 49152 32768 16384 x131.left.left.right.right y131.left.left.right.left = true := fullJoin (by decide +kernel) tiles131AACBA_ok tiles131AACBB_ok tiles131AACBC_ok tiles131AACBD_ok
theorem tiles131AAC_ok : tiles131AAC.ok sector131 32768 32768 32768 x131.left.left.right y131.left.left.right = true := diagJoin (by decide +kernel) tiles131AACA_ok tiles131AACB_ok tiles131AACC_ok
theorem tiles131AA_ok : tiles131AA.ok sector131 0 0 65536 x131.left.left y131.left.left = true := diagJoin (by decide +kernel) tiles131AAA_ok tiles131AAB_ok tiles131AAC_ok
theorem tiles131ABBA_ok : tiles131ABBA.ok sector131 65536 32768 16384 x131.left.right.left.left y131.left.left.right.left = true := fullJoin (by decide +kernel) tiles131ABBAA_ok tiles131ABBAB_ok tiles131ABBAC_ok tiles131ABBAD_ok
theorem tiles131ABB_ok : tiles131ABB.ok sector131 65536 32768 32768 x131.left.right.left y131.left.left.right = true := fullJoin (by decide +kernel) tiles131ABBA_ok tiles131ABBB_ok tiles131ABBC_ok tiles131ABBD_ok
theorem tiles131AB_ok : tiles131AB.ok sector131 65536 0 65536 x131.left.right y131.left.left = true := fullJoin (by decide +kernel) tiles131ABA_ok tiles131ABB_ok tiles131ABC_ok tiles131ABD_ok
theorem tiles131A_ok : tiles131A.ok sector131 0 0 131072 x131.left y131.left = true := diagJoin (by decide +kernel) tiles131AA_ok tiles131AB_ok tiles131AC_ok
theorem tiles131_ok : tiles131.ok sector131 0 0 262144 x131 y131 = true := diagJoin (by decide +kernel) tiles131A_ok tiles131B_ok tiles131C_ok
theorem x147LLLLRRL_ok : x147.left.left.left.left.right.right.left.ok sub120Knots samples sector147.left 12288 2048 = true := axisJoin x147.left.left.left.left.right.right.left x147LLLLRRL_head x147LLLLRRLL_ok x147LLLLRRLR_ok
theorem x147LLLLRRR_ok : x147.left.left.left.left.right.right.right.ok sub120Knots samples sector147.left 14336 2048 = true := axisJoin x147.left.left.left.left.right.right.right x147LLLLRRR_head x147LLLLRRRL_ok x147LLLLRRRR_ok
theorem x147LLLLRR_ok : x147.left.left.left.left.right.right.ok sub120Knots samples sector147.left 12288 4096 = true := axisJoin x147.left.left.left.left.right.right x147LLLLRR_head x147LLLLRRL_ok x147LLLLRRR_ok
theorem x147LLLLR_ok : x147.left.left.left.left.right.ok sub120Knots samples sector147.left 8192 8192 = true := axisJoin x147.left.left.left.left.right x147LLLLR_head x147LLLLRL_ok x147LLLLRR_ok
theorem x147LLLL_ok : x147.left.left.left.left.ok sub120Knots samples sector147.left 0 16384 = true := axisJoin x147.left.left.left.left x147LLLL_head x147LLLLL_ok x147LLLLR_ok
theorem x147LLLRL_ok : x147.left.left.left.right.left.ok sub120Knots samples sector147.left 16384 8192 = true := axisJoin x147.left.left.left.right.left x147LLLRL_head x147LLLRLL_ok x147LLLRLR_ok
theorem x147LLLR_ok : x147.left.left.left.right.ok sub120Knots samples sector147.left 16384 16384 = true := axisJoin x147.left.left.left.right x147LLLR_head x147LLLRL_ok x147LLLRR_ok
theorem x147LLL_ok : x147.left.left.left.ok sub120Knots samples sector147.left 0 32768 = true := axisJoin x147.left.left.left x147LLL_head x147LLLL_ok x147LLLR_ok
theorem x147LLRLL_ok : x147.left.left.right.left.left.ok sub120Knots samples sector147.left 32768 8192 = true := axisJoin x147.left.left.right.left.left x147LLRLL_head x147LLRLLL_ok x147LLRLLR_ok
theorem x147LLRLR_ok : x147.left.left.right.left.right.ok sub120Knots samples sector147.left 40960 8192 = true := axisJoin x147.left.left.right.left.right x147LLRLR_head x147LLRLRL_ok x147LLRLRR_ok
theorem x147LLRL_ok : x147.left.left.right.left.ok sub120Knots samples sector147.left 32768 16384 = true := axisJoin x147.left.left.right.left x147LLRL_head x147LLRLL_ok x147LLRLR_ok
theorem x147LLRR_ok : x147.left.left.right.right.ok sub120Knots samples sector147.left 49152 16384 = true := axisJoin x147.left.left.right.right x147LLRR_head x147LLRRL_ok x147LLRRR_ok
theorem x147LLR_ok : x147.left.left.right.ok sub120Knots samples sector147.left 32768 32768 = true := axisJoin x147.left.left.right x147LLR_head x147LLRL_ok x147LLRR_ok
theorem x147LL_ok : x147.left.left.ok sub120Knots samples sector147.left 0 65536 = true := axisJoin x147.left.left x147LL_head x147LLL_ok x147LLR_ok
theorem x147LRLL_ok : x147.left.right.left.left.ok sub120Knots samples sector147.left 65536 16384 = true := axisJoin x147.left.right.left.left x147LRLL_head x147LRLLL_ok x147LRLLR_ok
theorem x147LRL_ok : x147.left.right.left.ok sub120Knots samples sector147.left 65536 32768 = true := axisJoin x147.left.right.left x147LRL_head x147LRLL_ok x147LRLR_ok
theorem x147LR_ok : x147.left.right.ok sub120Knots samples sector147.left 65536 65536 = true := axisJoin x147.left.right x147LR_head x147LRL_ok x147LRR_ok
theorem x147L_ok : x147.left.ok sub120Knots samples sector147.left 0 131072 = true := axisJoin x147.left x147L_head x147LL_ok x147LR_ok
theorem x147_ok : x147.ok sub120Knots samples sector147.left 0 262144 = true := axisJoin x147 x147_head x147L_ok x147R_ok
theorem y147LLLLRLR_ok : y147.left.left.left.left.right.left.right.ok sub120Knots samples sector147.right 10240 2048 = true := axisJoin y147.left.left.left.left.right.left.right y147LLLLRLR_head y147LLLLRLRL_ok y147LLLLRLRR_ok
theorem y147LLLLRL_ok : y147.left.left.left.left.right.left.ok sub120Knots samples sector147.right 8192 4096 = true := axisJoin y147.left.left.left.left.right.left y147LLLLRL_head y147LLLLRLL_ok y147LLLLRLR_ok
theorem y147LLLLR_ok : y147.left.left.left.left.right.ok sub120Knots samples sector147.right 8192 8192 = true := axisJoin y147.left.left.left.left.right y147LLLLR_head y147LLLLRL_ok y147LLLLRR_ok
theorem y147LLLL_ok : y147.left.left.left.left.ok sub120Knots samples sector147.right 0 16384 = true := axisJoin y147.left.left.left.left y147LLLL_head y147LLLLL_ok y147LLLLR_ok
theorem y147LLLRR_ok : y147.left.left.left.right.right.ok sub120Knots samples sector147.right 24576 8192 = true := axisJoin y147.left.left.left.right.right y147LLLRR_head y147LLLRRL_ok y147LLLRRR_ok
theorem y147LLLR_ok : y147.left.left.left.right.ok sub120Knots samples sector147.right 16384 16384 = true := axisJoin y147.left.left.left.right y147LLLR_head y147LLLRL_ok y147LLLRR_ok
theorem y147LLL_ok : y147.left.left.left.ok sub120Knots samples sector147.right 0 32768 = true := axisJoin y147.left.left.left y147LLL_head y147LLLL_ok y147LLLR_ok
theorem y147LLRL_ok : y147.left.left.right.left.ok sub120Knots samples sector147.right 32768 16384 = true := axisJoin y147.left.left.right.left y147LLRL_head y147LLRLL_ok y147LLRLR_ok
theorem y147LLRR_ok : y147.left.left.right.right.ok sub120Knots samples sector147.right 49152 16384 = true := axisJoin y147.left.left.right.right y147LLRR_head y147LLRRL_ok y147LLRRR_ok
theorem y147LLR_ok : y147.left.left.right.ok sub120Knots samples sector147.right 32768 32768 = true := axisJoin y147.left.left.right y147LLR_head y147LLRL_ok y147LLRR_ok
theorem y147LL_ok : y147.left.left.ok sub120Knots samples sector147.right 0 65536 = true := axisJoin y147.left.left y147LL_head y147LLL_ok y147LLR_ok
theorem y147L_ok : y147.left.ok sub120Knots samples sector147.right 0 131072 = true := axisJoin y147.left y147L_head y147LL_ok y147LR_ok
theorem y147_ok : y147.ok sub120Knots samples sector147.right 0 262144 = true := axisJoin y147 y147_head y147L_ok y147R_ok
theorem tiles147AAAACB_ok : tiles147AAAACB.ok sector147 12288 8192 4096 x147.left.left.left.left.right.right y147.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles147AAAACBA_ok tiles147AAAACBB_ok tiles147AAAACBC_ok tiles147AAAACBD_ok
theorem tiles147AAAAC_ok : tiles147AAAAC.ok sector147 8192 8192 8192 x147.left.left.left.left.right y147.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles147AAAACA_ok tiles147AAAACB_ok tiles147AAAACC_ok
theorem tiles147AAAA_ok : tiles147AAAA.ok sector147 0 0 16384 x147.left.left.left.left y147.left.left.left.left = true := diagJoin (by decide +kernel) tiles147AAAAA_ok tiles147AAAAB_ok tiles147AAAAC_ok
theorem tiles147AAAC_ok : tiles147AAAC.ok sector147 16384 16384 16384 x147.left.left.left.right y147.left.left.left.right = true := diagJoin (by decide +kernel) tiles147AAACA_ok tiles147AAACB_ok tiles147AAACC_ok
theorem tiles147AAA_ok : tiles147AAA.ok sector147 0 0 32768 x147.left.left.left y147.left.left.left = true := diagJoin (by decide +kernel) tiles147AAAA_ok tiles147AAAB_ok tiles147AAAC_ok
theorem tiles147AABB_ok : tiles147AABB.ok sector147 32768 16384 16384 x147.left.left.right.left y147.left.left.left.right = true := fullJoin (by decide +kernel) tiles147AABBA_ok tiles147AABBB_ok tiles147AABBC_ok tiles147AABBD_ok
theorem tiles147AAB_ok : tiles147AAB.ok sector147 32768 0 32768 x147.left.left.right y147.left.left.left = true := fullJoin (by decide +kernel) tiles147AABA_ok tiles147AABB_ok tiles147AABC_ok tiles147AABD_ok
theorem tiles147AACB_ok : tiles147AACB.ok sector147 49152 32768 16384 x147.left.left.right.right y147.left.left.right.left = true := fullJoin (by decide +kernel) tiles147AACBA_ok tiles147AACBB_ok tiles147AACBC_ok tiles147AACBD_ok
theorem tiles147AAC_ok : tiles147AAC.ok sector147 32768 32768 32768 x147.left.left.right y147.left.left.right = true := diagJoin (by decide +kernel) tiles147AACA_ok tiles147AACB_ok tiles147AACC_ok
theorem tiles147AA_ok : tiles147AA.ok sector147 0 0 65536 x147.left.left y147.left.left = true := diagJoin (by decide +kernel) tiles147AAA_ok tiles147AAB_ok tiles147AAC_ok
theorem tiles147ABBB_ok : tiles147ABBB.ok sector147 65536 49152 16384 x147.left.right.left.left y147.left.left.right.right = true := fullJoin (by decide +kernel) tiles147ABBBA_ok tiles147ABBBB_ok tiles147ABBBC_ok tiles147ABBBD_ok
theorem tiles147ABB_ok : tiles147ABB.ok sector147 65536 32768 32768 x147.left.right.left y147.left.left.right = true := fullJoin (by decide +kernel) tiles147ABBA_ok tiles147ABBB_ok tiles147ABBC_ok tiles147ABBD_ok
theorem tiles147AB_ok : tiles147AB.ok sector147 65536 0 65536 x147.left.right y147.left.left = true := fullJoin (by decide +kernel) tiles147ABA_ok tiles147ABB_ok tiles147ABC_ok tiles147ABD_ok
theorem tiles147A_ok : tiles147A.ok sector147 0 0 131072 x147.left y147.left = true := diagJoin (by decide +kernel) tiles147AA_ok tiles147AB_ok tiles147AC_ok
theorem tiles147_ok : tiles147.ok sector147 0 0 262144 x147 y147 = true := diagJoin (by decide +kernel) tiles147A_ok tiles147B_ok tiles147C_ok
theorem x163LLLLLLL_ok : x163.left.left.left.left.left.left.left.ok sub120Knots samples sector163.left 0 2048 = true := axisJoin x163.left.left.left.left.left.left.left x163LLLLLLL_head x163LLLLLLLL_ok x163LLLLLLLR_ok
theorem x163LLLLLL_ok : x163.left.left.left.left.left.left.ok sub120Knots samples sector163.left 0 4096 = true := axisJoin x163.left.left.left.left.left.left x163LLLLLL_head x163LLLLLLL_ok x163LLLLLLR_ok
theorem x163LLLLL_ok : x163.left.left.left.left.left.ok sub120Knots samples sector163.left 0 8192 = true := axisJoin x163.left.left.left.left.left x163LLLLL_head x163LLLLLL_ok x163LLLLLR_ok
theorem x163LLLLRL_ok : x163.left.left.left.left.right.left.ok sub120Knots samples sector163.left 8192 4096 = true := axisJoin x163.left.left.left.left.right.left x163LLLLRL_head x163LLLLRLL_ok x163LLLLRLR_ok
theorem x163LLLLR_ok : x163.left.left.left.left.right.ok sub120Knots samples sector163.left 8192 8192 = true := axisJoin x163.left.left.left.left.right x163LLLLR_head x163LLLLRL_ok x163LLLLRR_ok
theorem x163LLLL_ok : x163.left.left.left.left.ok sub120Knots samples sector163.left 0 16384 = true := axisJoin x163.left.left.left.left x163LLLL_head x163LLLLL_ok x163LLLLR_ok
theorem x163LLLRL_ok : x163.left.left.left.right.left.ok sub120Knots samples sector163.left 16384 8192 = true := axisJoin x163.left.left.left.right.left x163LLLRL_head x163LLLRLL_ok x163LLLRLR_ok
theorem x163LLLR_ok : x163.left.left.left.right.ok sub120Knots samples sector163.left 16384 16384 = true := axisJoin x163.left.left.left.right x163LLLR_head x163LLLRL_ok x163LLLRR_ok
theorem x163LLL_ok : x163.left.left.left.ok sub120Knots samples sector163.left 0 32768 = true := axisJoin x163.left.left.left x163LLL_head x163LLLL_ok x163LLLR_ok
theorem x163LLRLL_ok : x163.left.left.right.left.left.ok sub120Knots samples sector163.left 32768 8192 = true := axisJoin x163.left.left.right.left.left x163LLRLL_head x163LLRLLL_ok x163LLRLLR_ok
theorem x163LLRLR_ok : x163.left.left.right.left.right.ok sub120Knots samples sector163.left 40960 8192 = true := axisJoin x163.left.left.right.left.right x163LLRLR_head x163LLRLRL_ok x163LLRLRR_ok
theorem x163LLRL_ok : x163.left.left.right.left.ok sub120Knots samples sector163.left 32768 16384 = true := axisJoin x163.left.left.right.left x163LLRL_head x163LLRLL_ok x163LLRLR_ok
theorem x163LLRR_ok : x163.left.left.right.right.ok sub120Knots samples sector163.left 49152 16384 = true := axisJoin x163.left.left.right.right x163LLRR_head x163LLRRL_ok x163LLRRR_ok
theorem x163LLR_ok : x163.left.left.right.ok sub120Knots samples sector163.left 32768 32768 = true := axisJoin x163.left.left.right x163LLR_head x163LLRL_ok x163LLRR_ok
theorem x163LL_ok : x163.left.left.ok sub120Knots samples sector163.left 0 65536 = true := axisJoin x163.left.left x163LL_head x163LLL_ok x163LLR_ok
theorem x163LRL_ok : x163.left.right.left.ok sub120Knots samples sector163.left 65536 32768 = true := axisJoin x163.left.right.left x163LRL_head x163LRLL_ok x163LRLR_ok
theorem x163LR_ok : x163.left.right.ok sub120Knots samples sector163.left 65536 65536 = true := axisJoin x163.left.right x163LR_head x163LRL_ok x163LRR_ok
theorem x163L_ok : x163.left.ok sub120Knots samples sector163.left 0 131072 = true := axisJoin x163.left x163L_head x163LL_ok x163LR_ok
theorem x163_ok : x163.ok sub120Knots samples sector163.left 0 262144 = true := axisJoin x163 x163_head x163L_ok x163R_ok
theorem y163LLLLLLL_ok : y163.left.left.left.left.left.left.left.ok sub120Knots samples sector163.right 0 2048 = true := axisJoin y163.left.left.left.left.left.left.left y163LLLLLLL_head y163LLLLLLLL_ok y163LLLLLLLR_ok
theorem y163LLLLLL_ok : y163.left.left.left.left.left.left.ok sub120Knots samples sector163.right 0 4096 = true := axisJoin y163.left.left.left.left.left.left y163LLLLLL_head y163LLLLLLL_ok y163LLLLLLR_ok
theorem y163LLLLL_ok : y163.left.left.left.left.left.ok sub120Knots samples sector163.right 0 8192 = true := axisJoin y163.left.left.left.left.left y163LLLLL_head y163LLLLLL_ok y163LLLLLR_ok
theorem y163LLLLRL_ok : y163.left.left.left.left.right.left.ok sub120Knots samples sector163.right 8192 4096 = true := axisJoin y163.left.left.left.left.right.left y163LLLLRL_head y163LLLLRLL_ok y163LLLLRLR_ok
theorem y163LLLLR_ok : y163.left.left.left.left.right.ok sub120Knots samples sector163.right 8192 8192 = true := axisJoin y163.left.left.left.left.right y163LLLLR_head y163LLLLRL_ok y163LLLLRR_ok
theorem y163LLLL_ok : y163.left.left.left.left.ok sub120Knots samples sector163.right 0 16384 = true := axisJoin y163.left.left.left.left y163LLLL_head y163LLLLL_ok y163LLLLR_ok
theorem y163LLLRL_ok : y163.left.left.left.right.left.ok sub120Knots samples sector163.right 16384 8192 = true := axisJoin y163.left.left.left.right.left y163LLLRL_head y163LLLRLL_ok y163LLLRLR_ok
theorem y163LLLR_ok : y163.left.left.left.right.ok sub120Knots samples sector163.right 16384 16384 = true := axisJoin y163.left.left.left.right y163LLLR_head y163LLLRL_ok y163LLLRR_ok
theorem y163LLL_ok : y163.left.left.left.ok sub120Knots samples sector163.right 0 32768 = true := axisJoin y163.left.left.left y163LLL_head y163LLLL_ok y163LLLR_ok
theorem y163LLRLL_ok : y163.left.left.right.left.left.ok sub120Knots samples sector163.right 32768 8192 = true := axisJoin y163.left.left.right.left.left y163LLRLL_head y163LLRLLL_ok y163LLRLLR_ok
theorem y163LLRL_ok : y163.left.left.right.left.ok sub120Knots samples sector163.right 32768 16384 = true := axisJoin y163.left.left.right.left y163LLRL_head y163LLRLL_ok y163LLRLR_ok
theorem y163LLRR_ok : y163.left.left.right.right.ok sub120Knots samples sector163.right 49152 16384 = true := axisJoin y163.left.left.right.right y163LLRR_head y163LLRRL_ok y163LLRRR_ok
theorem y163LLR_ok : y163.left.left.right.ok sub120Knots samples sector163.right 32768 32768 = true := axisJoin y163.left.left.right y163LLR_head y163LLRL_ok y163LLRR_ok
theorem y163LL_ok : y163.left.left.ok sub120Knots samples sector163.right 0 65536 = true := axisJoin y163.left.left y163LL_head y163LLL_ok y163LLR_ok
theorem y163L_ok : y163.left.ok sub120Knots samples sector163.right 0 131072 = true := axisJoin y163.left y163L_head y163LL_ok y163LR_ok
theorem y163_ok : y163.ok sub120Knots samples sector163.right 0 262144 = true := axisJoin y163 y163_head y163L_ok y163R_ok
theorem tiles163AAAAC_ok : tiles163AAAAC.ok sector163 8192 8192 8192 x163.left.left.left.left.right y163.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles163AAAACA_ok tiles163AAAACB_ok tiles163AAAACC_ok
theorem tiles163AAAA_ok : tiles163AAAA.ok sector163 0 0 16384 x163.left.left.left.left y163.left.left.left.left = true := diagJoin (by decide +kernel) tiles163AAAAA_ok tiles163AAAAB_ok tiles163AAAAC_ok
theorem tiles163AAACA_ok : tiles163AAACA.ok sector163 16384 16384 8192 x163.left.left.left.right.left y163.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles163AAACAA_ok tiles163AAACAB_ok tiles163AAACAC_ok
theorem tiles163AAAC_ok : tiles163AAAC.ok sector163 16384 16384 16384 x163.left.left.left.right y163.left.left.left.right = true := diagJoin (by decide +kernel) tiles163AAACA_ok tiles163AAACB_ok tiles163AAACC_ok
theorem tiles163AAA_ok : tiles163AAA.ok sector163 0 0 32768 x163.left.left.left y163.left.left.left = true := diagJoin (by decide +kernel) tiles163AAAA_ok tiles163AAAB_ok tiles163AAAC_ok
theorem tiles163AACA_ok : tiles163AACA.ok sector163 32768 32768 16384 x163.left.left.right.left y163.left.left.right.left = true := diagJoin (by decide +kernel) tiles163AACAA_ok tiles163AACAB_ok tiles163AACAC_ok
theorem tiles163AACC_ok : tiles163AACC.ok sector163 49152 49152 16384 x163.left.left.right.right y163.left.left.right.right = true := diagJoin (by decide +kernel) tiles163AACCA_ok tiles163AACCB_ok tiles163AACCC_ok
theorem tiles163AAC_ok : tiles163AAC.ok sector163 32768 32768 32768 x163.left.left.right y163.left.left.right = true := diagJoin (by decide +kernel) tiles163AACA_ok tiles163AACB_ok tiles163AACC_ok
theorem tiles163AA_ok : tiles163AA.ok sector163 0 0 65536 x163.left.left y163.left.left = true := diagJoin (by decide +kernel) tiles163AAA_ok tiles163AAB_ok tiles163AAC_ok
theorem tiles163A_ok : tiles163A.ok sector163 0 0 131072 x163.left y163.left = true := diagJoin (by decide +kernel) tiles163AA_ok tiles163AB_ok tiles163AC_ok
theorem tiles163_ok : tiles163.ok sector163 0 0 262144 x163 y163 = true := diagJoin (by decide +kernel) tiles163A_ok tiles163B_ok tiles163C_ok
end PerdewSunFx.Sub120
