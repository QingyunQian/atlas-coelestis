import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk5
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk19
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk35
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk51
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk67
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk84
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk97
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk112
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk128
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x5_ok : x5.ok sub120Knots samples sector5.left 0 262144 = true := axisJoin x5 x5_head x5L_ok x5R_ok
theorem x21LR_ok : x21.left.right.ok sub120Knots samples sector21.left 65536 65536 = true := axisJoin x21.left.right x21LR_head x21LRL_ok x21LRR_ok
theorem x21L_ok : x21.left.ok sub120Knots samples sector21.left 0 131072 = true := axisJoin x21.left x21L_head x21LL_ok x21LR_ok
theorem x21_ok : x21.ok sub120Knots samples sector21.left 0 262144 = true := axisJoin x21 x21_head x21L_ok x21R_ok
theorem tiles21_ok : tiles21.ok sector21 0 0 262144 x21 y21 = true := diagJoin (by decide +kernel) tiles21A_ok tiles21B_ok tiles21C_ok
theorem x37LRL_ok : x37.left.right.left.ok sub120Knots samples sector37.left 65536 32768 = true := axisJoin x37.left.right.left x37LRL_head x37LRLL_ok x37LRLR_ok
theorem x37LR_ok : x37.left.right.ok sub120Knots samples sector37.left 65536 65536 = true := axisJoin x37.left.right x37LR_head x37LRL_ok x37LRR_ok
theorem x37L_ok : x37.left.ok sub120Knots samples sector37.left 0 131072 = true := axisJoin x37.left x37L_head x37LL_ok x37LR_ok
theorem x37_ok : x37.ok sub120Knots samples sector37.left 0 262144 = true := axisJoin x37 x37_head x37L_ok x37R_ok
theorem tiles37AB_ok : tiles37AB.ok sector37 65536 0 65536 x37.left.right y37.left.left = true := fullJoin (by decide +kernel) tiles37ABA_ok tiles37ABB_ok tiles37ABC_ok tiles37ABD_ok
theorem tiles37A_ok : tiles37A.ok sector37 0 0 131072 x37.left y37.left = true := diagJoin (by decide +kernel) tiles37AA_ok tiles37AB_ok tiles37AC_ok
theorem tiles37_ok : tiles37.ok sector37 0 0 262144 x37 y37 = true := diagJoin (by decide +kernel) tiles37A_ok tiles37B_ok tiles37C_ok
theorem x53LL_ok : x53.left.left.ok sub120Knots samples sector53.left 0 65536 = true := axisJoin x53.left.left x53LL_head x53LLL_ok x53LLR_ok
theorem x53LRL_ok : x53.left.right.left.ok sub120Knots samples sector53.left 65536 32768 = true := axisJoin x53.left.right.left x53LRL_head x53LRLL_ok x53LRLR_ok
theorem x53LRR_ok : x53.left.right.right.ok sub120Knots samples sector53.left 98304 32768 = true := axisJoin x53.left.right.right x53LRR_head x53LRRL_ok x53LRRR_ok
theorem x53LR_ok : x53.left.right.ok sub120Knots samples sector53.left 65536 65536 = true := axisJoin x53.left.right x53LR_head x53LRL_ok x53LRR_ok
theorem x53L_ok : x53.left.ok sub120Knots samples sector53.left 0 131072 = true := axisJoin x53.left x53L_head x53LL_ok x53LR_ok
theorem x53_ok : x53.ok sub120Knots samples sector53.left 0 262144 = true := axisJoin x53 x53_head x53L_ok x53R_ok
theorem y53LLL_ok : y53.left.left.left.ok sub120Knots samples sector53.right 0 32768 = true := axisJoin y53.left.left.left y53LLL_head y53LLLL_ok y53LLLR_ok
theorem y53LL_ok : y53.left.left.ok sub120Knots samples sector53.right 0 65536 = true := axisJoin y53.left.left y53LL_head y53LLL_ok y53LLR_ok
theorem y53L_ok : y53.left.ok sub120Knots samples sector53.right 0 131072 = true := axisJoin y53.left y53L_head y53LL_ok y53LR_ok
theorem y53_ok : y53.ok sub120Knots samples sector53.right 0 262144 = true := axisJoin y53 y53_head y53L_ok y53R_ok
theorem tiles53AB_ok : tiles53AB.ok sector53 65536 0 65536 x53.left.right y53.left.left = true := fullJoin (by decide +kernel) tiles53ABA_ok tiles53ABB_ok tiles53ABC_ok tiles53ABD_ok
theorem tiles53A_ok : tiles53A.ok sector53 0 0 131072 x53.left y53.left = true := diagJoin (by decide +kernel) tiles53AA_ok tiles53AB_ok tiles53AC_ok
theorem tiles53_ok : tiles53.ok sector53 0 0 262144 x53 y53 = true := diagJoin (by decide +kernel) tiles53A_ok tiles53B_ok tiles53C_ok
theorem x69LLRL_ok : x69.left.left.right.left.ok sub120Knots samples sector69.left 32768 16384 = true := axisJoin x69.left.left.right.left x69LLRL_head x69LLRLL_ok x69LLRLR_ok
theorem x69LLR_ok : x69.left.left.right.ok sub120Knots samples sector69.left 32768 32768 = true := axisJoin x69.left.left.right x69LLR_head x69LLRL_ok x69LLRR_ok
theorem x69LL_ok : x69.left.left.ok sub120Knots samples sector69.left 0 65536 = true := axisJoin x69.left.left x69LL_head x69LLL_ok x69LLR_ok
theorem x69LRL_ok : x69.left.right.left.ok sub120Knots samples sector69.left 65536 32768 = true := axisJoin x69.left.right.left x69LRL_head x69LRLL_ok x69LRLR_ok
theorem x69LRR_ok : x69.left.right.right.ok sub120Knots samples sector69.left 98304 32768 = true := axisJoin x69.left.right.right x69LRR_head x69LRRL_ok x69LRRR_ok
theorem x69LR_ok : x69.left.right.ok sub120Knots samples sector69.left 65536 65536 = true := axisJoin x69.left.right x69LR_head x69LRL_ok x69LRR_ok
theorem x69L_ok : x69.left.ok sub120Knots samples sector69.left 0 131072 = true := axisJoin x69.left x69L_head x69LL_ok x69LR_ok
theorem x69_ok : x69.ok sub120Knots samples sector69.left 0 262144 = true := axisJoin x69 x69_head x69L_ok x69R_ok
theorem y69LLL_ok : y69.left.left.left.ok sub120Knots samples sector69.right 0 32768 = true := axisJoin y69.left.left.left y69LLL_head y69LLLL_ok y69LLLR_ok
theorem y69LL_ok : y69.left.left.ok sub120Knots samples sector69.right 0 65536 = true := axisJoin y69.left.left y69LL_head y69LLL_ok y69LLR_ok
theorem y69L_ok : y69.left.ok sub120Knots samples sector69.right 0 131072 = true := axisJoin y69.left y69L_head y69LL_ok y69LR_ok
theorem y69_ok : y69.ok sub120Knots samples sector69.right 0 262144 = true := axisJoin y69 y69_head y69L_ok y69R_ok
theorem tiles69AAB_ok : tiles69AAB.ok sector69 32768 0 32768 x69.left.left.right y69.left.left.left = true := fullJoin (by decide +kernel) tiles69AABA_ok tiles69AABB_ok tiles69AABC_ok tiles69AABD_ok
theorem tiles69AA_ok : tiles69AA.ok sector69 0 0 65536 x69.left.left y69.left.left = true := diagJoin (by decide +kernel) tiles69AAA_ok tiles69AAB_ok tiles69AAC_ok
theorem tiles69ABC_ok : tiles69ABC.ok sector69 98304 0 32768 x69.left.right.right y69.left.left.left = true := fullJoin (by decide +kernel) tiles69ABCA_ok tiles69ABCB_ok tiles69ABCC_ok tiles69ABCD_ok
theorem tiles69AB_ok : tiles69AB.ok sector69 65536 0 65536 x69.left.right y69.left.left = true := fullJoin (by decide +kernel) tiles69ABA_ok tiles69ABB_ok tiles69ABC_ok tiles69ABD_ok
theorem tiles69A_ok : tiles69A.ok sector69 0 0 131072 x69.left y69.left = true := diagJoin (by decide +kernel) tiles69AA_ok tiles69AB_ok tiles69AC_ok
theorem tiles69_ok : tiles69.ok sector69 0 0 262144 x69 y69 = true := diagJoin (by decide +kernel) tiles69A_ok tiles69B_ok tiles69C_ok
theorem x85LLLRR_ok : x85.left.left.left.right.right.ok sub120Knots samples sector85.left 24576 8192 = true := axisJoin x85.left.left.left.right.right x85LLLRR_head x85LLLRRL_ok x85LLLRRR_ok
theorem x85LLLR_ok : x85.left.left.left.right.ok sub120Knots samples sector85.left 16384 16384 = true := axisJoin x85.left.left.left.right x85LLLR_head x85LLLRL_ok x85LLLRR_ok
theorem x85LLL_ok : x85.left.left.left.ok sub120Knots samples sector85.left 0 32768 = true := axisJoin x85.left.left.left x85LLL_head x85LLLL_ok x85LLLR_ok
theorem x85LLR_ok : x85.left.left.right.ok sub120Knots samples sector85.left 32768 32768 = true := axisJoin x85.left.left.right x85LLR_head x85LLRL_ok x85LLRR_ok
theorem x85LL_ok : x85.left.left.ok sub120Knots samples sector85.left 0 65536 = true := axisJoin x85.left.left x85LL_head x85LLL_ok x85LLR_ok
theorem x85LRLR_ok : x85.left.right.left.right.ok sub120Knots samples sector85.left 81920 16384 = true := axisJoin x85.left.right.left.right x85LRLR_head x85LRLRL_ok x85LRLRR_ok
theorem x85LRL_ok : x85.left.right.left.ok sub120Knots samples sector85.left 65536 32768 = true := axisJoin x85.left.right.left x85LRL_head x85LRLL_ok x85LRLR_ok
theorem x85LRRL_ok : x85.left.right.right.left.ok sub120Knots samples sector85.left 98304 16384 = true := axisJoin x85.left.right.right.left x85LRRL_head x85LRRLL_ok x85LRRLR_ok
theorem x85LRR_ok : x85.left.right.right.ok sub120Knots samples sector85.left 98304 32768 = true := axisJoin x85.left.right.right x85LRR_head x85LRRL_ok x85LRRR_ok
theorem x85LR_ok : x85.left.right.ok sub120Knots samples sector85.left 65536 65536 = true := axisJoin x85.left.right x85LR_head x85LRL_ok x85LRR_ok
theorem x85L_ok : x85.left.ok sub120Knots samples sector85.left 0 131072 = true := axisJoin x85.left x85L_head x85LL_ok x85LR_ok
theorem x85_ok : x85.ok sub120Knots samples sector85.left 0 262144 = true := axisJoin x85 x85_head x85L_ok x85R_ok
theorem y85LLLL_ok : y85.left.left.left.left.ok sub120Knots samples sector85.right 0 16384 = true := axisJoin y85.left.left.left.left y85LLLL_head y85LLLLL_ok y85LLLLR_ok
theorem y85LLL_ok : y85.left.left.left.ok sub120Knots samples sector85.right 0 32768 = true := axisJoin y85.left.left.left y85LLL_head y85LLLL_ok y85LLLR_ok
theorem y85LL_ok : y85.left.left.ok sub120Knots samples sector85.right 0 65536 = true := axisJoin y85.left.left y85LL_head y85LLL_ok y85LLR_ok
theorem y85L_ok : y85.left.ok sub120Knots samples sector85.right 0 131072 = true := axisJoin y85.left y85L_head y85LL_ok y85LR_ok
theorem y85_ok : y85.ok sub120Knots samples sector85.right 0 262144 = true := axisJoin y85 y85_head y85L_ok y85R_ok
theorem tiles85AAB_ok : tiles85AAB.ok sector85 32768 0 32768 x85.left.left.right y85.left.left.left = true := fullJoin (by decide +kernel) tiles85AABA_ok tiles85AABB_ok tiles85AABC_ok tiles85AABD_ok
theorem tiles85AA_ok : tiles85AA.ok sector85 0 0 65536 x85.left.left y85.left.left = true := diagJoin (by decide +kernel) tiles85AAA_ok tiles85AAB_ok tiles85AAC_ok
theorem tiles85ABAD_ok : tiles85ABAD.ok sector85 81920 16384 16384 x85.left.right.left.right y85.left.left.left.right = true := fullJoin (by decide +kernel) tiles85ABADA_ok tiles85ABADB_ok tiles85ABADC_ok tiles85ABADD_ok
theorem tiles85ABA_ok : tiles85ABA.ok sector85 65536 0 32768 x85.left.right.left y85.left.left.left = true := fullJoin (by decide +kernel) tiles85ABAA_ok tiles85ABAB_ok tiles85ABAC_ok tiles85ABAD_ok
theorem tiles85ABD_ok : tiles85ABD.ok sector85 98304 32768 32768 x85.left.right.right y85.left.left.right = true := fullJoin (by decide +kernel) tiles85ABDA_ok tiles85ABDB_ok tiles85ABDC_ok tiles85ABDD_ok
theorem tiles85AB_ok : tiles85AB.ok sector85 65536 0 65536 x85.left.right y85.left.left = true := fullJoin (by decide +kernel) tiles85ABA_ok tiles85ABB_ok tiles85ABC_ok tiles85ABD_ok
theorem tiles85A_ok : tiles85A.ok sector85 0 0 131072 x85.left y85.left = true := diagJoin (by decide +kernel) tiles85AA_ok tiles85AB_ok tiles85AC_ok
theorem tiles85_ok : tiles85.ok sector85 0 0 262144 x85 y85 = true := diagJoin (by decide +kernel) tiles85A_ok tiles85B_ok tiles85C_ok
theorem x101LLLRRL_ok : x101.left.left.left.right.right.left.ok sub120Knots samples sector101.left 24576 4096 = true := axisJoin x101.left.left.left.right.right.left x101LLLRRL_head x101LLLRRLL_ok x101LLLRRLR_ok
theorem x101LLLRR_ok : x101.left.left.left.right.right.ok sub120Knots samples sector101.left 24576 8192 = true := axisJoin x101.left.left.left.right.right x101LLLRR_head x101LLLRRL_ok x101LLLRRR_ok
theorem x101LLLR_ok : x101.left.left.left.right.ok sub120Knots samples sector101.left 16384 16384 = true := axisJoin x101.left.left.left.right x101LLLR_head x101LLLRL_ok x101LLLRR_ok
theorem x101LLL_ok : x101.left.left.left.ok sub120Knots samples sector101.left 0 32768 = true := axisJoin x101.left.left.left x101LLL_head x101LLLL_ok x101LLLR_ok
theorem x101LLRL_ok : x101.left.left.right.left.ok sub120Knots samples sector101.left 32768 16384 = true := axisJoin x101.left.left.right.left x101LLRL_head x101LLRLL_ok x101LLRLR_ok
theorem x101LLRR_ok : x101.left.left.right.right.ok sub120Knots samples sector101.left 49152 16384 = true := axisJoin x101.left.left.right.right x101LLRR_head x101LLRRL_ok x101LLRRR_ok
theorem x101LLR_ok : x101.left.left.right.ok sub120Knots samples sector101.left 32768 32768 = true := axisJoin x101.left.left.right x101LLR_head x101LLRL_ok x101LLRR_ok
theorem x101LL_ok : x101.left.left.ok sub120Knots samples sector101.left 0 65536 = true := axisJoin x101.left.left x101LL_head x101LLL_ok x101LLR_ok
theorem x101LRLL_ok : x101.left.right.left.left.ok sub120Knots samples sector101.left 65536 16384 = true := axisJoin x101.left.right.left.left x101LRLL_head x101LRLLL_ok x101LRLLR_ok
theorem x101LRLR_ok : x101.left.right.left.right.ok sub120Knots samples sector101.left 81920 16384 = true := axisJoin x101.left.right.left.right x101LRLR_head x101LRLRL_ok x101LRLRR_ok
theorem x101LRL_ok : x101.left.right.left.ok sub120Knots samples sector101.left 65536 32768 = true := axisJoin x101.left.right.left x101LRL_head x101LRLL_ok x101LRLR_ok
theorem x101LRR_ok : x101.left.right.right.ok sub120Knots samples sector101.left 98304 32768 = true := axisJoin x101.left.right.right x101LRR_head x101LRRL_ok x101LRRR_ok
theorem x101LR_ok : x101.left.right.ok sub120Knots samples sector101.left 65536 65536 = true := axisJoin x101.left.right x101LR_head x101LRL_ok x101LRR_ok
theorem x101L_ok : x101.left.ok sub120Knots samples sector101.left 0 131072 = true := axisJoin x101.left x101L_head x101LL_ok x101LR_ok
theorem x101_ok : x101.ok sub120Knots samples sector101.left 0 262144 = true := axisJoin x101 x101_head x101L_ok x101R_ok
theorem y101LLLLRL_ok : y101.left.left.left.left.right.left.ok sub120Knots samples sector101.right 8192 4096 = true := axisJoin y101.left.left.left.left.right.left y101LLLLRL_head y101LLLLRLL_ok y101LLLLRLR_ok
theorem y101LLLLR_ok : y101.left.left.left.left.right.ok sub120Knots samples sector101.right 8192 8192 = true := axisJoin y101.left.left.left.left.right y101LLLLR_head y101LLLLRL_ok y101LLLLRR_ok
theorem y101LLLL_ok : y101.left.left.left.left.ok sub120Knots samples sector101.right 0 16384 = true := axisJoin y101.left.left.left.left y101LLLL_head y101LLLLL_ok y101LLLLR_ok
theorem y101LLLR_ok : y101.left.left.left.right.ok sub120Knots samples sector101.right 16384 16384 = true := axisJoin y101.left.left.left.right y101LLLR_head y101LLLRL_ok y101LLLRR_ok
theorem y101LLL_ok : y101.left.left.left.ok sub120Knots samples sector101.right 0 32768 = true := axisJoin y101.left.left.left y101LLL_head y101LLLL_ok y101LLLR_ok
theorem y101LLRL_ok : y101.left.left.right.left.ok sub120Knots samples sector101.right 32768 16384 = true := axisJoin y101.left.left.right.left y101LLRL_head y101LLRLL_ok y101LLRLR_ok
theorem y101LLR_ok : y101.left.left.right.ok sub120Knots samples sector101.right 32768 32768 = true := axisJoin y101.left.left.right y101LLR_head y101LLRL_ok y101LLRR_ok
theorem y101LL_ok : y101.left.left.ok sub120Knots samples sector101.right 0 65536 = true := axisJoin y101.left.left y101LL_head y101LLL_ok y101LLR_ok
theorem y101L_ok : y101.left.ok sub120Knots samples sector101.right 0 131072 = true := axisJoin y101.left y101L_head y101LL_ok y101LR_ok
theorem y101_ok : y101.ok sub120Knots samples sector101.right 0 262144 = true := axisJoin y101 y101_head y101L_ok y101R_ok
theorem tiles101AAAB_ok : tiles101AAAB.ok sector101 16384 0 16384 x101.left.left.left.right y101.left.left.left.left = true := fullJoin (by decide +kernel) tiles101AAABA_ok tiles101AAABB_ok tiles101AAABC_ok tiles101AAABD_ok
theorem tiles101AAA_ok : tiles101AAA.ok sector101 0 0 32768 x101.left.left.left y101.left.left.left = true := diagJoin (by decide +kernel) tiles101AAAA_ok tiles101AAAB_ok tiles101AAAC_ok
theorem tiles101AABD_ok : tiles101AABD.ok sector101 49152 16384 16384 x101.left.left.right.right y101.left.left.left.right = true := fullJoin (by decide +kernel) tiles101AABDA_ok tiles101AABDB_ok tiles101AABDC_ok tiles101AABDD_ok
theorem tiles101AAB_ok : tiles101AAB.ok sector101 32768 0 32768 x101.left.left.right y101.left.left.left = true := fullJoin (by decide +kernel) tiles101AABA_ok tiles101AABB_ok tiles101AABC_ok tiles101AABD_ok
theorem tiles101AA_ok : tiles101AA.ok sector101 0 0 65536 x101.left.left y101.left.left = true := diagJoin (by decide +kernel) tiles101AAA_ok tiles101AAB_ok tiles101AAC_ok
theorem tiles101ABAB_ok : tiles101ABAB.ok sector101 65536 16384 16384 x101.left.right.left.left y101.left.left.left.right = true := fullJoin (by decide +kernel) tiles101ABABA_ok tiles101ABABB_ok tiles101ABABC_ok tiles101ABABD_ok
theorem tiles101ABA_ok : tiles101ABA.ok sector101 65536 0 32768 x101.left.right.left y101.left.left.left = true := fullJoin (by decide +kernel) tiles101ABAA_ok tiles101ABAB_ok tiles101ABAC_ok tiles101ABAD_ok
theorem tiles101ABBC_ok : tiles101ABBC.ok sector101 81920 32768 16384 x101.left.right.left.right y101.left.left.right.left = true := fullJoin (by decide +kernel) tiles101ABBCA_ok tiles101ABBCB_ok tiles101ABBCC_ok tiles101ABBCD_ok
theorem tiles101ABB_ok : tiles101ABB.ok sector101 65536 32768 32768 x101.left.right.left y101.left.left.right = true := fullJoin (by decide +kernel) tiles101ABBA_ok tiles101ABBB_ok tiles101ABBC_ok tiles101ABBD_ok
theorem tiles101ABD_ok : tiles101ABD.ok sector101 98304 32768 32768 x101.left.right.right y101.left.left.right = true := fullJoin (by decide +kernel) tiles101ABDA_ok tiles101ABDB_ok tiles101ABDC_ok tiles101ABDD_ok
theorem tiles101AB_ok : tiles101AB.ok sector101 65536 0 65536 x101.left.right y101.left.left = true := fullJoin (by decide +kernel) tiles101ABA_ok tiles101ABB_ok tiles101ABC_ok tiles101ABD_ok
theorem tiles101A_ok : tiles101A.ok sector101 0 0 131072 x101.left y101.left = true := diagJoin (by decide +kernel) tiles101AA_ok tiles101AB_ok tiles101AC_ok
theorem tiles101_ok : tiles101.ok sector101 0 0 262144 x101 y101 = true := diagJoin (by decide +kernel) tiles101A_ok tiles101B_ok tiles101C_ok
theorem x117LLLRLL_ok : x117.left.left.left.right.left.left.ok sub120Knots samples sector117.left 16384 4096 = true := axisJoin x117.left.left.left.right.left.left x117LLLRLL_head x117LLLRLLL_ok x117LLLRLLR_ok
theorem x117LLLRLR_ok : x117.left.left.left.right.left.right.ok sub120Knots samples sector117.left 20480 4096 = true := axisJoin x117.left.left.left.right.left.right x117LLLRLR_head x117LLLRLRL_ok x117LLLRLRR_ok
theorem x117LLLRL_ok : x117.left.left.left.right.left.ok sub120Knots samples sector117.left 16384 8192 = true := axisJoin x117.left.left.left.right.left x117LLLRL_head x117LLLRLL_ok x117LLLRLR_ok
theorem x117LLLR_ok : x117.left.left.left.right.ok sub120Knots samples sector117.left 16384 16384 = true := axisJoin x117.left.left.left.right x117LLLR_head x117LLLRL_ok x117LLLRR_ok
theorem x117LLL_ok : x117.left.left.left.ok sub120Knots samples sector117.left 0 32768 = true := axisJoin x117.left.left.left x117LLL_head x117LLLL_ok x117LLLR_ok
theorem x117LLRL_ok : x117.left.left.right.left.ok sub120Knots samples sector117.left 32768 16384 = true := axisJoin x117.left.left.right.left x117LLRL_head x117LLRLL_ok x117LLRLR_ok
theorem x117LLRR_ok : x117.left.left.right.right.ok sub120Knots samples sector117.left 49152 16384 = true := axisJoin x117.left.left.right.right x117LLRR_head x117LLRRL_ok x117LLRRR_ok
theorem x117LLR_ok : x117.left.left.right.ok sub120Knots samples sector117.left 32768 32768 = true := axisJoin x117.left.left.right x117LLR_head x117LLRL_ok x117LLRR_ok
theorem x117LL_ok : x117.left.left.ok sub120Knots samples sector117.left 0 65536 = true := axisJoin x117.left.left x117LL_head x117LLL_ok x117LLR_ok
theorem x117LRLL_ok : x117.left.right.left.left.ok sub120Knots samples sector117.left 65536 16384 = true := axisJoin x117.left.right.left.left x117LRLL_head x117LRLLL_ok x117LRLLR_ok
theorem x117LRLR_ok : x117.left.right.left.right.ok sub120Knots samples sector117.left 81920 16384 = true := axisJoin x117.left.right.left.right x117LRLR_head x117LRLRL_ok x117LRLRR_ok
theorem x117LRL_ok : x117.left.right.left.ok sub120Knots samples sector117.left 65536 32768 = true := axisJoin x117.left.right.left x117LRL_head x117LRLL_ok x117LRLR_ok
theorem x117LR_ok : x117.left.right.ok sub120Knots samples sector117.left 65536 65536 = true := axisJoin x117.left.right x117LR_head x117LRL_ok x117LRR_ok
theorem x117L_ok : x117.left.ok sub120Knots samples sector117.left 0 131072 = true := axisJoin x117.left x117L_head x117LL_ok x117LR_ok
theorem x117_ok : x117.ok sub120Knots samples sector117.left 0 262144 = true := axisJoin x117 x117_head x117L_ok x117R_ok
theorem y117LLLLRL_ok : y117.left.left.left.left.right.left.ok sub120Knots samples sector117.right 8192 4096 = true := axisJoin y117.left.left.left.left.right.left y117LLLLRL_head y117LLLLRLL_ok y117LLLLRLR_ok
theorem y117LLLLR_ok : y117.left.left.left.left.right.ok sub120Knots samples sector117.right 8192 8192 = true := axisJoin y117.left.left.left.left.right y117LLLLR_head y117LLLLRL_ok y117LLLLRR_ok
theorem y117LLLL_ok : y117.left.left.left.left.ok sub120Knots samples sector117.right 0 16384 = true := axisJoin y117.left.left.left.left y117LLLL_head y117LLLLL_ok y117LLLLR_ok
theorem y117LLLR_ok : y117.left.left.left.right.ok sub120Knots samples sector117.right 16384 16384 = true := axisJoin y117.left.left.left.right y117LLLR_head y117LLLRL_ok y117LLLRR_ok
theorem y117LLL_ok : y117.left.left.left.ok sub120Knots samples sector117.right 0 32768 = true := axisJoin y117.left.left.left y117LLL_head y117LLLL_ok y117LLLR_ok
theorem y117LLRL_ok : y117.left.left.right.left.ok sub120Knots samples sector117.right 32768 16384 = true := axisJoin y117.left.left.right.left y117LLRL_head y117LLRLL_ok y117LLRLR_ok
theorem y117LLR_ok : y117.left.left.right.ok sub120Knots samples sector117.right 32768 32768 = true := axisJoin y117.left.left.right y117LLR_head y117LLRL_ok y117LLRR_ok
theorem y117LL_ok : y117.left.left.ok sub120Knots samples sector117.right 0 65536 = true := axisJoin y117.left.left y117LL_head y117LLL_ok y117LLR_ok
theorem y117L_ok : y117.left.ok sub120Knots samples sector117.right 0 131072 = true := axisJoin y117.left y117L_head y117LL_ok y117LR_ok
theorem y117_ok : y117.ok sub120Knots samples sector117.right 0 262144 = true := axisJoin y117 y117_head y117L_ok y117R_ok
theorem tiles117AAABB_ok : tiles117AAABB.ok sector117 16384 8192 8192 x117.left.left.left.right.left y117.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles117AAABBA_ok tiles117AAABBB_ok tiles117AAABBC_ok tiles117AAABBD_ok
theorem tiles117AAAB_ok : tiles117AAAB.ok sector117 16384 0 16384 x117.left.left.left.right y117.left.left.left.left = true := fullJoin (by decide +kernel) tiles117AAABA_ok tiles117AAABB_ok tiles117AAABC_ok tiles117AAABD_ok
theorem tiles117AAA_ok : tiles117AAA.ok sector117 0 0 32768 x117.left.left.left y117.left.left.left = true := diagJoin (by decide +kernel) tiles117AAAA_ok tiles117AAAB_ok tiles117AAAC_ok
theorem tiles117AABB_ok : tiles117AABB.ok sector117 32768 16384 16384 x117.left.left.right.left y117.left.left.left.right = true := fullJoin (by decide +kernel) tiles117AABBA_ok tiles117AABBB_ok tiles117AABBC_ok tiles117AABBD_ok
theorem tiles117AABD_ok : tiles117AABD.ok sector117 49152 16384 16384 x117.left.left.right.right y117.left.left.left.right = true := fullJoin (by decide +kernel) tiles117AABDA_ok tiles117AABDB_ok tiles117AABDC_ok tiles117AABDD_ok
theorem tiles117AAB_ok : tiles117AAB.ok sector117 32768 0 32768 x117.left.left.right y117.left.left.left = true := fullJoin (by decide +kernel) tiles117AABA_ok tiles117AABB_ok tiles117AABC_ok tiles117AABD_ok
theorem tiles117AA_ok : tiles117AA.ok sector117 0 0 65536 x117.left.left y117.left.left = true := diagJoin (by decide +kernel) tiles117AAA_ok tiles117AAB_ok tiles117AAC_ok
theorem tiles117ABBA_ok : tiles117ABBA.ok sector117 65536 32768 16384 x117.left.right.left.left y117.left.left.right.left = true := fullJoin (by decide +kernel) tiles117ABBAA_ok tiles117ABBAB_ok tiles117ABBAC_ok tiles117ABBAD_ok
theorem tiles117ABBC_ok : tiles117ABBC.ok sector117 81920 32768 16384 x117.left.right.left.right y117.left.left.right.left = true := fullJoin (by decide +kernel) tiles117ABBCA_ok tiles117ABBCB_ok tiles117ABBCC_ok tiles117ABBCD_ok
theorem tiles117ABB_ok : tiles117ABB.ok sector117 65536 32768 32768 x117.left.right.left y117.left.left.right = true := fullJoin (by decide +kernel) tiles117ABBA_ok tiles117ABBB_ok tiles117ABBC_ok tiles117ABBD_ok
theorem tiles117AB_ok : tiles117AB.ok sector117 65536 0 65536 x117.left.right y117.left.left = true := fullJoin (by decide +kernel) tiles117ABA_ok tiles117ABB_ok tiles117ABC_ok tiles117ABD_ok
theorem tiles117A_ok : tiles117A.ok sector117 0 0 131072 x117.left y117.left = true := diagJoin (by decide +kernel) tiles117AA_ok tiles117AB_ok tiles117AC_ok
theorem tiles117_ok : tiles117.ok sector117 0 0 262144 x117 y117 = true := diagJoin (by decide +kernel) tiles117A_ok tiles117B_ok tiles117C_ok
theorem x133LLLL_ok : x133.left.left.left.left.ok sub120Knots samples sector133.left 0 16384 = true := axisJoin x133.left.left.left.left x133LLLL_head x133LLLLL_ok x133LLLLR_ok
theorem x133LLLRL_ok : x133.left.left.left.right.left.ok sub120Knots samples sector133.left 16384 8192 = true := axisJoin x133.left.left.left.right.left x133LLLRL_head x133LLLRLL_ok x133LLLRLR_ok
theorem x133LLLR_ok : x133.left.left.left.right.ok sub120Knots samples sector133.left 16384 16384 = true := axisJoin x133.left.left.left.right x133LLLR_head x133LLLRL_ok x133LLLRR_ok
theorem x133LLL_ok : x133.left.left.left.ok sub120Knots samples sector133.left 0 32768 = true := axisJoin x133.left.left.left x133LLL_head x133LLLL_ok x133LLLR_ok
theorem x133LLRL_ok : x133.left.left.right.left.ok sub120Knots samples sector133.left 32768 16384 = true := axisJoin x133.left.left.right.left x133LLRL_head x133LLRLL_ok x133LLRLR_ok
theorem x133LLRR_ok : x133.left.left.right.right.ok sub120Knots samples sector133.left 49152 16384 = true := axisJoin x133.left.left.right.right x133LLRR_head x133LLRRL_ok x133LLRRR_ok
theorem x133LLR_ok : x133.left.left.right.ok sub120Knots samples sector133.left 32768 32768 = true := axisJoin x133.left.left.right x133LLR_head x133LLRL_ok x133LLRR_ok
theorem x133LL_ok : x133.left.left.ok sub120Knots samples sector133.left 0 65536 = true := axisJoin x133.left.left x133LL_head x133LLL_ok x133LLR_ok
theorem x133LRLL_ok : x133.left.right.left.left.ok sub120Knots samples sector133.left 65536 16384 = true := axisJoin x133.left.right.left.left x133LRLL_head x133LRLLL_ok x133LRLLR_ok
theorem x133LRL_ok : x133.left.right.left.ok sub120Knots samples sector133.left 65536 32768 = true := axisJoin x133.left.right.left x133LRL_head x133LRLL_ok x133LRLR_ok
theorem x133LR_ok : x133.left.right.ok sub120Knots samples sector133.left 65536 65536 = true := axisJoin x133.left.right x133LR_head x133LRL_ok x133LRR_ok
theorem x133L_ok : x133.left.ok sub120Knots samples sector133.left 0 131072 = true := axisJoin x133.left x133L_head x133LL_ok x133LR_ok
theorem x133_ok : x133.ok sub120Knots samples sector133.left 0 262144 = true := axisJoin x133 x133_head x133L_ok x133R_ok
theorem y133LLLLRL_ok : y133.left.left.left.left.right.left.ok sub120Knots samples sector133.right 8192 4096 = true := axisJoin y133.left.left.left.left.right.left y133LLLLRL_head y133LLLLRLL_ok y133LLLLRLR_ok
theorem y133LLLLR_ok : y133.left.left.left.left.right.ok sub120Knots samples sector133.right 8192 8192 = true := axisJoin y133.left.left.left.left.right y133LLLLR_head y133LLLLRL_ok y133LLLLRR_ok
theorem y133LLLL_ok : y133.left.left.left.left.ok sub120Knots samples sector133.right 0 16384 = true := axisJoin y133.left.left.left.left y133LLLL_head y133LLLLL_ok y133LLLLR_ok
theorem y133LLLR_ok : y133.left.left.left.right.ok sub120Knots samples sector133.right 16384 16384 = true := axisJoin y133.left.left.left.right y133LLLR_head y133LLLRL_ok y133LLLRR_ok
theorem y133LLL_ok : y133.left.left.left.ok sub120Knots samples sector133.right 0 32768 = true := axisJoin y133.left.left.left y133LLL_head y133LLLL_ok y133LLLR_ok
theorem y133LLRL_ok : y133.left.left.right.left.ok sub120Knots samples sector133.right 32768 16384 = true := axisJoin y133.left.left.right.left y133LLRL_head y133LLRLL_ok y133LLRLR_ok
theorem y133LLR_ok : y133.left.left.right.ok sub120Knots samples sector133.right 32768 32768 = true := axisJoin y133.left.left.right y133LLR_head y133LLRL_ok y133LLRR_ok
theorem y133LL_ok : y133.left.left.ok sub120Knots samples sector133.right 0 65536 = true := axisJoin y133.left.left y133LL_head y133LLL_ok y133LLR_ok
theorem y133L_ok : y133.left.ok sub120Knots samples sector133.right 0 131072 = true := axisJoin y133.left y133L_head y133LL_ok y133LR_ok
theorem y133_ok : y133.ok sub120Knots samples sector133.right 0 262144 = true := axisJoin y133 y133_head y133L_ok y133R_ok
theorem tiles133AAA_ok : tiles133AAA.ok sector133 0 0 32768 x133.left.left.left y133.left.left.left = true := diagJoin (by decide +kernel) tiles133AAAA_ok tiles133AAAB_ok tiles133AAAC_ok
theorem tiles133AABB_ok : tiles133AABB.ok sector133 32768 16384 16384 x133.left.left.right.left y133.left.left.left.right = true := fullJoin (by decide +kernel) tiles133AABBA_ok tiles133AABBB_ok tiles133AABBC_ok tiles133AABBD_ok
theorem tiles133AAB_ok : tiles133AAB.ok sector133 32768 0 32768 x133.left.left.right y133.left.left.left = true := fullJoin (by decide +kernel) tiles133AABA_ok tiles133AABB_ok tiles133AABC_ok tiles133AABD_ok
theorem tiles133AACB_ok : tiles133AACB.ok sector133 49152 32768 16384 x133.left.left.right.right y133.left.left.right.left = true := fullJoin (by decide +kernel) tiles133AACBA_ok tiles133AACBB_ok tiles133AACBC_ok tiles133AACBD_ok
theorem tiles133AAC_ok : tiles133AAC.ok sector133 32768 32768 32768 x133.left.left.right y133.left.left.right = true := diagJoin (by decide +kernel) tiles133AACA_ok tiles133AACB_ok tiles133AACC_ok
theorem tiles133AA_ok : tiles133AA.ok sector133 0 0 65536 x133.left.left y133.left.left = true := diagJoin (by decide +kernel) tiles133AAA_ok tiles133AAB_ok tiles133AAC_ok
theorem tiles133ABB_ok : tiles133ABB.ok sector133 65536 32768 32768 x133.left.right.left y133.left.left.right = true := fullJoin (by decide +kernel) tiles133ABBA_ok tiles133ABBB_ok tiles133ABBC_ok tiles133ABBD_ok
theorem tiles133AB_ok : tiles133AB.ok sector133 65536 0 65536 x133.left.right y133.left.left = true := fullJoin (by decide +kernel) tiles133ABA_ok tiles133ABB_ok tiles133ABC_ok tiles133ABD_ok
theorem tiles133A_ok : tiles133A.ok sector133 0 0 131072 x133.left y133.left = true := diagJoin (by decide +kernel) tiles133AA_ok tiles133AB_ok tiles133AC_ok
theorem tiles133_ok : tiles133.ok sector133 0 0 262144 x133 y133 = true := diagJoin (by decide +kernel) tiles133A_ok tiles133B_ok tiles133C_ok
theorem x149LLLLRRL_ok : x149.left.left.left.left.right.right.left.ok sub120Knots samples sector149.left 12288 2048 = true := axisJoin x149.left.left.left.left.right.right.left x149LLLLRRL_head x149LLLLRRLL_ok x149LLLLRRLR_ok
theorem x149LLLLRRR_ok : x149.left.left.left.left.right.right.right.ok sub120Knots samples sector149.left 14336 2048 = true := axisJoin x149.left.left.left.left.right.right.right x149LLLLRRR_head x149LLLLRRRL_ok x149LLLLRRRR_ok
theorem x149LLLLRR_ok : x149.left.left.left.left.right.right.ok sub120Knots samples sector149.left 12288 4096 = true := axisJoin x149.left.left.left.left.right.right x149LLLLRR_head x149LLLLRRL_ok x149LLLLRRR_ok
theorem x149LLLLR_ok : x149.left.left.left.left.right.ok sub120Knots samples sector149.left 8192 8192 = true := axisJoin x149.left.left.left.left.right x149LLLLR_head x149LLLLRL_ok x149LLLLRR_ok
theorem x149LLLL_ok : x149.left.left.left.left.ok sub120Knots samples sector149.left 0 16384 = true := axisJoin x149.left.left.left.left x149LLLL_head x149LLLLL_ok x149LLLLR_ok
theorem x149LLLRL_ok : x149.left.left.left.right.left.ok sub120Knots samples sector149.left 16384 8192 = true := axisJoin x149.left.left.left.right.left x149LLLRL_head x149LLLRLL_ok x149LLLRLR_ok
theorem x149LLLR_ok : x149.left.left.left.right.ok sub120Knots samples sector149.left 16384 16384 = true := axisJoin x149.left.left.left.right x149LLLR_head x149LLLRL_ok x149LLLRR_ok
theorem x149LLL_ok : x149.left.left.left.ok sub120Knots samples sector149.left 0 32768 = true := axisJoin x149.left.left.left x149LLL_head x149LLLL_ok x149LLLR_ok
theorem x149LLRL_ok : x149.left.left.right.left.ok sub120Knots samples sector149.left 32768 16384 = true := axisJoin x149.left.left.right.left x149LLRL_head x149LLRLL_ok x149LLRLR_ok
theorem x149LLRR_ok : x149.left.left.right.right.ok sub120Knots samples sector149.left 49152 16384 = true := axisJoin x149.left.left.right.right x149LLRR_head x149LLRRL_ok x149LLRRR_ok
theorem x149LLR_ok : x149.left.left.right.ok sub120Knots samples sector149.left 32768 32768 = true := axisJoin x149.left.left.right x149LLR_head x149LLRL_ok x149LLRR_ok
theorem x149LL_ok : x149.left.left.ok sub120Knots samples sector149.left 0 65536 = true := axisJoin x149.left.left x149LL_head x149LLL_ok x149LLR_ok
theorem x149LRLL_ok : x149.left.right.left.left.ok sub120Knots samples sector149.left 65536 16384 = true := axisJoin x149.left.right.left.left x149LRLL_head x149LRLLL_ok x149LRLLR_ok
theorem x149LRL_ok : x149.left.right.left.ok sub120Knots samples sector149.left 65536 32768 = true := axisJoin x149.left.right.left x149LRL_head x149LRLL_ok x149LRLR_ok
theorem x149LR_ok : x149.left.right.ok sub120Knots samples sector149.left 65536 65536 = true := axisJoin x149.left.right x149LR_head x149LRL_ok x149LRR_ok
theorem x149L_ok : x149.left.ok sub120Knots samples sector149.left 0 131072 = true := axisJoin x149.left x149L_head x149LL_ok x149LR_ok
theorem x149_ok : x149.ok sub120Knots samples sector149.left 0 262144 = true := axisJoin x149 x149_head x149L_ok x149R_ok
theorem y149LLLLRLR_ok : y149.left.left.left.left.right.left.right.ok sub120Knots samples sector149.right 10240 2048 = true := axisJoin y149.left.left.left.left.right.left.right y149LLLLRLR_head y149LLLLRLRL_ok y149LLLLRLRR_ok
theorem y149LLLLRL_ok : y149.left.left.left.left.right.left.ok sub120Knots samples sector149.right 8192 4096 = true := axisJoin y149.left.left.left.left.right.left y149LLLLRL_head y149LLLLRLL_ok y149LLLLRLR_ok
theorem y149LLLLR_ok : y149.left.left.left.left.right.ok sub120Knots samples sector149.right 8192 8192 = true := axisJoin y149.left.left.left.left.right y149LLLLR_head y149LLLLRL_ok y149LLLLRR_ok
theorem y149LLLL_ok : y149.left.left.left.left.ok sub120Knots samples sector149.right 0 16384 = true := axisJoin y149.left.left.left.left y149LLLL_head y149LLLLL_ok y149LLLLR_ok
theorem y149LLLR_ok : y149.left.left.left.right.ok sub120Knots samples sector149.right 16384 16384 = true := axisJoin y149.left.left.left.right y149LLLR_head y149LLLRL_ok y149LLLRR_ok
theorem y149LLL_ok : y149.left.left.left.ok sub120Knots samples sector149.right 0 32768 = true := axisJoin y149.left.left.left y149LLL_head y149LLLL_ok y149LLLR_ok
theorem y149LLRL_ok : y149.left.left.right.left.ok sub120Knots samples sector149.right 32768 16384 = true := axisJoin y149.left.left.right.left y149LLRL_head y149LLRLL_ok y149LLRLR_ok
theorem y149LLRR_ok : y149.left.left.right.right.ok sub120Knots samples sector149.right 49152 16384 = true := axisJoin y149.left.left.right.right y149LLRR_head y149LLRRL_ok y149LLRRR_ok
theorem y149LLR_ok : y149.left.left.right.ok sub120Knots samples sector149.right 32768 32768 = true := axisJoin y149.left.left.right y149LLR_head y149LLRL_ok y149LLRR_ok
theorem y149LL_ok : y149.left.left.ok sub120Knots samples sector149.right 0 65536 = true := axisJoin y149.left.left y149LL_head y149LLL_ok y149LLR_ok
theorem y149L_ok : y149.left.ok sub120Knots samples sector149.right 0 131072 = true := axisJoin y149.left y149L_head y149LL_ok y149LR_ok
theorem y149_ok : y149.ok sub120Knots samples sector149.right 0 262144 = true := axisJoin y149 y149_head y149L_ok y149R_ok
theorem tiles149AAAACB_ok : tiles149AAAACB.ok sector149 12288 8192 4096 x149.left.left.left.left.right.right y149.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles149AAAACBA_ok tiles149AAAACBB_ok tiles149AAAACBC_ok tiles149AAAACBD_ok
theorem tiles149AAAAC_ok : tiles149AAAAC.ok sector149 8192 8192 8192 x149.left.left.left.left.right y149.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles149AAAACA_ok tiles149AAAACB_ok tiles149AAAACC_ok
theorem tiles149AAAA_ok : tiles149AAAA.ok sector149 0 0 16384 x149.left.left.left.left y149.left.left.left.left = true := diagJoin (by decide +kernel) tiles149AAAAA_ok tiles149AAAAB_ok tiles149AAAAC_ok
theorem tiles149AAAC_ok : tiles149AAAC.ok sector149 16384 16384 16384 x149.left.left.left.right y149.left.left.left.right = true := diagJoin (by decide +kernel) tiles149AAACA_ok tiles149AAACB_ok tiles149AAACC_ok
theorem tiles149AAA_ok : tiles149AAA.ok sector149 0 0 32768 x149.left.left.left y149.left.left.left = true := diagJoin (by decide +kernel) tiles149AAAA_ok tiles149AAAB_ok tiles149AAAC_ok
theorem tiles149AACB_ok : tiles149AACB.ok sector149 49152 32768 16384 x149.left.left.right.right y149.left.left.right.left = true := fullJoin (by decide +kernel) tiles149AACBA_ok tiles149AACBB_ok tiles149AACBC_ok tiles149AACBD_ok
theorem tiles149AAC_ok : tiles149AAC.ok sector149 32768 32768 32768 x149.left.left.right y149.left.left.right = true := diagJoin (by decide +kernel) tiles149AACA_ok tiles149AACB_ok tiles149AACC_ok
theorem tiles149AA_ok : tiles149AA.ok sector149 0 0 65536 x149.left.left y149.left.left = true := diagJoin (by decide +kernel) tiles149AAA_ok tiles149AAB_ok tiles149AAC_ok
theorem tiles149ABBBA_ok : tiles149ABBBA.ok sector149 65536 49152 8192 x149.left.right.left.left.left y149.left.left.right.right.left = true := fullJoin (by decide +kernel) tiles149ABBBAA_ok tiles149ABBBAB_ok tiles149ABBBAC_ok tiles149ABBBAD_ok
theorem tiles149ABBB_ok : tiles149ABBB.ok sector149 65536 49152 16384 x149.left.right.left.left y149.left.left.right.right = true := fullJoin (by decide +kernel) tiles149ABBBA_ok tiles149ABBBB_ok tiles149ABBBC_ok tiles149ABBBD_ok
theorem tiles149ABB_ok : tiles149ABB.ok sector149 65536 32768 32768 x149.left.right.left y149.left.left.right = true := fullJoin (by decide +kernel) tiles149ABBA_ok tiles149ABBB_ok tiles149ABBC_ok tiles149ABBD_ok
theorem tiles149AB_ok : tiles149AB.ok sector149 65536 0 65536 x149.left.right y149.left.left = true := fullJoin (by decide +kernel) tiles149ABA_ok tiles149ABB_ok tiles149ABC_ok tiles149ABD_ok
theorem tiles149A_ok : tiles149A.ok sector149 0 0 131072 x149.left y149.left = true := diagJoin (by decide +kernel) tiles149AA_ok tiles149AB_ok tiles149AC_ok
theorem tiles149_ok : tiles149.ok sector149 0 0 262144 x149 y149 = true := diagJoin (by decide +kernel) tiles149A_ok tiles149B_ok tiles149C_ok
theorem x165LLLLLLL_ok : x165.left.left.left.left.left.left.left.ok sub120Knots samples sector165.left 0 2048 = true := axisJoin x165.left.left.left.left.left.left.left x165LLLLLLL_head x165LLLLLLLL_ok x165LLLLLLLR_ok
theorem x165LLLLLL_ok : x165.left.left.left.left.left.left.ok sub120Knots samples sector165.left 0 4096 = true := axisJoin x165.left.left.left.left.left.left x165LLLLLL_head x165LLLLLLL_ok x165LLLLLLR_ok
theorem x165LLLLL_ok : x165.left.left.left.left.left.ok sub120Knots samples sector165.left 0 8192 = true := axisJoin x165.left.left.left.left.left x165LLLLL_head x165LLLLLL_ok x165LLLLLR_ok
theorem x165LLLLRL_ok : x165.left.left.left.left.right.left.ok sub120Knots samples sector165.left 8192 4096 = true := axisJoin x165.left.left.left.left.right.left x165LLLLRL_head x165LLLLRLL_ok x165LLLLRLR_ok
theorem x165LLLLR_ok : x165.left.left.left.left.right.ok sub120Knots samples sector165.left 8192 8192 = true := axisJoin x165.left.left.left.left.right x165LLLLR_head x165LLLLRL_ok x165LLLLRR_ok
theorem x165LLLL_ok : x165.left.left.left.left.ok sub120Knots samples sector165.left 0 16384 = true := axisJoin x165.left.left.left.left x165LLLL_head x165LLLLL_ok x165LLLLR_ok
theorem x165LLLRL_ok : x165.left.left.left.right.left.ok sub120Knots samples sector165.left 16384 8192 = true := axisJoin x165.left.left.left.right.left x165LLLRL_head x165LLLRLL_ok x165LLLRLR_ok
theorem x165LLLR_ok : x165.left.left.left.right.ok sub120Knots samples sector165.left 16384 16384 = true := axisJoin x165.left.left.left.right x165LLLR_head x165LLLRL_ok x165LLLRR_ok
theorem x165LLL_ok : x165.left.left.left.ok sub120Knots samples sector165.left 0 32768 = true := axisJoin x165.left.left.left x165LLL_head x165LLLL_ok x165LLLR_ok
theorem x165LLRLR_ok : x165.left.left.right.left.right.ok sub120Knots samples sector165.left 40960 8192 = true := axisJoin x165.left.left.right.left.right x165LLRLR_head x165LLRLRL_ok x165LLRLRR_ok
theorem x165LLRL_ok : x165.left.left.right.left.ok sub120Knots samples sector165.left 32768 16384 = true := axisJoin x165.left.left.right.left x165LLRL_head x165LLRLL_ok x165LLRLR_ok
theorem x165LLRR_ok : x165.left.left.right.right.ok sub120Knots samples sector165.left 49152 16384 = true := axisJoin x165.left.left.right.right x165LLRR_head x165LLRRL_ok x165LLRRR_ok
theorem x165LLR_ok : x165.left.left.right.ok sub120Knots samples sector165.left 32768 32768 = true := axisJoin x165.left.left.right x165LLR_head x165LLRL_ok x165LLRR_ok
theorem x165LL_ok : x165.left.left.ok sub120Knots samples sector165.left 0 65536 = true := axisJoin x165.left.left x165LL_head x165LLL_ok x165LLR_ok
theorem x165LRL_ok : x165.left.right.left.ok sub120Knots samples sector165.left 65536 32768 = true := axisJoin x165.left.right.left x165LRL_head x165LRLL_ok x165LRLR_ok
theorem x165LR_ok : x165.left.right.ok sub120Knots samples sector165.left 65536 65536 = true := axisJoin x165.left.right x165LR_head x165LRL_ok x165LRR_ok
theorem x165L_ok : x165.left.ok sub120Knots samples sector165.left 0 131072 = true := axisJoin x165.left x165L_head x165LL_ok x165LR_ok
theorem x165_ok : x165.ok sub120Knots samples sector165.left 0 262144 = true := axisJoin x165 x165_head x165L_ok x165R_ok
theorem y165LLLLLLL_ok : y165.left.left.left.left.left.left.left.ok sub120Knots samples sector165.right 0 2048 = true := axisJoin y165.left.left.left.left.left.left.left y165LLLLLLL_head y165LLLLLLLL_ok y165LLLLLLLR_ok
theorem y165LLLLLL_ok : y165.left.left.left.left.left.left.ok sub120Knots samples sector165.right 0 4096 = true := axisJoin y165.left.left.left.left.left.left y165LLLLLL_head y165LLLLLLL_ok y165LLLLLLR_ok
theorem y165LLLLL_ok : y165.left.left.left.left.left.ok sub120Knots samples sector165.right 0 8192 = true := axisJoin y165.left.left.left.left.left y165LLLLL_head y165LLLLLL_ok y165LLLLLR_ok
theorem y165LLLLRL_ok : y165.left.left.left.left.right.left.ok sub120Knots samples sector165.right 8192 4096 = true := axisJoin y165.left.left.left.left.right.left y165LLLLRL_head y165LLLLRLL_ok y165LLLLRLR_ok
theorem y165LLLLR_ok : y165.left.left.left.left.right.ok sub120Knots samples sector165.right 8192 8192 = true := axisJoin y165.left.left.left.left.right y165LLLLR_head y165LLLLRL_ok y165LLLLRR_ok
theorem y165LLLL_ok : y165.left.left.left.left.ok sub120Knots samples sector165.right 0 16384 = true := axisJoin y165.left.left.left.left y165LLLL_head y165LLLLL_ok y165LLLLR_ok
theorem y165LLLR_ok : y165.left.left.left.right.ok sub120Knots samples sector165.right 16384 16384 = true := axisJoin y165.left.left.left.right y165LLLR_head y165LLLRL_ok y165LLLRR_ok
theorem y165LLL_ok : y165.left.left.left.ok sub120Knots samples sector165.right 0 32768 = true := axisJoin y165.left.left.left y165LLL_head y165LLLL_ok y165LLLR_ok
theorem y165LLRLR_ok : y165.left.left.right.left.right.ok sub120Knots samples sector165.right 40960 8192 = true := axisJoin y165.left.left.right.left.right y165LLRLR_head y165LLRLRL_ok y165LLRLRR_ok
theorem y165LLRL_ok : y165.left.left.right.left.ok sub120Knots samples sector165.right 32768 16384 = true := axisJoin y165.left.left.right.left y165LLRL_head y165LLRLL_ok y165LLRLR_ok
theorem y165LLRR_ok : y165.left.left.right.right.ok sub120Knots samples sector165.right 49152 16384 = true := axisJoin y165.left.left.right.right y165LLRR_head y165LLRRL_ok y165LLRRR_ok
theorem y165LLR_ok : y165.left.left.right.ok sub120Knots samples sector165.right 32768 32768 = true := axisJoin y165.left.left.right y165LLR_head y165LLRL_ok y165LLRR_ok
theorem y165LL_ok : y165.left.left.ok sub120Knots samples sector165.right 0 65536 = true := axisJoin y165.left.left y165LL_head y165LLL_ok y165LLR_ok
theorem y165L_ok : y165.left.ok sub120Knots samples sector165.right 0 131072 = true := axisJoin y165.left y165L_head y165LL_ok y165LR_ok
theorem y165_ok : y165.ok sub120Knots samples sector165.right 0 262144 = true := axisJoin y165 y165_head y165L_ok y165R_ok
theorem tiles165AAAAA_ok : tiles165AAAAA.ok sector165 0 0 8192 x165.left.left.left.left.left y165.left.left.left.left.left = true := diagJoin (by decide +kernel) tiles165AAAAAA_ok tiles165AAAAAB_ok tiles165AAAAAC_ok
theorem tiles165AAAAC_ok : tiles165AAAAC.ok sector165 8192 8192 8192 x165.left.left.left.left.right y165.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles165AAAACA_ok tiles165AAAACB_ok tiles165AAAACC_ok
theorem tiles165AAAA_ok : tiles165AAAA.ok sector165 0 0 16384 x165.left.left.left.left y165.left.left.left.left = true := diagJoin (by decide +kernel) tiles165AAAAA_ok tiles165AAAAB_ok tiles165AAAAC_ok
theorem tiles165AAACA_ok : tiles165AAACA.ok sector165 16384 16384 8192 x165.left.left.left.right.left y165.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles165AAACAA_ok tiles165AAACAB_ok tiles165AAACAC_ok
theorem tiles165AAAC_ok : tiles165AAAC.ok sector165 16384 16384 16384 x165.left.left.left.right y165.left.left.left.right = true := diagJoin (by decide +kernel) tiles165AAACA_ok tiles165AAACB_ok tiles165AAACC_ok
theorem tiles165AAA_ok : tiles165AAA.ok sector165 0 0 32768 x165.left.left.left y165.left.left.left = true := diagJoin (by decide +kernel) tiles165AAAA_ok tiles165AAAB_ok tiles165AAAC_ok
theorem tiles165AACA_ok : tiles165AACA.ok sector165 32768 32768 16384 x165.left.left.right.left y165.left.left.right.left = true := diagJoin (by decide +kernel) tiles165AACAA_ok tiles165AACAB_ok tiles165AACAC_ok
theorem tiles165AACC_ok : tiles165AACC.ok sector165 49152 49152 16384 x165.left.left.right.right y165.left.left.right.right = true := diagJoin (by decide +kernel) tiles165AACCA_ok tiles165AACCB_ok tiles165AACCC_ok
theorem tiles165AAC_ok : tiles165AAC.ok sector165 32768 32768 32768 x165.left.left.right y165.left.left.right = true := diagJoin (by decide +kernel) tiles165AACA_ok tiles165AACB_ok tiles165AACC_ok
theorem tiles165AA_ok : tiles165AA.ok sector165 0 0 65536 x165.left.left y165.left.left = true := diagJoin (by decide +kernel) tiles165AAA_ok tiles165AAB_ok tiles165AAC_ok
theorem tiles165AC_ok : tiles165AC.ok sector165 65536 65536 65536 x165.left.right y165.left.right = true := diagJoin (by decide +kernel) tiles165ACA_ok tiles165ACB_ok tiles165ACC_ok
theorem tiles165A_ok : tiles165A.ok sector165 0 0 131072 x165.left y165.left = true := diagJoin (by decide +kernel) tiles165AA_ok tiles165AB_ok tiles165AC_ok
theorem tiles165_ok : tiles165.ok sector165 0 0 262144 x165 y165 = true := diagJoin (by decide +kernel) tiles165A_ok tiles165B_ok tiles165C_ok
end PerdewSunFx.Sub120
