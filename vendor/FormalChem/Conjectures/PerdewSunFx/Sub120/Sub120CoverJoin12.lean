import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk12
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk22
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk38
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk54
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk70
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk87
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk101
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk115
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk131
import Conjectures.PerdewSunFx.Sub120.Sub120CoverChunk147

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x12_ok : x12.ok sub120Knots samples sector12.left 0 262144 = true := axisJoin x12 x12_head x12L_ok x12R_ok
theorem x28LR_ok : x28.left.right.ok sub120Knots samples sector28.left 65536 65536 = true := axisJoin x28.left.right x28LR_head x28LRL_ok x28LRR_ok
theorem x28L_ok : x28.left.ok sub120Knots samples sector28.left 0 131072 = true := axisJoin x28.left x28L_head x28LL_ok x28LR_ok
theorem x28_ok : x28.ok sub120Knots samples sector28.left 0 262144 = true := axisJoin x28 x28_head x28L_ok x28R_ok
theorem tiles28A_ok : tiles28A.ok sector28 0 0 131072 x28.left y28.left = true := diagJoin (by decide +kernel) tiles28AA_ok tiles28AB_ok tiles28AC_ok
theorem tiles28_ok : tiles28.ok sector28 0 0 262144 x28 y28 = true := diagJoin (by decide +kernel) tiles28A_ok tiles28B_ok tiles28C_ok
theorem x44LRL_ok : x44.left.right.left.ok sub120Knots samples sector44.left 65536 32768 = true := axisJoin x44.left.right.left x44LRL_head x44LRLL_ok x44LRLR_ok
theorem x44LRR_ok : x44.left.right.right.ok sub120Knots samples sector44.left 98304 32768 = true := axisJoin x44.left.right.right x44LRR_head x44LRRL_ok x44LRRR_ok
theorem x44LR_ok : x44.left.right.ok sub120Knots samples sector44.left 65536 65536 = true := axisJoin x44.left.right x44LR_head x44LRL_ok x44LRR_ok
theorem x44L_ok : x44.left.ok sub120Knots samples sector44.left 0 131072 = true := axisJoin x44.left x44L_head x44LL_ok x44LR_ok
theorem x44_ok : x44.ok sub120Knots samples sector44.left 0 262144 = true := axisJoin x44 x44_head x44L_ok x44R_ok
theorem tiles44AB_ok : tiles44AB.ok sector44 65536 0 65536 x44.left.right y44.left.left = true := fullJoin (by decide +kernel) tiles44ABA_ok tiles44ABB_ok tiles44ABC_ok tiles44ABD_ok
theorem tiles44A_ok : tiles44A.ok sector44 0 0 131072 x44.left y44.left = true := diagJoin (by decide +kernel) tiles44AA_ok tiles44AB_ok tiles44AC_ok
theorem tiles44_ok : tiles44.ok sector44 0 0 262144 x44 y44 = true := diagJoin (by decide +kernel) tiles44A_ok tiles44B_ok tiles44C_ok
theorem x60LLR_ok : x60.left.left.right.ok sub120Knots samples sector60.left 32768 32768 = true := axisJoin x60.left.left.right x60LLR_head x60LLRL_ok x60LLRR_ok
theorem x60LL_ok : x60.left.left.ok sub120Knots samples sector60.left 0 65536 = true := axisJoin x60.left.left x60LL_head x60LLL_ok x60LLR_ok
theorem x60LRL_ok : x60.left.right.left.ok sub120Knots samples sector60.left 65536 32768 = true := axisJoin x60.left.right.left x60LRL_head x60LRLL_ok x60LRLR_ok
theorem x60LRR_ok : x60.left.right.right.ok sub120Knots samples sector60.left 98304 32768 = true := axisJoin x60.left.right.right x60LRR_head x60LRRL_ok x60LRRR_ok
theorem x60LR_ok : x60.left.right.ok sub120Knots samples sector60.left 65536 65536 = true := axisJoin x60.left.right x60LR_head x60LRL_ok x60LRR_ok
theorem x60L_ok : x60.left.ok sub120Knots samples sector60.left 0 131072 = true := axisJoin x60.left x60L_head x60LL_ok x60LR_ok
theorem x60_ok : x60.ok sub120Knots samples sector60.left 0 262144 = true := axisJoin x60 x60_head x60L_ok x60R_ok
theorem y60LLL_ok : y60.left.left.left.ok sub120Knots samples sector60.right 0 32768 = true := axisJoin y60.left.left.left y60LLL_head y60LLLL_ok y60LLLR_ok
theorem y60LL_ok : y60.left.left.ok sub120Knots samples sector60.right 0 65536 = true := axisJoin y60.left.left y60LL_head y60LLL_ok y60LLR_ok
theorem y60L_ok : y60.left.ok sub120Knots samples sector60.right 0 131072 = true := axisJoin y60.left y60L_head y60LL_ok y60LR_ok
theorem y60_ok : y60.ok sub120Knots samples sector60.right 0 262144 = true := axisJoin y60 y60_head y60L_ok y60R_ok
theorem tiles60AB_ok : tiles60AB.ok sector60 65536 0 65536 x60.left.right y60.left.left = true := fullJoin (by decide +kernel) tiles60ABA_ok tiles60ABB_ok tiles60ABC_ok tiles60ABD_ok
theorem tiles60A_ok : tiles60A.ok sector60 0 0 131072 x60.left y60.left = true := diagJoin (by decide +kernel) tiles60AA_ok tiles60AB_ok tiles60AC_ok
theorem tiles60_ok : tiles60.ok sector60 0 0 262144 x60 y60 = true := diagJoin (by decide +kernel) tiles60A_ok tiles60B_ok tiles60C_ok
theorem x76LLRL_ok : x76.left.left.right.left.ok sub120Knots samples sector76.left 32768 16384 = true := axisJoin x76.left.left.right.left x76LLRL_head x76LLRLL_ok x76LLRLR_ok
theorem x76LLR_ok : x76.left.left.right.ok sub120Knots samples sector76.left 32768 32768 = true := axisJoin x76.left.left.right x76LLR_head x76LLRL_ok x76LLRR_ok
theorem x76LL_ok : x76.left.left.ok sub120Knots samples sector76.left 0 65536 = true := axisJoin x76.left.left x76LL_head x76LLL_ok x76LLR_ok
theorem x76LRL_ok : x76.left.right.left.ok sub120Knots samples sector76.left 65536 32768 = true := axisJoin x76.left.right.left x76LRL_head x76LRLL_ok x76LRLR_ok
theorem x76LRRL_ok : x76.left.right.right.left.ok sub120Knots samples sector76.left 98304 16384 = true := axisJoin x76.left.right.right.left x76LRRL_head x76LRRLL_ok x76LRRLR_ok
theorem x76LRR_ok : x76.left.right.right.ok sub120Knots samples sector76.left 98304 32768 = true := axisJoin x76.left.right.right x76LRR_head x76LRRL_ok x76LRRR_ok
theorem x76LR_ok : x76.left.right.ok sub120Knots samples sector76.left 65536 65536 = true := axisJoin x76.left.right x76LR_head x76LRL_ok x76LRR_ok
theorem x76L_ok : x76.left.ok sub120Knots samples sector76.left 0 131072 = true := axisJoin x76.left x76L_head x76LL_ok x76LR_ok
theorem x76_ok : x76.ok sub120Knots samples sector76.left 0 262144 = true := axisJoin x76 x76_head x76L_ok x76R_ok
theorem y76LLL_ok : y76.left.left.left.ok sub120Knots samples sector76.right 0 32768 = true := axisJoin y76.left.left.left y76LLL_head y76LLLL_ok y76LLLR_ok
theorem y76LL_ok : y76.left.left.ok sub120Knots samples sector76.right 0 65536 = true := axisJoin y76.left.left y76LL_head y76LLL_ok y76LLR_ok
theorem y76L_ok : y76.left.ok sub120Knots samples sector76.right 0 131072 = true := axisJoin y76.left y76L_head y76LL_ok y76LR_ok
theorem y76_ok : y76.ok sub120Knots samples sector76.right 0 262144 = true := axisJoin y76 y76_head y76L_ok y76R_ok
theorem tiles76AAB_ok : tiles76AAB.ok sector76 32768 0 32768 x76.left.left.right y76.left.left.left = true := fullJoin (by decide +kernel) tiles76AABA_ok tiles76AABB_ok tiles76AABC_ok tiles76AABD_ok
theorem tiles76AA_ok : tiles76AA.ok sector76 0 0 65536 x76.left.left y76.left.left = true := diagJoin (by decide +kernel) tiles76AAA_ok tiles76AAB_ok tiles76AAC_ok
theorem tiles76ABA_ok : tiles76ABA.ok sector76 65536 0 32768 x76.left.right.left y76.left.left.left = true := fullJoin (by decide +kernel) tiles76ABAA_ok tiles76ABAB_ok tiles76ABAC_ok tiles76ABAD_ok
theorem tiles76ABCB_ok : tiles76ABCB.ok sector76 98304 16384 16384 x76.left.right.right.left y76.left.left.left.right = true := fullJoin (by decide +kernel) tiles76ABCBA_ok tiles76ABCBB_ok tiles76ABCBC_ok tiles76ABCBD_ok
theorem tiles76ABC_ok : tiles76ABC.ok sector76 98304 0 32768 x76.left.right.right y76.left.left.left = true := fullJoin (by decide +kernel) tiles76ABCA_ok tiles76ABCB_ok tiles76ABCC_ok tiles76ABCD_ok
theorem tiles76AB_ok : tiles76AB.ok sector76 65536 0 65536 x76.left.right y76.left.left = true := fullJoin (by decide +kernel) tiles76ABA_ok tiles76ABB_ok tiles76ABC_ok tiles76ABD_ok
theorem tiles76A_ok : tiles76A.ok sector76 0 0 131072 x76.left y76.left = true := diagJoin (by decide +kernel) tiles76AA_ok tiles76AB_ok tiles76AC_ok
theorem tiles76_ok : tiles76.ok sector76 0 0 262144 x76 y76 = true := diagJoin (by decide +kernel) tiles76A_ok tiles76B_ok tiles76C_ok
theorem x92LLLRRL_ok : x92.left.left.left.right.right.left.ok sub120Knots samples sector92.left 24576 4096 = true := axisJoin x92.left.left.left.right.right.left x92LLLRRL_head x92LLLRRLL_ok x92LLLRRLR_ok
theorem x92LLLRR_ok : x92.left.left.left.right.right.ok sub120Knots samples sector92.left 24576 8192 = true := axisJoin x92.left.left.left.right.right x92LLLRR_head x92LLLRRL_ok x92LLLRRR_ok
theorem x92LLLR_ok : x92.left.left.left.right.ok sub120Knots samples sector92.left 16384 16384 = true := axisJoin x92.left.left.left.right x92LLLR_head x92LLLRL_ok x92LLLRR_ok
theorem x92LLL_ok : x92.left.left.left.ok sub120Knots samples sector92.left 0 32768 = true := axisJoin x92.left.left.left x92LLL_head x92LLLL_ok x92LLLR_ok
theorem x92LLRL_ok : x92.left.left.right.left.ok sub120Knots samples sector92.left 32768 16384 = true := axisJoin x92.left.left.right.left x92LLRL_head x92LLRLL_ok x92LLRLR_ok
theorem x92LLR_ok : x92.left.left.right.ok sub120Knots samples sector92.left 32768 32768 = true := axisJoin x92.left.left.right x92LLR_head x92LLRL_ok x92LLRR_ok
theorem x92LL_ok : x92.left.left.ok sub120Knots samples sector92.left 0 65536 = true := axisJoin x92.left.left x92LL_head x92LLL_ok x92LLR_ok
theorem x92LRLL_ok : x92.left.right.left.left.ok sub120Knots samples sector92.left 65536 16384 = true := axisJoin x92.left.right.left.left x92LRLL_head x92LRLLL_ok x92LRLLR_ok
theorem x92LRLR_ok : x92.left.right.left.right.ok sub120Knots samples sector92.left 81920 16384 = true := axisJoin x92.left.right.left.right x92LRLR_head x92LRLRL_ok x92LRLRR_ok
theorem x92LRL_ok : x92.left.right.left.ok sub120Knots samples sector92.left 65536 32768 = true := axisJoin x92.left.right.left x92LRL_head x92LRLL_ok x92LRLR_ok
theorem x92LRRL_ok : x92.left.right.right.left.ok sub120Knots samples sector92.left 98304 16384 = true := axisJoin x92.left.right.right.left x92LRRL_head x92LRRLL_ok x92LRRLR_ok
theorem x92LRR_ok : x92.left.right.right.ok sub120Knots samples sector92.left 98304 32768 = true := axisJoin x92.left.right.right x92LRR_head x92LRRL_ok x92LRRR_ok
theorem x92LR_ok : x92.left.right.ok sub120Knots samples sector92.left 65536 65536 = true := axisJoin x92.left.right x92LR_head x92LRL_ok x92LRR_ok
theorem x92L_ok : x92.left.ok sub120Knots samples sector92.left 0 131072 = true := axisJoin x92.left x92L_head x92LL_ok x92LR_ok
theorem x92_ok : x92.ok sub120Knots samples sector92.left 0 262144 = true := axisJoin x92 x92_head x92L_ok x92R_ok
theorem y92LLLLR_ok : y92.left.left.left.left.right.ok sub120Knots samples sector92.right 8192 8192 = true := axisJoin y92.left.left.left.left.right y92LLLLR_head y92LLLLRL_ok y92LLLLRR_ok
theorem y92LLLL_ok : y92.left.left.left.left.ok sub120Knots samples sector92.right 0 16384 = true := axisJoin y92.left.left.left.left y92LLLL_head y92LLLLL_ok y92LLLLR_ok
theorem y92LLLR_ok : y92.left.left.left.right.ok sub120Knots samples sector92.right 16384 16384 = true := axisJoin y92.left.left.left.right y92LLLR_head y92LLLRL_ok y92LLLRR_ok
theorem y92LLL_ok : y92.left.left.left.ok sub120Knots samples sector92.right 0 32768 = true := axisJoin y92.left.left.left y92LLL_head y92LLLL_ok y92LLLR_ok
theorem y92LL_ok : y92.left.left.ok sub120Knots samples sector92.right 0 65536 = true := axisJoin y92.left.left y92LL_head y92LLL_ok y92LLR_ok
theorem y92L_ok : y92.left.ok sub120Knots samples sector92.right 0 131072 = true := axisJoin y92.left y92L_head y92LL_ok y92LR_ok
theorem y92_ok : y92.ok sub120Knots samples sector92.right 0 262144 = true := axisJoin y92 y92_head y92L_ok y92R_ok
theorem tiles92AAAB_ok : tiles92AAAB.ok sector92 16384 0 16384 x92.left.left.left.right y92.left.left.left.left = true := fullJoin (by decide +kernel) tiles92AAABA_ok tiles92AAABB_ok tiles92AAABC_ok tiles92AAABD_ok
theorem tiles92AAA_ok : tiles92AAA.ok sector92 0 0 32768 x92.left.left.left y92.left.left.left = true := diagJoin (by decide +kernel) tiles92AAAA_ok tiles92AAAB_ok tiles92AAAC_ok
theorem tiles92AAB_ok : tiles92AAB.ok sector92 32768 0 32768 x92.left.left.right y92.left.left.left = true := fullJoin (by decide +kernel) tiles92AABA_ok tiles92AABB_ok tiles92AABC_ok tiles92AABD_ok
theorem tiles92AA_ok : tiles92AA.ok sector92 0 0 65536 x92.left.left y92.left.left = true := diagJoin (by decide +kernel) tiles92AAA_ok tiles92AAB_ok tiles92AAC_ok
theorem tiles92ABAB_ok : tiles92ABAB.ok sector92 65536 16384 16384 x92.left.right.left.left y92.left.left.left.right = true := fullJoin (by decide +kernel) tiles92ABABA_ok tiles92ABABB_ok tiles92ABABC_ok tiles92ABABD_ok
theorem tiles92ABA_ok : tiles92ABA.ok sector92 65536 0 32768 x92.left.right.left y92.left.left.left = true := fullJoin (by decide +kernel) tiles92ABAA_ok tiles92ABAB_ok tiles92ABAC_ok tiles92ABAD_ok
theorem tiles92ABDA_ok : tiles92ABDA.ok sector92 98304 32768 16384 x92.left.right.right.left y92.left.left.right.left = true := fullJoin (by decide +kernel) tiles92ABDAA_ok tiles92ABDAB_ok tiles92ABDAC_ok tiles92ABDAD_ok
theorem tiles92ABD_ok : tiles92ABD.ok sector92 98304 32768 32768 x92.left.right.right y92.left.left.right = true := fullJoin (by decide +kernel) tiles92ABDA_ok tiles92ABDB_ok tiles92ABDC_ok tiles92ABDD_ok
theorem tiles92AB_ok : tiles92AB.ok sector92 65536 0 65536 x92.left.right y92.left.left = true := fullJoin (by decide +kernel) tiles92ABA_ok tiles92ABB_ok tiles92ABC_ok tiles92ABD_ok
theorem tiles92A_ok : tiles92A.ok sector92 0 0 131072 x92.left y92.left = true := diagJoin (by decide +kernel) tiles92AA_ok tiles92AB_ok tiles92AC_ok
theorem tiles92_ok : tiles92.ok sector92 0 0 262144 x92 y92 = true := diagJoin (by decide +kernel) tiles92A_ok tiles92B_ok tiles92C_ok
theorem x108LLLRLR_ok : x108.left.left.left.right.left.right.ok sub120Knots samples sector108.left 20480 4096 = true := axisJoin x108.left.left.left.right.left.right x108LLLRLR_head x108LLLRLRL_ok x108LLLRLRR_ok
theorem x108LLLRL_ok : x108.left.left.left.right.left.ok sub120Knots samples sector108.left 16384 8192 = true := axisJoin x108.left.left.left.right.left x108LLLRL_head x108LLLRLL_ok x108LLLRLR_ok
theorem x108LLLRR_ok : x108.left.left.left.right.right.ok sub120Knots samples sector108.left 24576 8192 = true := axisJoin x108.left.left.left.right.right x108LLLRR_head x108LLLRRL_ok x108LLLRRR_ok
theorem x108LLLR_ok : x108.left.left.left.right.ok sub120Knots samples sector108.left 16384 16384 = true := axisJoin x108.left.left.left.right x108LLLR_head x108LLLRL_ok x108LLLRR_ok
theorem x108LLL_ok : x108.left.left.left.ok sub120Knots samples sector108.left 0 32768 = true := axisJoin x108.left.left.left x108LLL_head x108LLLL_ok x108LLLR_ok
theorem x108LLRL_ok : x108.left.left.right.left.ok sub120Knots samples sector108.left 32768 16384 = true := axisJoin x108.left.left.right.left x108LLRL_head x108LLRLL_ok x108LLRLR_ok
theorem x108LLRR_ok : x108.left.left.right.right.ok sub120Knots samples sector108.left 49152 16384 = true := axisJoin x108.left.left.right.right x108LLRR_head x108LLRRL_ok x108LLRRR_ok
theorem x108LLR_ok : x108.left.left.right.ok sub120Knots samples sector108.left 32768 32768 = true := axisJoin x108.left.left.right x108LLR_head x108LLRL_ok x108LLRR_ok
theorem x108LL_ok : x108.left.left.ok sub120Knots samples sector108.left 0 65536 = true := axisJoin x108.left.left x108LL_head x108LLL_ok x108LLR_ok
theorem x108LRLL_ok : x108.left.right.left.left.ok sub120Knots samples sector108.left 65536 16384 = true := axisJoin x108.left.right.left.left x108LRLL_head x108LRLLL_ok x108LRLLR_ok
theorem x108LRLRR_ok : x108.left.right.left.right.right.ok sub120Knots samples sector108.left 90112 8192 = true := axisJoin x108.left.right.left.right.right x108LRLRR_head x108LRLRRL_ok x108LRLRRR_ok
theorem x108LRLR_ok : x108.left.right.left.right.ok sub120Knots samples sector108.left 81920 16384 = true := axisJoin x108.left.right.left.right x108LRLR_head x108LRLRL_ok x108LRLRR_ok
theorem x108LRL_ok : x108.left.right.left.ok sub120Knots samples sector108.left 65536 32768 = true := axisJoin x108.left.right.left x108LRL_head x108LRLL_ok x108LRLR_ok
theorem x108LRRL_ok : x108.left.right.right.left.ok sub120Knots samples sector108.left 98304 16384 = true := axisJoin x108.left.right.right.left x108LRRL_head x108LRRLL_ok x108LRRLR_ok
theorem x108LRR_ok : x108.left.right.right.ok sub120Knots samples sector108.left 98304 32768 = true := axisJoin x108.left.right.right x108LRR_head x108LRRL_ok x108LRRR_ok
theorem x108LR_ok : x108.left.right.ok sub120Knots samples sector108.left 65536 65536 = true := axisJoin x108.left.right x108LR_head x108LRL_ok x108LRR_ok
theorem x108L_ok : x108.left.ok sub120Knots samples sector108.left 0 131072 = true := axisJoin x108.left x108L_head x108LL_ok x108LR_ok
theorem x108_ok : x108.ok sub120Knots samples sector108.left 0 262144 = true := axisJoin x108 x108_head x108L_ok x108R_ok
theorem y108LLLLRL_ok : y108.left.left.left.left.right.left.ok sub120Knots samples sector108.right 8192 4096 = true := axisJoin y108.left.left.left.left.right.left y108LLLLRL_head y108LLLLRLL_ok y108LLLLRLR_ok
theorem y108LLLLR_ok : y108.left.left.left.left.right.ok sub120Knots samples sector108.right 8192 8192 = true := axisJoin y108.left.left.left.left.right y108LLLLR_head y108LLLLRL_ok y108LLLLRR_ok
theorem y108LLLL_ok : y108.left.left.left.left.ok sub120Knots samples sector108.right 0 16384 = true := axisJoin y108.left.left.left.left y108LLLL_head y108LLLLL_ok y108LLLLR_ok
theorem y108LLLR_ok : y108.left.left.left.right.ok sub120Knots samples sector108.right 16384 16384 = true := axisJoin y108.left.left.left.right y108LLLR_head y108LLLRL_ok y108LLLRR_ok
theorem y108LLL_ok : y108.left.left.left.ok sub120Knots samples sector108.right 0 32768 = true := axisJoin y108.left.left.left y108LLL_head y108LLLL_ok y108LLLR_ok
theorem y108LLRLR_ok : y108.left.left.right.left.right.ok sub120Knots samples sector108.right 40960 8192 = true := axisJoin y108.left.left.right.left.right y108LLRLR_head y108LLRLRL_ok y108LLRLRR_ok
theorem y108LLRL_ok : y108.left.left.right.left.ok sub120Knots samples sector108.right 32768 16384 = true := axisJoin y108.left.left.right.left y108LLRL_head y108LLRLL_ok y108LLRLR_ok
theorem y108LLR_ok : y108.left.left.right.ok sub120Knots samples sector108.right 32768 32768 = true := axisJoin y108.left.left.right y108LLR_head y108LLRL_ok y108LLRR_ok
theorem y108LL_ok : y108.left.left.ok sub120Knots samples sector108.right 0 65536 = true := axisJoin y108.left.left y108LL_head y108LLL_ok y108LLR_ok
theorem y108L_ok : y108.left.ok sub120Knots samples sector108.right 0 131072 = true := axisJoin y108.left y108L_head y108LL_ok y108LR_ok
theorem y108_ok : y108.ok sub120Knots samples sector108.right 0 262144 = true := axisJoin y108 y108_head y108L_ok y108R_ok
theorem tiles108AAAB_ok : tiles108AAAB.ok sector108 16384 0 16384 x108.left.left.left.right y108.left.left.left.left = true := fullJoin (by decide +kernel) tiles108AAABA_ok tiles108AAABB_ok tiles108AAABC_ok tiles108AAABD_ok
theorem tiles108AAA_ok : tiles108AAA.ok sector108 0 0 32768 x108.left.left.left y108.left.left.left = true := diagJoin (by decide +kernel) tiles108AAAA_ok tiles108AAAB_ok tiles108AAAC_ok
theorem tiles108AABD_ok : tiles108AABD.ok sector108 49152 16384 16384 x108.left.left.right.right y108.left.left.left.right = true := fullJoin (by decide +kernel) tiles108AABDA_ok tiles108AABDB_ok tiles108AABDC_ok tiles108AABDD_ok
theorem tiles108AAB_ok : tiles108AAB.ok sector108 32768 0 32768 x108.left.left.right y108.left.left.left = true := fullJoin (by decide +kernel) tiles108AABA_ok tiles108AABB_ok tiles108AABC_ok tiles108AABD_ok
theorem tiles108AA_ok : tiles108AA.ok sector108 0 0 65536 x108.left.left y108.left.left = true := diagJoin (by decide +kernel) tiles108AAA_ok tiles108AAB_ok tiles108AAC_ok
theorem tiles108ABBC_ok : tiles108ABBC.ok sector108 81920 32768 16384 x108.left.right.left.right y108.left.left.right.left = true := fullJoin (by decide +kernel) tiles108ABBCA_ok tiles108ABBCB_ok tiles108ABBCC_ok tiles108ABBCD_ok
theorem tiles108ABB_ok : tiles108ABB.ok sector108 65536 32768 32768 x108.left.right.left y108.left.left.right = true := fullJoin (by decide +kernel) tiles108ABBA_ok tiles108ABBB_ok tiles108ABBC_ok tiles108ABBD_ok
theorem tiles108ABD_ok : tiles108ABD.ok sector108 98304 32768 32768 x108.left.right.right y108.left.left.right = true := fullJoin (by decide +kernel) tiles108ABDA_ok tiles108ABDB_ok tiles108ABDC_ok tiles108ABDD_ok
theorem tiles108AB_ok : tiles108AB.ok sector108 65536 0 65536 x108.left.right y108.left.left = true := fullJoin (by decide +kernel) tiles108ABA_ok tiles108ABB_ok tiles108ABC_ok tiles108ABD_ok
theorem tiles108A_ok : tiles108A.ok sector108 0 0 131072 x108.left y108.left = true := diagJoin (by decide +kernel) tiles108AA_ok tiles108AB_ok tiles108AC_ok
theorem tiles108_ok : tiles108.ok sector108 0 0 262144 x108 y108 = true := diagJoin (by decide +kernel) tiles108A_ok tiles108B_ok tiles108C_ok
theorem x124LLLRLL_ok : x124.left.left.left.right.left.left.ok sub120Knots samples sector124.left 16384 4096 = true := axisJoin x124.left.left.left.right.left.left x124LLLRLL_head x124LLLRLLL_ok x124LLLRLLR_ok
theorem x124LLLRL_ok : x124.left.left.left.right.left.ok sub120Knots samples sector124.left 16384 8192 = true := axisJoin x124.left.left.left.right.left x124LLLRL_head x124LLLRLL_ok x124LLLRLR_ok
theorem x124LLLR_ok : x124.left.left.left.right.ok sub120Knots samples sector124.left 16384 16384 = true := axisJoin x124.left.left.left.right x124LLLR_head x124LLLRL_ok x124LLLRR_ok
theorem x124LLL_ok : x124.left.left.left.ok sub120Knots samples sector124.left 0 32768 = true := axisJoin x124.left.left.left x124LLL_head x124LLLL_ok x124LLLR_ok
theorem x124LLRL_ok : x124.left.left.right.left.ok sub120Knots samples sector124.left 32768 16384 = true := axisJoin x124.left.left.right.left x124LLRL_head x124LLRLL_ok x124LLRLR_ok
theorem x124LLRRL_ok : x124.left.left.right.right.left.ok sub120Knots samples sector124.left 49152 8192 = true := axisJoin x124.left.left.right.right.left x124LLRRL_head x124LLRRLL_ok x124LLRRLR_ok
theorem x124LLRRR_ok : x124.left.left.right.right.right.ok sub120Knots samples sector124.left 57344 8192 = true := axisJoin x124.left.left.right.right.right x124LLRRR_head x124LLRRRL_ok x124LLRRRR_ok
theorem x124LLRR_ok : x124.left.left.right.right.ok sub120Knots samples sector124.left 49152 16384 = true := axisJoin x124.left.left.right.right x124LLRR_head x124LLRRL_ok x124LLRRR_ok
theorem x124LLR_ok : x124.left.left.right.ok sub120Knots samples sector124.left 32768 32768 = true := axisJoin x124.left.left.right x124LLR_head x124LLRL_ok x124LLRR_ok
theorem x124LL_ok : x124.left.left.ok sub120Knots samples sector124.left 0 65536 = true := axisJoin x124.left.left x124LL_head x124LLL_ok x124LLR_ok
theorem x124LRLLL_ok : x124.left.right.left.left.left.ok sub120Knots samples sector124.left 65536 8192 = true := axisJoin x124.left.right.left.left.left x124LRLLL_head x124LRLLLL_ok x124LRLLLR_ok
theorem x124LRLLR_ok : x124.left.right.left.left.right.ok sub120Knots samples sector124.left 73728 8192 = true := axisJoin x124.left.right.left.left.right x124LRLLR_head x124LRLLRL_ok x124LRLLRR_ok
theorem x124LRLL_ok : x124.left.right.left.left.ok sub120Knots samples sector124.left 65536 16384 = true := axisJoin x124.left.right.left.left x124LRLL_head x124LRLLL_ok x124LRLLR_ok
theorem x124LRLRL_ok : x124.left.right.left.right.left.ok sub120Knots samples sector124.left 81920 8192 = true := axisJoin x124.left.right.left.right.left x124LRLRL_head x124LRLRLL_ok x124LRLRLR_ok
theorem x124LRLR_ok : x124.left.right.left.right.ok sub120Knots samples sector124.left 81920 16384 = true := axisJoin x124.left.right.left.right x124LRLR_head x124LRLRL_ok x124LRLRR_ok
theorem x124LRL_ok : x124.left.right.left.ok sub120Knots samples sector124.left 65536 32768 = true := axisJoin x124.left.right.left x124LRL_head x124LRLL_ok x124LRLR_ok
theorem x124LR_ok : x124.left.right.ok sub120Knots samples sector124.left 65536 65536 = true := axisJoin x124.left.right x124LR_head x124LRL_ok x124LRR_ok
theorem x124L_ok : x124.left.ok sub120Knots samples sector124.left 0 131072 = true := axisJoin x124.left x124L_head x124LL_ok x124LR_ok
theorem x124_ok : x124.ok sub120Knots samples sector124.left 0 262144 = true := axisJoin x124 x124_head x124L_ok x124R_ok
theorem y124LLLLRL_ok : y124.left.left.left.left.right.left.ok sub120Knots samples sector124.right 8192 4096 = true := axisJoin y124.left.left.left.left.right.left y124LLLLRL_head y124LLLLRLL_ok y124LLLLRLR_ok
theorem y124LLLLR_ok : y124.left.left.left.left.right.ok sub120Knots samples sector124.right 8192 8192 = true := axisJoin y124.left.left.left.left.right y124LLLLR_head y124LLLLRL_ok y124LLLLRR_ok
theorem y124LLLL_ok : y124.left.left.left.left.ok sub120Knots samples sector124.right 0 16384 = true := axisJoin y124.left.left.left.left y124LLLL_head y124LLLLL_ok y124LLLLR_ok
theorem y124LLLR_ok : y124.left.left.left.right.ok sub120Knots samples sector124.right 16384 16384 = true := axisJoin y124.left.left.left.right y124LLLR_head y124LLLRL_ok y124LLLRR_ok
theorem y124LLL_ok : y124.left.left.left.ok sub120Knots samples sector124.right 0 32768 = true := axisJoin y124.left.left.left y124LLL_head y124LLLL_ok y124LLLR_ok
theorem y124LLRLL_ok : y124.left.left.right.left.left.ok sub120Knots samples sector124.right 32768 8192 = true := axisJoin y124.left.left.right.left.left y124LLRLL_head y124LLRLLL_ok y124LLRLLR_ok
theorem y124LLRLR_ok : y124.left.left.right.left.right.ok sub120Knots samples sector124.right 40960 8192 = true := axisJoin y124.left.left.right.left.right y124LLRLR_head y124LLRLRL_ok y124LLRLRR_ok
theorem y124LLRL_ok : y124.left.left.right.left.ok sub120Knots samples sector124.right 32768 16384 = true := axisJoin y124.left.left.right.left y124LLRL_head y124LLRLL_ok y124LLRLR_ok
theorem y124LLR_ok : y124.left.left.right.ok sub120Knots samples sector124.right 32768 32768 = true := axisJoin y124.left.left.right y124LLR_head y124LLRL_ok y124LLRR_ok
theorem y124LL_ok : y124.left.left.ok sub120Knots samples sector124.right 0 65536 = true := axisJoin y124.left.left y124LL_head y124LLL_ok y124LLR_ok
theorem y124L_ok : y124.left.ok sub120Knots samples sector124.right 0 131072 = true := axisJoin y124.left y124L_head y124LL_ok y124LR_ok
theorem y124_ok : y124.ok sub120Knots samples sector124.right 0 262144 = true := axisJoin y124 y124_head y124L_ok y124R_ok
theorem tiles124AAABB_ok : tiles124AAABB.ok sector124 16384 8192 8192 x124.left.left.left.right.left y124.left.left.left.left.right = true := fullJoin (by decide +kernel) tiles124AAABBA_ok tiles124AAABBB_ok tiles124AAABBC_ok tiles124AAABBD_ok
theorem tiles124AAAB_ok : tiles124AAAB.ok sector124 16384 0 16384 x124.left.left.left.right y124.left.left.left.left = true := fullJoin (by decide +kernel) tiles124AAABA_ok tiles124AAABB_ok tiles124AAABC_ok tiles124AAABD_ok
theorem tiles124AAA_ok : tiles124AAA.ok sector124 0 0 32768 x124.left.left.left y124.left.left.left = true := diagJoin (by decide +kernel) tiles124AAAA_ok tiles124AAAB_ok tiles124AAAC_ok
theorem tiles124AABB_ok : tiles124AABB.ok sector124 32768 16384 16384 x124.left.left.right.left y124.left.left.left.right = true := fullJoin (by decide +kernel) tiles124AABBA_ok tiles124AABBB_ok tiles124AABBC_ok tiles124AABBD_ok
theorem tiles124AAB_ok : tiles124AAB.ok sector124 32768 0 32768 x124.left.left.right y124.left.left.left = true := fullJoin (by decide +kernel) tiles124AABA_ok tiles124AABB_ok tiles124AABC_ok tiles124AABD_ok
theorem tiles124AA_ok : tiles124AA.ok sector124 0 0 65536 x124.left.left y124.left.left = true := diagJoin (by decide +kernel) tiles124AAA_ok tiles124AAB_ok tiles124AAC_ok
theorem tiles124ABBAA_ok : tiles124ABBAA.ok sector124 65536 32768 8192 x124.left.right.left.left.left y124.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles124ABBAAA_ok tiles124ABBAAB_ok tiles124ABBAAC_ok tiles124ABBAAD_ok
theorem tiles124ABBAD_ok : tiles124ABBAD.ok sector124 73728 40960 8192 x124.left.right.left.left.right y124.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles124ABBADA_ok tiles124ABBADB_ok tiles124ABBADC_ok tiles124ABBADD_ok
theorem tiles124ABBA_ok : tiles124ABBA.ok sector124 65536 32768 16384 x124.left.right.left.left y124.left.left.right.left = true := fullJoin (by decide +kernel) tiles124ABBAA_ok tiles124ABBAB_ok tiles124ABBAC_ok tiles124ABBAD_ok
theorem tiles124ABB_ok : tiles124ABB.ok sector124 65536 32768 32768 x124.left.right.left y124.left.left.right = true := fullJoin (by decide +kernel) tiles124ABBA_ok tiles124ABBB_ok tiles124ABBC_ok tiles124ABBD_ok
theorem tiles124AB_ok : tiles124AB.ok sector124 65536 0 65536 x124.left.right y124.left.left = true := fullJoin (by decide +kernel) tiles124ABA_ok tiles124ABB_ok tiles124ABC_ok tiles124ABD_ok
theorem tiles124A_ok : tiles124A.ok sector124 0 0 131072 x124.left y124.left = true := diagJoin (by decide +kernel) tiles124AA_ok tiles124AB_ok tiles124AC_ok
theorem tiles124_ok : tiles124.ok sector124 0 0 262144 x124 y124 = true := diagJoin (by decide +kernel) tiles124A_ok tiles124B_ok tiles124C_ok
theorem x140LLLLRRR_ok : x140.left.left.left.left.right.right.right.ok sub120Knots samples sector140.left 14336 2048 = true := axisJoin x140.left.left.left.left.right.right.right x140LLLLRRR_head x140LLLLRRRL_ok x140LLLLRRRR_ok
theorem x140LLLLRR_ok : x140.left.left.left.left.right.right.ok sub120Knots samples sector140.left 12288 4096 = true := axisJoin x140.left.left.left.left.right.right x140LLLLRR_head x140LLLLRRL_ok x140LLLLRRR_ok
theorem x140LLLLR_ok : x140.left.left.left.left.right.ok sub120Knots samples sector140.left 8192 8192 = true := axisJoin x140.left.left.left.left.right x140LLLLR_head x140LLLLRL_ok x140LLLLRR_ok
theorem x140LLLL_ok : x140.left.left.left.left.ok sub120Knots samples sector140.left 0 16384 = true := axisJoin x140.left.left.left.left x140LLLL_head x140LLLLL_ok x140LLLLR_ok
theorem x140LLLRL_ok : x140.left.left.left.right.left.ok sub120Knots samples sector140.left 16384 8192 = true := axisJoin x140.left.left.left.right.left x140LLLRL_head x140LLLRLL_ok x140LLLRLR_ok
theorem x140LLLR_ok : x140.left.left.left.right.ok sub120Knots samples sector140.left 16384 16384 = true := axisJoin x140.left.left.left.right x140LLLR_head x140LLLRL_ok x140LLLRR_ok
theorem x140LLL_ok : x140.left.left.left.ok sub120Knots samples sector140.left 0 32768 = true := axisJoin x140.left.left.left x140LLL_head x140LLLL_ok x140LLLR_ok
theorem x140LLRL_ok : x140.left.left.right.left.ok sub120Knots samples sector140.left 32768 16384 = true := axisJoin x140.left.left.right.left x140LLRL_head x140LLRLL_ok x140LLRLR_ok
theorem x140LLRR_ok : x140.left.left.right.right.ok sub120Knots samples sector140.left 49152 16384 = true := axisJoin x140.left.left.right.right x140LLRR_head x140LLRRL_ok x140LLRRR_ok
theorem x140LLR_ok : x140.left.left.right.ok sub120Knots samples sector140.left 32768 32768 = true := axisJoin x140.left.left.right x140LLR_head x140LLRL_ok x140LLRR_ok
theorem x140LL_ok : x140.left.left.ok sub120Knots samples sector140.left 0 65536 = true := axisJoin x140.left.left x140LL_head x140LLL_ok x140LLR_ok
theorem x140LRLL_ok : x140.left.right.left.left.ok sub120Knots samples sector140.left 65536 16384 = true := axisJoin x140.left.right.left.left x140LRLL_head x140LRLLL_ok x140LRLLR_ok
theorem x140LRL_ok : x140.left.right.left.ok sub120Knots samples sector140.left 65536 32768 = true := axisJoin x140.left.right.left x140LRL_head x140LRLL_ok x140LRLR_ok
theorem x140LR_ok : x140.left.right.ok sub120Knots samples sector140.left 65536 65536 = true := axisJoin x140.left.right x140LR_head x140LRL_ok x140LRR_ok
theorem x140L_ok : x140.left.ok sub120Knots samples sector140.left 0 131072 = true := axisJoin x140.left x140L_head x140LL_ok x140LR_ok
theorem x140_ok : x140.ok sub120Knots samples sector140.left 0 262144 = true := axisJoin x140 x140_head x140L_ok x140R_ok
theorem y140LLLLRLR_ok : y140.left.left.left.left.right.left.right.ok sub120Knots samples sector140.right 10240 2048 = true := axisJoin y140.left.left.left.left.right.left.right y140LLLLRLR_head y140LLLLRLRL_ok y140LLLLRLRR_ok
theorem y140LLLLRL_ok : y140.left.left.left.left.right.left.ok sub120Knots samples sector140.right 8192 4096 = true := axisJoin y140.left.left.left.left.right.left y140LLLLRL_head y140LLLLRLL_ok y140LLLLRLR_ok
theorem y140LLLLR_ok : y140.left.left.left.left.right.ok sub120Knots samples sector140.right 8192 8192 = true := axisJoin y140.left.left.left.left.right y140LLLLR_head y140LLLLRL_ok y140LLLLRR_ok
theorem y140LLLL_ok : y140.left.left.left.left.ok sub120Knots samples sector140.right 0 16384 = true := axisJoin y140.left.left.left.left y140LLLL_head y140LLLLL_ok y140LLLLR_ok
theorem y140LLLR_ok : y140.left.left.left.right.ok sub120Knots samples sector140.right 16384 16384 = true := axisJoin y140.left.left.left.right y140LLLR_head y140LLLRL_ok y140LLLRR_ok
theorem y140LLL_ok : y140.left.left.left.ok sub120Knots samples sector140.right 0 32768 = true := axisJoin y140.left.left.left y140LLL_head y140LLLL_ok y140LLLR_ok
theorem y140LLRL_ok : y140.left.left.right.left.ok sub120Knots samples sector140.right 32768 16384 = true := axisJoin y140.left.left.right.left y140LLRL_head y140LLRLL_ok y140LLRLR_ok
theorem y140LLRR_ok : y140.left.left.right.right.ok sub120Knots samples sector140.right 49152 16384 = true := axisJoin y140.left.left.right.right y140LLRR_head y140LLRRL_ok y140LLRRR_ok
theorem y140LLR_ok : y140.left.left.right.ok sub120Knots samples sector140.right 32768 32768 = true := axisJoin y140.left.left.right y140LLR_head y140LLRL_ok y140LLRR_ok
theorem y140LL_ok : y140.left.left.ok sub120Knots samples sector140.right 0 65536 = true := axisJoin y140.left.left y140LL_head y140LLL_ok y140LLR_ok
theorem y140L_ok : y140.left.ok sub120Knots samples sector140.right 0 131072 = true := axisJoin y140.left y140L_head y140LL_ok y140LR_ok
theorem y140_ok : y140.ok sub120Knots samples sector140.right 0 262144 = true := axisJoin y140 y140_head y140L_ok y140R_ok
theorem tiles140AAAACB_ok : tiles140AAAACB.ok sector140 12288 8192 4096 x140.left.left.left.left.right.right y140.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles140AAAACBA_ok tiles140AAAACBB_ok tiles140AAAACBC_ok tiles140AAAACBD_ok
theorem tiles140AAAAC_ok : tiles140AAAAC.ok sector140 8192 8192 8192 x140.left.left.left.left.right y140.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles140AAAACA_ok tiles140AAAACB_ok tiles140AAAACC_ok
theorem tiles140AAAA_ok : tiles140AAAA.ok sector140 0 0 16384 x140.left.left.left.left y140.left.left.left.left = true := diagJoin (by decide +kernel) tiles140AAAAA_ok tiles140AAAAB_ok tiles140AAAAC_ok
theorem tiles140AAA_ok : tiles140AAA.ok sector140 0 0 32768 x140.left.left.left y140.left.left.left = true := diagJoin (by decide +kernel) tiles140AAAA_ok tiles140AAAB_ok tiles140AAAC_ok
theorem tiles140AABB_ok : tiles140AABB.ok sector140 32768 16384 16384 x140.left.left.right.left y140.left.left.left.right = true := fullJoin (by decide +kernel) tiles140AABBA_ok tiles140AABBB_ok tiles140AABBC_ok tiles140AABBD_ok
theorem tiles140AAB_ok : tiles140AAB.ok sector140 32768 0 32768 x140.left.left.right y140.left.left.left = true := fullJoin (by decide +kernel) tiles140AABA_ok tiles140AABB_ok tiles140AABC_ok tiles140AABD_ok
theorem tiles140AACB_ok : tiles140AACB.ok sector140 49152 32768 16384 x140.left.left.right.right y140.left.left.right.left = true := fullJoin (by decide +kernel) tiles140AACBA_ok tiles140AACBB_ok tiles140AACBC_ok tiles140AACBD_ok
theorem tiles140AAC_ok : tiles140AAC.ok sector140 32768 32768 32768 x140.left.left.right y140.left.left.right = true := diagJoin (by decide +kernel) tiles140AACA_ok tiles140AACB_ok tiles140AACC_ok
theorem tiles140AA_ok : tiles140AA.ok sector140 0 0 65536 x140.left.left y140.left.left = true := diagJoin (by decide +kernel) tiles140AAA_ok tiles140AAB_ok tiles140AAC_ok
theorem tiles140ABBB_ok : tiles140ABBB.ok sector140 65536 49152 16384 x140.left.right.left.left y140.left.left.right.right = true := fullJoin (by decide +kernel) tiles140ABBBA_ok tiles140ABBBB_ok tiles140ABBBC_ok tiles140ABBBD_ok
theorem tiles140ABB_ok : tiles140ABB.ok sector140 65536 32768 32768 x140.left.right.left y140.left.left.right = true := fullJoin (by decide +kernel) tiles140ABBA_ok tiles140ABBB_ok tiles140ABBC_ok tiles140ABBD_ok
theorem tiles140AB_ok : tiles140AB.ok sector140 65536 0 65536 x140.left.right y140.left.left = true := fullJoin (by decide +kernel) tiles140ABA_ok tiles140ABB_ok tiles140ABC_ok tiles140ABD_ok
theorem tiles140A_ok : tiles140A.ok sector140 0 0 131072 x140.left y140.left = true := diagJoin (by decide +kernel) tiles140AA_ok tiles140AB_ok tiles140AC_ok
theorem tiles140_ok : tiles140.ok sector140 0 0 262144 x140 y140 = true := diagJoin (by decide +kernel) tiles140A_ok tiles140B_ok tiles140C_ok
theorem x156LLLLL_ok : x156.left.left.left.left.left.ok sub120Knots samples sector156.left 0 8192 = true := axisJoin x156.left.left.left.left.left x156LLLLL_head x156LLLLLL_ok x156LLLLLR_ok
theorem x156LLLLRRL_ok : x156.left.left.left.left.right.right.left.ok sub120Knots samples sector156.left 12288 2048 = true := axisJoin x156.left.left.left.left.right.right.left x156LLLLRRL_head x156LLLLRRLL_ok x156LLLLRRLR_ok
theorem x156LLLLRR_ok : x156.left.left.left.left.right.right.ok sub120Knots samples sector156.left 12288 4096 = true := axisJoin x156.left.left.left.left.right.right x156LLLLRR_head x156LLLLRRL_ok x156LLLLRRR_ok
theorem x156LLLLR_ok : x156.left.left.left.left.right.ok sub120Knots samples sector156.left 8192 8192 = true := axisJoin x156.left.left.left.left.right x156LLLLR_head x156LLLLRL_ok x156LLLLRR_ok
theorem x156LLLL_ok : x156.left.left.left.left.ok sub120Knots samples sector156.left 0 16384 = true := axisJoin x156.left.left.left.left x156LLLL_head x156LLLLL_ok x156LLLLR_ok
theorem x156LLLRLR_ok : x156.left.left.left.right.left.right.ok sub120Knots samples sector156.left 20480 4096 = true := axisJoin x156.left.left.left.right.left.right x156LLLRLR_head x156LLLRLRL_ok x156LLLRLRR_ok
theorem x156LLLRL_ok : x156.left.left.left.right.left.ok sub120Knots samples sector156.left 16384 8192 = true := axisJoin x156.left.left.left.right.left x156LLLRL_head x156LLLRLL_ok x156LLLRLR_ok
theorem x156LLLR_ok : x156.left.left.left.right.ok sub120Knots samples sector156.left 16384 16384 = true := axisJoin x156.left.left.left.right x156LLLR_head x156LLLRL_ok x156LLLRR_ok
theorem x156LLL_ok : x156.left.left.left.ok sub120Knots samples sector156.left 0 32768 = true := axisJoin x156.left.left.left x156LLL_head x156LLLL_ok x156LLLR_ok
theorem x156LLRLL_ok : x156.left.left.right.left.left.ok sub120Knots samples sector156.left 32768 8192 = true := axisJoin x156.left.left.right.left.left x156LLRLL_head x156LLRLLL_ok x156LLRLLR_ok
theorem x156LLRLR_ok : x156.left.left.right.left.right.ok sub120Knots samples sector156.left 40960 8192 = true := axisJoin x156.left.left.right.left.right x156LLRLR_head x156LLRLRL_ok x156LLRLRR_ok
theorem x156LLRL_ok : x156.left.left.right.left.ok sub120Knots samples sector156.left 32768 16384 = true := axisJoin x156.left.left.right.left x156LLRL_head x156LLRLL_ok x156LLRLR_ok
theorem x156LLRRR_ok : x156.left.left.right.right.right.ok sub120Knots samples sector156.left 57344 8192 = true := axisJoin x156.left.left.right.right.right x156LLRRR_head x156LLRRRL_ok x156LLRRRR_ok
theorem x156LLRR_ok : x156.left.left.right.right.ok sub120Knots samples sector156.left 49152 16384 = true := axisJoin x156.left.left.right.right x156LLRR_head x156LLRRL_ok x156LLRRR_ok
theorem x156LLR_ok : x156.left.left.right.ok sub120Knots samples sector156.left 32768 32768 = true := axisJoin x156.left.left.right x156LLR_head x156LLRL_ok x156LLRR_ok
theorem x156LL_ok : x156.left.left.ok sub120Knots samples sector156.left 0 65536 = true := axisJoin x156.left.left x156LL_head x156LLL_ok x156LLR_ok
theorem x156LRLL_ok : x156.left.right.left.left.ok sub120Knots samples sector156.left 65536 16384 = true := axisJoin x156.left.right.left.left x156LRLL_head x156LRLLL_ok x156LRLLR_ok
theorem x156LRL_ok : x156.left.right.left.ok sub120Knots samples sector156.left 65536 32768 = true := axisJoin x156.left.right.left x156LRL_head x156LRLL_ok x156LRLR_ok
theorem x156LR_ok : x156.left.right.ok sub120Knots samples sector156.left 65536 65536 = true := axisJoin x156.left.right x156LR_head x156LRL_ok x156LRR_ok
theorem x156L_ok : x156.left.ok sub120Knots samples sector156.left 0 131072 = true := axisJoin x156.left x156L_head x156LL_ok x156LR_ok
theorem x156_ok : x156.ok sub120Knots samples sector156.left 0 262144 = true := axisJoin x156 x156_head x156L_ok x156R_ok
theorem y156LLLLLL_ok : y156.left.left.left.left.left.left.ok sub120Knots samples sector156.right 0 4096 = true := axisJoin y156.left.left.left.left.left.left y156LLLLLL_head y156LLLLLLL_ok y156LLLLLLR_ok
theorem y156LLLLL_ok : y156.left.left.left.left.left.ok sub120Knots samples sector156.right 0 8192 = true := axisJoin y156.left.left.left.left.left y156LLLLL_head y156LLLLLL_ok y156LLLLLR_ok
theorem y156LLLLRLR_ok : y156.left.left.left.left.right.left.right.ok sub120Knots samples sector156.right 10240 2048 = true := axisJoin y156.left.left.left.left.right.left.right y156LLLLRLR_head y156LLLLRLRL_ok y156LLLLRLRR_ok
theorem y156LLLLRL_ok : y156.left.left.left.left.right.left.ok sub120Knots samples sector156.right 8192 4096 = true := axisJoin y156.left.left.left.left.right.left y156LLLLRL_head y156LLLLRLL_ok y156LLLLRLR_ok
theorem y156LLLLR_ok : y156.left.left.left.left.right.ok sub120Knots samples sector156.right 8192 8192 = true := axisJoin y156.left.left.left.left.right y156LLLLR_head y156LLLLRL_ok y156LLLLRR_ok
theorem y156LLLL_ok : y156.left.left.left.left.ok sub120Knots samples sector156.right 0 16384 = true := axisJoin y156.left.left.left.left y156LLLL_head y156LLLLL_ok y156LLLLR_ok
theorem y156LLLRLL_ok : y156.left.left.left.right.left.left.ok sub120Knots samples sector156.right 16384 4096 = true := axisJoin y156.left.left.left.right.left.left y156LLLRLL_head y156LLLRLLL_ok y156LLLRLLR_ok
theorem y156LLLRL_ok : y156.left.left.left.right.left.ok sub120Knots samples sector156.right 16384 8192 = true := axisJoin y156.left.left.left.right.left y156LLLRL_head y156LLLRLL_ok y156LLLRLR_ok
theorem y156LLLRR_ok : y156.left.left.left.right.right.ok sub120Knots samples sector156.right 24576 8192 = true := axisJoin y156.left.left.left.right.right y156LLLRR_head y156LLLRRL_ok y156LLLRRR_ok
theorem y156LLLR_ok : y156.left.left.left.right.ok sub120Knots samples sector156.right 16384 16384 = true := axisJoin y156.left.left.left.right y156LLLR_head y156LLLRL_ok y156LLLRR_ok
theorem y156LLL_ok : y156.left.left.left.ok sub120Knots samples sector156.right 0 32768 = true := axisJoin y156.left.left.left y156LLL_head y156LLLL_ok y156LLLR_ok
theorem y156LLRLL_ok : y156.left.left.right.left.left.ok sub120Knots samples sector156.right 32768 8192 = true := axisJoin y156.left.left.right.left.left y156LLRLL_head y156LLRLLL_ok y156LLRLLR_ok
theorem y156LLRLR_ok : y156.left.left.right.left.right.ok sub120Knots samples sector156.right 40960 8192 = true := axisJoin y156.left.left.right.left.right y156LLRLR_head y156LLRLRL_ok y156LLRLRR_ok
theorem y156LLRL_ok : y156.left.left.right.left.ok sub120Knots samples sector156.right 32768 16384 = true := axisJoin y156.left.left.right.left y156LLRL_head y156LLRLL_ok y156LLRLR_ok
theorem y156LLRRL_ok : y156.left.left.right.right.left.ok sub120Knots samples sector156.right 49152 8192 = true := axisJoin y156.left.left.right.right.left y156LLRRL_head y156LLRRLL_ok y156LLRRLR_ok
theorem y156LLRR_ok : y156.left.left.right.right.ok sub120Knots samples sector156.right 49152 16384 = true := axisJoin y156.left.left.right.right y156LLRR_head y156LLRRL_ok y156LLRRR_ok
theorem y156LLR_ok : y156.left.left.right.ok sub120Knots samples sector156.right 32768 32768 = true := axisJoin y156.left.left.right y156LLR_head y156LLRL_ok y156LLRR_ok
theorem y156LL_ok : y156.left.left.ok sub120Knots samples sector156.right 0 65536 = true := axisJoin y156.left.left y156LL_head y156LLL_ok y156LLR_ok
theorem y156L_ok : y156.left.ok sub120Knots samples sector156.right 0 131072 = true := axisJoin y156.left y156L_head y156LL_ok y156LR_ok
theorem y156_ok : y156.ok sub120Knots samples sector156.right 0 262144 = true := axisJoin y156 y156_head y156L_ok y156R_ok
theorem tiles156AAAACBB_ok : tiles156AAAACBB.ok sector156 12288 10240 2048 x156.left.left.left.left.right.right.left y156.left.left.left.left.right.left.right = true := fullJoin (by decide +kernel) tiles156AAAACBBA_ok tiles156AAAACBBB_ok tiles156AAAACBBC_ok tiles156AAAACBBD_ok
theorem tiles156AAAACB_ok : tiles156AAAACB.ok sector156 12288 8192 4096 x156.left.left.left.left.right.right y156.left.left.left.left.right.left = true := fullJoin (by decide +kernel) tiles156AAAACBA_ok tiles156AAAACBB_ok tiles156AAAACBC_ok tiles156AAAACBD_ok
theorem tiles156AAAAC_ok : tiles156AAAAC.ok sector156 8192 8192 8192 x156.left.left.left.left.right y156.left.left.left.left.right = true := diagJoin (by decide +kernel) tiles156AAAACA_ok tiles156AAAACB_ok tiles156AAAACC_ok
theorem tiles156AAAA_ok : tiles156AAAA.ok sector156 0 0 16384 x156.left.left.left.left y156.left.left.left.left = true := diagJoin (by decide +kernel) tiles156AAAAA_ok tiles156AAAAB_ok tiles156AAAAC_ok
theorem tiles156AAACA_ok : tiles156AAACA.ok sector156 16384 16384 8192 x156.left.left.left.right.left y156.left.left.left.right.left = true := diagJoin (by decide +kernel) tiles156AAACAA_ok tiles156AAACAB_ok tiles156AAACAC_ok
theorem tiles156AAAC_ok : tiles156AAAC.ok sector156 16384 16384 16384 x156.left.left.left.right y156.left.left.left.right = true := diagJoin (by decide +kernel) tiles156AAACA_ok tiles156AAACB_ok tiles156AAACC_ok
theorem tiles156AAA_ok : tiles156AAA.ok sector156 0 0 32768 x156.left.left.left y156.left.left.left = true := diagJoin (by decide +kernel) tiles156AAAA_ok tiles156AAAB_ok tiles156AAAC_ok
theorem tiles156AACAB_ok : tiles156AACAB.ok sector156 40960 32768 8192 x156.left.left.right.left.right y156.left.left.right.left.left = true := fullJoin (by decide +kernel) tiles156AACABA_ok tiles156AACABB_ok tiles156AACABC_ok tiles156AACABD_ok
theorem tiles156AACA_ok : tiles156AACA.ok sector156 32768 32768 16384 x156.left.left.right.left y156.left.left.right.left = true := diagJoin (by decide +kernel) tiles156AACAA_ok tiles156AACAB_ok tiles156AACAC_ok
theorem tiles156AACB_ok : tiles156AACB.ok sector156 49152 32768 16384 x156.left.left.right.right y156.left.left.right.left = true := fullJoin (by decide +kernel) tiles156AACBA_ok tiles156AACBB_ok tiles156AACBC_ok tiles156AACBD_ok
theorem tiles156AACCB_ok : tiles156AACCB.ok sector156 57344 49152 8192 x156.left.left.right.right.right y156.left.left.right.right.left = true := fullJoin (by decide +kernel) tiles156AACCBA_ok tiles156AACCBB_ok tiles156AACCBC_ok tiles156AACCBD_ok
theorem tiles156AACC_ok : tiles156AACC.ok sector156 49152 49152 16384 x156.left.left.right.right y156.left.left.right.right = true := diagJoin (by decide +kernel) tiles156AACCA_ok tiles156AACCB_ok tiles156AACCC_ok
theorem tiles156AAC_ok : tiles156AAC.ok sector156 32768 32768 32768 x156.left.left.right y156.left.left.right = true := diagJoin (by decide +kernel) tiles156AACA_ok tiles156AACB_ok tiles156AACC_ok
theorem tiles156AA_ok : tiles156AA.ok sector156 0 0 65536 x156.left.left y156.left.left = true := diagJoin (by decide +kernel) tiles156AAA_ok tiles156AAB_ok tiles156AAC_ok
theorem tiles156ABBB_ok : tiles156ABBB.ok sector156 65536 49152 16384 x156.left.right.left.left y156.left.left.right.right = true := fullJoin (by decide +kernel) tiles156ABBBA_ok tiles156ABBBB_ok tiles156ABBBC_ok tiles156ABBBD_ok
theorem tiles156ABB_ok : tiles156ABB.ok sector156 65536 32768 32768 x156.left.right.left y156.left.left.right = true := fullJoin (by decide +kernel) tiles156ABBA_ok tiles156ABBB_ok tiles156ABBC_ok tiles156ABBD_ok
theorem tiles156AB_ok : tiles156AB.ok sector156 65536 0 65536 x156.left.right y156.left.left = true := fullJoin (by decide +kernel) tiles156ABA_ok tiles156ABB_ok tiles156ABC_ok tiles156ABD_ok
theorem tiles156A_ok : tiles156A.ok sector156 0 0 131072 x156.left y156.left = true := diagJoin (by decide +kernel) tiles156AA_ok tiles156AB_ok tiles156AC_ok
theorem tiles156_ok : tiles156.ok sector156 0 0 262144 x156 y156 = true := diagJoin (by decide +kernel) tiles156A_ok tiles156B_ok tiles156C_ok
end PerdewSunFx.Sub120
