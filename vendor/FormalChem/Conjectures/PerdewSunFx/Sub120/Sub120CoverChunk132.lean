import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y148LLRRL_ok : y148.left.left.right.right.left.ok sub120Knots samples sector148.right 49152 8192 = true := by decide +kernel
theorem y132LLRR_ok : y132.left.left.right.right.ok sub120Knots samples sector132.right 49152 16384 = true := by decide +kernel
theorem x164LLLRLR_ok : x164.left.left.left.right.left.right.ok sub120Knots samples sector164.left 20480 4096 = true := by decide +kernel
theorem y116LLLRL_ok : y116.left.left.left.right.left.ok sub120Knots samples sector116.right 16384 8192 = true := by decide +kernel
theorem x132LRLLL_ok : x132.left.right.left.left.left.ok sub120Knots samples sector132.left 65536 8192 = true := by decide +kernel
theorem x148LLRLL_ok : x148.left.left.right.left.left.ok sub120Knots samples sector148.left 32768 8192 = true := by decide +kernel
theorem y116LLLRR_ok : y116.left.left.left.right.right.ok sub120Knots samples sector116.right 24576 8192 = true := by decide +kernel
theorem y84LLR_ok : y84.left.left.right.ok sub120Knots samples sector84.right 32768 32768 = true := by decide +kernel
theorem x132LLLRR_ok : x132.left.left.left.right.right.ok sub120Knots samples sector132.left 24576 8192 = true := by decide +kernel
theorem x116LLRLL_ok : x116.left.left.right.left.left.ok sub120Knots samples sector116.left 32768 8192 = true := by decide +kernel
theorem y164LLLLRR_ok : y164.left.left.left.left.right.right.ok sub120Knots samples sector164.right 12288 4096 = true := by decide +kernel
theorem y52LLLL_ok : y52.left.left.left.left.ok sub120Knots samples sector52.right 0 16384 = true := by decide +kernel
theorem x84LRLRR_ok : x84.left.right.left.right.right.ok sub120Knots samples sector84.left 90112 8192 = true := by decide +kernel
theorem y100LLLLRR_ok : y100.left.left.left.left.right.right.ok sub120Knots samples sector100.right 12288 4096 = true := by decide +kernel
theorem sector164_ok : sector164.ok ends = true := by decide +kernel
theorem x116LLLRLRR_ok : x116.left.left.left.right.left.right.right.ok sub120Knots samples sector116.left 22528 2048 = true := by decide +kernel
theorem x100LRRLR_ok : x100.left.right.right.left.right.ok sub120Knots samples sector100.left 106496 8192 = true := by decide +kernel
theorem x164LLLLRLL_ok : x164.left.left.left.left.right.left.left.ok sub120Knots samples sector164.left 8192 2048 = true := by decide +kernel
theorem x148LLLLRL_ok : x148.left.left.left.left.right.left.ok sub120Knots samples sector148.left 8192 4096 = true := by decide +kernel
theorem tiles116AAABBC_ok : tiles116AAABBC.ok sector116 20480 8192 4096 x116.left.left.left.right.left.right y116.left.left.left.left.right.left = true := by decide +kernel
theorem tiles132AAAC_ok : tiles132AAAC.ok sector132 16384 16384 16384 x132.left.left.left.right y132.left.left.left.right = true := by decide +kernel
theorem x100LLLRLL_ok : x100.left.left.left.right.left.left.ok sub120Knots samples sector100.left 16384 4096 = true := by decide +kernel
theorem x132LLLLRL_ok : x132.left.left.left.left.right.left.ok sub120Knots samples sector132.left 8192 4096 = true := by decide +kernel
theorem tiles84ABC_ok : tiles84ABC.ok sector84 98304 0 32768 x84.left.right.right y84.left.left.left = true := by decide +kernel
theorem tiles116AABBC_ok : tiles116AABBC.ok sector116 40960 16384 8192 x116.left.left.right.left.right y116.left.left.left.right.left = true := by decide +kernel
theorem tiles68ABCB_ok : tiles68ABCB.ok sector68 98304 16384 16384 x68.left.right.right.left y68.left.left.left.right = true := by decide +kernel
theorem tiles84ABDA_ok : tiles84ABDA.ok sector84 98304 32768 16384 x84.left.right.right.left y84.left.left.right.left = true := by decide +kernel
theorem tiles132ABBAD_ok : tiles132ABBAD.ok sector132 73728 40960 8192 x132.left.right.left.left.right y132.left.left.right.left.right = true := by decide +kernel
theorem y164LLLLLL_head : rootCheck sector164.right 0 4096 y164.left.left.left.left.left.left = true := by decide +kernel
theorem y148LLLL_head : rootCheck sector148.right 0 16384 y148.left.left.left.left = true := by decide +kernel
theorem y132LLL_head : rootCheck sector132.right 0 32768 y132.left.left.left = true := by decide +kernel
theorem x164LLR_head : rootCheck sector164.left 32768 32768 x164.left.left.right = true := by decide +kernel
theorem x164LLLLLL_head : rootCheck sector164.left 0 4096 x164.left.left.left.left.left.left = true := by decide +kernel
theorem y116LLRL_head : rootCheck sector116.right 32768 16384 y116.left.left.right.left = true := by decide +kernel
theorem x148L_head : rootCheck sector148.left 0 131072 x148.left = true := by decide +kernel
theorem x148LLLRL_head : rootCheck sector148.left 16384 8192 x148.left.left.left.right.left = true := by decide +kernel
theorem y100LLRL_head : rootCheck sector100.right 32768 16384 y100.left.left.right.left = true := by decide +kernel
theorem x132L_head : rootCheck sector132.left 0 131072 x132.left = true := by decide +kernel
theorem x132LLL_head : rootCheck sector132.left 0 32768 x132.left.left.left = true := by decide +kernel
theorem tiles100AABB_ok : tiles100AABB.ok sector100 32768 16384 16384 x100.left.left.right.left y100.left.left.left.right = true := by decide +kernel
theorem x116LLR_head : rootCheck sector116.left 32768 32768 x116.left.left.right = true := by decide +kernel
theorem y68_head : rootCheck sector68.right 0 262144 y68 = true := by decide +kernel
theorem y68LLL_head : rootCheck sector68.right 0 32768 y68.left.left.left = true := by decide +kernel
theorem x100LR_head : rootCheck sector100.left 65536 65536 x100.left.right = true := by decide +kernel
theorem x100LLL_head : rootCheck sector100.left 0 32768 x100.left.left.left = true := by decide +kernel
theorem x84L_head : rootCheck sector84.left 0 131072 x84.left = true := by decide +kernel
theorem x84LL_head : rootCheck sector84.left 0 65536 x84.left.left = true := by decide +kernel
theorem tiles132B_ok : tiles132B.ok sector132 131072 0 131072 x132.right y132.left = true := by decide +kernel
theorem tiles100AABDD_ok : tiles100AABDD.ok sector100 57344 24576 8192 x100.left.left.right.right.right y100.left.left.left.right.right = true := by decide +kernel
theorem x52LL_head : rootCheck sector52.left 0 65536 x52.left.left = true := by decide +kernel
theorem tiles148ABBBC_ok : tiles148ABBBC.ok sector148 73728 49152 8192 x148.left.right.left.left.right y148.left.left.right.right.left = true := by decide +kernel
theorem tiles100AAABDD_ok : tiles100AAABDD.ok sector100 28672 12288 4096 x100.left.left.left.right.right.right y100.left.left.left.left.right.right = true := by decide +kernel
theorem tiles84ABB_ok : tiles84ABB.ok sector84 65536 32768 32768 x84.left.right.left y84.left.left.right = true := by decide +kernel
theorem tiles84AABB_ok : tiles84AABB.ok sector84 32768 16384 16384 x84.left.left.right.left y84.left.left.left.right = true := by decide +kernel
theorem tiles68AABB_ok : tiles68AABB.ok sector68 32768 16384 16384 x68.left.left.right.left y68.left.left.left.right = true := by decide +kernel
theorem tiles148ABD_ok : tiles148ABD.ok sector148 98304 32768 32768 x148.left.right.right y148.left.left.right = true := by decide +kernel
theorem tiles132ABBC_ok : tiles132ABBC.ok sector132 81920 32768 16384 x132.left.right.left.right y132.left.left.right.left = true := by decide +kernel
theorem tiles132AAABC_ok : tiles132AAABC.ok sector132 24576 0 8192 x132.left.left.left.right.right y132.left.left.left.left.left = true := by decide +kernel
theorem tiles116AABDC_ok : tiles116AABDC.ok sector116 57344 16384 8192 x116.left.left.right.right.right y116.left.left.left.right.left = true := by decide +kernel
theorem tiles100ABDB_ok : tiles100ABDB.ok sector100 98304 49152 16384 x100.left.right.right.left y100.left.left.right.right = true := by decide +kernel
theorem tiles100ABABA_ok : tiles100ABABA.ok sector100 65536 16384 8192 x100.left.right.left.left.left y100.left.left.left.right.left = true := by decide +kernel
theorem y68LR_ok : y68.left.right.ok sub120Knots samples sector68.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
