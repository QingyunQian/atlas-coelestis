import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x164LLLLRLR_ok : x164.left.left.left.left.right.left.right.ok sub120Knots samples sector164.left 10240 2048 = true := by decide +kernel
theorem y84LLLL_ok : y84.left.left.left.left.ok sub120Knots samples sector84.right 0 16384 = true := by decide +kernel
theorem y164LLLLRLR_ok : y164.left.left.left.left.right.left.right.ok sub120Knots samples sector164.right 10240 2048 = true := by decide +kernel
theorem x132LLRRRL_ok : x132.left.left.right.right.right.left.ok sub120Knots samples sector132.left 57344 4096 = true := by decide +kernel
theorem y132LLRLLL_ok : y132.left.left.right.left.left.left.ok sub120Knots samples sector132.right 32768 4096 = true := by decide +kernel
theorem x116LLLRLL_ok : x116.left.left.left.right.left.left.ok sub120Knots samples sector116.left 16384 4096 = true := by decide +kernel
theorem x148LRLLR_ok : x148.left.right.left.left.right.ok sub120Knots samples sector148.left 73728 8192 = true := by decide +kernel
theorem y164LLLLRLL_ok : y164.left.left.left.left.right.left.left.ok sub120Knots samples sector164.right 8192 2048 = true := by decide +kernel
theorem x164LLLLLLR_ok : x164.left.left.left.left.left.left.right.ok sub120Knots samples sector164.left 2048 2048 = true := by decide +kernel
theorem x116LLRRL_ok : x116.left.left.right.right.left.ok sub120Knots samples sector116.left 49152 8192 = true := by decide +kernel
theorem x148LRLR_ok : x148.left.right.left.right.ok sub120Knots samples sector148.left 81920 16384 = true := by decide +kernel
theorem x100LRLRL_ok : x100.left.right.left.right.left.ok sub120Knots samples sector100.left 81920 8192 = true := by decide +kernel
theorem x52LLR_ok : x52.left.left.right.ok sub120Knots samples sector52.left 32768 32768 = true := by decide +kernel
theorem x68LLRR_ok : x68.left.left.right.right.ok sub120Knots samples sector68.left 49152 16384 = true := by decide +kernel
theorem sector36_ok : sector36.ok ends = true := by decide +kernel
theorem x68LRLL_ok : x68.left.right.left.left.ok sub120Knots samples sector68.left 65536 16384 = true := by decide +kernel
theorem x132LLLRLR_ok : x132.left.left.left.right.left.right.ok sub120Knots samples sector132.left 20480 4096 = true := by decide +kernel
theorem y100LLLLL_ok : y100.left.left.left.left.left.ok sub120Knots samples sector100.right 0 8192 = true := by decide +kernel
theorem tiles132AAABBA_ok : tiles132AAABBA.ok sector132 16384 8192 4096 x132.left.left.left.right.left.left y132.left.left.left.left.right.left = true := by decide +kernel
theorem x132LLLLRRL_ok : x132.left.left.left.left.right.right.left.ok sub120Knots samples sector132.left 12288 2048 = true := by decide +kernel
theorem y100LR_ok : y100.left.right.ok sub120Knots samples sector100.right 65536 65536 = true := by decide +kernel
theorem tiles84AABA_ok : tiles84AABA.ok sector84 32768 0 16384 x84.left.left.right.left y84.left.left.left.left = true := by decide +kernel
theorem tiles84AAA_ok : tiles84AAA.ok sector84 0 0 32768 x84.left.left.left y84.left.left.left = true := by decide +kernel
theorem tiles148ABBBA_ok : tiles148ABBBA.ok sector148 65536 49152 8192 x148.left.right.left.left.left y148.left.left.right.right.left = true := by decide +kernel
theorem tiles52AA_ok : tiles52AA.ok sector52 0 0 65536 x52.left.left y52.left.left = true := by decide +kernel
theorem tiles84ABDC_ok : tiles84ABDC.ok sector84 114688 32768 16384 x84.left.right.right.right y84.left.left.right.left = true := by decide +kernel
theorem tiles148AAAACBA_ok : tiles148AAAACBA.ok sector148 12288 8192 2048 x148.left.left.left.left.right.right.left y148.left.left.left.left.right.left.left = true := by decide +kernel
theorem y164LLRR_head : rootCheck sector164.right 49152 16384 y164.left.left.right.right = true := by decide +kernel
theorem y164LLLLR_head : rootCheck sector164.right 8192 8192 y164.left.left.left.left.right = true := by decide +kernel
theorem y148LLRL_head : rootCheck sector148.right 32768 16384 y148.left.left.right.left = true := by decide +kernel
theorem y132LLR_head : rootCheck sector132.right 32768 32768 y132.left.left.right = true := by decide +kernel
theorem x164LR_head : rootCheck sector164.left 65536 65536 x164.left.right = true := by decide +kernel
theorem x164LLLLR_head : rootCheck sector164.left 8192 8192 x164.left.left.left.left.right = true := by decide +kernel
theorem y116L_head : rootCheck sector116.right 0 131072 y116.left = true := by decide +kernel
theorem y116LLLLR_head : rootCheck sector116.right 8192 8192 y116.left.left.left.left.right = true := by decide +kernel
theorem x148LLRL_head : rootCheck sector148.left 32768 16384 x148.left.left.right.left = true := by decide +kernel
theorem y100L_head : rootCheck sector100.right 0 131072 y100.left = true := by decide +kernel
theorem y84LR_ok : y84.left.right.ok sub120Knots samples sector84.right 65536 65536 = true := by decide +kernel
theorem x132LLRR_head : rootCheck sector132.left 49152 16384 x132.left.left.right.right = true := by decide +kernel
theorem tiles84B_ok : tiles84B.ok sector84 131072 0 131072 x84.right y84.left = true := by decide +kernel
theorem x116LRL_head : rootCheck sector116.left 65536 32768 x116.left.right.left = true := by decide +kernel
theorem x116LLLR_head : rootCheck sector116.left 16384 16384 x116.left.left.left.right = true := by decide +kernel
theorem tiles148AACBA_ok : tiles148AACBA.ok sector148 49152 32768 8192 x148.left.left.right.right.left y148.left.left.right.left.left = true := by decide +kernel
theorem y52LL_head : rootCheck sector52.right 0 65536 y52.left.left = true := by decide +kernel
theorem x100LL_head : rootCheck sector100.left 0 65536 x100.left.left = true := by decide +kernel
theorem tiles132AAABD_ok : tiles132AAABD.ok sector132 24576 8192 8192 x132.left.left.left.right.right y132.left.left.left.left.right = true := by decide +kernel
theorem tiles132AABD_ok : tiles132AABD.ok sector132 49152 16384 16384 x132.left.left.right.right y132.left.left.left.right = true := by decide +kernel
theorem x68LRR_head : rootCheck sector68.left 98304 32768 x68.left.right.right = true := by decide +kernel
theorem x68LLRL_head : rootCheck sector68.left 32768 16384 x68.left.left.right.left = true := by decide +kernel
theorem tiles164AAB_ok : tiles164AAB.ok sector164 32768 0 32768 x164.left.left.right y164.left.left.left = true := by decide +kernel
theorem x36L_head : rootCheck sector36.left 0 131072 x36.left = true := by decide +kernel
theorem tiles100AAABA_ok : tiles100AAABA.ok sector100 16384 0 8192 x100.left.left.left.right.left y100.left.left.left.left.left = true := by decide +kernel
theorem tiles84ABDB_ok : tiles84ABDB.ok sector84 98304 49152 16384 x84.left.right.right.left y84.left.left.right.right = true := by decide +kernel
theorem tiles84ABAA_ok : tiles84ABAA.ok sector84 65536 0 16384 x84.left.right.left.left y84.left.left.left.left = true := by decide +kernel
theorem tiles68AAC_ok : tiles68AAC.ok sector68 32768 32768 32768 x68.left.left.right y68.left.left.right = true := by decide +kernel
theorem tiles36ABB_ok : tiles36ABB.ok sector36 65536 32768 32768 x36.left.right.left y36.left.left.right = true := by decide +kernel
theorem tiles132C_ok : tiles132C.ok sector132 131072 131072 131072 x132.right y132.right = true := by decide +kernel
theorem tiles132AABBC_ok : tiles132AABBC.ok sector132 40960 16384 8192 x132.left.left.right.left.right y132.left.left.left.right.left = true := by decide +kernel
theorem tiles116ABBB_ok : tiles116ABBB.ok sector116 65536 49152 16384 x116.left.right.left.left y116.left.left.right.right = true := by decide +kernel
theorem tiles100C_ok : tiles100C.ok sector100 131072 131072 131072 x100.right y100.right = true := by decide +kernel
theorem tiles100ABAC_ok : tiles100ABAC.ok sector100 81920 0 16384 x100.left.right.left.right y100.left.left.left.left = true := by decide +kernel
theorem y84R_ok : y84.right.ok sub120Knots samples sector84.right 131072 131072 = true := by decide +kernel
theorem y132R_ok : y132.right.ok sub120Knots samples sector132.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
