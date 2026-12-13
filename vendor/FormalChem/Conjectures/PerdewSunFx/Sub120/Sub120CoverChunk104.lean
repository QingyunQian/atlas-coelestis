import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x148LLRRR_ok : x148.left.left.right.right.right.ok sub120Knots samples sector148.left 57344 8192 = true := by decide +kernel
theorem y148LLLLL_ok : y148.left.left.left.left.left.ok sub120Knots samples sector148.right 0 8192 = true := by decide +kernel
theorem x132LRLR_ok : x132.left.right.left.right.ok sub120Knots samples sector132.left 81920 16384 = true := by decide +kernel
theorem x148LLRRL_ok : x148.left.left.right.right.left.ok sub120Knots samples sector148.left 49152 8192 = true := by decide +kernel
theorem y132LLLRR_ok : y132.left.left.left.right.right.ok sub120Knots samples sector132.right 24576 8192 = true := by decide +kernel
theorem x100LLLRLR_ok : x100.left.left.left.right.left.right.ok sub120Knots samples sector100.left 20480 4096 = true := by decide +kernel
theorem x148LLRLR_ok : x148.left.left.right.left.right.ok sub120Knots samples sector148.left 40960 8192 = true := by decide +kernel
theorem y148LR_ok : y148.left.right.ok sub120Knots samples sector148.right 65536 65536 = true := by decide +kernel
theorem x132LLRLR_ok : x132.left.left.right.left.right.ok sub120Knots samples sector132.left 40960 8192 = true := by decide +kernel
theorem x116LRLLR_ok : x116.left.right.left.left.right.ok sub120Knots samples sector116.left 73728 8192 = true := by decide +kernel
theorem x68R_ok : x68.right.ok sub120Knots samples sector68.left 131072 131072 = true := by decide +kernel
theorem x84LRRR_ok : x84.left.right.right.right.ok sub120Knots samples sector84.left 114688 16384 = true := by decide +kernel
theorem x84LRRLR_ok : x84.left.right.right.left.right.ok sub120Knots samples sector84.left 106496 8192 = true := by decide +kernel
theorem x100LLRLR_ok : x100.left.left.right.left.right.ok sub120Knots samples sector100.left 40960 8192 = true := by decide +kernel
theorem sector116_ok : sector116.ok ends = true := by decide +kernel
theorem x36LRL_ok : x36.left.right.left.ok sub120Knots samples sector36.left 65536 32768 = true := by decide +kernel
theorem x100LRRR_ok : x100.left.right.right.right.ok sub120Knots samples sector100.left 114688 16384 = true := by decide +kernel
theorem x36LRR_ok : x36.left.right.right.ok sub120Knots samples sector36.left 98304 32768 = true := by decide +kernel
theorem x20L_ok : x20.left.ok sub120Knots samples sector20.left 0 131072 = true := by decide +kernel
theorem tiles100AAABDA_ok : tiles100AAABDA.ok sector100 24576 8192 4096 x100.left.left.left.right.right.left y100.left.left.left.left.right.left = true := by decide +kernel
theorem x36LL_ok : x36.left.left.ok sub120Knots samples sector36.left 0 65536 = true := by decide +kernel
theorem tiles164AAACC_ok : tiles164AAACC.ok sector164 24576 24576 8192 x164.left.left.left.right.right y164.left.left.left.right.right = true := by decide +kernel
theorem tiles164AAAACC_ok : tiles164AAAACC.ok sector164 12288 12288 4096 x164.left.left.left.left.right.right y164.left.left.left.left.right.right = true := by decide +kernel
theorem tiles164AC_ok : tiles164AC.ok sector164 65536 65536 65536 x164.left.right y164.left.right = true := by decide +kernel
theorem tiles116AABBA_ok : tiles116AABBA.ok sector116 32768 16384 8192 x116.left.left.right.left.left y116.left.left.left.right.left = true := by decide +kernel
theorem tiles4_ok : tiles4.ok sector4 0 0 262144 x4 y4 = true := by decide +kernel
theorem tiles116AABDD_ok : tiles116AABDD.ok sector116 57344 24576 8192 x116.left.left.right.right.right y116.left.left.left.right.right = true := by decide +kernel
theorem tiles68AABC_ok : tiles68AABC.ok sector68 49152 0 16384 x68.left.left.right.right y68.left.left.left.left = true := by decide +kernel
theorem y164LLLLRL_head : rootCheck sector164.right 8192 4096 y164.left.left.left.left.right.left = true := by decide +kernel
theorem y148LLL_head : rootCheck sector148.right 0 32768 y148.left.left.left = true := by decide +kernel
theorem y132LLRL_head : rootCheck sector132.right 32768 16384 y132.left.left.right.left = true := by decide +kernel
theorem x164LRL_head : rootCheck sector164.left 65536 32768 x164.left.right.left = true := by decide +kernel
theorem x164LLLLRL_head : rootCheck sector164.left 8192 4096 x164.left.left.left.left.right.left = true := by decide +kernel
theorem y116LL_head : rootCheck sector116.right 0 65536 y116.left.left = true := by decide +kernel
theorem y116LLLLRL_head : rootCheck sector116.right 8192 4096 y116.left.left.left.left.right.left = true := by decide +kernel
theorem x148LLL_head : rootCheck sector148.left 0 32768 x148.left.left.left = true := by decide +kernel
theorem y100LL_head : rootCheck sector100.right 0 65536 y100.left.left = true := by decide +kernel
theorem y4_ok : y4.ok sub120Knots samples sector4.right 0 262144 = true := by decide +kernel
theorem x132LLRRR_head : rootCheck sector132.left 57344 8192 x132.left.left.right.right.right = true := by decide +kernel
theorem tiles36ABC_ok : tiles36ABC.ok sector36 98304 0 32768 x36.left.right.right y36.left.left.left = true := by decide +kernel
theorem x116LRLL_head : rootCheck sector116.left 65536 16384 x116.left.right.left.left = true := by decide +kernel
theorem x116LLLRLR_head : rootCheck sector116.left 20480 4096 x116.left.left.left.right.left.right = true := by decide +kernel
theorem tiles100B_ok : tiles100B.ok sector100 131072 0 131072 x100.right y100.left = true := by decide +kernel
theorem x100_head : rootCheck sector100.left 0 262144 x100 = true := by decide +kernel
theorem x100LLRR_head : rootCheck sector100.left 49152 16384 x100.left.left.right.right = true := by decide +kernel
theorem tiles100AAABDC_ok : tiles100AAABDC.ok sector100 28672 8192 4096 x100.left.left.left.right.right.right y100.left.left.left.left.right.left = true := by decide +kernel
theorem x84LRLR_head : rootCheck sector84.left 81920 16384 x84.left.right.left.right = true := by decide +kernel
theorem tiles164AAAB_ok : tiles164AAAB.ok sector164 16384 0 16384 x164.left.left.left.right y164.left.left.left.left = true := by decide +kernel
theorem tiles36AA_ok : tiles36AA.ok sector36 0 0 65536 x36.left.left y36.left.left = true := by decide +kernel
theorem x52LRL_head : rootCheck sector52.left 65536 32768 x52.left.right.left = true := by decide +kernel
theorem x36LR_head : rootCheck sector36.left 65536 65536 x36.left.right = true := by decide +kernel
theorem tiles100ABDD_ok : tiles100ABDD.ok sector100 114688 49152 16384 x100.left.right.right.right y100.left.left.right.right = true := by decide +kernel
theorem tiles116AAABA_ok : tiles116AAABA.ok sector116 16384 0 8192 x116.left.left.left.right.left y116.left.left.left.left.left = true := by decide +kernel
theorem tiles84AAC_ok : tiles84AAC.ok sector84 32768 32768 32768 x84.left.left.right y84.left.left.right = true := by decide +kernel
theorem tiles68AABD_ok : tiles68AABD.ok sector68 49152 16384 16384 x68.left.left.right.right y68.left.left.left.right = true := by decide +kernel
theorem tiles20C_ok : tiles20C.ok sector20 131072 131072 131072 x20.right y20.right = true := by decide +kernel
theorem tiles132ABC_ok : tiles132ABC.ok sector132 98304 0 32768 x132.left.right.right y132.left.left.left = true := by decide +kernel
theorem tiles132AABA_ok : tiles132AABA.ok sector132 32768 0 16384 x132.left.left.right.left y132.left.left.left.left = true := by decide +kernel
theorem tiles116AAC_ok : tiles116AAC.ok sector116 32768 32768 32768 x116.left.left.right y116.left.left.right = true := by decide +kernel
theorem tiles100AC_ok : tiles100AC.ok sector100 65536 65536 65536 x100.left.right y100.left.right = true := by decide +kernel
theorem tiles100ABABC_ok : tiles100ABABC.ok sector100 73728 16384 8192 x100.left.right.left.left.right y100.left.left.left.right.left = true := by decide +kernel
theorem y68R_ok : y68.right.ok sub120Knots samples sector68.right 131072 131072 = true := by decide +kernel
theorem y100R_ok : y100.right.ok sub120Knots samples sector100.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
