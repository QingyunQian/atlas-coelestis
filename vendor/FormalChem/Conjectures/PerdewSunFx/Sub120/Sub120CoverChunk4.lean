import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y148LLRLR_ok : y148.left.left.right.left.right.ok sub120Knots samples sector148.right 40960 8192 = true := by decide +kernel
theorem y148LLLRL_ok : y148.left.left.left.right.left.ok sub120Knots samples sector148.right 16384 8192 = true := by decide +kernel
theorem y132LLRLR_ok : y132.left.left.right.left.right.ok sub120Knots samples sector132.right 40960 8192 = true := by decide +kernel
theorem x164LLLRR_ok : x164.left.left.left.right.right.ok sub120Knots samples sector164.left 24576 8192 = true := by decide +kernel
theorem y164LLRRL_ok : y164.left.left.right.right.left.ok sub120Knots samples sector164.right 49152 8192 = true := by decide +kernel
theorem x116LRR_ok : x116.left.right.right.ok sub120Knots samples sector116.left 98304 32768 = true := by decide +kernel
theorem y84LLLRR_ok : y84.left.left.left.right.right.ok sub120Knots samples sector84.right 24576 8192 = true := by decide +kernel
theorem x100LLLRRLL_ok : x100.left.left.left.right.right.left.left.ok sub120Knots samples sector100.left 24576 2048 = true := by decide +kernel
theorem y164LLLLLR_ok : y164.left.left.left.left.left.right.ok sub120Knots samples sector164.right 4096 4096 = true := by decide +kernel
theorem y148LLLLRLL_ok : y148.left.left.left.left.right.left.left.ok sub120Knots samples sector148.right 8192 2048 = true := by decide +kernel
theorem x84LLRLL_ok : x84.left.left.right.left.left.ok sub120Knots samples sector84.left 32768 8192 = true := by decide +kernel
theorem y132LLLLRR_ok : y132.left.left.left.left.right.right.ok sub120Knots samples sector132.right 12288 4096 = true := by decide +kernel
theorem x52R_ok : x52.right.ok sub120Knots samples sector52.left 131072 131072 = true := by decide +kernel
theorem y52LLLR_ok : y52.left.left.left.right.ok sub120Knots samples sector52.right 16384 16384 = true := by decide +kernel
theorem sector20_ok : sector20.ok ends = true := by decide +kernel
theorem x116R_ok : x116.right.ok sub120Knots samples sector116.left 131072 131072 = true := by decide +kernel
theorem x36R_ok : x36.right.ok sub120Knots samples sector36.left 131072 131072 = true := by decide +kernel
theorem x164LRLR_ok : x164.left.right.left.right.ok sub120Knots samples sector164.left 81920 16384 = true := by decide +kernel
theorem y116LR_ok : y116.left.right.ok sub120Knots samples sector116.right 65536 65536 = true := by decide +kernel
theorem y100LLRR_ok : y100.left.left.right.right.ok sub120Knots samples sector100.right 49152 16384 = true := by decide +kernel
theorem tiles148AAACB_ok : tiles148AAACB.ok sector148 24576 16384 8192 x148.left.left.left.right.right y148.left.left.left.right.left = true := by decide +kernel
theorem tiles116ABBA_ok : tiles116ABBA.ok sector116 65536 32768 16384 x116.left.right.left.left y116.left.left.right.left = true := by decide +kernel
theorem tiles68AABA_ok : tiles68AABA.ok sector68 32768 0 16384 x68.left.left.right.left y68.left.left.left.left = true := by decide +kernel
theorem tiles52ABA_ok : tiles52ABA.ok sector52 65536 0 32768 x52.left.right.left y52.left.left.left = true := by decide +kernel
theorem tiles116ABBCB_ok : tiles116ABBCB.ok sector116 81920 40960 8192 x116.left.right.left.right.left y116.left.left.right.left.right = true := by decide +kernel
theorem tiles164AACAC_ok : tiles164AACAC.ok sector164 40960 40960 8192 x164.left.left.right.left.right y164.left.left.right.left.right = true := by decide +kernel
theorem tiles36ABA_ok : tiles36ABA.ok sector36 65536 0 32768 x36.left.right.left y36.left.left.left = true := by decide +kernel
theorem y164LLRL_head : rootCheck sector164.right 32768 16384 y164.left.left.right.left = true := by decide +kernel
theorem y164LLLLLLL_head : rootCheck sector164.right 0 2048 y164.left.left.left.left.left.left.left = true := by decide +kernel
theorem y148LLLLR_head : rootCheck sector148.right 8192 8192 y148.left.left.left.left.right = true := by decide +kernel
theorem y132LLLR_head : rootCheck sector132.right 16384 16384 y132.left.left.left.right = true := by decide +kernel
theorem x164LLRR_head : rootCheck sector164.left 49152 16384 x164.left.left.right.right = true := by decide +kernel
theorem x164LLLLLLL_head : rootCheck sector164.left 0 2048 x164.left.left.left.left.left.left.left = true := by decide +kernel
theorem y116LLL_head : rootCheck sector116.right 0 32768 y116.left.left.left = true := by decide +kernel
theorem x148LRL_head : rootCheck sector148.left 65536 32768 x148.left.right.left = true := by decide +kernel
theorem x148LLLLR_head : rootCheck sector148.left 8192 8192 x148.left.left.left.left.right = true := by decide +kernel
theorem y100LLLR_head : rootCheck sector100.right 16384 16384 y100.left.left.left.right = true := by decide +kernel
theorem x132LRL_head : rootCheck sector132.left 65536 32768 x132.left.right.left = true := by decide +kernel
theorem x132LLLRL_head : rootCheck sector132.left 16384 8192 x132.left.left.left.right.left = true := by decide +kernel
theorem y84L_head : rootCheck sector84.right 0 131072 y84.left = true := by decide +kernel
theorem tiles100AABDC_ok : tiles100AABDC.ok sector100 57344 16384 8192 x100.left.left.right.right.right y100.left.left.left.right.left = true := by decide +kernel
theorem y68LL_head : rootCheck sector68.right 0 65536 y68.left.left = true := by decide +kernel
theorem tiles68ABAB_ok : tiles68ABAB.ok sector68 65536 16384 16384 x68.left.right.left.left y68.left.left.left.right = true := by decide +kernel
theorem x100LRRL_head : rootCheck sector100.left 98304 16384 x100.left.right.right.left = true := by decide +kernel
theorem x100LLLRR_head : rootCheck sector100.left 24576 8192 x100.left.left.left.right.right = true := by decide +kernel
theorem x84LRR_head : rootCheck sector84.left 98304 32768 x84.left.right.right = true := by decide +kernel
theorem x84LLRL_head : rootCheck sector84.left 32768 16384 x84.left.left.right.left = true := by decide +kernel
theorem tiles116B_ok : tiles116B.ok sector116 131072 0 131072 x116.right y116.left = true := by decide +kernel
theorem x52L_head : rootCheck sector52.left 0 131072 x52.left = true := by decide +kernel
theorem x52LRR_head : rootCheck sector52.left 98304 32768 x52.left.right.right = true := by decide +kernel
theorem tiles100AAAA_ok : tiles100AAAA.ok sector100 0 0 16384 x100.left.left.left.left y100.left.left.left.left = true := by decide +kernel
theorem tiles148AAAACC_ok : tiles148AAAACC.ok sector148 12288 12288 4096 x148.left.left.left.left.right.right y148.left.left.left.left.right.right = true := by decide +kernel
theorem tiles116ABA_ok : tiles116ABA.ok sector116 65536 0 32768 x116.left.right.left y116.left.left.left = true := by decide +kernel
theorem tiles68AC_ok : tiles68AC.ok sector68 65536 65536 65536 x68.left.right y68.left.right = true := by decide +kernel
theorem tiles52AC_ok : tiles52AC.ok sector52 65536 65536 65536 x52.left.right y52.left.right = true := by decide +kernel
theorem tiles148ABBC_ok : tiles148ABBC.ok sector148 81920 32768 16384 x148.left.right.left.right y148.left.left.right.left = true := by decide +kernel
theorem tiles132ABBAA_ok : tiles132ABBAA.ok sector132 65536 32768 8192 x132.left.right.left.left.left y132.left.left.right.left.left = true := by decide +kernel
theorem tiles132AAABA_ok : tiles132AAABA.ok sector132 16384 0 8192 x132.left.left.left.right.left y132.left.left.left.left.left = true := by decide +kernel
theorem tiles116AABBD_ok : tiles116AABBD.ok sector116 40960 24576 8192 x116.left.left.right.left.right y116.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABC_ok : tiles100ABC.ok sector100 98304 0 32768 x100.left.right.right y100.left.left.left = true := by decide +kernel
theorem tiles100AAC_ok : tiles100AAC.ok sector100 32768 32768 32768 x100.left.left.right y100.left.left.right = true := by decide +kernel
theorem y52LR_ok : y52.left.right.ok sub120Knots samples sector52.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
