import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x148LLLLRRR_ok : x148.left.left.left.left.right.right.right.ok sub120Knots samples sector148.left 14336 2048 = true := by decide +kernel
theorem y164LLRLR_ok : y164.left.left.right.left.right.ok sub120Knots samples sector164.right 40960 8192 = true := by decide +kernel
theorem y116LLRLR_ok : y116.left.left.right.left.right.ok sub120Knots samples sector116.right 40960 8192 = true := by decide +kernel
theorem y148LLLRR_ok : y148.left.left.left.right.right.ok sub120Knots samples sector148.right 24576 8192 = true := by decide +kernel
theorem y164LLRRR_ok : y164.left.left.right.right.right.ok sub120Knots samples sector164.right 57344 8192 = true := by decide +kernel
theorem x164LLRLL_ok : x164.left.left.right.left.left.ok sub120Knots samples sector164.left 32768 8192 = true := by decide +kernel
theorem y68LLLL_ok : y68.left.left.left.left.ok sub120Knots samples sector68.right 0 16384 = true := by decide +kernel
theorem x164LLLRLL_ok : x164.left.left.left.right.left.left.ok sub120Knots samples sector164.left 16384 4096 = true := by decide +kernel
theorem y68LLLR_ok : y68.left.left.left.right.ok sub120Knots samples sector68.right 16384 16384 = true := by decide +kernel
theorem x116LRLLL_ok : x116.left.right.left.left.left.ok sub120Knots samples sector116.left 65536 8192 = true := by decide +kernel
theorem x84R_ok : x84.right.ok sub120Knots samples sector84.left 131072 131072 = true := by decide +kernel
theorem x100LRLLL_ok : x100.left.right.left.left.left.ok sub120Knots samples sector100.left 65536 8192 = true := by decide +kernel
theorem x132LLLRLLR_ok : x132.left.left.left.right.left.left.right.ok sub120Knots samples sector132.left 18432 2048 = true := by decide +kernel
theorem y116LLLLRR_ok : y116.left.left.left.left.right.right.ok sub120Knots samples sector116.right 12288 4096 = true := by decide +kernel
theorem sector4_ok : sector4.ok ends = true := by decide +kernel
theorem x68LRLR_ok : x68.left.right.left.right.ok sub120Knots samples sector68.left 81920 16384 = true := by decide +kernel
theorem x132LLRRRR_ok : x132.left.left.right.right.right.right.ok sub120Knots samples sector132.left 61440 4096 = true := by decide +kernel
theorem x52LRLR_ok : x52.left.right.left.right.ok sub120Knots samples sector52.left 81920 16384 = true := by decide +kernel
theorem x84LLRLR_ok : x84.left.left.right.left.right.ok sub120Knots samples sector84.left 40960 8192 = true := by decide +kernel
theorem x20R_ok : x20.right.ok sub120Knots samples sector20.left 131072 131072 = true := by decide +kernel
theorem tiles164AAACAA_ok : tiles164AAACAA.ok sector164 16384 16384 4096 x164.left.left.left.right.left.left y164.left.left.left.right.left.left = true := by decide +kernel
theorem tiles132ABBD_ok : tiles132ABBD.ok sector132 81920 49152 16384 x132.left.right.left.right y132.left.left.right.right = true := by decide +kernel
theorem x84LLLRL_ok : x84.left.left.left.right.left.ok sub120Knots samples sector84.left 16384 8192 = true := by decide +kernel
theorem x52LLL_ok : x52.left.left.left.ok sub120Knots samples sector52.left 0 32768 = true := by decide +kernel
theorem y52LLR_ok : y52.left.left.right.ok sub120Knots samples sector52.right 32768 32768 = true := by decide +kernel
theorem tiles148AACBD_ok : tiles148AACBD.ok sector148 57344 40960 8192 x148.left.left.right.right.right y148.left.left.right.left.right = true := by decide +kernel
theorem tiles148ABBBD_ok : tiles148ABBBD.ok sector148 73728 57344 8192 x148.left.right.left.left.right y148.left.left.right.right.right = true := by decide +kernel
theorem y164L_head : rootCheck sector164.right 0 131072 y164.left = true := by decide +kernel
theorem y164LLLR_head : rootCheck sector164.right 16384 16384 y164.left.left.left.right = true := by decide +kernel
theorem y148LL_head : rootCheck sector148.right 0 65536 y148.left.left = true := by decide +kernel
theorem y132_head : rootCheck sector132.right 0 262144 y132 = true := by decide +kernel
theorem y132LLLLRL_head : rootCheck sector132.right 8192 4096 y132.left.left.left.left.right.left = true := by decide +kernel
theorem x164LLLR_head : rootCheck sector164.left 16384 16384 x164.left.left.left.right = true := by decide +kernel
theorem tiles164AACAB_ok : tiles164AACAB.ok sector164 40960 32768 8192 x164.left.left.right.left.right y164.left.left.right.left.left = true := by decide +kernel
theorem x148LRLL_head : rootCheck sector148.left 65536 16384 x148.left.right.left.left = true := by decide +kernel
theorem x148LLLLRR_head : rootCheck sector148.left 12288 4096 x148.left.left.left.left.right.right = true := by decide +kernel
theorem y100LLLL_head : rootCheck sector100.right 0 16384 y100.left.left.left.left = true := by decide +kernel
theorem x132LRLL_head : rootCheck sector132.left 65536 16384 x132.left.right.left.left = true := by decide +kernel
theorem x132LLLRLL_head : rootCheck sector132.left 16384 4096 x132.left.left.left.right.left.left = true := by decide +kernel
theorem y84LL_head : rootCheck sector84.right 0 65536 y84.left.left = true := by decide +kernel
theorem x116_head : rootCheck sector116.left 0 262144 x116 = true := by decide +kernel
theorem x116LLRR_head : rootCheck sector116.left 49152 16384 x116.left.left.right.right = true := by decide +kernel
theorem tiles164AAAACB_ok : tiles164AAAACB.ok sector164 12288 8192 4096 x164.left.left.left.left.right.right y164.left.left.left.left.right.left = true := by decide +kernel
theorem x100LRL_head : rootCheck sector100.left 65536 32768 x100.left.right.left = true := by decide +kernel
theorem x100LLLRRL_head : rootCheck sector100.left 24576 4096 x100.left.left.left.right.right.left = true := by decide +kernel
theorem x84LRRL_head : rootCheck sector84.left 98304 16384 x84.left.right.right.left = true := by decide +kernel
theorem x84LLL_head : rootCheck sector84.left 0 32768 x84.left.left.left = true := by decide +kernel
theorem x68_head : rootCheck sector68.left 0 262144 x68 = true := by decide +kernel
theorem x68LRL_head : rootCheck sector68.left 65536 32768 x68.left.right.left = true := by decide +kernel
theorem tiles100ABDC_ok : tiles100ABDC.ok sector100 114688 32768 16384 x100.left.right.right.right y100.left.left.right.left = true := by decide +kernel
theorem tiles148AAACC_ok : tiles148AAACC.ok sector148 24576 24576 8192 x148.left.left.left.right.right y148.left.left.left.right.right = true := by decide +kernel
theorem tiles164C_ok : tiles164C.ok sector164 131072 131072 131072 x164.right y164.right = true := by decide +kernel
theorem tiles84C_ok : tiles84C.ok sector84 131072 131072 131072 x84.right y84.right = true := by decide +kernel
theorem tiles84ABADC_ok : tiles84ABADC.ok sector84 90112 16384 8192 x84.left.right.left.right.right y84.left.left.left.right.left = true := by decide +kernel
theorem tiles68ABCA_ok : tiles68ABCA.ok sector68 98304 0 16384 x68.left.right.right.left y68.left.left.left.left = true := by decide +kernel
theorem tiles36C_ok : tiles36C.ok sector36 131072 131072 131072 x36.right y36.right = true := by decide +kernel
theorem tiles148ABA_ok : tiles148ABA.ok sector148 65536 0 32768 x148.left.right.left y148.left.left.left = true := by decide +kernel
theorem tiles132AACBB_ok : tiles132AACBB.ok sector132 49152 40960 8192 x132.left.left.right.right.left y132.left.left.right.left.right = true := by decide +kernel
theorem tiles116ABC_ok : tiles116ABC.ok sector116 98304 0 32768 x116.left.right.right y116.left.left.left = true := by decide +kernel
theorem tiles116AAABC_ok : tiles116AAABC.ok sector116 24576 0 8192 x116.left.left.left.right.right y116.left.left.left.left.left = true := by decide +kernel
theorem tiles100ABBCB_ok : tiles100ABBCB.ok sector100 81920 40960 8192 x100.left.right.left.right.left y100.left.left.right.left.right = true := by decide +kernel
theorem tiles100AAAC_ok : tiles100AAAC.ok sector100 16384 16384 16384 x100.left.left.left.right y100.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
