import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y164LR_ok : y164.left.right.ok sub120Knots samples sector164.right 65536 65536 = true := by decide +kernel
theorem x164LRLL_ok : x164.left.right.left.left.ok sub120Knots samples sector164.left 65536 16384 = true := by decide +kernel
theorem y132LLLLRLR_ok : y132.left.left.left.left.right.left.right.ok sub120Knots samples sector132.right 10240 2048 = true := by decide +kernel
theorem x164LLLLRR_ok : x164.left.left.left.left.right.right.ok sub120Knots samples sector164.left 12288 4096 = true := by decide +kernel
theorem y164LLLRR_ok : y164.left.left.left.right.right.ok sub120Knots samples sector164.right 24576 8192 = true := by decide +kernel
theorem x116LLRLR_ok : x116.left.left.right.left.right.ok sub120Knots samples sector116.left 40960 8192 = true := by decide +kernel
theorem y164LLLRLR_ok : y164.left.left.left.right.left.right.ok sub120Knots samples sector164.right 20480 4096 = true := by decide +kernel
theorem y100LLLRR_ok : y100.left.left.left.right.right.ok sub120Knots samples sector100.right 24576 8192 = true := by decide +kernel
theorem x116LRLRR_ok : x116.left.right.left.right.right.ok sub120Knots samples sector116.left 90112 8192 = true := by decide +kernel
theorem x164LLLLLLLR_ok : x164.left.left.left.left.left.left.left.right.ok sub120Knots samples sector164.left 1024 1024 = true := by decide +kernel
theorem y100LLLLRLR_ok : y100.left.left.left.left.right.left.right.ok sub120Knots samples sector100.right 10240 2048 = true := by decide +kernel
theorem x84LLRR_ok : x84.left.left.right.right.ok sub120Knots samples sector84.left 49152 16384 = true := by decide +kernel
theorem x84LRLRL_ok : x84.left.right.left.right.left.ok sub120Knots samples sector84.left 81920 8192 = true := by decide +kernel
theorem x68LRRR_ok : x68.left.right.right.right.ok sub120Knots samples sector68.left 114688 16384 = true := by decide +kernel
theorem sector148_ok : sector148.ok ends = true := by decide +kernel
theorem x100R_ok : x100.right.ok sub120Knots samples sector100.left 131072 131072 = true := by decide +kernel
theorem y116LLLLL_ok : y116.left.left.left.left.left.ok sub120Knots samples sector116.right 0 8192 = true := by decide +kernel
theorem x68LLRLL_ok : x68.left.left.right.left.left.ok sub120Knots samples sector68.left 32768 8192 = true := by decide +kernel
theorem y20_ok : y20.ok sub120Knots samples sector20.right 0 262144 = true := by decide +kernel
theorem y164R_ok : y164.right.ok sub120Knots samples sector164.right 131072 131072 = true := by decide +kernel
theorem x68LLL_ok : x68.left.left.left.ok sub120Knots samples sector68.left 0 32768 = true := by decide +kernel
theorem tiles132ABBAB_ok : tiles132ABBAB.ok sector132 65536 40960 8192 x132.left.right.left.left.left y132.left.left.right.left.right = true := by decide +kernel
theorem tiles164AAACAC_ok : tiles164AAACAC.ok sector164 20480 20480 4096 x164.left.left.left.right.left.right y164.left.left.left.right.left.right = true := by decide +kernel
theorem tiles68ABCD_ok : tiles68ABCD.ok sector68 114688 16384 16384 x68.left.right.right.right y68.left.left.left.right = true := by decide +kernel
theorem tiles132ABBB_ok : tiles132ABBB.ok sector132 65536 49152 16384 x132.left.right.left.left y132.left.left.right.right = true := by decide +kernel
theorem x84LLLL_ok : x84.left.left.left.left.ok sub120Knots samples sector84.left 0 16384 = true := by decide +kernel
theorem tiles164AAACAB_ok : tiles164AAACAB.ok sector164 20480 16384 4096 x164.left.left.left.right.left.right y164.left.left.left.right.left.left = true := by decide +kernel
theorem y164LLR_head : rootCheck sector164.right 32768 32768 y164.left.left.right = true := by decide +kernel
theorem y164LLLL_head : rootCheck sector164.right 0 16384 y164.left.left.left.left = true := by decide +kernel
theorem y148LLRR_head : rootCheck sector148.right 49152 16384 y148.left.left.right.right = true := by decide +kernel
theorem y132LL_head : rootCheck sector132.right 0 65536 y132.left.left = true := by decide +kernel
theorem x164L_head : rootCheck sector164.left 0 131072 x164.left = true := by decide +kernel
theorem x164LLLL_head : rootCheck sector164.left 0 16384 x164.left.left.left.left = true := by decide +kernel
theorem y116_head : rootCheck sector116.right 0 262144 y116 = true := by decide +kernel
theorem y116LLLL_head : rootCheck sector116.right 0 16384 y116.left.left.left.left = true := by decide +kernel
theorem x148LLRR_head : rootCheck sector148.left 49152 16384 x148.left.left.right.right = true := by decide +kernel
theorem y100_head : rootCheck sector100.right 0 262144 y100 = true := by decide +kernel
theorem tiles148AACA_ok : tiles148AACA.ok sector148 32768 32768 16384 x148.left.left.right.left y148.left.left.right.left = true := by decide +kernel
theorem x132LLLLR_head : rootCheck sector132.left 8192 8192 x132.left.left.left.left.right = true := by decide +kernel
theorem y84LLLR_head : rootCheck sector84.right 16384 16384 y84.left.left.left.right = true := by decide +kernel
theorem x116LR_head : rootCheck sector116.left 65536 65536 x116.left.right = true := by decide +kernel
theorem x116LLL_head : rootCheck sector116.left 0 32768 x116.left.left.left = true := by decide +kernel
theorem tiles164AAACB_ok : tiles164AAACB.ok sector164 24576 16384 8192 x164.left.left.left.right.right y164.left.left.left.right.left = true := by decide +kernel
theorem y52L_head : rootCheck sector52.right 0 131072 y52.left = true := by decide +kernel
theorem x100LRLL_head : rootCheck sector100.left 65536 16384 x100.left.right.left.left = true := by decide +kernel
theorem tiles148AAAACA_ok : tiles148AAAACA.ok sector148 8192 8192 4096 x148.left.left.left.left.right.left y148.left.left.left.left.right.left = true := by decide +kernel
theorem tiles148AACBB_ok : tiles148AACBB.ok sector148 49152 40960 8192 x148.left.left.right.right.left y148.left.left.right.left.right = true := by decide +kernel
theorem x68LR_head : rootCheck sector68.left 65536 65536 x68.left.right = true := by decide +kernel
theorem x68LLR_head : rootCheck sector68.left 32768 32768 x68.left.left.right = true := by decide +kernel
theorem tiles68AAA_ok : tiles68AAA.ok sector68 0 0 32768 x68.left.left.left y68.left.left.left = true := by decide +kernel
theorem x36_head : rootCheck sector36.left 0 262144 x36 = true := by decide +kernel
theorem tiles132AACBD_ok : tiles132AACBD.ok sector132 57344 40960 8192 x132.left.left.right.right.right y132.left.left.right.left.right = true := by decide +kernel
theorem tiles84ABDD_ok : tiles84ABDD.ok sector84 114688 49152 16384 x84.left.right.right.right y84.left.left.right.right = true := by decide +kernel
theorem tiles84ABAC_ok : tiles84ABAC.ok sector84 81920 0 16384 x84.left.right.left.right y84.left.left.left.left = true := by decide +kernel
theorem tiles68ABAC_ok : tiles68ABAC.ok sector68 81920 0 16384 x68.left.right.left.right y68.left.left.left.left = true := by decide +kernel
theorem tiles36ABD_ok : tiles36ABD.ok sector36 98304 32768 32768 x36.left.right.right y36.left.left.right = true := by decide +kernel
theorem tiles148AAAACBC_ok : tiles148AAAACBC.ok sector148 14336 8192 2048 x148.left.left.left.left.right.right.right y148.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles132AABC_ok : tiles132AABC.ok sector132 49152 0 16384 x132.left.left.right.right y132.left.left.left.left = true := by decide +kernel
theorem tiles116ABBCC_ok : tiles116ABBCC.ok sector116 90112 32768 8192 x116.left.right.left.right.right y116.left.left.right.left.left = true := by decide +kernel
theorem tiles116AAABBB_ok : tiles116AAABBB.ok sector116 16384 12288 4096 x116.left.left.left.right.left.left y116.left.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABBA_ok : tiles100ABBA.ok sector100 65536 32768 16384 x100.left.right.left.left y100.left.left.right.left = true := by decide +kernel
theorem tiles100AAABC_ok : tiles100AAABC.ok sector100 24576 0 8192 x100.left.left.left.right.right y100.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
