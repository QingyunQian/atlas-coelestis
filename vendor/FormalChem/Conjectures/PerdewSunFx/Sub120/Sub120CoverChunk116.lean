import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x148LLLLRRL_ok : x148.left.left.left.left.right.right.left.ok sub120Knots samples sector148.left 12288 2048 = true := by decide +kernel
theorem y132LLLLRLL_ok : y132.left.left.left.left.right.left.left.ok sub120Knots samples sector132.right 8192 2048 = true := by decide +kernel
theorem y164LLRLL_ok : y164.left.left.right.left.left.ok sub120Knots samples sector164.right 32768 8192 = true := by decide +kernel
theorem y100LLRLL_ok : y100.left.left.right.left.left.ok sub120Knots samples sector100.right 32768 8192 = true := by decide +kernel
theorem x164LLRRL_ok : x164.left.left.right.right.left.ok sub120Knots samples sector164.left 49152 8192 = true := by decide +kernel
theorem x132LLRRL_ok : x132.left.left.right.right.left.ok sub120Knots samples sector132.left 49152 8192 = true := by decide +kernel
theorem y164LLLRLL_ok : y164.left.left.left.right.left.left.ok sub120Knots samples sector164.right 16384 4096 = true := by decide +kernel
theorem y100LLLRL_ok : y100.left.left.left.right.left.ok sub120Knots samples sector100.right 16384 8192 = true := by decide +kernel
theorem y116LLLLRLL_ok : y116.left.left.left.left.right.left.left.ok sub120Knots samples sector116.right 8192 2048 = true := by decide +kernel
theorem y164LLLLLLLR_ok : y164.left.left.left.left.left.left.left.right.ok sub120Knots samples sector164.right 1024 1024 = true := by decide +kernel
theorem y132LR_ok : y132.left.right.ok sub120Knots samples sector132.right 65536 65536 = true := by decide +kernel
theorem x100LLRRR_ok : x100.left.left.right.right.right.ok sub120Knots samples sector100.left 57344 8192 = true := by decide +kernel
theorem x100LLRRL_ok : x100.left.left.right.right.left.ok sub120Knots samples sector100.left 49152 8192 = true := by decide +kernel
theorem sector84_ok : sector84.ok ends = true := by decide +kernel
theorem sector68_ok : sector68.ok ends = true := by decide +kernel
theorem y100LLRLR_ok : y100.left.left.right.left.right.ok sub120Knots samples sector100.right 40960 8192 = true := by decide +kernel
theorem x132LLLLL_ok : x132.left.left.left.left.left.ok sub120Knots samples sector132.left 0 8192 = true := by decide +kernel
theorem tiles164AAAAA_ok : tiles164AAAAA.ok sector164 0 0 8192 x164.left.left.left.left.left y164.left.left.left.left.left = true := by decide +kernel
theorem x116LLLL_ok : x116.left.left.left.left.ok sub120Knots samples sector116.left 0 16384 = true := by decide +kernel
theorem tiles148AAAACBD_ok : tiles148AAAACBD.ok sector148 14336 10240 2048 x148.left.left.left.left.right.right.right y148.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles132AABBA_ok : tiles132AABBA.ok sector132 32768 16384 8192 x132.left.left.right.left.left y132.left.left.left.right.left = true := by decide +kernel
theorem y148R_ok : y148.right.ok sub120Knots samples sector148.right 131072 131072 = true := by decide +kernel
theorem tiles116AAABD_ok : tiles116AAABD.ok sector116 24576 8192 8192 x116.left.left.left.right.right y116.left.left.left.left.right = true := by decide +kernel
theorem tiles132AABBD_ok : tiles132AABBD.ok sector132 40960 24576 8192 x132.left.left.right.left.right y132.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABBCC_ok : tiles100ABBCC.ok sector100 90112 32768 8192 x100.left.right.left.right.right y100.left.left.right.left.left = true := by decide +kernel
theorem tiles100ABABB_ok : tiles100ABABB.ok sector100 65536 24576 8192 x100.left.right.left.left.left y100.left.left.left.right.right = true := by decide +kernel
theorem tiles52B_ok : tiles52B.ok sector52 131072 0 131072 x52.right y52.left = true := by decide +kernel
theorem tiles116AABDB_ok : tiles116AABDB.ok sector116 49152 24576 8192 x116.left.left.right.right.left y116.left.left.left.right.right = true := by decide +kernel
theorem y164LLLLL_head : rootCheck sector164.right 0 8192 y164.left.left.left.left.left = true := by decide +kernel
theorem y148LLLR_head : rootCheck sector148.right 16384 16384 y148.left.left.left.right = true := by decide +kernel
theorem y132LLRLL_head : rootCheck sector132.right 32768 8192 y132.left.left.right.left.left = true := by decide +kernel
theorem x164LL_head : rootCheck sector164.left 0 65536 x164.left.left = true := by decide +kernel
theorem x164LLLLL_head : rootCheck sector164.left 0 8192 x164.left.left.left.left.left = true := by decide +kernel
theorem y116LLR_head : rootCheck sector116.right 32768 32768 y116.left.left.right = true := by decide +kernel
theorem x148_head : rootCheck sector148.left 0 262144 x148 = true := by decide +kernel
theorem x148LLLR_head : rootCheck sector148.left 16384 16384 x148.left.left.left.right = true := by decide +kernel
theorem y100LLR_head : rootCheck sector100.right 32768 32768 y100.left.left.right = true := by decide +kernel
theorem x132_head : rootCheck sector132.left 0 262144 x132 = true := by decide +kernel
theorem x132LLRL_head : rootCheck sector132.left 32768 16384 x132.left.left.right.left = true := by decide +kernel
theorem tiles164AACCA_ok : tiles164AACCA.ok sector164 49152 49152 8192 x164.left.left.right.right.left y164.left.left.right.right.left = true := by decide +kernel
theorem x116LL_head : rootCheck sector116.left 0 65536 x116.left.left = true := by decide +kernel
theorem tiles148AC_ok : tiles148AC.ok sector148 65536 65536 65536 x148.left.right y148.left.right = true := by decide +kernel
theorem tiles100ABDAD_ok : tiles100ABDAD.ok sector100 106496 40960 8192 x100.left.right.right.left.right y100.left.left.right.left.right = true := by decide +kernel
theorem x100L_head : rootCheck sector100.left 0 131072 x100.left = true := by decide +kernel
theorem x100LLRL_head : rootCheck sector100.left 32768 16384 x100.left.left.right.left = true := by decide +kernel
theorem x84_head : rootCheck sector84.left 0 262144 x84 = true := by decide +kernel
theorem x84LRL_head : rootCheck sector84.left 65536 32768 x84.left.right.left = true := by decide +kernel
theorem tiles68ABAA_ok : tiles68ABAA.ok sector68 65536 0 16384 x68.left.right.left.left y68.left.left.left.left = true := by decide +kernel
theorem tiles164AACB_ok : tiles164AACB.ok sector164 49152 32768 16384 x164.left.left.right.right y164.left.left.right.left = true := by decide +kernel
theorem tiles164AAAAB_ok : tiles164AAAAB.ok sector164 8192 0 8192 x164.left.left.left.left.right y164.left.left.left.left.left = true := by decide +kernel
theorem tiles100ABAD_ok : tiles100ABAD.ok sector100 81920 16384 16384 x100.left.right.left.right y100.left.left.left.right = true := by decide +kernel
theorem tiles164B_ok : tiles164B.ok sector164 131072 0 131072 x164.right y164.left = true := by decide +kernel
theorem tiles116AABA_ok : tiles116AABA.ok sector116 32768 0 16384 x116.left.left.right.left y116.left.left.left.left = true := by decide +kernel
theorem tiles68ABCC_ok : tiles68ABCC.ok sector68 114688 0 16384 x68.left.right.right.right y68.left.left.left.left = true := by decide +kernel
theorem tiles52ABB_ok : tiles52ABB.ok sector52 65536 32768 32768 x52.left.right.left y52.left.left.right = true := by decide +kernel
theorem tiles148ABBA_ok : tiles148ABBA.ok sector148 65536 32768 16384 x148.left.right.left.left y148.left.left.right.left = true := by decide +kernel
theorem tiles132AACC_ok : tiles132AACC.ok sector132 49152 49152 16384 x132.left.left.right.right y132.left.left.right.right = true := by decide +kernel
theorem tiles116AC_ok : tiles116AC.ok sector116 65536 65536 65536 x116.left.right y116.left.right = true := by decide +kernel
theorem tiles116AAAC_ok : tiles116AAAC.ok sector116 16384 16384 16384 x116.left.left.left.right y116.left.left.left.right = true := by decide +kernel
theorem tiles100ABBCD_ok : tiles100ABBCD.ok sector100 90112 40960 8192 x100.left.right.left.right.right y100.left.left.right.left.right = true := by decide +kernel
theorem tiles100AABC_ok : tiles100AABC.ok sector100 49152 0 16384 x100.left.left.right.right y100.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
