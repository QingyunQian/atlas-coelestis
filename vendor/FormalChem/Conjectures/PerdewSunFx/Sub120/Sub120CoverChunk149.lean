import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y148LLLLRLRL_ok : y148.left.left.left.left.right.left.right.left.ok sub120Knots samples sector148.right 10240 1024 = true := by decide +kernel
theorem x164LLLLLLLL_ok : x164.left.left.left.left.left.left.left.left.ok sub120Knots samples sector164.left 0 1024 = true := by decide +kernel
theorem y100LLLLRLL_ok : y100.left.left.left.left.right.left.left.ok sub120Knots samples sector100.right 8192 2048 = true := by decide +kernel
theorem x100LRRLL_ok : x100.left.right.right.left.left.ok sub120Knots samples sector100.left 98304 8192 = true := by decide +kernel
theorem y132LLLRL_ok : y132.left.left.left.right.left.ok sub120Knots samples sector132.right 16384 8192 = true := by decide +kernel
theorem y116LLLLRLR_ok : y116.left.left.left.left.right.left.right.ok sub120Knots samples sector116.right 10240 2048 = true := by decide +kernel
theorem x84LLLRR_ok : x84.left.left.left.right.right.ok sub120Knots samples sector84.left 24576 8192 = true := by decide +kernel
theorem y164LLLLLLR_ok : y164.left.left.left.left.left.left.right.ok sub120Knots samples sector164.right 2048 2048 = true := by decide +kernel
theorem x132LRLLR_ok : x132.left.right.left.left.right.ok sub120Knots samples sector132.left 73728 8192 = true := by decide +kernel
theorem y132LLLLL_ok : y132.left.left.left.left.left.ok sub120Knots samples sector132.right 0 8192 = true := by decide +kernel
theorem x164LLLLLR_ok : x164.left.left.left.left.left.right.ok sub120Knots samples sector164.left 4096 4096 = true := by decide +kernel
theorem x100LRLRR_ok : x100.left.right.left.right.right.ok sub120Knots samples sector100.left 90112 8192 = true := by decide +kernel
theorem x84LRLL_ok : x84.left.right.left.left.ok sub120Knots samples sector84.left 65536 16384 = true := by decide +kernel
theorem x68LLRLR_ok : x68.left.left.right.left.right.ok sub120Knots samples sector68.left 40960 8192 = true := by decide +kernel
theorem sector132_ok : sector132.ok ends = true := by decide +kernel
theorem x100LLLRRLR_ok : x100.left.left.left.right.right.left.right.ok sub120Knots samples sector100.left 26624 2048 = true := by decide +kernel
theorem x148R_ok : x148.right.ok sub120Knots samples sector148.left 131072 131072 = true := by decide +kernel
theorem x52LRRL_ok : x52.left.right.right.left.ok sub120Knots samples sector52.left 98304 16384 = true := by decide +kernel
theorem tiles132AAAA_ok : tiles132AAAA.ok sector132 0 0 16384 x132.left.left.left.left y132.left.left.left.left = true := by decide +kernel
theorem x164R_ok : x164.right.ok sub120Knots samples sector164.left 131072 131072 = true := by decide +kernel
theorem tiles132AACBC_ok : tiles132AACBC.ok sector132 57344 32768 8192 x132.left.left.right.right.right y132.left.left.right.left.left = true := by decide +kernel
theorem tiles116AAABBA_ok : tiles116AAABBA.ok sector116 16384 8192 4096 x116.left.left.left.right.left.left y116.left.left.left.left.right.left = true := by decide +kernel
theorem tiles52ABC_ok : tiles52ABC.ok sector52 98304 0 32768 x52.left.right.right y52.left.left.left = true := by decide +kernel
theorem tiles132AACBA_ok : tiles132AACBA.ok sector132 49152 32768 8192 x132.left.left.right.right.left y132.left.left.right.left.left = true := by decide +kernel
theorem tiles100AABA_ok : tiles100AABA.ok sector100 32768 0 16384 x100.left.left.right.left y100.left.left.left.left = true := by decide +kernel
theorem tiles68ABAD_ok : tiles68ABAD.ok sector68 81920 16384 16384 x68.left.right.left.right y68.left.left.left.right = true := by decide +kernel
theorem tiles84ABADB_ok : tiles84ABADB.ok sector84 81920 24576 8192 x84.left.right.left.right.left y84.left.left.left.right.right = true := by decide +kernel
theorem y164_head : rootCheck sector164.right 0 262144 y164 = true := by decide +kernel
theorem y164LLL_head : rootCheck sector164.right 0 32768 y164.left.left.left = true := by decide +kernel
theorem y148L_head : rootCheck sector148.right 0 131072 y148.left = true := by decide +kernel
theorem y148LLLLRLR_head : rootCheck sector148.right 10240 2048 y148.left.left.left.left.right.left.right = true := by decide +kernel
theorem y132LLLLR_head : rootCheck sector132.right 8192 8192 y132.left.left.left.left.right = true := by decide +kernel
theorem x164LLL_head : rootCheck sector164.left 0 32768 x164.left.left.left = true := by decide +kernel
theorem tiles84ABAB_ok : tiles84ABAB.ok sector84 65536 16384 16384 x84.left.right.left.left y84.left.left.left.right = true := by decide +kernel
theorem x148LR_head : rootCheck sector148.left 65536 65536 x148.left.right = true := by decide +kernel
theorem x148LLLL_head : rootCheck sector148.left 0 16384 x148.left.left.left.left = true := by decide +kernel
theorem y100LLL_head : rootCheck sector100.right 0 32768 y100.left.left.left = true := by decide +kernel
theorem x132LR_head : rootCheck sector132.left 65536 65536 x132.left.right = true := by decide +kernel
theorem x132LLLR_head : rootCheck sector132.left 16384 16384 x132.left.left.left.right = true := by decide +kernel
theorem y84_head : rootCheck sector84.right 0 262144 y84 = true := by decide +kernel
theorem tiles164AACCC_ok : tiles164AACCC.ok sector164 57344 57344 8192 x164.left.left.right.right.right y164.left.left.right.right.right = true := by decide +kernel
theorem y68L_head : rootCheck sector68.right 0 131072 y68.left = true := by decide +kernel
theorem tiles84AABD_ok : tiles84AABD.ok sector84 49152 16384 16384 x84.left.left.right.right y84.left.left.left.right = true := by decide +kernel
theorem x100LRR_head : rootCheck sector100.left 98304 32768 x100.left.right.right = true := by decide +kernel
theorem x100LLLR_head : rootCheck sector100.left 16384 16384 x100.left.left.left.right = true := by decide +kernel
theorem x84LR_head : rootCheck sector84.left 65536 65536 x84.left.right = true := by decide +kernel
theorem x84LLR_head : rootCheck sector84.left 32768 32768 x84.left.left.right = true := by decide +kernel
theorem tiles132AC_ok : tiles132AC.ok sector132 65536 65536 65536 x132.left.right y132.left.right = true := by decide +kernel
theorem x52_head : rootCheck sector52.left 0 262144 x52 = true := by decide +kernel
theorem x52LR_head : rootCheck sector52.left 65536 65536 x52.left.right = true := by decide +kernel
theorem tiles148ABBD_ok : tiles148ABBD.ok sector148 81920 49152 16384 x148.left.right.left.right y148.left.left.right.right = true := by decide +kernel
theorem tiles148C_ok : tiles148C.ok sector148 131072 131072 131072 x148.right y148.right = true := by decide +kernel
theorem tiles116ABBCA_ok : tiles116ABBCA.ok sector116 81920 32768 8192 x116.left.right.left.right.left y116.left.left.right.left.left = true := by decide +kernel
theorem tiles68C_ok : tiles68C.ok sector68 131072 131072 131072 x68.right y68.right = true := by decide +kernel
theorem tiles52C_ok : tiles52C.ok sector52 131072 131072 131072 x52.right y52.right = true := by decide +kernel
theorem tiles148ABC_ok : tiles148ABC.ok sector148 98304 0 32768 x148.left.right.right y148.left.left.left = true := by decide +kernel
theorem tiles132ABBAC_ok : tiles132ABBAC.ok sector132 73728 32768 8192 x132.left.right.left.left.right y132.left.left.right.left.left = true := by decide +kernel
theorem tiles132AAABBC_ok : tiles132AAABBC.ok sector132 20480 8192 4096 x132.left.left.left.right.left.right y132.left.left.left.left.right.left = true := by decide +kernel
theorem tiles116AABC_ok : tiles116AABC.ok sector116 49152 0 16384 x116.left.left.right.right y116.left.left.left.left = true := by decide +kernel
theorem tiles100ABDAC_ok : tiles100ABDAC.ok sector100 106496 32768 8192 x100.left.right.right.left.right y100.left.left.right.left.left = true := by decide +kernel
theorem tiles100ABAA_ok : tiles100ABAA.ok sector100 65536 0 16384 x100.left.right.left.left y100.left.left.left.left = true := by decide +kernel
theorem y52R_ok : y52.right.ok sub120Knots samples sector52.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
