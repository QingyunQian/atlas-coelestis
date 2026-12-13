import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x164LLRLR_ok : x164.left.left.right.left.right.ok sub120Knots samples sector164.left 40960 8192 = true := by decide +kernel
theorem x132LLLLRRR_ok : x132.left.left.left.left.right.right.right.ok sub120Knots samples sector132.left 14336 2048 = true := by decide +kernel
theorem y148LLLLRR_ok : y148.left.left.left.left.right.right.ok sub120Knots samples sector148.right 12288 4096 = true := by decide +kernel
theorem x116LRLRL_ok : x116.left.right.left.right.left.ok sub120Knots samples sector116.left 81920 8192 = true := by decide +kernel
theorem x164LLRRR_ok : x164.left.left.right.right.right.ok sub120Knots samples sector164.left 57344 8192 = true := by decide +kernel
theorem x148LLLRLR_ok : x148.left.left.left.right.left.right.ok sub120Knots samples sector148.left 20480 4096 = true := by decide +kernel
theorem x148LLLRR_ok : x148.left.left.left.right.right.ok sub120Knots samples sector148.left 24576 8192 = true := by decide +kernel
theorem y148LLRRR_ok : y148.left.left.right.right.right.ok sub120Knots samples sector148.right 57344 8192 = true := by decide +kernel
theorem x132LLRLL_ok : x132.left.left.right.left.left.ok sub120Knots samples sector132.left 32768 8192 = true := by decide +kernel
theorem x116LLRRR_ok : x116.left.left.right.right.right.ok sub120Knots samples sector116.left 57344 8192 = true := by decide +kernel
theorem x100LLRLL_ok : x100.left.left.right.left.left.ok sub120Knots samples sector100.left 32768 8192 = true := by decide +kernel
theorem x100LRLLR_ok : x100.left.right.left.left.right.ok sub120Knots samples sector100.left 73728 8192 = true := by decide +kernel
theorem x132LRR_ok : x132.left.right.right.ok sub120Knots samples sector132.left 98304 32768 = true := by decide +kernel
theorem y116LLRR_ok : y116.left.left.right.right.ok sub120Knots samples sector116.right 49152 16384 = true := by decide +kernel
theorem sector52_ok : sector52.ok ends = true := by decide +kernel
theorem x68LRRL_ok : x68.left.right.right.left.ok sub120Knots samples sector68.left 98304 16384 = true := by decide +kernel
theorem x132R_ok : x132.right.ok sub120Knots samples sector132.left 131072 131072 = true := by decide +kernel
theorem x148LRR_ok : x148.left.right.right.ok sub120Knots samples sector148.left 98304 32768 = true := by decide +kernel
theorem y68LLR_ok : y68.left.left.right.ok sub120Knots samples sector68.right 32768 32768 = true := by decide +kernel
theorem tiles164AAAACA_ok : tiles164AAAACA.ok sector164 8192 8192 4096 x164.left.left.left.left.right.left y164.left.left.left.left.right.left = true := by decide +kernel
theorem tiles148AAAB_ok : tiles148AAAB.ok sector148 16384 0 16384 x148.left.left.left.right y148.left.left.left.left = true := by decide +kernel
theorem tiles148AAACA_ok : tiles148AAACA.ok sector148 16384 16384 8192 x148.left.left.left.right.left y148.left.left.left.right.left = true := by decide +kernel
theorem tiles132AAABBD_ok : tiles132AAABBD.ok sector132 20480 12288 4096 x132.left.left.left.right.left.right y132.left.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABDAA_ok : tiles100ABDAA.ok sector100 98304 32768 8192 x100.left.right.right.left.left y100.left.left.right.left.left = true := by decide +kernel
theorem tiles84ABADD_ok : tiles84ABADD.ok sector84 90112 24576 8192 x84.left.right.left.right.right y84.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABABD_ok : tiles100ABABD.ok sector100 73728 24576 8192 x100.left.right.left.left.right y100.left.left.left.right.right = true := by decide +kernel
theorem tiles116ABD_ok : tiles116ABD.ok sector116 98304 32768 32768 x116.left.right.right y116.left.left.right = true := by decide +kernel
theorem y164LL_head : rootCheck sector164.right 0 65536 y164.left.left = true := by decide +kernel
theorem y164LLLRL_head : rootCheck sector164.right 16384 8192 y164.left.left.left.right.left = true := by decide +kernel
theorem y148LLR_head : rootCheck sector148.right 32768 32768 y148.left.left.right = true := by decide +kernel
theorem y132L_head : rootCheck sector132.right 0 131072 y132.left = true := by decide +kernel
theorem x164_head : rootCheck sector164.left 0 262144 x164 = true := by decide +kernel
theorem x164LLLRL_head : rootCheck sector164.left 16384 8192 x164.left.left.left.right.left = true := by decide +kernel
theorem tiles100AABDA_ok : tiles100AABDA.ok sector100 49152 16384 8192 x100.left.left.right.right.left y100.left.left.left.right.left = true := by decide +kernel
theorem x148LL_head : rootCheck sector148.left 0 65536 x148.left.left = true := by decide +kernel
theorem tiles36B_ok : tiles36B.ok sector36 131072 0 131072 x36.right y36.left = true := by decide +kernel
theorem y100LLLLR_head : rootCheck sector100.right 8192 8192 y100.left.left.left.left.right = true := by decide +kernel
theorem x132LL_head : rootCheck sector132.left 0 65536 x132.left.left = true := by decide +kernel
theorem x132LLLL_head : rootCheck sector132.left 0 16384 x132.left.left.left.left = true := by decide +kernel
theorem y84LLL_head : rootCheck sector84.right 0 32768 y84.left.left.left = true := by decide +kernel
theorem x116L_head : rootCheck sector116.left 0 131072 x116.left = true := by decide +kernel
theorem x116LLRL_head : rootCheck sector116.left 32768 16384 x116.left.left.right.left = true := by decide +kernel
theorem tiles164AB_ok : tiles164AB.ok sector164 65536 0 65536 x164.left.right y164.left.left = true := by decide +kernel
theorem y52_head : rootCheck sector52.right 0 262144 y52 = true := by decide +kernel
theorem x100LRLR_head : rootCheck sector100.left 81920 16384 x100.left.right.left.right = true := by decide +kernel
theorem x100LLLRL_head : rootCheck sector100.left 16384 8192 x100.left.left.left.right.left = true := by decide +kernel
theorem x84LLLR_head : rootCheck sector84.left 16384 16384 x84.left.left.left.right = true := by decide +kernel
theorem x68L_head : rootCheck sector68.left 0 131072 x68.left = true := by decide +kernel
theorem x68LL_head : rootCheck sector68.left 0 65536 x68.left.left = true := by decide +kernel
theorem tiles100ABDAB_ok : tiles100ABDAB.ok sector100 98304 40960 8192 x100.left.right.right.left.left y100.left.left.right.left.right = true := by decide +kernel
theorem tiles148AAAAB_ok : tiles148AAAAB.ok sector148 8192 0 8192 x148.left.left.left.left.right y148.left.left.left.left.left = true := by decide +kernel
theorem tiles148AACC_ok : tiles148AACC.ok sector148 49152 49152 16384 x148.left.left.right.right y148.left.left.right.right = true := by decide +kernel
theorem tiles84AC_ok : tiles84AC.ok sector84 65536 65536 65536 x84.left.right y84.left.right = true := by decide +kernel
theorem tiles84ABADA_ok : tiles84ABADA.ok sector84 81920 16384 8192 x84.left.right.left.right.left y84.left.left.left.right.left = true := by decide +kernel
theorem tiles68ABB_ok : tiles68ABB.ok sector68 65536 32768 32768 x68.left.right.left y68.left.left.right = true := by decide +kernel
theorem tiles36AC_ok : tiles36AC.ok sector36 65536 65536 65536 x36.left.right y36.left.right = true := by decide +kernel
theorem tiles148AACBC_ok : tiles148AACBC.ok sector148 57344 32768 8192 x148.left.left.right.right.right y148.left.left.right.left.left = true := by decide +kernel
theorem tiles132AACA_ok : tiles132AACA.ok sector132 32768 32768 16384 x132.left.left.right.left y132.left.left.right.left = true := by decide +kernel
theorem tiles116ABBD_ok : tiles116ABBD.ok sector116 81920 49152 16384 x116.left.right.left.right y116.left.left.right.right = true := by decide +kernel
theorem tiles116AAABBD_ok : tiles116AAABBD.ok sector116 20480 12288 4096 x116.left.left.left.right.left.right y116.left.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABBB_ok : tiles100ABBB.ok sector100 65536 49152 16384 x100.left.right.left.left y100.left.left.right.right = true := by decide +kernel
theorem tiles100AAABDB_ok : tiles100AAABDB.ok sector100 24576 12288 4096 x100.left.left.left.right.right.left y100.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
