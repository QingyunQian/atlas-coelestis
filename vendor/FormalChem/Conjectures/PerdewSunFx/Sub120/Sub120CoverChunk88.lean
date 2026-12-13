import Conjectures.PerdewSunFx.Sub120.Sub120CoverData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x148LRLLL_ok : x148.left.right.left.left.left.ok sub120Knots samples sector148.left 65536 8192 = true := by decide +kernel
theorem y164LLLLLLLL_ok : y164.left.left.left.left.left.left.left.left.ok sub120Knots samples sector164.right 0 1024 = true := by decide +kernel
theorem x132LLLRLLL_ok : x132.left.left.left.right.left.left.left.ok sub120Knots samples sector132.left 16384 2048 = true := by decide +kernel
theorem x148LLLLL_ok : x148.left.left.left.left.left.ok sub120Knots samples sector148.left 0 8192 = true := by decide +kernel
theorem y148LLRLL_ok : y148.left.left.right.left.left.ok sub120Knots samples sector148.right 32768 8192 = true := by decide +kernel
theorem x116LLLRLRL_ok : x116.left.left.left.right.left.right.left.ok sub120Knots samples sector116.left 20480 2048 = true := by decide +kernel
theorem y116LLRLL_ok : y116.left.left.right.left.left.ok sub120Knots samples sector116.right 32768 8192 = true := by decide +kernel
theorem x116LLLRR_ok : x116.left.left.left.right.right.ok sub120Knots samples sector116.left 24576 8192 = true := by decide +kernel
theorem x148LLLRLL_ok : x148.left.left.left.right.left.left.ok sub120Knots samples sector148.left 16384 4096 = true := by decide +kernel
theorem y148LLLLRLRR_ok : y148.left.left.left.left.right.left.right.right.ok sub120Knots samples sector148.right 11264 1024 = true := by decide +kernel
theorem y132LLRLLR_ok : y132.left.left.right.left.left.right.ok sub120Knots samples sector132.right 36864 4096 = true := by decide +kernel
theorem y36_ok : y36.ok sub120Knots samples sector36.right 0 262144 = true := by decide +kernel
theorem x84LRRLL_ok : x84.left.right.right.left.left.ok sub120Knots samples sector84.left 98304 8192 = true := by decide +kernel
theorem x100LLLRRR_ok : x100.left.left.left.right.right.right.ok sub120Knots samples sector100.left 28672 4096 = true := by decide +kernel
theorem sector100_ok : sector100.ok ends = true := by decide +kernel
theorem y84LLLRL_ok : y84.left.left.left.right.left.ok sub120Knots samples sector84.right 16384 8192 = true := by decide +kernel
theorem x52LRLL_ok : x52.left.right.left.left.ok sub120Knots samples sector52.left 65536 16384 = true := by decide +kernel
theorem x52LRRR_ok : x52.left.right.right.right.ok sub120Knots samples sector52.left 114688 16384 = true := by decide +kernel
theorem x164LRR_ok : x164.left.right.right.ok sub120Knots samples sector164.left 98304 32768 = true := by decide +kernel
theorem x100LLLL_ok : x100.left.left.left.left.ok sub120Knots samples sector100.left 0 16384 = true := by decide +kernel
theorem tiles148AAAACBB_ok : tiles148AAAACBB.ok sector148 12288 10240 2048 x148.left.left.left.left.right.right.left y148.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles148AAB_ok : tiles148AAB.ok sector148 32768 0 32768 x148.left.left.right y148.left.left.left = true := by decide +kernel
theorem tiles100AAABB_ok : tiles100AAABB.ok sector100 16384 8192 8192 x100.left.left.left.right.left y100.left.left.left.left.right = true := by decide +kernel
theorem x4_ok : x4.ok sub120Knots samples sector4.left 0 262144 = true := by decide +kernel
theorem tiles116ABBCD_ok : tiles116ABBCD.ok sector116 90112 40960 8192 x116.left.right.left.right.right y116.left.left.right.left.right = true := by decide +kernel
theorem tiles148AAAAA_ok : tiles148AAAAA.ok sector148 0 0 8192 x148.left.left.left.left.left y148.left.left.left.left.left = true := by decide +kernel
theorem tiles68B_ok : tiles68B.ok sector68 131072 0 131072 x68.right y68.left = true := by decide +kernel
theorem tiles100ABBCA_ok : tiles100ABBCA.ok sector100 81920 32768 8192 x100.left.right.left.right.left y100.left.left.right.left.left = true := by decide +kernel
theorem y148_head : rootCheck sector148.right 0 262144 y148 = true := by decide +kernel
theorem y148LLLLRL_head : rootCheck sector148.right 8192 4096 y148.left.left.left.left.right.left = true := by decide +kernel
theorem y132LLLL_head : rootCheck sector132.right 0 16384 y132.left.left.left.left = true := by decide +kernel
theorem x164LLRL_head : rootCheck sector164.left 32768 16384 x164.left.left.right.left = true := by decide +kernel
theorem tiles20A_ok : tiles20A.ok sector20 0 0 131072 x20.left y20.left = true := by decide +kernel
theorem y116LLLR_head : rootCheck sector116.right 16384 16384 y116.left.left.left.right = true := by decide +kernel
theorem x148LLR_head : rootCheck sector148.left 32768 32768 x148.left.left.right = true := by decide +kernel
theorem tiles164AACAA_ok : tiles164AACAA.ok sector164 32768 32768 8192 x164.left.left.right.left.left y164.left.left.right.left.left = true := by decide +kernel
theorem y100LLLLRL_head : rootCheck sector100.right 8192 4096 y100.left.left.left.left.right.left = true := by decide +kernel
theorem x132LLR_head : rootCheck sector132.left 32768 32768 x132.left.left.right = true := by decide +kernel
theorem x132LLLLRR_head : rootCheck sector132.left 12288 4096 x132.left.left.left.left.right.right = true := by decide +kernel
theorem tiles20B_ok : tiles20B.ok sector20 131072 0 131072 x20.right y20.left = true := by decide +kernel
theorem x116LRLR_head : rootCheck sector116.left 81920 16384 x116.left.right.left.right = true := by decide +kernel
theorem x116LLLRL_head : rootCheck sector116.left 16384 8192 x116.left.left.left.right.left = true := by decide +kernel
theorem tiles132AABBB_ok : tiles132AABBB.ok sector132 32768 24576 8192 x132.left.left.right.left.left y132.left.left.left.right.right = true := by decide +kernel
theorem y52LLL_head : rootCheck sector52.right 0 32768 y52.left.left.left = true := by decide +kernel
theorem x100LLR_head : rootCheck sector100.left 32768 32768 x100.left.left.right = true := by decide +kernel
theorem tiles132AAABBB_ok : tiles132AAABBB.ok sector132 16384 12288 4096 x132.left.left.left.right.left.left y132.left.left.left.left.right.right = true := by decide +kernel
theorem tiles84AABC_ok : tiles84AABC.ok sector84 49152 0 16384 x84.left.left.right.right y84.left.left.left.left = true := by decide +kernel
theorem tiles164AACCB_ok : tiles164AACCB.ok sector164 57344 49152 8192 x164.left.left.right.right.right y164.left.left.right.right.left = true := by decide +kernel
theorem tiles116AAAA_ok : tiles116AAAA.ok sector116 0 0 16384 x116.left.left.left.left y116.left.left.left.left = true := by decide +kernel
theorem tiles148B_ok : tiles148B.ok sector148 131072 0 131072 x148.right y148.left = true := by decide +kernel
theorem tiles132ABD_ok : tiles132ABD.ok sector132 98304 32768 32768 x132.left.right.right y132.left.left.right = true := by decide +kernel
theorem x20_head : rootCheck sector20.left 0 262144 x20 = true := by decide +kernel
theorem tiles116AABDA_ok : tiles116AABDA.ok sector116 49152 16384 8192 x116.left.left.right.right.left y116.left.left.left.right.left = true := by decide +kernel
theorem tiles68ABD_ok : tiles68ABD.ok sector68 98304 32768 32768 x68.left.right.right y68.left.left.right = true := by decide +kernel
theorem tiles52ABD_ok : tiles52ABD.ok sector52 98304 32768 32768 x52.left.right.right y52.left.left.right = true := by decide +kernel
theorem tiles148ABBBB_ok : tiles148ABBBB.ok sector148 65536 57344 8192 x148.left.right.left.left.left y148.left.left.right.right.right = true := by decide +kernel
theorem tiles132ABA_ok : tiles132ABA.ok sector132 65536 0 32768 x132.left.right.left y132.left.left.left = true := by decide +kernel
theorem tiles116C_ok : tiles116C.ok sector116 131072 131072 131072 x116.right y116.right = true := by decide +kernel
theorem tiles116AABBB_ok : tiles116AABBB.ok sector116 32768 24576 8192 x116.left.left.right.left.left y116.left.left.left.right.right = true := by decide +kernel
theorem tiles100ABBD_ok : tiles100ABBD.ok sector100 81920 49152 16384 x100.left.right.left.right y100.left.left.right.right = true := by decide +kernel
theorem tiles100AABDB_ok : tiles100AABDB.ok sector100 49152 24576 8192 x100.left.left.right.right.left y100.left.left.left.right.right = true := by decide +kernel
theorem y116R_ok : y116.right.ok sub120Knots samples sector116.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
