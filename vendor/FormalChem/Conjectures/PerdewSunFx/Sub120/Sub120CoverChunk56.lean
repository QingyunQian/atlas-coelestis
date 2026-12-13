import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y157LLLLRLRL_ok : y157.left.left.left.left.right.left.right.left.ok sub120Knots samples sector157.right 10240 1024 = true := by decide +kernel
theorem y141LLLLRLL_ok : y141.left.left.left.left.right.left.left.ok sub120Knots samples sector141.right 8192 2048 = true := by decide +kernel
theorem x157LLLRLL_ok : x157.left.left.left.right.left.left.ok sub120Knots samples sector157.left 16384 4096 = true := by decide +kernel
theorem y157LR_ok : y157.left.right.ok sub120Knots samples sector157.right 65536 65536 = true := by decide +kernel
theorem y93LLLLRL_ok : y93.left.left.left.left.right.left.ok sub120Knots samples sector93.right 8192 4096 = true := by decide +kernel
theorem y141LLLLL_ok : y141.left.left.left.left.left.ok sub120Knots samples sector141.right 0 8192 = true := by decide +kernel
theorem x141LLRRR_ok : x141.left.left.right.right.right.ok sub120Knots samples sector141.left 57344 8192 = true := by decide +kernel
theorem y141LR_ok : y141.left.right.ok sub120Knots samples sector141.right 65536 65536 = true := by decide +kernel
theorem x125LLLRR_ok : x125.left.left.left.right.right.ok sub120Knots samples sector125.left 24576 8192 = true := by decide +kernel
theorem x125LLLRLR_ok : x125.left.left.left.right.left.right.ok sub120Knots samples sector125.left 20480 4096 = true := by decide +kernel
theorem y61LLLR_ok : y61.left.left.left.right.ok sub120Knots samples sector61.right 16384 16384 = true := by decide +kernel
theorem x93LRRLL_ok : x93.left.right.right.left.left.ok sub120Knots samples sector93.left 98304 8192 = true := by decide +kernel
theorem x77R_ok : x77.right.ok sub120Knots samples sector77.left 131072 131072 = true := by decide +kernel
theorem x61LLRL_ok : x61.left.left.right.left.ok sub120Knots samples sector61.left 32768 16384 = true := by decide +kernel
theorem x45LL_ok : x45.left.left.ok sub120Knots samples sector45.left 0 65536 = true := by decide +kernel
theorem x157LLRRLR_ok : x157.left.left.right.right.left.right.ok sub120Knots samples sector157.left 53248 4096 = true := by decide +kernel
theorem x77LLL_ok : x77.left.left.left.ok sub120Knots samples sector77.left 0 32768 = true := by decide +kernel
theorem x77LLRLR_ok : x77.left.left.right.left.right.ok sub120Knots samples sector77.left 40960 8192 = true := by decide +kernel
theorem x93LRRR_ok : x93.left.right.right.right.ok sub120Knots samples sector93.left 114688 16384 = true := by decide +kernel
theorem y157R_ok : y157.right.ok sub120Knots samples sector157.right 131072 131072 = true := by decide +kernel
theorem y61LLR_ok : y61.left.left.right.ok sub120Knots samples sector61.right 32768 32768 = true := by decide +kernel
theorem tiles157AAB_ok : tiles157AAB.ok sector157 32768 0 32768 x157.left.left.right y157.left.left.left = true := by decide +kernel
theorem x61LLL_ok : x61.left.left.left.ok sub120Knots samples sector61.left 0 32768 = true := by decide +kernel
theorem tiles141ABBBC_ok : tiles141ABBBC.ok sector141 73728 49152 8192 x141.left.right.left.left.right y141.left.left.right.right.left = true := by decide +kernel
theorem tiles125ABBAD_ok : tiles125ABBAD.ok sector125 73728 40960 8192 x125.left.right.left.left.right y125.left.left.right.left.right = true := by decide +kernel
theorem tiles141ABBD_ok : tiles141ABBD.ok sector141 81920 49152 16384 x141.left.right.left.right y141.left.left.right.right = true := by decide +kernel
theorem tiles125AAABBD_ok : tiles125AAABBD.ok sector125 20480 12288 4096 x125.left.left.left.right.left.right y125.left.left.left.left.right.right = true := by decide +kernel
theorem y157LLR_head : rootCheck sector157.right 32768 32768 y157.left.left.right = true := by decide +kernel
theorem y157LLRLL_head : rootCheck sector157.right 32768 8192 y157.left.left.right.left.left = true := by decide +kernel
theorem y157LLLLL_head : rootCheck sector157.right 0 8192 y157.left.left.left.left.left = true := by decide +kernel
theorem y141LLLL_head : rootCheck sector141.right 0 16384 y141.left.left.left.left = true := by decide +kernel
theorem y125LLR_head : rootCheck sector125.right 32768 32768 y125.left.left.right = true := by decide +kernel
theorem x157LR_head : rootCheck sector157.left 65536 65536 x157.left.right = true := by decide +kernel
theorem x157LLL_head : rootCheck sector157.left 0 32768 x157.left.left.left = true := by decide +kernel
theorem tiles157AACCBD_ok : tiles157AACCBD.ok sector157 61440 53248 4096 x157.left.left.right.right.right.right y157.left.left.right.right.left.right = true := by decide +kernel
theorem x141LR_head : rootCheck sector141.left 65536 65536 x141.left.right = true := by decide +kernel
theorem x141LLRL_head : rootCheck sector141.left 32768 16384 x141.left.left.right.left = true := by decide +kernel
theorem tiles125AAABBC_ok : tiles125AAABBC.ok sector125 20480 8192 4096 x125.left.left.left.right.left.right y125.left.left.left.left.right.left = true := by decide +kernel
theorem x125LRLRL_head : rootCheck sector125.left 81920 8192 x125.left.right.left.right.left = true := by decide +kernel
theorem x125LLRL_head : rootCheck sector125.left 32768 16384 x125.left.left.right.left = true := by decide +kernel
theorem tiles141ABBA_ok : tiles141ABBA.ok sector141 65536 32768 16384 x141.left.right.left.left y141.left.left.right.left = true := by decide +kernel
theorem x109L_head : rootCheck sector109.left 0 131072 x109.left = true := by decide +kernel
theorem x109LLRR_head : rootCheck sector109.left 49152 16384 x109.left.left.right.right = true := by decide +kernel
theorem y45LLR_ok : y45.left.left.right.ok sub120Knots samples sector45.right 32768 32768 = true := by decide +kernel
theorem x93LRLR_head : rootCheck sector93.left 81920 16384 x93.left.right.left.right = true := by decide +kernel
theorem tiles109B_ok : tiles109B.ok sector109 131072 0 131072 x109.right y109.left = true := by decide +kernel
theorem tiles157ABBBD_ok : tiles157ABBBD.ok sector157 73728 57344 8192 x157.left.right.left.left.right y157.left.left.right.right.right = true := by decide +kernel
theorem x61LRR_head : rootCheck sector61.left 98304 32768 x61.left.right.right = true := by decide +kernel
theorem tiles141B_ok : tiles141B.ok sector141 131072 0 131072 x141.right y141.left = true := by decide +kernel
theorem tiles125ABBAB_ok : tiles125ABBAB.ok sector125 65536 40960 8192 x125.left.right.left.left.left y125.left.left.right.left.right = true := by decide +kernel
theorem x29LRL_head : rootCheck sector29.left 65536 32768 x29.left.right.left = true := by decide +kernel
theorem tiles141C_ok : tiles141C.ok sector141 131072 131072 131072 x141.right y141.right = true := by decide +kernel
theorem tiles93AC_ok : tiles93AC.ok sector93 65536 65536 65536 x93.left.right y93.left.right = true := by decide +kernel
theorem tiles77AC_ok : tiles77AC.ok sector77 65536 65536 65536 x77.left.right y77.left.right = true := by decide +kernel
theorem tiles61ABD_ok : tiles61ABD.ok sector61 98304 32768 32768 x61.left.right.right y61.left.left.right = true := by decide +kernel
theorem tiles157ABD_ok : tiles157ABD.ok sector157 98304 32768 32768 x157.left.right.right y157.left.left.right = true := by decide +kernel
theorem tiles157AACBC_ok : tiles157AACBC.ok sector157 57344 32768 8192 x157.left.left.right.right.right y157.left.left.right.left.left = true := by decide +kernel
theorem tiles141AACC_ok : tiles141AACC.ok sector141 49152 49152 16384 x141.left.left.right.right y141.left.left.right.right = true := by decide +kernel
theorem tiles125ABC_ok : tiles125ABC.ok sector125 98304 0 32768 x125.left.right.right y125.left.left.left = true := by decide +kernel
theorem tiles109C_ok : tiles109C.ok sector109 131072 131072 131072 x109.right y109.right = true := by decide +kernel
theorem tiles109AABDC_ok : tiles109AABDC.ok sector109 57344 16384 8192 x109.left.left.right.right.right y109.left.left.left.right.left = true := by decide +kernel
theorem y45LR_ok : y45.left.right.ok sub120Knots samples sector45.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
