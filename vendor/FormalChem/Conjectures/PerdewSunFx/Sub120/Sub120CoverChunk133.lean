import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y157LLLRRL_ok : y157.left.left.left.right.right.left.ok sub120Knots samples sector157.right 24576 4096 = true := by decide +kernel
theorem y141LLLLRLRL_ok : y141.left.left.left.left.right.left.right.left.ok sub120Knots samples sector141.right 10240 1024 = true := by decide +kernel
theorem y157LLLRLLL_ok : y157.left.left.left.right.left.left.left.ok sub120Knots samples sector157.right 16384 2048 = true := by decide +kernel
theorem x125LLRLR_ok : x125.left.left.right.left.right.ok sub120Knots samples sector125.left 40960 8192 = true := by decide +kernel
theorem x141LLLLRRRR_ok : x141.left.left.left.left.right.right.right.right.ok sub120Knots samples sector141.left 15360 1024 = true := by decide +kernel
theorem x157LLLLRL_ok : x157.left.left.left.left.right.left.ok sub120Knots samples sector157.left 8192 4096 = true := by decide +kernel
theorem x141LLRLR_ok : x141.left.left.right.left.right.ok sub120Knots samples sector141.left 40960 8192 = true := by decide +kernel
theorem x109LRLRRL_ok : x109.left.right.left.right.right.left.ok sub120Knots samples sector109.left 90112 4096 = true := by decide +kernel
theorem x141LLLRLR_ok : x141.left.left.left.right.left.right.ok sub120Knots samples sector141.left 20480 4096 = true := by decide +kernel
theorem x109LRLLL_ok : x109.left.right.left.left.left.ok sub120Knots samples sector109.left 65536 8192 = true := by decide +kernel
theorem x93LRLLR_ok : x93.left.right.left.left.right.ok sub120Knots samples sector93.left 73728 8192 = true := by decide +kernel
theorem x61R_ok : x61.right.ok sub120Knots samples sector61.left 131072 131072 = true := by decide +kernel
theorem y157LLLRLLR_ok : y157.left.left.left.right.left.left.right.ok sub120Knots samples sector157.right 18432 2048 = true := by decide +kernel
theorem x77LRLL_ok : x77.left.right.left.left.ok sub120Knots samples sector77.left 65536 16384 = true := by decide +kernel
theorem sector61_ok : sector61.ok ends = true := by decide +kernel
theorem y157LLRLLL_ok : y157.left.left.right.left.left.left.ok sub120Knots samples sector157.right 32768 4096 = true := by decide +kernel
theorem x157LRLR_ok : x157.left.right.left.right.ok sub120Knots samples sector157.left 81920 16384 = true := by decide +kernel
theorem y157LLLLLLR_ok : y157.left.left.left.left.left.left.right.ok sub120Knots samples sector157.right 2048 2048 = true := by decide +kernel
theorem y109LLRR_ok : y109.left.left.right.right.ok sub120Knots samples sector109.right 49152 16384 = true := by decide +kernel
theorem y109LR_ok : y109.left.right.ok sub120Knots samples sector109.right 65536 65536 = true := by decide +kernel
theorem x13R_ok : x13.right.ok sub120Knots samples sector13.left 131072 131072 = true := by decide +kernel
theorem tiles109AAABD_ok : tiles109AAABD.ok sector109 24576 8192 8192 x109.left.left.left.right.right y109.left.left.left.left.right = true := by decide +kernel
theorem tiles109ABBCDC_ok : tiles109ABBCDC.ok sector109 94208 40960 4096 x109.left.right.left.right.right.right y109.left.left.right.left.right.left = true := by decide +kernel
theorem tiles109AABB_ok : tiles109AABB.ok sector109 32768 16384 16384 x109.left.left.right.left y109.left.left.left.right = true := by decide +kernel
theorem tiles125AAAC_ok : tiles125AAAC.ok sector125 16384 16384 16384 x125.left.left.left.right y125.left.left.left.right = true := by decide +kernel
theorem tiles109ABBCA_ok : tiles109ABBCA.ok sector109 81920 32768 8192 x109.left.right.left.right.left y109.left.left.right.left.left = true := by decide +kernel
theorem tiles109AABDD_ok : tiles109AABDD.ok sector109 57344 24576 8192 x109.left.left.right.right.right y109.left.left.left.right.right = true := by decide +kernel
theorem y141R_ok : y141.right.ok sub120Knots samples sector141.right 131072 131072 = true := by decide +kernel
theorem y157LLLR_head : rootCheck sector157.right 16384 16384 y157.left.left.left.right = true := by decide +kernel
theorem y141_head : rootCheck sector141.right 0 262144 y141 = true := by decide +kernel
theorem y141LLLLRL_head : rootCheck sector141.right 8192 4096 y141.left.left.left.left.right.left = true := by decide +kernel
theorem y125LLRLL_head : rootCheck sector125.right 32768 8192 y125.left.left.right.left.left = true := by decide +kernel
theorem x157LL_head : rootCheck sector157.left 0 65536 x157.left.left = true := by decide +kernel
theorem x157LLLRR_head : rootCheck sector157.left 24576 8192 x157.left.left.left.right.right = true := by decide +kernel
theorem y109L_head : rootCheck sector109.right 0 131072 y109.left = true := by decide +kernel
theorem y109LLLL_head : rootCheck sector109.right 0 16384 y109.left.left.left.left = true := by decide +kernel
theorem x141LLLLR_head : rootCheck sector141.left 8192 8192 x141.left.left.left.left.right = true := by decide +kernel
theorem y93LLLR_head : rootCheck sector93.right 16384 16384 y93.left.left.left.right = true := by decide +kernel
theorem x125_head : rootCheck sector125.left 0 262144 x125 = true := by decide +kernel
theorem x125LRLL_head : rootCheck sector125.left 65536 16384 x125.left.right.left.left = true := by decide +kernel
theorem y77_head : rootCheck sector77.right 0 262144 y77 = true := by decide +kernel
theorem x109LRRL_head : rootCheck sector109.left 98304 16384 x109.left.right.right.left = true := by decide +kernel
theorem x109LLLR_head : rootCheck sector109.left 16384 16384 x109.left.left.left.right = true := by decide +kernel
theorem x93LR_head : rootCheck sector93.left 65536 65536 x93.left.right = true := by decide +kernel
theorem x93LLR_head : rootCheck sector93.left 32768 32768 x93.left.left.right = true := by decide +kernel
theorem y45LL_head : rootCheck sector45.right 0 65536 y45.left.left = true := by decide +kernel
theorem x77LL_head : rootCheck sector77.left 0 65536 x77.left.left = true := by decide +kernel
theorem tiles157ABBBA_ok : tiles157ABBBA.ok sector157 65536 49152 8192 x157.left.right.left.left.left y157.left.left.right.right.left = true := by decide +kernel
theorem x45_head : rootCheck sector45.left 0 262144 x45 = true := by decide +kernel
theorem x45LRR_head : rootCheck sector45.left 98304 32768 x45.left.right.right = true := by decide +kernel
theorem tiles29AA_ok : tiles29AA.ok sector29 0 0 65536 x29.left.left y29.left.left = true := by decide +kernel
theorem tiles157AAAACBBB_ok : tiles157AAAACBBB.ok sector157 12288 11264 1024 x157.left.left.left.left.right.right.left.left y157.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles93ABAA_ok : tiles93ABAA.ok sector93 65536 0 16384 x93.left.right.left.left y93.left.left.left.left = true := by decide +kernel
theorem tiles77ABB_ok : tiles77ABB.ok sector77 65536 32768 32768 x77.left.right.left y77.left.left.right = true := by decide +kernel
theorem tiles45ABB_ok : tiles45ABB.ok sector45 65536 32768 32768 x45.left.right.left y45.left.left.right = true := by decide +kernel
theorem tiles157ABBA_ok : tiles157ABBA.ok sector157 65536 32768 16384 x157.left.right.left.left y157.left.left.right.left = true := by decide +kernel
theorem tiles141ABD_ok : tiles141ABD.ok sector141 98304 32768 32768 x141.left.right.right y141.left.left.right = true := by decide +kernel
theorem tiles141AABA_ok : tiles141AABA.ok sector141 32768 0 16384 x141.left.left.right.left y141.left.left.left.left = true := by decide +kernel
theorem tiles125AABBB_ok : tiles125AABBB.ok sector125 32768 24576 8192 x125.left.left.right.left.left y125.left.left.left.right.right = true := by decide +kernel
theorem tiles109ABBCDD_ok : tiles109ABBCDD.ok sector109 94208 45056 4096 x109.left.right.left.right.right.right y109.left.left.right.left.right.right = true := by decide +kernel
theorem y77R_ok : y77.right.ok sub120Knots samples sector77.right 131072 131072 = true := by decide +kernel
theorem y109R_ok : y109.right.ok sub120Knots samples sector109.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
