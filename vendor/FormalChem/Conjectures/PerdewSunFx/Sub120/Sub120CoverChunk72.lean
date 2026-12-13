import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x157LLRLLL_ok : x157.left.left.right.left.left.left.ok sub120Knots samples sector157.left 32768 4096 = true := by decide +kernel
theorem y157LLLRLR_ok : y157.left.left.left.right.left.right.ok sub120Knots samples sector157.right 20480 4096 = true := by decide +kernel
theorem x157LLRRRR_ok : x157.left.left.right.right.right.right.ok sub120Knots samples sector157.left 61440 4096 = true := by decide +kernel
theorem y157LLLRRR_ok : y157.left.left.left.right.right.right.ok sub120Knots samples sector157.right 28672 4096 = true := by decide +kernel
theorem y157LLLLRR_ok : y157.left.left.left.left.right.right.ok sub120Knots samples sector157.right 12288 4096 = true := by decide +kernel
theorem y141LLRLR_ok : y141.left.left.right.left.right.ok sub120Knots samples sector141.right 40960 8192 = true := by decide +kernel
theorem y93LLLRR_ok : y93.left.left.left.right.right.ok sub120Knots samples sector93.right 24576 8192 = true := by decide +kernel
theorem x125LLRRL_ok : x125.left.left.right.right.left.ok sub120Knots samples sector125.left 49152 8192 = true := by decide +kernel
theorem y93LLLRL_ok : y93.left.left.left.right.left.ok sub120Knots samples sector93.right 16384 8192 = true := by decide +kernel
theorem x109LRLRL_ok : x109.left.right.left.right.left.ok sub120Knots samples sector109.left 81920 8192 = true := by decide +kernel
theorem y45LLLL_ok : y45.left.left.left.left.ok sub120Knots samples sector45.right 0 16384 = true := by decide +kernel
theorem x125LRR_ok : x125.left.right.right.ok sub120Knots samples sector125.left 98304 32768 = true := by decide +kernel
theorem x45R_ok : x45.right.ok sub120Knots samples sector45.left 131072 131072 = true := by decide +kernel
theorem y125LLLLRR_ok : y125.left.left.left.left.right.right.ok sub120Knots samples sector125.right 12288 4096 = true := by decide +kernel
theorem sector157_ok : sector157.ok ends = true := by decide +kernel
theorem x93LRRLR_ok : x93.left.right.right.left.right.ok sub120Knots samples sector93.left 106496 8192 = true := by decide +kernel
theorem x61LRLL_ok : x61.left.right.left.left.ok sub120Knots samples sector61.left 65536 16384 = true := by decide +kernel
theorem x157LLLLLLR_ok : x157.left.left.left.left.left.left.right.ok sub120Knots samples sector157.left 2048 2048 = true := by decide +kernel
theorem y93LLLLL_ok : y93.left.left.left.left.left.ok sub120Knots samples sector93.right 0 8192 = true := by decide +kernel
theorem x29LRLR_ok : x29.left.right.left.right.ok sub120Knots samples sector29.left 81920 16384 = true := by decide +kernel
theorem x93LLLL_ok : x93.left.left.left.left.ok sub120Knots samples sector93.left 0 16384 = true := by decide +kernel
theorem tiles157AAACC_ok : tiles157AAACC.ok sector157 24576 24576 8192 x157.left.left.left.right.right y157.left.left.left.right.right = true := by decide +kernel
theorem tiles157AACABD_ok : tiles157AACABD.ok sector157 45056 36864 4096 x157.left.left.right.left.right.right y157.left.left.right.left.left.right = true := by decide +kernel
theorem tiles141ABBBA_ok : tiles141ABBBA.ok sector141 65536 49152 8192 x141.left.right.left.left.left y141.left.left.right.right.left = true := by decide +kernel
theorem tiles93AABA_ok : tiles93AABA.ok sector93 32768 0 16384 x93.left.left.right.left y93.left.left.left.left = true := by decide +kernel
theorem tiles29ABA_ok : tiles29ABA.ok sector29 65536 0 32768 x29.left.right.left y29.left.left.left = true := by decide +kernel
theorem tiles125AAAA_ok : tiles125AAAA.ok sector125 0 0 16384 x125.left.left.left.left y125.left.left.left.left = true := by decide +kernel
theorem y157LLRR_head : rootCheck sector157.right 49152 16384 y157.left.left.right.right = true := by decide +kernel
theorem y157LLL_head : rootCheck sector157.right 0 32768 y157.left.left.left = true := by decide +kernel
theorem y157LLLLLL_head : rootCheck sector157.right 0 4096 y157.left.left.left.left.left.left = true := by decide +kernel
theorem y141LLLLR_head : rootCheck sector141.right 8192 8192 y141.left.left.left.left.right = true := by decide +kernel
theorem y125LLRL_head : rootCheck sector125.right 32768 16384 y125.left.left.right.left = true := by decide +kernel
theorem x157LRL_head : rootCheck sector157.left 65536 32768 x157.left.right.left = true := by decide +kernel
theorem x157LLLR_head : rootCheck sector157.left 16384 16384 x157.left.left.left.right = true := by decide +kernel
theorem y109_head : rootCheck sector109.right 0 262144 y109 = true := by decide +kernel
theorem y109LLLR_head : rootCheck sector109.right 16384 16384 y109.left.left.left.right = true := by decide +kernel
theorem x141LLL_head : rootCheck sector141.left 0 32768 x141.left.left.left = true := by decide +kernel
theorem y93_head : rootCheck sector93.right 0 262144 y93 = true := by decide +kernel
theorem tiles77B_ok : tiles77B.ok sector77 131072 0 131072 x77.right y77.left = true := by decide +kernel
theorem x125LLL_head : rootCheck sector125.left 0 32768 x125.left.left.left = true := by decide +kernel
theorem tiles141AAAAA_ok : tiles141AAAAA.ok sector141 0 0 8192 x141.left.left.left.left.left y141.left.left.left.left.left = true := by decide +kernel
theorem x109LR_head : rootCheck sector109.left 65536 65536 x109.left.right = true := by decide +kernel
theorem x109LLRL_head : rootCheck sector109.left 32768 16384 x109.left.left.right.left = true := by decide +kernel
theorem x93_head : rootCheck sector93.left 0 262144 x93 = true := by decide +kernel
theorem x93LRLL_head : rootCheck sector93.left 65536 16384 x93.left.right.left.left = true := by decide +kernel
theorem y45_head : rootCheck sector45.right 0 262144 y45 = true := by decide +kernel
theorem x77LRR_head : rootCheck sector77.left 98304 32768 x77.left.right.right = true := by decide +kernel
theorem tiles157AACAA_ok : tiles157AACAA.ok sector157 32768 32768 8192 x157.left.left.right.left.left y157.left.left.right.left.left = true := by decide +kernel
theorem x45LR_head : rootCheck sector45.left 65536 65536 x45.left.right = true := by decide +kernel
theorem tiles93AABB_ok : tiles93AABB.ok sector93 32768 16384 16384 x93.left.left.right.left y93.left.left.left.right = true := by decide +kernel
theorem x29_head : rootCheck sector29.left 0 262144 x29 = true := by decide +kernel
theorem x13_head : rootCheck sector13.left 0 262144 x13 = true := by decide +kernel
theorem tiles93ABDD_ok : tiles93ABDD.ok sector93 114688 49152 16384 x93.left.right.right.right y93.left.left.right.right = true := by decide +kernel
theorem tiles77ABCC_ok : tiles77ABCC.ok sector77 114688 0 16384 x77.left.right.right.right y77.left.left.left.left = true := by decide +kernel
theorem tiles61ABB_ok : tiles61ABB.ok sector61 65536 32768 32768 x61.left.right.left y61.left.left.right = true := by decide +kernel
theorem tiles157ABC_ok : tiles157ABC.ok sector157 98304 0 32768 x157.left.right.right y157.left.left.left = true := by decide +kernel
theorem tiles157AACBA_ok : tiles157AACBA.ok sector157 49152 32768 8192 x157.left.left.right.right.left y157.left.left.right.left.left = true := by decide +kernel
theorem tiles141AACBB_ok : tiles141AACBB.ok sector141 49152 40960 8192 x141.left.left.right.right.left y141.left.left.right.left.right = true := by decide +kernel
theorem tiles125ABBB_ok : tiles125ABBB.ok sector125 65536 49152 16384 x125.left.right.left.left y125.left.left.right.right = true := by decide +kernel
theorem tiles109AC_ok : tiles109AC.ok sector109 65536 65536 65536 x109.left.right y109.left.right = true := by decide +kernel
theorem tiles109AABC_ok : tiles109AABC.ok sector109 49152 0 16384 x109.left.left.right.right y109.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
