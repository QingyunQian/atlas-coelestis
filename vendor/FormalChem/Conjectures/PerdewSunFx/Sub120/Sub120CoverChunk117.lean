import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y157LLRLRL_ok : y157.left.left.right.left.right.left.ok sub120Knots samples sector157.right 40960 4096 = true := by decide +kernel
theorem y141LLLRL_ok : y141.left.left.left.right.left.ok sub120Knots samples sector141.right 16384 8192 = true := by decide +kernel
theorem x157LLLLLLL_ok : x157.left.left.left.left.left.left.left.ok sub120Knots samples sector157.left 0 2048 = true := by decide +kernel
theorem x125LLLRLLR_ok : x125.left.left.left.right.left.left.right.ok sub120Knots samples sector125.left 18432 2048 = true := by decide +kernel
theorem y157LLLLRLRR_ok : y157.left.left.left.left.right.left.right.right.ok sub120Knots samples sector157.right 11264 1024 = true := by decide +kernel
theorem y141LLLRR_ok : y141.left.left.left.right.right.ok sub120Knots samples sector141.right 24576 8192 = true := by decide +kernel
theorem y109LLLRR_ok : y109.left.left.left.right.right.ok sub120Knots samples sector109.right 24576 8192 = true := by decide +kernel
theorem y125LLRLLL_ok : y125.left.left.right.left.left.left.ok sub120Knots samples sector125.right 32768 4096 = true := by decide +kernel
theorem y157LLLLRLL_ok : y157.left.left.left.left.right.left.left.ok sub120Knots samples sector157.right 8192 2048 = true := by decide +kernel
theorem x109LLRLL_ok : x109.left.left.right.left.left.ok sub120Knots samples sector109.left 32768 8192 = true := by decide +kernel
theorem y125LLLLL_ok : y125.left.left.left.left.left.ok sub120Knots samples sector125.right 0 8192 = true := by decide +kernel
theorem x93LRLLL_ok : x93.left.right.left.left.left.ok sub120Knots samples sector93.left 65536 8192 = true := by decide +kernel
theorem y141LLLLRLRR_ok : y141.left.left.left.left.right.left.right.right.ok sub120Knots samples sector141.right 11264 1024 = true := by decide +kernel
theorem x77LLRR_ok : x77.left.left.right.right.ok sub120Knots samples sector77.left 49152 16384 = true := by decide +kernel
theorem sector45_ok : sector45.ok ends = true := by decide +kernel
theorem y157LLLLLR_ok : y157.left.left.left.left.left.right.ok sub120Knots samples sector157.right 4096 4096 = true := by decide +kernel
theorem x29R_ok : x29.right.ok sub120Knots samples sector29.left 131072 131072 = true := by decide +kernel
theorem y45LLLR_ok : y45.left.left.left.right.ok sub120Knots samples sector45.right 16384 16384 = true := by decide +kernel
theorem x29LRR_ok : x29.left.right.right.ok sub120Knots samples sector29.left 98304 32768 = true := by decide +kernel
theorem x157LLLLLR_ok : x157.left.left.left.left.left.right.ok sub120Knots samples sector157.left 4096 4096 = true := by decide +kernel
theorem x13L_ok : x13.left.ok sub120Knots samples sector13.left 0 131072 = true := by decide +kernel
theorem tiles141AABBD_ok : tiles141AABBD.ok sector141 40960 24576 8192 x141.left.left.right.left.right y141.left.left.left.right.right = true := by decide +kernel
theorem tiles61AA_ok : tiles61AA.ok sector61 0 0 65536 x61.left.left y61.left.left = true := by decide +kernel
theorem tiles45ABA_ok : tiles45ABA.ok sector45 65536 0 32768 x45.left.right.left y45.left.left.left = true := by decide +kernel
theorem tiles157AAAACC_ok : tiles157AAAACC.ok sector157 12288 12288 4096 x157.left.left.left.left.right.right y157.left.left.left.left.right.right = true := by decide +kernel
theorem tiles157AC_ok : tiles157AC.ok sector157 65536 65536 65536 x157.left.right y157.left.right = true := by decide +kernel
theorem tiles109ABA_ok : tiles109ABA.ok sector109 65536 0 32768 x109.left.right.left y109.left.left.left = true := by decide +kernel
theorem tiles125AABBD_ok : tiles125AABBD.ok sector125 40960 24576 8192 x125.left.left.right.left.right y125.left.left.left.right.right = true := by decide +kernel
theorem y157LLLL_head : rootCheck sector157.right 0 16384 y157.left.left.left.left = true := by decide +kernel
theorem y141LLRR_head : rootCheck sector141.right 49152 16384 y141.left.left.right.right = true := by decide +kernel
theorem tiles157AACCBA_ok : tiles157AACCBA.ok sector157 57344 49152 4096 x157.left.left.right.right.right.left y157.left.left.right.right.left.left = true := by decide +kernel
theorem y125LLLLR_head : rootCheck sector125.right 8192 8192 y125.left.left.left.left.right = true := by decide +kernel
theorem x157LLRRL_head : rootCheck sector157.left 49152 8192 x157.left.left.right.right.left = true := by decide +kernel
theorem x157LLLLRR_head : rootCheck sector157.left 12288 4096 x157.left.left.left.left.right.right = true := by decide +kernel
theorem y109LLL_head : rootCheck sector109.right 0 32768 y109.left.left.left = true := by decide +kernel
theorem x141LL_head : rootCheck sector141.left 0 65536 x141.left.left = true := by decide +kernel
theorem x141LLLL_head : rootCheck sector141.left 0 16384 x141.left.left.left.left = true := by decide +kernel
theorem y93LLL_head : rootCheck sector93.right 0 32768 y93.left.left.left = true := by decide +kernel
theorem tiles141AAAACBC_ok : tiles141AAAACBC.ok sector141 14336 8192 2048 x141.left.left.left.left.right.right.right y141.left.left.left.left.right.left.left = true := by decide +kernel
theorem x125LLLRLL_head : rootCheck sector125.left 16384 4096 x125.left.left.left.right.left.left = true := by decide +kernel
theorem y61L_head : rootCheck sector61.right 0 131072 y61.left = true := by decide +kernel
theorem y61LLL_head : rootCheck sector61.right 0 32768 y61.left.left.left = true := by decide +kernel
theorem x109LL_head : rootCheck sector109.left 0 65536 x109.left.left = true := by decide +kernel
theorem tiles141AC_ok : tiles141AC.ok sector141 65536 65536 65536 x141.left.right y141.left.right = true := by decide +kernel
theorem x93LLLRR_head : rootCheck sector93.left 24576 8192 x93.left.left.left.right.right = true := by decide +kernel
theorem x77_head : rootCheck sector77.left 0 262144 x77 = true := by decide +kernel
theorem x77LR_head : rootCheck sector77.left 65536 65536 x77.left.right = true := by decide +kernel
theorem tiles157AACABB_ok : tiles157AACABB.ok sector157 40960 36864 4096 x157.left.left.right.left.right.left y157.left.left.right.left.left.right = true := by decide +kernel
theorem tiles109AABDB_ok : tiles109AABDB.ok sector109 49152 24576 8192 x109.left.left.right.right.left y109.left.left.left.right.right = true := by decide +kernel
theorem tiles157AAACAC_ok : tiles157AAACAC.ok sector157 20480 20480 4096 x157.left.left.left.right.left.right y157.left.left.left.right.left.right = true := by decide +kernel
theorem x29LR_head : rootCheck sector29.left 65536 65536 x29.left.right = true := by decide +kernel
theorem tiles157AAAACBBC_ok : tiles157AAAACBBC.ok sector157 13312 10240 1024 x157.left.left.left.left.right.right.left.right y157.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles93ABAC_ok : tiles93ABAC.ok sector93 81920 0 16384 x93.left.right.left.right y93.left.left.left.left = true := by decide +kernel
theorem tiles77ABCA_ok : tiles77ABCA.ok sector77 98304 0 16384 x77.left.right.right.left y77.left.left.left.left = true := by decide +kernel
theorem tiles45ABD_ok : tiles45ABD.ok sector45 98304 32768 32768 x45.left.right.right y45.left.left.right = true := by decide +kernel
theorem tiles157ABBBC_ok : tiles157ABBBC.ok sector157 73728 49152 8192 x157.left.right.left.left.right y157.left.left.right.right.left = true := by decide +kernel
theorem tiles157AAAACBA_ok : tiles157AAAACBA.ok sector157 12288 8192 2048 x157.left.left.left.left.right.right.left y157.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles141AABBC_ok : tiles141AABBC.ok sector141 40960 16384 8192 x141.left.left.right.left.right y141.left.left.left.right.left = true := by decide +kernel
theorem tiles125AABC_ok : tiles125AABC.ok sector125 49152 0 16384 x125.left.left.right.right y125.left.left.left.left = true := by decide +kernel
theorem tiles109ABBD_ok : tiles109ABBD.ok sector109 81920 49152 16384 x109.left.right.left.right y109.left.left.right.right = true := by decide +kernel
theorem y93R_ok : y93.right.ok sub120Knots samples sector93.right 131072 131072 = true := by decide +kernel
theorem y125R_ok : y125.right.ok sub120Knots samples sector125.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
