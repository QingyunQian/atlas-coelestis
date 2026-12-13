import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x157LLLLRRLL_ok : x157.left.left.left.left.right.right.left.left.ok sub120Knots samples sector157.left 12288 1024 = true := by decide +kernel
theorem y157LLLLLLL_ok : y157.left.left.left.left.left.left.left.ok sub120Knots samples sector157.right 0 2048 = true := by decide +kernel
theorem x157LLRRLL_ok : x157.left.left.right.right.left.left.ok sub120Knots samples sector157.left 49152 4096 = true := by decide +kernel
theorem x141LLLRR_ok : x141.left.left.left.right.right.ok sub120Knots samples sector141.left 24576 8192 = true := by decide +kernel
theorem x141LLLLRRL_ok : x141.left.left.left.left.right.right.left.ok sub120Knots samples sector141.left 12288 2048 = true := by decide +kernel
theorem y141LLRLL_ok : y141.left.left.right.left.left.ok sub120Knots samples sector141.right 32768 8192 = true := by decide +kernel
theorem y125LLRLLR_ok : y125.left.left.right.left.left.right.ok sub120Knots samples sector125.right 36864 4096 = true := by decide +kernel
theorem x141LLLLL_ok : x141.left.left.left.left.left.ok sub120Knots samples sector141.left 0 8192 = true := by decide +kernel
theorem y157LLRRLR_ok : y157.left.left.right.right.left.right.ok sub120Knots samples sector157.right 53248 4096 = true := by decide +kernel
theorem x77LRLR_ok : x77.left.right.left.right.ok sub120Knots samples sector77.left 81920 16384 = true := by decide +kernel
theorem x125LLLL_ok : x125.left.left.left.left.ok sub120Knots samples sector125.left 0 16384 = true := by decide +kernel
theorem x157LLRRRL_ok : x157.left.left.right.right.right.left.ok sub120Knots samples sector157.left 57344 4096 = true := by decide +kernel
theorem y109LLLLRR_ok : y109.left.left.left.left.right.right.ok sub120Knots samples sector109.right 12288 4096 = true := by decide +kernel
theorem y29_ok : y29.ok sub120Knots samples sector29.right 0 262144 = true := by decide +kernel
theorem sector141_ok : sector141.ok ends = true := by decide +kernel
theorem x93LLLRRR_ok : x93.left.left.left.right.right.right.ok sub120Knots samples sector93.left 28672 4096 = true := by decide +kernel
theorem x45LRLL_ok : x45.left.right.left.left.ok sub120Knots samples sector45.left 65536 16384 = true := by decide +kernel
theorem x93LLLRL_ok : x93.left.left.left.right.left.ok sub120Knots samples sector93.left 16384 8192 = true := by decide +kernel
theorem x109LLLL_ok : x109.left.left.left.left.ok sub120Knots samples sector109.left 0 16384 = true := by decide +kernel
theorem x157R_ok : x157.right.ok sub120Knots samples sector157.left 131072 131072 = true := by decide +kernel
theorem y13_ok : y13.ok sub120Knots samples sector13.right 0 262144 = true := by decide +kernel
theorem tiles125AAC_ok : tiles125AAC.ok sector125 32768 32768 32768 x125.left.left.right y125.left.left.right = true := by decide +kernel
theorem tiles157AAACB_ok : tiles157AAACB.ok sector157 24576 16384 8192 x157.left.left.left.right.right y157.left.left.left.right.left = true := by decide +kernel
theorem tiles141AACBD_ok : tiles141AACBD.ok sector141 57344 40960 8192 x141.left.left.right.right.right y141.left.left.right.left.right = true := by decide +kernel
theorem tiles13_ok : tiles13.ok sector13 0 0 262144 x13 y13 = true := by decide +kernel
theorem tiles157AACBBA_ok : tiles157AACBBA.ok sector157 49152 40960 4096 x157.left.left.right.right.left.left y157.left.left.right.left.right.left = true := by decide +kernel
theorem tiles45AA_ok : tiles45AA.ok sector45 0 0 65536 x45.left.left y45.left.left = true := by decide +kernel
theorem tiles29ABC_ok : tiles29ABC.ok sector29 98304 0 32768 x29.left.right.right y29.left.left.left = true := by decide +kernel
theorem y157LLLRL_head : rootCheck sector157.right 16384 8192 y157.left.left.left.right.left = true := by decide +kernel
theorem y141LL_head : rootCheck sector141.right 0 65536 y141.left.left = true := by decide +kernel
theorem tiles77ABCBB_ok : tiles77ABCBB.ok sector77 98304 24576 8192 x77.left.right.right.left.left y77.left.left.left.right.right = true := by decide +kernel
theorem y125LLLR_head : rootCheck sector125.right 16384 16384 y125.left.left.left.right = true := by decide +kernel
theorem x157LLRR_head : rootCheck sector157.left 49152 16384 x157.left.left.right.right = true := by decide +kernel
theorem x157LLLL_head : rootCheck sector157.left 0 16384 x157.left.left.left.left = true := by decide +kernel
theorem y109LLR_head : rootCheck sector109.right 32768 32768 y109.left.left.right = true := by decide +kernel
theorem x141LRL_head : rootCheck sector141.left 65536 32768 x141.left.right.left = true := by decide +kernel
theorem x141LLLR_head : rootCheck sector141.left 16384 16384 x141.left.left.left.right = true := by decide +kernel
theorem y93L_head : rootCheck sector93.right 0 131072 y93.left = true := by decide +kernel
theorem tiles77AAA_ok : tiles77AAA.ok sector77 0 0 32768 x77.left.left.left y77.left.left.left = true := by decide +kernel
theorem x125LLLR_head : rootCheck sector125.left 16384 16384 x125.left.left.left.right = true := by decide +kernel
theorem tiles109AABDA_ok : tiles109AABDA.ok sector109 49152 16384 8192 x109.left.left.right.right.left y109.left.left.left.right.left = true := by decide +kernel
theorem x109LRR_head : rootCheck sector109.left 98304 32768 x109.left.right.right = true := by decide +kernel
theorem x109LLL_head : rootCheck sector109.left 0 32768 x109.left.left.left = true := by decide +kernel
theorem x93L_head : rootCheck sector93.left 0 131072 x93.left = true := by decide +kernel
theorem x93LL_head : rootCheck sector93.left 0 65536 x93.left.left = true := by decide +kernel
theorem y45L_head : rootCheck sector45.right 0 131072 y45.left = true := by decide +kernel
theorem x77LRRL_head : rootCheck sector77.left 98304 16384 x77.left.right.right.left = true := by decide +kernel
theorem tiles93ABDC_ok : tiles93ABDC.ok sector93 114688 32768 16384 x93.left.right.right.right y93.left.left.right.left = true := by decide +kernel
theorem tiles141AAAAB_ok : tiles141AAAAB.ok sector141 8192 0 8192 x141.left.left.left.left.right y141.left.left.left.left.left = true := by decide +kernel
theorem tiles93AAAA_ok : tiles93AAAA.ok sector93 0 0 16384 x93.left.left.left.left y93.left.left.left.left = true := by decide +kernel
theorem x29L_head : rootCheck sector29.left 0 131072 x29.left = true := by decide +kernel
theorem tiles157AACBD_ok : tiles157AACBD.ok sector157 57344 40960 8192 x157.left.left.right.right.right y157.left.left.right.left.right = true := by decide +kernel
theorem tiles93ABDB_ok : tiles93ABDB.ok sector93 98304 49152 16384 x93.left.right.right.left y93.left.left.right.right = true := by decide +kernel
theorem tiles77ABCBC_ok : tiles77ABCBC.ok sector77 106496 16384 8192 x77.left.right.right.left.right y77.left.left.left.right.left = true := by decide +kernel
theorem tiles45C_ok : tiles45C.ok sector45 131072 131072 131072 x45.right y45.right = true := by decide +kernel
theorem tiles157ABBD_ok : tiles157ABBD.ok sector157 81920 49152 16384 x157.left.right.left.right y157.left.left.right.right = true := by decide +kernel
theorem tiles157AACABC_ok : tiles157AACABC.ok sector157 45056 32768 4096 x157.left.left.right.left.right.right y157.left.left.right.left.left.left = true := by decide +kernel
theorem tiles141AABD_ok : tiles141AABD.ok sector141 49152 16384 16384 x141.left.left.right.right y141.left.left.left.right = true := by decide +kernel
theorem tiles125ABBAC_ok : tiles125ABBAC.ok sector125 73728 32768 8192 x125.left.right.left.left.right y125.left.left.right.left.left = true := by decide +kernel
theorem tiles109ABDC_ok : tiles109ABDC.ok sector109 114688 32768 16384 x109.left.right.right.right y109.left.left.right.left = true := by decide +kernel
theorem tiles109AAAC_ok : tiles109AAAC.ok sector109 16384 16384 16384 x109.left.left.left.right y109.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
