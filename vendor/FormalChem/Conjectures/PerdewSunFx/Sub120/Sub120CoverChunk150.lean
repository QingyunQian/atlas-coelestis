import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y141LLRRL_ok : y141.left.left.right.right.left.ok sub120Knots samples sector141.right 49152 8192 = true := by decide +kernel
theorem x141LRLLL_ok : x141.left.right.left.left.left.ok sub120Knots samples sector141.left 65536 8192 = true := by decide +kernel
theorem x157LLLRRL_ok : x157.left.left.left.right.right.left.ok sub120Knots samples sector157.left 24576 4096 = true := by decide +kernel
theorem x157LLLLRRLR_ok : x157.left.left.left.left.right.right.left.right.ok sub120Knots samples sector157.left 13312 1024 = true := by decide +kernel
theorem x157LLLRRR_ok : x157.left.left.left.right.right.right.ok sub120Knots samples sector157.left 28672 4096 = true := by decide +kernel
theorem y109LLLRL_ok : y109.left.left.left.right.left.ok sub120Knots samples sector109.right 16384 8192 = true := by decide +kernel
theorem y125LLLRR_ok : y125.left.left.left.right.right.ok sub120Knots samples sector125.right 24576 8192 = true := by decide +kernel
theorem x125LRLLR_ok : x125.left.right.left.left.right.ok sub120Knots samples sector125.left 73728 8192 = true := by decide +kernel
theorem y61LLLL_ok : y61.left.left.left.left.ok sub120Knots samples sector61.right 0 16384 = true := by decide +kernel
theorem x109LLRRR_ok : x109.left.left.right.right.right.ok sub120Knots samples sector109.left 57344 8192 = true := by decide +kernel
theorem x93LLRRR_ok : x93.left.left.right.right.right.ok sub120Knots samples sector93.left 57344 8192 = true := by decide +kernel
theorem x93R_ok : x93.right.ok sub120Knots samples sector93.left 131072 131072 = true := by decide +kernel
theorem x157LLRLLR_ok : x157.left.left.right.left.left.right.ok sub120Knots samples sector157.left 36864 4096 = true := by decide +kernel
theorem sector93_ok : sector93.ok ends = true := by decide +kernel
theorem sector13_ok : sector13.ok ends = true := by decide +kernel
theorem x61LRRR_ok : x61.left.right.right.right.ok sub120Knots samples sector61.left 114688 16384 = true := by decide +kernel
theorem x141R_ok : x141.right.ok sub120Knots samples sector141.left 131072 131072 = true := by decide +kernel
theorem x109LLLRLL_ok : x109.left.left.left.right.left.left.ok sub120Knots samples sector109.left 16384 4096 = true := by decide +kernel
theorem tiles125AAABBA_ok : tiles125AAABBA.ok sector125 16384 8192 4096 x125.left.left.left.right.left.left y125.left.left.left.left.right.left = true := by decide +kernel
theorem tiles141AAACB_ok : tiles141AAACB.ok sector141 24576 16384 8192 x141.left.left.left.right.right y141.left.left.left.right.left = true := by decide +kernel
theorem x29LRLL_ok : x29.left.right.left.left.ok sub120Knots samples sector29.left 65536 16384 = true := by decide +kernel
theorem tiles125AABBA_ok : tiles125AABBA.ok sector125 32768 16384 8192 x125.left.left.right.left.left y125.left.left.left.right.left = true := by decide +kernel
theorem tiles93ABAB_ok : tiles93ABAB.ok sector93 65536 16384 16384 x93.left.right.left.left y93.left.left.left.right = true := by decide +kernel
theorem tiles157AAAAA_ok : tiles157AAAAA.ok sector157 0 0 8192 x157.left.left.left.left.left y157.left.left.left.left.left = true := by decide +kernel
theorem tiles93ABDA_ok : tiles93ABDA.ok sector93 98304 32768 16384 x93.left.right.right.left y93.left.left.right.left = true := by decide +kernel
theorem tiles125AAABD_ok : tiles125AAABD.ok sector125 24576 8192 8192 x125.left.left.left.right.right y125.left.left.left.left.right = true := by decide +kernel
theorem tiles109ABBCDA_ok : tiles109ABBCDA.ok sector109 90112 40960 4096 x109.left.right.left.right.right.left y109.left.left.right.left.right.left = true := by decide +kernel
theorem y157_head : rootCheck sector157.right 0 262144 y157 = true := by decide +kernel
theorem y157LLRRL_head : rootCheck sector157.right 49152 8192 y157.left.left.right.right.left = true := by decide +kernel
theorem y157LLLLR_head : rootCheck sector157.right 8192 8192 y157.left.left.left.left.right = true := by decide +kernel
theorem y141LLRL_head : rootCheck sector141.right 32768 16384 y141.left.left.right.left = true := by decide +kernel
theorem y125_head : rootCheck sector125.right 0 262144 y125 = true := by decide +kernel
theorem y125LLLLRL_head : rootCheck sector125.right 8192 4096 y125.left.left.left.left.right.left = true := by decide +kernel
theorem x157LLRL_head : rootCheck sector157.left 32768 16384 x157.left.left.right.left = true := by decide +kernel
theorem x157LLLLRRL_head : rootCheck sector157.left 12288 2048 x157.left.left.left.left.right.right.left = true := by decide +kernel
theorem y109LLLLR_head : rootCheck sector109.right 8192 8192 y109.left.left.left.left.right = true := by decide +kernel
theorem x141LLLLRR_head : rootCheck sector141.left 12288 4096 x141.left.left.left.left.right.right = true := by decide +kernel
theorem y93LLLL_head : rootCheck sector93.right 0 16384 y93.left.left.left.left = true := by decide +kernel
theorem x125L_head : rootCheck sector125.left 0 131072 x125.left = true := by decide +kernel
theorem x125LRLLL_head : rootCheck sector125.left 65536 8192 x125.left.right.left.left.left = true := by decide +kernel
theorem y77L_head : rootCheck sector77.right 0 131072 y77.left = true := by decide +kernel
theorem x109LRL_head : rootCheck sector109.left 65536 32768 x109.left.right.left = true := by decide +kernel
theorem x109LLLRL_head : rootCheck sector109.left 16384 8192 x109.left.left.left.right.left = true := by decide +kernel
theorem x93LRR_head : rootCheck sector93.left 98304 32768 x93.left.right.right = true := by decide +kernel
theorem x93LLRR_head : rootCheck sector93.left 49152 16384 x93.left.left.right.right = true := by decide +kernel
theorem y45LLL_head : rootCheck sector45.right 0 32768 y45.left.left.left = true := by decide +kernel
theorem x77LLR_head : rootCheck sector77.left 32768 32768 x77.left.left.right = true := by decide +kernel
theorem tiles141AACA_ok : tiles141AACA.ok sector141 32768 32768 16384 x141.left.left.right.left y141.left.left.right.left = true := by decide +kernel
theorem x45L_head : rootCheck sector45.left 0 131072 x45.left = true := by decide +kernel
theorem x45LRL_head : rootCheck sector45.left 65536 32768 x45.left.right.left = true := by decide +kernel
theorem tiles125AC_ok : tiles125AC.ok sector125 65536 65536 65536 x125.left.right y125.left.right = true := by decide +kernel
theorem tiles141AACBC_ok : tiles141AACBC.ok sector141 57344 32768 8192 x141.left.left.right.right.right y141.left.left.right.left.left = true := by decide +kernel
theorem tiles93AAC_ok : tiles93AAC.ok sector93 32768 32768 32768 x93.left.left.right y93.left.left.right = true := by decide +kernel
theorem tiles77AAC_ok : tiles77AAC.ok sector77 32768 32768 32768 x77.left.left.right y77.left.left.right = true := by decide +kernel
theorem tiles29C_ok : tiles29C.ok sector29 131072 131072 131072 x29.right y29.right = true := by decide +kernel
theorem tiles157ABA_ok : tiles157ABA.ok sector157 65536 0 32768 x157.left.right.left y157.left.left.left = true := by decide +kernel
theorem tiles141ABC_ok : tiles141ABC.ok sector141 98304 0 32768 x141.left.right.right y141.left.left.left = true := by decide +kernel
theorem tiles141AAACC_ok : tiles141AAACC.ok sector141 24576 24576 8192 x141.left.left.left.right.right y141.left.left.left.right.right = true := by decide +kernel
theorem tiles125AABA_ok : tiles125AABA.ok sector125 32768 0 16384 x125.left.left.right.left y125.left.left.left.left = true := by decide +kernel
theorem tiles109ABBCDB_ok : tiles109ABBCDB.ok sector109 90112 45056 4096 x109.left.right.left.right.right.left y109.left.left.right.left.right.right = true := by decide +kernel
theorem y77LR_ok : y77.left.right.ok sub120Knots samples sector77.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
