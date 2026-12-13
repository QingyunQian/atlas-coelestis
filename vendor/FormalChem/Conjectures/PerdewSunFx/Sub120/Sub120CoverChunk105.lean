import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y109LLRLR_ok : y109.left.left.right.left.right.ok sub120Knots samples sector109.right 40960 8192 = true := by decide +kernel
theorem y157LLRLLR_ok : y157.left.left.right.left.left.right.ok sub120Knots samples sector157.right 36864 4096 = true := by decide +kernel
theorem y125LLLLRLR_ok : y125.left.left.left.left.right.left.right.ok sub120Knots samples sector125.right 10240 2048 = true := by decide +kernel
theorem y125LLLRL_ok : y125.left.left.left.right.left.ok sub120Knots samples sector125.right 16384 8192 = true := by decide +kernel
theorem x157LLRLRR_ok : x157.left.left.right.left.right.right.ok sub120Knots samples sector157.left 45056 4096 = true := by decide +kernel
theorem x141LRLR_ok : x141.left.right.left.right.ok sub120Knots samples sector141.left 81920 16384 = true := by decide +kernel
theorem x141LLRRL_ok : x141.left.left.right.right.left.ok sub120Knots samples sector141.left 49152 8192 = true := by decide +kernel
theorem y109LLLLRLR_ok : y109.left.left.left.left.right.left.right.ok sub120Knots samples sector109.right 10240 2048 = true := by decide +kernel
theorem x109LLLRLRL_ok : x109.left.left.left.right.left.right.left.ok sub120Knots samples sector109.left 20480 2048 = true := by decide +kernel
theorem x125LRLRLR_ok : x125.left.right.left.right.left.right.ok sub120Knots samples sector125.left 86016 4096 = true := by decide +kernel
theorem x157LLLLRRR_ok : x157.left.left.left.left.right.right.right.ok sub120Knots samples sector157.left 14336 2048 = true := by decide +kernel
theorem y157LLRLRR_ok : y157.left.left.right.left.right.right.ok sub120Knots samples sector157.right 45056 4096 = true := by decide +kernel
theorem x77LRRLL_ok : x77.left.right.right.left.left.ok sub120Knots samples sector77.left 98304 8192 = true := by decide +kernel
theorem x77LLRLL_ok : x77.left.left.right.left.left.ok sub120Knots samples sector77.left 32768 8192 = true := by decide +kernel
theorem sector29_ok : sector29.ok ends = true := by decide +kernel
theorem x77LRRR_ok : x77.left.right.right.right.ok sub120Knots samples sector77.left 114688 16384 = true := by decide +kernel
theorem x125LRLLLR_ok : x125.left.right.left.left.left.right.ok sub120Knots samples sector125.left 69632 4096 = true := by decide +kernel
theorem y109LLLLL_ok : y109.left.left.left.left.left.ok sub120Knots samples sector109.right 0 8192 = true := by decide +kernel
theorem tiles157AAAACBBA_ok : tiles157AAAACBBA.ok sector157 12288 10240 1024 x157.left.left.left.left.right.right.left.left y157.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles157AAAACBBD_ok : tiles157AAAACBBD.ok sector157 13312 11264 1024 x157.left.left.left.left.right.right.left.right y157.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles141AAAB_ok : tiles141AAAB.ok sector141 16384 0 16384 x141.left.left.left.right y141.left.left.left.left = true := by decide +kernel
theorem tiles157AAAACA_ok : tiles157AAAACA.ok sector157 8192 8192 4096 x157.left.left.left.left.right.left y157.left.left.left.left.right.left = true := by decide +kernel
theorem tiles157AAAB_ok : tiles157AAAB.ok sector157 16384 0 16384 x157.left.left.left.right y157.left.left.left.left = true := by decide +kernel
theorem y93LR_ok : y93.left.right.ok sub120Knots samples sector93.right 65536 65536 = true := by decide +kernel
theorem tiles77AABA_ok : tiles77AABA.ok sector77 32768 0 16384 x77.left.left.right.left y77.left.left.left.left = true := by decide +kernel
theorem tiles141AACBA_ok : tiles141AACBA.ok sector141 49152 32768 8192 x141.left.left.right.right.left y141.left.left.right.left.left = true := by decide +kernel
theorem tiles77ABCBD_ok : tiles77ABCBD.ok sector77 106496 24576 8192 x77.left.right.right.left.right y77.left.left.left.right.right = true := by decide +kernel
theorem tiles141AAACA_ok : tiles141AAACA.ok sector141 16384 16384 8192 x141.left.left.left.right.left y141.left.left.left.right.left = true := by decide +kernel
theorem y157LLLRLL_head : rootCheck sector157.right 16384 4096 y157.left.left.left.right.left.left = true := by decide +kernel
theorem y141LLR_head : rootCheck sector141.right 32768 32768 y141.left.left.right = true := by decide +kernel
theorem tiles61B_ok : tiles61B.ok sector61 131072 0 131072 x61.right y61.left = true := by decide +kernel
theorem y125LLLL_head : rootCheck sector125.right 0 16384 y125.left.left.left.left = true := by decide +kernel
theorem x157LLRRR_head : rootCheck sector157.left 57344 8192 x157.left.left.right.right.right = true := by decide +kernel
theorem x157LLLLR_head : rootCheck sector157.left 8192 8192 x157.left.left.left.left.right = true := by decide +kernel
theorem y109LLRL_head : rootCheck sector109.right 32768 16384 y109.left.left.right.left = true := by decide +kernel
theorem x141LRLL_head : rootCheck sector141.left 65536 16384 x141.left.right.left.left = true := by decide +kernel
theorem x141LLLRL_head : rootCheck sector141.left 16384 8192 x141.left.left.left.right.left = true := by decide +kernel
theorem y93LL_head : rootCheck sector93.right 0 65536 y93.left.left = true := by decide +kernel
theorem tiles141AABBA_ok : tiles141AABBA.ok sector141 32768 16384 8192 x141.left.left.right.left.left y141.left.left.left.right.left = true := by decide +kernel
theorem x125LLLRL_head : rootCheck sector125.left 16384 8192 x125.left.left.left.right.left = true := by decide +kernel
theorem y61_head : rootCheck sector61.right 0 262144 y61 = true := by decide +kernel
theorem y61LL_head : rootCheck sector61.right 0 65536 y61.left.left = true := by decide +kernel
theorem x109LRLL_head : rootCheck sector109.left 65536 16384 x109.left.right.left.left = true := by decide +kernel
theorem tiles93ABB_ok : tiles93ABB.ok sector93 65536 32768 32768 x93.left.right.left y93.left.left.right = true := by decide +kernel
theorem tiles77AABC_ok : tiles77AABC.ok sector77 49152 0 16384 x77.left.left.right.right y77.left.left.left.left = true := by decide +kernel
theorem x77L_head : rootCheck sector77.left 0 131072 x77.left = true := by decide +kernel
theorem x77LRL_head : rootCheck sector77.left 65536 32768 x77.left.right.left = true := by decide +kernel
theorem tiles77AABD_ok : tiles77AABD.ok sector77 49152 16384 16384 x77.left.left.right.right y77.left.left.left.right = true := by decide +kernel
theorem tiles109ABBCC_ok : tiles109ABBCC.ok sector109 90112 32768 8192 x109.left.right.left.right.right y109.left.left.right.left.left = true := by decide +kernel
theorem tiles157AAAACBD_ok : tiles157AAAACBD.ok sector157 14336 10240 2048 x157.left.left.left.left.right.right.right y157.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles157C_ok : tiles157C.ok sector157 131072 131072 131072 x157.right y157.right = true := by decide +kernel
theorem tiles157AACBBB_ok : tiles157AACBBB.ok sector157 49152 45056 4096 x157.left.left.right.right.left.left y157.left.left.right.left.right.right = true := by decide +kernel
theorem tiles93ABC_ok : tiles93ABC.ok sector93 98304 0 32768 x93.left.right.right y93.left.left.left = true := by decide +kernel
theorem tiles77ABCBA_ok : tiles77ABCBA.ok sector77 98304 16384 8192 x77.left.right.right.left.left y77.left.left.left.right.left = true := by decide +kernel
theorem tiles45AC_ok : tiles45AC.ok sector45 65536 65536 65536 x45.left.right y45.left.right = true := by decide +kernel
theorem tiles157ABBC_ok : tiles157ABBC.ok sector157 81920 32768 16384 x157.left.right.left.right y157.left.left.right.left = true := by decide +kernel
theorem tiles157AAAACBC_ok : tiles157AAAACBC.ok sector157 14336 8192 2048 x157.left.left.left.left.right.right.right y157.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles141AABC_ok : tiles141AABC.ok sector141 49152 0 16384 x141.left.left.right.right y141.left.left.left.left = true := by decide +kernel
theorem tiles125ABA_ok : tiles125ABA.ok sector125 65536 0 32768 x125.left.right.left y125.left.left.left = true := by decide +kernel
theorem tiles109ABC_ok : tiles109ABC.ok sector109 98304 0 32768 x109.left.right.right y109.left.left.left = true := by decide +kernel
theorem tiles109AAABC_ok : tiles109AAABC.ok sector109 24576 0 8192 x109.left.left.left.right.right y109.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
