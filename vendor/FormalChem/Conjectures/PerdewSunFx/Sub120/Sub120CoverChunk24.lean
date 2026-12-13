import Conjectures.PerdewSunFx.Sub120.Sub120CoverData13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x157LRLL_ok : x157.left.right.left.left.ok sub120Knots samples sector157.left 65536 16384 = true := by decide +kernel
theorem y77LLLR_ok : y77.left.left.left.right.ok sub120Knots samples sector77.right 16384 16384 = true := by decide +kernel
theorem y93LLR_ok : y93.left.left.right.ok sub120Knots samples sector93.right 32768 32768 = true := by decide +kernel
theorem y109LLRLL_ok : y109.left.left.right.left.left.ok sub120Knots samples sector109.right 32768 8192 = true := by decide +kernel
theorem y77LLLL_ok : y77.left.left.left.left.ok sub120Knots samples sector77.right 0 16384 = true := by decide +kernel
theorem y157LLRRLL_ok : y157.left.left.right.right.left.left.ok sub120Knots samples sector157.right 49152 4096 = true := by decide +kernel
theorem x125LRLRLL_ok : x125.left.right.left.right.left.left.ok sub120Knots samples sector125.left 81920 4096 = true := by decide +kernel
theorem x125LLRLL_ok : x125.left.left.right.left.left.ok sub120Knots samples sector125.left 32768 8192 = true := by decide +kernel
theorem y141LLRRR_ok : y141.left.left.right.right.right.ok sub120Knots samples sector141.right 57344 8192 = true := by decide +kernel
theorem x109LRLLR_ok : x109.left.right.left.left.right.ok sub120Knots samples sector109.left 73728 8192 = true := by decide +kernel
theorem y141LLLLRR_ok : y141.left.left.left.left.right.right.ok sub120Knots samples sector141.right 12288 4096 = true := by decide +kernel
theorem x93LRLRL_ok : x93.left.right.left.right.left.ok sub120Knots samples sector93.left 81920 8192 = true := by decide +kernel
theorem x93LLRLL_ok : x93.left.left.right.left.left.ok sub120Knots samples sector93.left 32768 8192 = true := by decide +kernel
theorem x61LLRR_ok : x61.left.left.right.right.ok sub120Knots samples sector61.left 49152 16384 = true := by decide +kernel
theorem sector109_ok : sector109.ok ends = true := by decide +kernel
theorem x61LRLR_ok : x61.left.right.left.right.ok sub120Knots samples sector61.left 81920 16384 = true := by decide +kernel
theorem y93LLLLRR_ok : y93.left.left.left.left.right.right.ok sub120Knots samples sector93.right 12288 4096 = true := by decide +kernel
theorem x93LLRRL_ok : x93.left.left.right.right.left.ok sub120Knots samples sector93.left 49152 8192 = true := by decide +kernel
theorem x109LRRLR_ok : x109.left.right.right.left.right.ok sub120Knots samples sector109.left 106496 8192 = true := by decide +kernel
theorem tiles157AAACAB_ok : tiles157AAACAB.ok sector157 20480 16384 4096 x157.left.left.left.right.left.right y157.left.left.left.right.left.left = true := by decide +kernel
theorem tiles141AAAACBA_ok : tiles141AAAACBA.ok sector141 12288 8192 2048 x141.left.left.left.left.right.right.left y141.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles45ABC_ok : tiles45ABC.ok sector45 98304 0 32768 x45.left.right.right y45.left.left.left = true := by decide +kernel
theorem tiles109ABDA_ok : tiles109ABDA.ok sector109 98304 32768 16384 x109.left.right.right.left y109.left.left.right.left = true := by decide +kernel
theorem tiles125ABBD_ok : tiles125ABBD.ok sector125 81920 49152 16384 x125.left.right.left.right y125.left.left.right.right = true := by decide +kernel
theorem tiles125ABBC_ok : tiles125ABBC.ok sector125 81920 32768 16384 x125.left.right.left.right y125.left.left.right.left = true := by decide +kernel
theorem tiles125AABD_ok : tiles125AABD.ok sector125 49152 16384 16384 x125.left.left.right.right y125.left.left.left.right = true := by decide +kernel
theorem tiles93ABAD_ok : tiles93ABAD.ok sector93 81920 16384 16384 x93.left.right.left.right y93.left.left.left.right = true := by decide +kernel
theorem tiles29B_ok : tiles29B.ok sector29 131072 0 131072 x29.right y29.left = true := by decide +kernel
theorem y157LLLRR_head : rootCheck sector157.right 24576 8192 y157.left.left.left.right.right = true := by decide +kernel
theorem y141L_head : rootCheck sector141.right 0 131072 y141.left = true := by decide +kernel
theorem y141LLLLRLR_head : rootCheck sector141.right 10240 2048 y141.left.left.left.left.right.left.right = true := by decide +kernel
theorem y125LLL_head : rootCheck sector125.right 0 32768 y125.left.left.left = true := by decide +kernel
theorem x157LLR_head : rootCheck sector157.left 32768 32768 x157.left.left.right = true := by decide +kernel
theorem x157LLLRL_head : rootCheck sector157.left 16384 8192 x157.left.left.left.right.left = true := by decide +kernel
theorem y109LL_head : rootCheck sector109.right 0 65536 y109.left.left = true := by decide +kernel
theorem x141_head : rootCheck sector141.left 0 262144 x141 = true := by decide +kernel
theorem x141LLR_head : rootCheck sector141.left 32768 32768 x141.left.left.right = true := by decide +kernel
theorem tiles157AACBBD_ok : tiles157AACBBD.ok sector157 53248 45056 4096 x157.left.left.right.right.left.right y157.left.left.right.left.right.right = true := by decide +kernel
theorem x125LRL_head : rootCheck sector125.left 65536 32768 x125.left.right.left = true := by decide +kernel
theorem x125LLR_head : rootCheck sector125.left 32768 32768 x125.left.left.right = true := by decide +kernel
theorem y77LLL_head : rootCheck sector77.right 0 32768 y77.left.left.left = true := by decide +kernel
theorem x109LRLRR_head : rootCheck sector109.left 90112 8192 x109.left.right.left.right.right = true := by decide +kernel
theorem tiles93B_ok : tiles93B.ok sector93 131072 0 131072 x93.right y93.left = true := by decide +kernel
theorem x93LRL_head : rootCheck sector93.left 65536 32768 x93.left.right.left = true := by decide +kernel
theorem x93LLL_head : rootCheck sector93.left 0 32768 x93.left.left.left = true := by decide +kernel
theorem tiles125B_ok : tiles125B.ok sector125 131072 0 131072 x125.right y125.left = true := by decide +kernel
theorem tiles77ABD_ok : tiles77ABD.ok sector77 98304 32768 32768 x77.left.right.right y77.left.left.right = true := by decide +kernel
theorem x61L_head : rootCheck sector61.left 0 131072 x61.left = true := by decide +kernel
theorem x61LL_head : rootCheck sector61.left 0 65536 x61.left.left = true := by decide +kernel
theorem tiles109ABDD_ok : tiles109ABDD.ok sector109 114688 49152 16384 x109.left.right.right.right y109.left.left.right.right = true := by decide +kernel
theorem tiles141ABBBD_ok : tiles141ABBBD.ok sector141 73728 57344 8192 x141.left.right.left.left.right y141.left.left.right.right.right = true := by decide +kernel
theorem tiles157AACBBC_ok : tiles157AACBBC.ok sector157 53248 40960 4096 x157.left.left.right.right.left.right y157.left.left.right.left.right.left = true := by decide +kernel
theorem tiles93C_ok : tiles93C.ok sector93 131072 131072 131072 x93.right y93.right = true := by decide +kernel
theorem tiles93AAAC_ok : tiles93AAAC.ok sector93 16384 16384 16384 x93.left.left.left.right y93.left.left.left.right = true := by decide +kernel
theorem tiles61C_ok : tiles61C.ok sector61 131072 131072 131072 x61.right y61.right = true := by decide +kernel
theorem tiles29ABD_ok : tiles29ABD.ok sector29 98304 32768 32768 x29.left.right.right y29.left.left.right = true := by decide +kernel
theorem tiles157AACCBB_ok : tiles157AACCBB.ok sector157 57344 53248 4096 x157.left.left.right.right.right.left y157.left.left.right.right.left.right = true := by decide +kernel
theorem tiles141ABBBB_ok : tiles141ABBBB.ok sector141 65536 57344 8192 x141.left.right.left.left.left y141.left.left.right.right.right = true := by decide +kernel
theorem tiles141AAAACBB_ok : tiles141AAAACBB.ok sector141 12288 10240 2048 x141.left.left.left.left.right.right.left y141.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles125AAABBB_ok : tiles125AAABBB.ok sector125 16384 12288 4096 x125.left.left.left.right.left.left y125.left.left.left.left.right.right = true := by decide +kernel
theorem tiles109ABBB_ok : tiles109ABBB.ok sector109 65536 49152 16384 x109.left.right.left.left y109.left.left.right.right = true := by decide +kernel
theorem y61LR_ok : y61.left.right.ok sub120Knots samples sector61.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
