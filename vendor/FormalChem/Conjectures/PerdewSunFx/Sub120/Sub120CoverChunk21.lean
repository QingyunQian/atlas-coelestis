import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x145LLLRL_ok : x145.left.left.left.right.left.ok sub120Knots samples sector145.left 16384 8192 = true := by decide +kernel
theorem y97LLR_ok : y97.left.left.right.ok sub120Knots samples sector97.right 32768 32768 = true := by decide +kernel
theorem y145LLLRLL_ok : y145.left.left.left.right.left.left.ok sub120Knots samples sector145.right 16384 4096 = true := by decide +kernel
theorem y161LLLLLLLL_ok : y161.left.left.left.left.left.left.left.left.ok sub120Knots samples sector161.right 0 1024 = true := by decide +kernel
theorem y161LLRRL_ok : y161.left.left.right.right.left.ok sub120Knots samples sector161.right 49152 8192 = true := by decide +kernel
theorem y129LLRLL_ok : y129.left.left.right.left.left.ok sub120Knots samples sector129.right 32768 8192 = true := by decide +kernel
theorem y161LLRLRL_ok : y161.left.left.right.left.right.left.ok sub120Knots samples sector161.right 40960 4096 = true := by decide +kernel
theorem x145LLRLL_ok : x145.left.left.right.left.left.ok sub120Knots samples sector145.left 32768 8192 = true := by decide +kernel
theorem y161LLRLLR_ok : y161.left.left.right.left.left.right.ok sub120Knots samples sector161.right 36864 4096 = true := by decide +kernel
theorem x113LRLLL_ok : x113.left.right.left.left.left.ok sub120Knots samples sector113.left 65536 8192 = true := by decide +kernel
theorem x81LLRLL_ok : x81.left.left.right.left.left.ok sub120Knots samples sector81.left 32768 8192 = true := by decide +kernel
theorem x97R_ok : x97.right.ok sub120Knots samples sector97.left 131072 131072 = true := by decide +kernel
theorem y161LLLLLR_ok : y161.left.left.left.left.left.right.ok sub120Knots samples sector161.right 4096 4096 = true := by decide +kernel
theorem x97LLLRL_ok : x97.left.left.left.right.left.ok sub120Knots samples sector97.left 16384 8192 = true := by decide +kernel
theorem y49LLLR_ok : y49.left.left.left.right.ok sub120Knots samples sector49.right 16384 16384 = true := by decide +kernel
theorem sector145_ok : sector145.ok ends = true := by decide +kernel
theorem x145LLRRLR_ok : x145.left.left.right.right.left.right.ok sub120Knots samples sector145.left 53248 4096 = true := by decide +kernel
theorem x97LRRR_ok : x97.left.right.right.right.ok sub120Knots samples sector97.left 114688 16384 = true := by decide +kernel
theorem x33LRL_ok : x33.left.right.left.ok sub120Knots samples sector33.left 65536 32768 = true := by decide +kernel
theorem tiles145AAACB_ok : tiles145AAACB.ok sector145 24576 16384 8192 x145.left.left.left.right.right y145.left.left.left.right.left = true := by decide +kernel
theorem x17R_ok : x17.right.ok sub120Knots samples sector17.left 131072 131072 = true := by decide +kernel
theorem y145R_ok : y145.right.ok sub120Knots samples sector145.right 131072 131072 = true := by decide +kernel
theorem tiles81ABAD_ok : tiles81ABAD.ok sector81 81920 16384 16384 x81.left.right.left.right y81.left.left.left.right = true := by decide +kernel
theorem tiles97ABDA_ok : tiles97ABDA.ok sector97 98304 32768 16384 x97.left.right.right.left y97.left.left.right.left = true := by decide +kernel
theorem tiles49ABA_ok : tiles49ABA.ok sector49 65536 0 32768 x49.left.right.left y49.left.left.left = true := by decide +kernel
theorem tiles97AABA_ok : tiles97AABA.ok sector97 32768 0 16384 x97.left.left.right.left y97.left.left.left.left = true := by decide +kernel
theorem tiles65B_ok : tiles65B.ok sector65 131072 0 131072 x65.right y65.left = true := by decide +kernel
theorem y161LLRL_head : rootCheck sector161.right 32768 16384 y161.left.left.right.left = true := by decide +kernel
theorem y161LLLLLL_head : rootCheck sector161.right 0 4096 y161.left.left.left.left.left.left = true := by decide +kernel
theorem y145LLLR_head : rootCheck sector145.right 16384 16384 y145.left.left.left.right = true := by decide +kernel
theorem y129LLRL_head : rootCheck sector129.right 32768 16384 y129.left.left.right.left = true := by decide +kernel
theorem x161LL_head : rootCheck sector161.left 0 65536 x161.left.left = true := by decide +kernel
theorem x161LLLLR_head : rootCheck sector161.left 8192 8192 x161.left.left.left.left.right = true := by decide +kernel
theorem tiles129AAABD_ok : tiles129AAABD.ok sector129 24576 8192 8192 x129.left.left.left.right.right y129.left.left.left.left.right = true := by decide +kernel
theorem y113LLLLRL_head : rootCheck sector113.right 8192 4096 y113.left.left.left.left.right.left = true := by decide +kernel
theorem x145LLRL_head : rootCheck sector145.left 32768 16384 x145.left.left.right.left = true := by decide +kernel
theorem tiles129ABBAB_ok : tiles129ABBAB.ok sector129 65536 40960 8192 x129.left.right.left.left.left y129.left.left.right.left.right = true := by decide +kernel
theorem x129L_head : rootCheck sector129.left 0 131072 x129.left = true := by decide +kernel
theorem x129LLLRL_head : rootCheck sector129.left 16384 8192 x129.left.left.left.right.left = true := by decide +kernel
theorem tiles145AAAAA_ok : tiles145AAAAA.ok sector145 0 0 8192 x145.left.left.left.left.left y145.left.left.left.left.left = true := by decide +kernel
theorem x113LLRR_head : rootCheck sector113.left 49152 16384 x113.left.left.right.right = true := by decide +kernel
theorem tiles97B_ok : tiles97B.ok sector97 131072 0 131072 x97.right y97.left = true := by decide +kernel
theorem tiles1_ok : tiles1.ok sector1 0 0 262144 x1 y1 = true := by decide +kernel
theorem x97LLRR_head : rootCheck sector97.left 49152 16384 x97.left.left.right.right = true := by decide +kernel
theorem y49_head : rootCheck sector49.right 0 262144 y49 = true := by decide +kernel
theorem tiles81AABD_ok : tiles81AABD.ok sector81 49152 16384 16384 x81.left.left.right.right y81.left.left.left.right = true := by decide +kernel
theorem x65L_head : rootCheck sector65.left 0 131072 x65.left = true := by decide +kernel
theorem x65LL_head : rootCheck sector65.left 0 65536 x65.left.left = true := by decide +kernel
theorem tiles129AC_ok : tiles129AC.ok sector129 65536 65536 65536 x129.left.right y129.left.right = true := by decide +kernel
theorem tiles145AABBA_ok : tiles145AABBA.ok sector145 32768 16384 8192 x145.left.left.right.left.left y145.left.left.left.right.left = true := by decide +kernel
theorem tiles129ABBB_ok : tiles129ABBB.ok sector129 65536 49152 16384 x129.left.right.left.left y129.left.left.right.right = true := by decide +kernel
theorem tiles97ABABC_ok : tiles97ABABC.ok sector97 73728 16384 8192 x97.left.right.left.left.right y97.left.left.left.right.left = true := by decide +kernel
theorem tiles81ABCBC_ok : tiles81ABCBC.ok sector81 106496 16384 8192 x81.left.right.right.left.right y81.left.left.left.right.left = true := by decide +kernel
theorem tiles65ABD_ok : tiles65ABD.ok sector65 98304 32768 32768 x65.left.right.right y65.left.left.right = true := by decide +kernel
theorem tiles145ABD_ok : tiles145ABD.ok sector145 98304 32768 32768 x145.left.right.right y145.left.left.right = true := by decide +kernel
theorem tiles145AABA_ok : tiles145AABA.ok sector145 32768 0 16384 x145.left.left.right.left y145.left.left.left.left = true := by decide +kernel
theorem tiles129AABBC_ok : tiles129AABBC.ok sector129 40960 16384 8192 x129.left.left.right.left.right y129.left.left.left.right.left = true := by decide +kernel
theorem tiles113ABBB_ok : tiles113ABBB.ok sector113 65536 49152 16384 x113.left.right.left.left y113.left.left.right.right = true := by decide +kernel
theorem tiles113AAABBD_ok : tiles113AAABBD.ok sector113 20480 12288 4096 x113.left.left.left.right.left.right y113.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
