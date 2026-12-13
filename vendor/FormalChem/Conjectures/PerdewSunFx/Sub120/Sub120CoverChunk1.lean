import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y161LLLRL_ok : y161.left.left.left.right.left.ok sub120Knots samples sector161.right 16384 8192 = true := by decide +kernel
theorem y161LLRLRR_ok : y161.left.left.right.left.right.right.ok sub120Knots samples sector161.right 45056 4096 = true := by decide +kernel
theorem x145LLRLR_ok : x145.left.left.right.left.right.ok sub120Knots samples sector145.left 40960 8192 = true := by decide +kernel
theorem y81LLLLR_ok : y81.left.left.left.left.right.ok sub120Knots samples sector81.right 8192 8192 = true := by decide +kernel
theorem y113LLLLRLL_ok : y113.left.left.left.left.right.left.left.ok sub120Knots samples sector113.right 8192 2048 = true := by decide +kernel
theorem x161LLRRR_ok : x161.left.left.right.right.right.ok sub120Knots samples sector161.left 57344 8192 = true := by decide +kernel
theorem x161LLLRLL_ok : x161.left.left.left.right.left.left.ok sub120Knots samples sector161.left 16384 4096 = true := by decide +kernel
theorem x97LLLRRLL_ok : x97.left.left.left.right.right.left.left.ok sub120Knots samples sector97.left 24576 2048 = true := by decide +kernel
theorem x129LLRLL_ok : x129.left.left.right.left.left.ok sub120Knots samples sector129.left 32768 8192 = true := by decide +kernel
theorem x113LLRRL_ok : x113.left.left.right.right.left.ok sub120Knots samples sector113.left 49152 8192 = true := by decide +kernel
theorem x97LLRLL_ok : x97.left.left.right.left.left.ok sub120Knots samples sector97.left 32768 8192 = true := by decide +kernel
theorem y161LLLLLLR_ok : y161.left.left.left.left.left.left.right.ok sub120Knots samples sector161.right 2048 2048 = true := by decide +kernel
theorem x49LL_ok : x49.left.left.ok sub120Knots samples sector49.left 0 65536 = true := by decide +kernel
theorem y129LR_ok : y129.left.right.ok sub120Knots samples sector129.right 65536 65536 = true := by decide +kernel
theorem y113LLLLRR_ok : y113.left.left.left.left.right.right.ok sub120Knots samples sector113.right 12288 4096 = true := by decide +kernel
theorem x65LRRR_ok : x65.left.right.right.right.ok sub120Knots samples sector65.left 114688 16384 = true := by decide +kernel
theorem x65LRLL_ok : x65.left.right.left.left.ok sub120Knots samples sector65.left 65536 16384 = true := by decide +kernel
theorem tiles113AAABBC_ok : tiles113AAABBC.ok sector113 20480 8192 4096 x113.left.left.left.right.left.right y113.left.left.left.left.right.left = true := by decide +kernel
theorem tiles145AAAACBD_ok : tiles145AAAACBD.ok sector145 14336 10240 2048 x145.left.left.left.left.right.right.right y145.left.left.left.left.right.left.right = true := by decide +kernel
theorem y81LLLLL_ok : y81.left.left.left.left.left.ok sub120Knots samples sector81.right 0 8192 = true := by decide +kernel
theorem tiles113AAABD_ok : tiles113AAABD.ok sector113 24576 8192 8192 x113.left.left.left.right.right y113.left.left.left.left.right = true := by decide +kernel
theorem tiles145AABBB_ok : tiles145AABBB.ok sector145 32768 24576 8192 x145.left.left.right.left.left y145.left.left.left.right.right = true := by decide +kernel
theorem tiles129AAAA_ok : tiles129AAAA.ok sector129 0 0 16384 x129.left.left.left.left y129.left.left.left.left = true := by decide +kernel
theorem tiles113AABDD_ok : tiles113AABDD.ok sector113 57344 24576 8192 x113.left.left.right.right.right y113.left.left.left.right.right = true := by decide +kernel
theorem tiles113AABBC_ok : tiles113AABBC.ok sector113 40960 16384 8192 x113.left.left.right.left.right y113.left.left.left.right.left = true := by decide +kernel
theorem tiles129AABBA_ok : tiles129AABBA.ok sector129 32768 16384 8192 x129.left.left.right.left.left y129.left.left.left.right.left = true := by decide +kernel
theorem tiles81ABCBD_ok : tiles81ABCBD.ok sector81 106496 24576 8192 x81.left.right.right.left.right y81.left.left.left.right.right = true := by decide +kernel
theorem y161LLRR_head : rootCheck sector161.right 49152 16384 y161.left.left.right.right = true := by decide +kernel
theorem y161LLLLL_head : rootCheck sector161.right 0 8192 y161.left.left.left.left.left = true := by decide +kernel
theorem y145LLL_head : rootCheck sector145.right 0 32768 y145.left.left.left = true := by decide +kernel
theorem y129LLR_head : rootCheck sector129.right 32768 32768 y129.left.left.right = true := by decide +kernel
theorem x161LRL_head : rootCheck sector161.left 65536 32768 x161.left.right.left = true := by decide +kernel
theorem x161LLLL_head : rootCheck sector161.left 0 16384 x161.left.left.left.left = true := by decide +kernel
theorem x1_ok : x1.ok sub120Knots samples sector1.left 0 262144 = true := by decide +kernel
theorem y113LLLLR_head : rootCheck sector113.right 8192 8192 y113.left.left.left.left.right = true := by decide +kernel
theorem x145LLRRL_head : rootCheck sector145.left 49152 8192 x145.left.left.right.right.left = true := by decide +kernel
theorem tiles81ABAB_ok : tiles81ABAB.ok sector81 65536 16384 16384 x81.left.right.left.left y81.left.left.left.right = true := by decide +kernel
theorem x129LLR_head : rootCheck sector129.left 32768 32768 x129.left.left.right = true := by decide +kernel
theorem tiles161AACAB_ok : tiles161AACAB.ok sector161 40960 32768 8192 x161.left.left.right.left.right y161.left.left.right.left.left = true := by decide +kernel
theorem tiles145ABBBD_ok : tiles145ABBBD.ok sector145 73728 57344 8192 x145.left.right.left.left.right y145.left.left.right.right.right = true := by decide +kernel
theorem x113LLR_head : rootCheck sector113.left 32768 32768 x113.left.left.right = true := by decide +kernel
theorem tiles145ABBBC_ok : tiles145ABBBC.ok sector145 73728 49152 8192 x145.left.right.left.left.right y145.left.left.right.right.left = true := by decide +kernel
theorem x97LRR_head : rootCheck sector97.left 98304 32768 x97.left.right.right = true := by decide +kernel
theorem x97LRLL_head : rootCheck sector97.left 65536 16384 x97.left.right.left.left = true := by decide +kernel
theorem tiles113B_ok : tiles113B.ok sector113 131072 0 131072 x113.right y113.left = true := by decide +kernel
theorem x81LRLR_head : rootCheck sector81.left 81920 16384 x81.left.right.left.right = true := by decide +kernel
theorem x65_head : rootCheck sector65.left 0 262144 x65 = true := by decide +kernel
theorem x65LRL_head : rootCheck sector65.left 65536 32768 x65.left.right.left = true := by decide +kernel
theorem tiles145AAAAB_ok : tiles145AAAAB.ok sector145 8192 0 8192 x145.left.left.left.left.right y145.left.left.left.left.left = true := by decide +kernel
theorem x33LR_head : rootCheck sector33.left 65536 65536 x33.left.right = true := by decide +kernel
theorem tiles145C_ok : tiles145C.ok sector145 131072 131072 131072 x145.right y145.right = true := by decide +kernel
theorem tiles97ABAC_ok : tiles97ABAC.ok sector97 81920 0 16384 x97.left.right.left.right y97.left.left.left.left = true := by decide +kernel
theorem tiles81ABCC_ok : tiles81ABCC.ok sector81 114688 0 16384 x81.left.right.right.right y81.left.left.left.left = true := by decide +kernel
theorem tiles65AC_ok : tiles65AC.ok sector65 65536 65536 65536 x65.left.right y65.left.right = true := by decide +kernel
theorem tiles17C_ok : tiles17C.ok sector17 131072 131072 131072 x17.right y17.right = true := by decide +kernel
theorem tiles145AABBC_ok : tiles145AABBC.ok sector145 40960 16384 8192 x145.left.left.right.left.right y145.left.left.left.right.left = true := by decide +kernel
theorem tiles129AABC_ok : tiles129AABC.ok sector129 49152 0 16384 x129.left.left.right.right y129.left.left.left.left = true := by decide +kernel
theorem tiles113ABBCC_ok : tiles113ABBCC.ok sector113 90112 32768 8192 x113.left.right.left.right.right y113.left.left.right.left.left = true := by decide +kernel
theorem tiles113AAABC_ok : tiles113AAABC.ok sector113 24576 0 8192 x113.left.left.left.right.right y113.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
