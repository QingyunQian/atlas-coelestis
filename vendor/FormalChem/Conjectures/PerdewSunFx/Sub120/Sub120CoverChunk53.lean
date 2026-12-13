import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y145LLRRL_ok : y145.left.left.right.right.left.ok sub120Knots samples sector145.right 49152 8192 = true := by decide +kernel
theorem y97LLLLRL_ok : y97.left.left.left.left.right.left.ok sub120Knots samples sector97.right 8192 4096 = true := by decide +kernel
theorem x145LLRRLL_ok : x145.left.left.right.right.left.left.ok sub120Knots samples sector145.left 49152 4096 = true := by decide +kernel
theorem x113LRR_ok : x113.left.right.right.ok sub120Knots samples sector113.left 98304 32768 = true := by decide +kernel
theorem x113LLLRLL_ok : x113.left.left.left.right.left.left.ok sub120Knots samples sector113.left 16384 4096 = true := by decide +kernel
theorem y145LLLLL_ok : y145.left.left.left.left.left.ok sub120Knots samples sector145.right 0 8192 = true := by decide +kernel
theorem x145LLLRRL_ok : x145.left.left.left.right.right.left.ok sub120Knots samples sector145.left 24576 4096 = true := by decide +kernel
theorem x129LRLLR_ok : x129.left.right.left.left.right.ok sub120Knots samples sector129.left 73728 8192 = true := by decide +kernel
theorem x81LLL_ok : x81.left.left.left.ok sub120Knots samples sector81.left 0 32768 = true := by decide +kernel
theorem x113LLRLL_ok : x113.left.left.right.left.left.ok sub120Knots samples sector113.left 32768 8192 = true := by decide +kernel
theorem x97LRRLL_ok : x97.left.right.right.left.left.ok sub120Knots samples sector97.left 98304 8192 = true := by decide +kernel
theorem x97LRLLR_ok : x97.left.right.left.left.right.ok sub120Knots samples sector97.left 73728 8192 = true := by decide +kernel
theorem x81LRLRR_ok : x81.left.right.left.right.right.ok sub120Knots samples sector81.left 90112 8192 = true := by decide +kernel
theorem x161LLLLLLLR_ok : x161.left.left.left.left.left.left.left.right.ok sub120Knots samples sector161.left 1024 1024 = true := by decide +kernel
theorem sector49_ok : sector49.ok ends = true := by decide +kernel
theorem sector129_ok : sector129.ok ends = true := by decide +kernel
theorem x97LRRLR_ok : x97.left.right.right.left.right.ok sub120Knots samples sector97.left 106496 8192 = true := by decide +kernel
theorem x161LLLLRLL_ok : x161.left.left.left.left.right.left.left.ok sub120Knots samples sector161.left 8192 2048 = true := by decide +kernel
theorem y97LLLLL_ok : y97.left.left.left.left.left.ok sub120Knots samples sector97.right 0 8192 = true := by decide +kernel
theorem x17L_ok : x17.left.ok sub120Knots samples sector17.left 0 131072 = true := by decide +kernel
theorem x65LLL_ok : x65.left.left.left.ok sub120Knots samples sector65.left 0 32768 = true := by decide +kernel
theorem tiles161AAACAB_ok : tiles161AAACAB.ok sector161 20480 16384 4096 x161.left.left.left.right.left.right y161.left.left.left.right.left.left = true := by decide +kernel
theorem tiles129AAAC_ok : tiles129AAAC.ok sector129 16384 16384 16384 x129.left.left.left.right y129.left.left.left.right = true := by decide +kernel
theorem tiles161AAACC_ok : tiles161AAACC.ok sector161 24576 24576 8192 x161.left.left.left.right.right y161.left.left.left.right.right = true := by decide +kernel
theorem tiles145AACBD_ok : tiles145AACBD.ok sector145 57344 40960 8192 x145.left.left.right.right.right y145.left.left.right.left.right = true := by decide +kernel
theorem tiles81ABCBB_ok : tiles81ABCBB.ok sector81 98304 24576 8192 x81.left.right.right.left.left y81.left.left.left.right.right = true := by decide +kernel
theorem tiles17A_ok : tiles17A.ok sector17 0 0 131072 x17.left y17.left = true := by decide +kernel
theorem y161LLRLL_head : rootCheck sector161.right 32768 8192 y161.left.left.right.left.left = true := by decide +kernel
theorem y145_head : rootCheck sector145.right 0 262144 y145 = true := by decide +kernel
theorem y145LLLL_head : rootCheck sector145.right 0 16384 y145.left.left.left.left = true := by decide +kernel
theorem y129LLLR_head : rootCheck sector129.right 16384 16384 y129.left.left.left.right = true := by decide +kernel
theorem x161LLRR_head : rootCheck sector161.left 49152 16384 x161.left.left.right.right = true := by decide +kernel
theorem x161LLLLRRL_head : rootCheck sector161.left 12288 2048 x161.left.left.left.left.right.right.left = true := by decide +kernel
theorem y113L_head : rootCheck sector113.right 0 131072 y113.left = true := by decide +kernel
theorem y113LLL_head : rootCheck sector113.right 0 32768 y113.left.left.left = true := by decide +kernel
theorem x145LL_head : rootCheck sector145.left 0 65536 x145.left.left = true := by decide +kernel
theorem x145LLLLRR_head : rootCheck sector145.left 12288 4096 x145.left.left.left.left.right.right = true := by decide +kernel
theorem x129LRL_head : rootCheck sector129.left 65536 32768 x129.left.right.left = true := by decide +kernel
theorem tiles97ABAD_ok : tiles97ABAD.ok sector97 81920 16384 16384 x97.left.right.left.right y97.left.left.left.right = true := by decide +kernel
theorem y65L_head : rootCheck sector65.right 0 131072 y65.left = true := by decide +kernel
theorem x113_head : rootCheck sector113.left 0 262144 x113 = true := by decide +kernel
theorem x113LLL_head : rootCheck sector113.left 0 32768 x113.left.left.left = true := by decide +kernel
theorem tiles145ABBD_ok : tiles145ABBD.ok sector145 81920 49152 16384 x145.left.right.left.right y145.left.left.right.right = true := by decide +kernel
theorem x97LLL_head : rootCheck sector97.left 0 32768 x97.left.left.left = true := by decide +kernel
theorem y49LL_head : rootCheck sector49.right 0 65536 y49.left.left = true := by decide +kernel
theorem x81_head : rootCheck sector81.left 0 262144 x81 = true := by decide +kernel
theorem x81LLR_head : rootCheck sector81.left 32768 32768 x81.left.left.right = true := by decide +kernel
theorem tiles145B_ok : tiles145B.ok sector145 131072 0 131072 x145.right y145.left = true := by decide +kernel
theorem x49LRR_head : rootCheck sector49.left 98304 32768 x49.left.right.right = true := by decide +kernel
theorem tiles145ABBA_ok : tiles145ABBA.ok sector145 65536 32768 16384 x145.left.right.left.left y145.left.left.right.left = true := by decide +kernel
theorem tiles129AAABBB_ok : tiles129AAABBB.ok sector129 16384 12288 4096 x129.left.left.left.right.left.left y129.left.left.left.left.right.right = true := by decide +kernel
theorem tiles97AAC_ok : tiles97AAC.ok sector97 32768 32768 32768 x97.left.left.right y97.left.left.right = true := by decide +kernel
theorem tiles81ABCA_ok : tiles81ABCA.ok sector81 98304 0 16384 x81.left.right.right.left y81.left.left.left.left = true := by decide +kernel
theorem tiles65AAC_ok : tiles65AAC.ok sector65 32768 32768 32768 x65.left.left.right y65.left.left.right = true := by decide +kernel
theorem tiles145ABBC_ok : tiles145ABBC.ok sector145 81920 32768 16384 x145.left.right.left.right y145.left.left.right.left = true := by decide +kernel
theorem tiles145AAAACC_ok : tiles145AAAACC.ok sector145 12288 12288 4096 x145.left.left.left.left.right.right y145.left.left.left.left.right.right = true := by decide +kernel
theorem tiles129AAABC_ok : tiles129AAABC.ok sector129 24576 0 8192 x129.left.left.left.right.right y129.left.left.left.left.left = true := by decide +kernel
theorem tiles113ABBAB_ok : tiles113ABBAB.ok sector113 65536 40960 8192 x113.left.right.left.left.left y113.left.left.right.left.right = true := by decide +kernel
theorem y97R_ok : y97.right.ok sub120Knots samples sector97.right 131072 131072 = true := by decide +kernel
theorem y49R_ok : y49.right.ok sub120Knots samples sector49.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
