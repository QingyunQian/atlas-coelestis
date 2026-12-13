import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x145LRLLL_ok : x145.left.right.left.left.left.ok sub120Knots samples sector145.left 65536 8192 = true := by decide +kernel
theorem x161LLRLLR_ok : x161.left.left.right.left.left.right.ok sub120Knots samples sector161.left 36864 4096 = true := by decide +kernel
theorem y129LLRR_ok : y129.left.left.right.right.ok sub120Knots samples sector129.right 49152 16384 = true := by decide +kernel
theorem y145LLRLR_ok : y145.left.left.right.left.right.ok sub120Knots samples sector145.right 40960 8192 = true := by decide +kernel
theorem y113LLLLRLR_ok : y113.left.left.left.left.right.left.right.ok sub120Knots samples sector113.right 10240 2048 = true := by decide +kernel
theorem y129LLLLRLL_ok : y129.left.left.left.left.right.left.left.ok sub120Knots samples sector129.right 8192 2048 = true := by decide +kernel
theorem y145LLRLLL_ok : y145.left.left.right.left.left.left.ok sub120Knots samples sector145.right 32768 4096 = true := by decide +kernel
theorem y129LLLLL_ok : y129.left.left.left.left.left.ok sub120Knots samples sector129.right 0 8192 = true := by decide +kernel
theorem x129LLRLR_ok : x129.left.left.right.left.right.ok sub120Knots samples sector129.left 40960 8192 = true := by decide +kernel
theorem x113LLRRR_ok : x113.left.left.right.right.right.ok sub120Knots samples sector113.left 57344 8192 = true := by decide +kernel
theorem x65R_ok : x65.right.ok sub120Knots samples sector65.left 131072 131072 = true := by decide +kernel
theorem y145LLLLRR_ok : y145.left.left.left.left.right.right.ok sub120Knots samples sector145.right 12288 4096 = true := by decide +kernel
theorem x81LRRR_ok : x81.left.right.right.right.ok sub120Knots samples sector81.left 114688 16384 = true := by decide +kernel
theorem y145LLLLRLRR_ok : y145.left.left.left.left.right.left.right.right.ok sub120Knots samples sector145.right 11264 1024 = true := by decide +kernel
theorem y113LLRR_ok : y113.left.left.right.right.ok sub120Knots samples sector113.right 49152 16384 = true := by decide +kernel
theorem sector113_ok : sector113.ok ends = true := by decide +kernel
theorem x97LLLRRLR_ok : x97.left.left.left.right.right.left.right.ok sub120Knots samples sector97.left 26624 2048 = true := by decide +kernel
theorem x161LLLLLR_ok : x161.left.left.left.left.left.right.ok sub120Knots samples sector161.left 4096 4096 = true := by decide +kernel
theorem x161LRR_ok : x161.left.right.right.ok sub120Knots samples sector161.left 98304 32768 = true := by decide +kernel
theorem tiles161AAAACB_ok : tiles161AAAACB.ok sector161 12288 8192 4096 x161.left.left.left.left.right.right y161.left.left.left.left.right.left = true := by decide +kernel
theorem x33LL_ok : x33.left.left.ok sub120Knots samples sector33.left 0 65536 = true := by decide +kernel
theorem tiles145ABBBA_ok : tiles145ABBBA.ok sector145 65536 49152 8192 x145.left.right.left.left.left y145.left.left.right.right.left = true := by decide +kernel
theorem tiles161AAACAA_ok : tiles161AAACAA.ok sector161 16384 16384 4096 x161.left.left.left.right.left.left y161.left.left.left.right.left.left = true := by decide +kernel
theorem tiles33AB_ok : tiles33AB.ok sector33 65536 0 65536 x33.left.right y33.left.left = true := by decide +kernel
theorem tiles129AAABBD_ok : tiles129AAABBD.ok sector129 20480 12288 4096 x129.left.left.left.right.left.right y129.left.left.left.left.right.right = true := by decide +kernel
theorem y49LLR_ok : y49.left.left.right.ok sub120Knots samples sector49.right 32768 32768 = true := by decide +kernel
theorem tiles113AABDB_ok : tiles113AABDB.ok sector113 49152 24576 8192 x113.left.left.right.right.left y113.left.left.left.right.right = true := by decide +kernel
theorem y161LLLR_head : rootCheck sector161.right 16384 16384 y161.left.left.left.right = true := by decide +kernel
theorem y145LL_head : rootCheck sector145.right 0 65536 y145.left.left = true := by decide +kernel
theorem y145LLLLRL_head : rootCheck sector145.right 8192 4096 y145.left.left.left.left.right.left = true := by decide +kernel
theorem y129LLLLR_head : rootCheck sector129.right 8192 8192 y129.left.left.left.left.right = true := by decide +kernel
theorem x161LLRL_head : rootCheck sector161.left 32768 16384 x161.left.left.right.left = true := by decide +kernel
theorem x161LLLLRLR_head : rootCheck sector161.left 10240 2048 x161.left.left.left.left.right.left.right = true := by decide +kernel
theorem y113LLR_head : rootCheck sector113.right 32768 32768 y113.left.left.right = true := by decide +kernel
theorem y113LLLL_head : rootCheck sector113.right 0 16384 y113.left.left.left.left = true := by decide +kernel
theorem x145LLRR_head : rootCheck sector145.left 49152 16384 x145.left.left.right.right = true := by decide +kernel
theorem tiles81B_ok : tiles81B.ok sector81 131072 0 131072 x81.right y81.left = true := by decide +kernel
theorem x129LL_head : rootCheck sector129.left 0 65536 x129.left.left = true := by decide +kernel
theorem y81LR_ok : y81.left.right.ok sub120Knots samples sector81.right 65536 65536 = true := by decide +kernel
theorem y81LLL_head : rootCheck sector81.right 0 32768 y81.left.left.left = true := by decide +kernel
theorem x113LRLL_head : rootCheck sector113.left 65536 16384 x113.left.right.left.left = true := by decide +kernel
theorem tiles161AAAB_ok : tiles161AAAB.ok sector161 16384 0 16384 x161.left.left.left.right y161.left.left.left.left = true := by decide +kernel
theorem x97L_head : rootCheck sector97.left 0 131072 x97.left = true := by decide +kernel
theorem x97LRL_head : rootCheck sector97.left 65536 32768 x97.left.right.left = true := by decide +kernel
theorem x97LLLRRL_head : rootCheck sector97.left 24576 4096 x97.left.left.left.right.right.left = true := by decide +kernel
theorem x81LRRL_head : rootCheck sector81.left 98304 16384 x81.left.right.right.left = true := by decide +kernel
theorem tiles161AACCA_ok : tiles161AACCA.ok sector161 49152 49152 8192 x161.left.left.right.right.left y161.left.left.right.right.left = true := by decide +kernel
theorem tiles81AABC_ok : tiles81AABC.ok sector81 49152 0 16384 x81.left.left.right.right y81.left.left.left.left = true := by decide +kernel
theorem x49L_head : rootCheck sector49.left 0 131072 x49.left = true := by decide +kernel
theorem x33_head : rootCheck sector33.left 0 262144 x33 = true := by decide +kernel
theorem tiles113AAABA_ok : tiles113AAABA.ok sector113 16384 0 8192 x113.left.left.left.right.left y113.left.left.left.left.left = true := by decide +kernel
theorem tiles97AAABC_ok : tiles97AAABC.ok sector97 24576 0 8192 x97.left.left.left.right.right y97.left.left.left.left.left = true := by decide +kernel
theorem tiles81ABAA_ok : tiles81ABAA.ok sector81 65536 0 16384 x81.left.right.left.left y81.left.left.left.left = true := by decide +kernel
theorem tiles49ABD_ok : tiles49ABD.ok sector49 98304 32768 32768 x49.left.right.right y49.left.left.right = true := by decide +kernel
theorem tiles145AACC_ok : tiles145AACC.ok sector145 49152 49152 16384 x145.left.left.right.right y145.left.left.right.right = true := by decide +kernel
theorem tiles129ABC_ok : tiles129ABC.ok sector129 98304 0 32768 x129.left.right.right y129.left.left.left = true := by decide +kernel
theorem tiles113C_ok : tiles113C.ok sector113 131072 131072 131072 x113.right y113.right = true := by decide +kernel
theorem tiles113AABC_ok : tiles113AABC.ok sector113 49152 0 16384 x113.left.left.right.right y113.left.left.left.left = true := by decide +kernel
theorem y65LR_ok : y65.left.right.ok sub120Knots samples sector65.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
