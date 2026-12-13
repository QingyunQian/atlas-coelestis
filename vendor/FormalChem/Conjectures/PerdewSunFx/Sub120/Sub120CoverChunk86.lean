import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x161LLRRLL_ok : x161.left.left.right.right.left.left.ok sub120Knots samples sector161.left 49152 4096 = true := by decide +kernel
theorem y161LLLLRLRL_ok : y161.left.left.left.left.right.left.right.left.ok sub120Knots samples sector161.right 10240 1024 = true := by decide +kernel
theorem x129LLLRLLL_ok : x129.left.left.left.right.left.left.left.ok sub120Knots samples sector129.left 16384 2048 = true := by decide +kernel
theorem x161LLLLLLLL_ok : x161.left.left.left.left.left.left.left.left.ok sub120Knots samples sector161.left 0 1024 = true := by decide +kernel
theorem y161LLLLRLL_ok : y161.left.left.left.left.right.left.left.ok sub120Knots samples sector161.right 8192 2048 = true := by decide +kernel
theorem y129LLLRL_ok : y129.left.left.left.right.left.ok sub120Knots samples sector129.right 16384 8192 = true := by decide +kernel
theorem y145LLRLLR_ok : y145.left.left.right.left.left.right.ok sub120Knots samples sector145.right 36864 4096 = true := by decide +kernel
theorem y145LR_ok : y145.left.right.ok sub120Knots samples sector145.right 65536 65536 = true := by decide +kernel
theorem x129LLRRR_ok : x129.left.left.right.right.right.ok sub120Knots samples sector129.left 57344 8192 = true := by decide +kernel
theorem y65LLLR_ok : y65.left.left.left.right.ok sub120Knots samples sector65.right 16384 16384 = true := by decide +kernel
theorem x97LLRLR_ok : x97.left.left.right.left.right.ok sub120Knots samples sector97.left 40960 8192 = true := by decide +kernel
theorem y49LLLL_ok : y49.left.left.left.left.ok sub120Knots samples sector49.right 0 16384 = true := by decide +kernel
theorem x81LRRLR_ok : x81.left.right.right.left.right.ok sub120Knots samples sector81.left 106496 8192 = true := by decide +kernel
theorem y129LLLLRR_ok : y129.left.left.left.left.right.right.ok sub120Knots samples sector129.right 12288 4096 = true := by decide +kernel
theorem sector97_ok : sector97.ok ends = true := by decide +kernel
theorem sector33_ok : sector33.ok ends = true := by decide +kernel
theorem x161LLRLLL_ok : x161.left.left.right.left.left.left.ok sub120Knots samples sector161.left 32768 4096 = true := by decide +kernel
theorem x81LLRLR_ok : x81.left.left.right.left.right.ok sub120Knots samples sector81.left 40960 8192 = true := by decide +kernel
theorem tiles161AAAACA_ok : tiles161AAAACA.ok sector161 8192 8192 4096 x161.left.left.left.left.right.left y161.left.left.left.left.right.left = true := by decide +kernel
theorem y17_ok : y17.ok sub120Knots samples sector17.right 0 262144 = true := by decide +kernel
theorem x97LLLL_ok : x97.left.left.left.left.ok sub120Knots samples sector97.left 0 16384 = true := by decide +kernel
theorem tiles145AAAACBA_ok : tiles145AAAACBA.ok sector145 12288 8192 2048 x145.left.left.left.left.right.right.left y145.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles97AABD_ok : tiles97AABD.ok sector97 49152 16384 16384 x97.left.left.right.right y97.left.left.left.right = true := by decide +kernel
theorem tiles129AABBD_ok : tiles129AABBD.ok sector129 40960 24576 8192 x129.left.left.right.left.right y129.left.left.left.right.right = true := by decide +kernel
theorem tiles145AACBA_ok : tiles145AACBA.ok sector145 49152 32768 8192 x145.left.left.right.right.left y145.left.left.right.left.left = true := by decide +kernel
theorem tiles161AAACB_ok : tiles161AAACB.ok sector161 24576 16384 8192 x161.left.left.left.right.right y161.left.left.left.right.left = true := by decide +kernel
theorem tiles97ABABD_ok : tiles97ABABD.ok sector97 73728 24576 8192 x97.left.right.left.left.right y97.left.left.left.right.right = true := by decide +kernel
theorem y161_head : rootCheck sector161.right 0 262144 y161 = true := by decide +kernel
theorem y161LLLL_head : rootCheck sector161.right 0 16384 y161.left.left.left.left = true := by decide +kernel
theorem y145LLR_head : rootCheck sector145.right 32768 32768 y145.left.left.right = true := by decide +kernel
theorem y145LLLLRLR_head : rootCheck sector145.right 10240 2048 y145.left.left.left.left.right.left.right = true := by decide +kernel
theorem y129LLLLRL_head : rootCheck sector129.right 8192 4096 y129.left.left.left.left.right.left = true := by decide +kernel
theorem x161LLRLL_head : rootCheck sector161.left 32768 8192 x161.left.left.right.left.left = true := by decide +kernel
theorem x161LLLLL_head : rootCheck sector161.left 0 8192 x161.left.left.left.left.left = true := by decide +kernel
theorem x145_head : rootCheck sector145.left 0 262144 x145 = true := by decide +kernel
theorem x145LLL_head : rootCheck sector145.left 0 32768 x145.left.left.left = true := by decide +kernel
theorem y97_head : rootCheck sector97.right 0 262144 y97 = true := by decide +kernel
theorem y97LLLR_head : rootCheck sector97.right 16384 16384 y97.left.left.left.right = true := by decide +kernel
theorem x129LLRR_head : rootCheck sector129.left 49152 16384 x129.left.left.right.right = true := by decide +kernel
theorem y81_head : rootCheck sector81.right 0 262144 y81 = true := by decide +kernel
theorem x113LR_head : rootCheck sector113.left 65536 65536 x113.left.right = true := by decide +kernel
theorem x113LLLRL_head : rootCheck sector113.left 16384 8192 x113.left.left.left.right.left = true := by decide +kernel
theorem tiles97AAABB_ok : tiles97AAABB.ok sector97 16384 8192 8192 x97.left.left.left.right.left y97.left.left.left.left.right = true := by decide +kernel
theorem x97LL_head : rootCheck sector97.left 0 65536 x97.left.left = true := by decide +kernel
theorem tiles113AABA_ok : tiles113AABA.ok sector113 32768 0 16384 x113.left.left.right.left y113.left.left.left.left = true := by decide +kernel
theorem x81LL_head : rootCheck sector81.left 0 65536 x81.left.left = true := by decide +kernel
theorem x65LRR_head : rootCheck sector65.left 98304 32768 x65.left.right.right = true := by decide +kernel
theorem tiles161AACCC_ok : tiles161AACCC.ok sector161 57344 57344 8192 x161.left.left.right.right.right y161.left.left.right.right.right = true := by decide +kernel
theorem tiles97AAAA_ok : tiles97AAAA.ok sector97 0 0 16384 x97.left.left.left.left y97.left.left.left.left = true := by decide +kernel
theorem tiles113AABDA_ok : tiles113AABDA.ok sector113 49152 16384 8192 x113.left.left.right.right.left y113.left.left.left.right.left = true := by decide +kernel
theorem tiles97AC_ok : tiles97AC.ok sector97 65536 65536 65536 x97.left.right y97.left.right = true := by decide +kernel
theorem tiles97AABC_ok : tiles97AABC.ok sector97 49152 0 16384 x97.left.left.right.right y97.left.left.left.left = true := by decide +kernel
theorem tiles81ABB_ok : tiles81ABB.ok sector81 65536 32768 32768 x81.left.right.left y81.left.left.right = true := by decide +kernel
theorem tiles49C_ok : tiles49C.ok sector49 131072 131072 131072 x49.right y49.right = true := by decide +kernel
theorem tiles145ABBBB_ok : tiles145ABBBB.ok sector145 65536 57344 8192 x145.left.right.left.left.left y145.left.left.right.right.right = true := by decide +kernel
theorem tiles145AAAACBC_ok : tiles145AAAACBC.ok sector145 14336 8192 2048 x145.left.left.left.left.right.right.right y145.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles129AAABBC_ok : tiles129AAABBC.ok sector129 20480 8192 4096 x129.left.left.left.right.left.right y129.left.left.left.left.right.left = true := by decide +kernel
theorem tiles113AAC_ok : tiles113AAC.ok sector113 32768 32768 32768 x113.left.left.right y113.left.left.right = true := by decide +kernel
theorem y81R_ok : y81.right.ok sub120Knots samples sector81.right 131072 131072 = true := by decide +kernel
theorem y129R_ok : y129.right.ok sub120Knots samples sector129.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
