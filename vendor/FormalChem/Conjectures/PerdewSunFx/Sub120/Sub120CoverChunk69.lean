import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y145LLLLRLRL_ok : y145.left.left.left.left.right.left.right.left.ok sub120Knots samples sector145.right 10240 1024 = true := by decide +kernel
theorem y161LR_ok : y161.left.right.ok sub120Knots samples sector161.right 65536 65536 = true := by decide +kernel
theorem y81LLLR_ok : y81.left.left.left.right.ok sub120Knots samples sector81.right 16384 16384 = true := by decide +kernel
theorem y161LLRRR_ok : y161.left.left.right.right.right.ok sub120Knots samples sector161.right 57344 8192 = true := by decide +kernel
theorem y113LLRLL_ok : y113.left.left.right.left.left.ok sub120Knots samples sector113.right 32768 8192 = true := by decide +kernel
theorem y129LLRLR_ok : y129.left.left.right.left.right.ok sub120Knots samples sector129.right 40960 8192 = true := by decide +kernel
theorem x145LLLLL_ok : x145.left.left.left.left.left.ok sub120Knots samples sector145.left 0 8192 = true := by decide +kernel
theorem x129LRLLL_ok : x129.left.right.left.left.left.ok sub120Knots samples sector129.left 65536 8192 = true := by decide +kernel
theorem x113LLLRLRR_ok : x113.left.left.left.right.left.right.right.ok sub120Knots samples sector113.left 22528 2048 = true := by decide +kernel
theorem x161LLLLRRR_ok : x161.left.left.left.left.right.right.right.ok sub120Knots samples sector161.left 14336 2048 = true := by decide +kernel
theorem x97LRLRL_ok : x97.left.right.left.right.left.ok sub120Knots samples sector97.left 81920 8192 = true := by decide +kernel
theorem x129LRR_ok : x129.left.right.right.ok sub120Knots samples sector129.left 98304 32768 = true := by decide +kernel
theorem x81LRRLL_ok : x81.left.right.right.left.left.ok sub120Knots samples sector81.left 98304 8192 = true := by decide +kernel
theorem x161LLLLLLR_ok : x161.left.left.left.left.left.left.right.ok sub120Knots samples sector161.left 2048 2048 = true := by decide +kernel
theorem sector65_ok : sector65.ok ends = true := by decide +kernel
theorem sector161_ok : sector161.ok ends = true := by decide +kernel
theorem x145LRR_ok : x145.left.right.right.ok sub120Knots samples sector145.left 98304 32768 = true := by decide +kernel
theorem x49LRRL_ok : x49.left.right.right.left.ok sub120Knots samples sector49.left 98304 16384 = true := by decide +kernel
theorem y113LR_ok : y113.left.right.ok sub120Knots samples sector113.right 65536 65536 = true := by decide +kernel
theorem x161R_ok : x161.right.ok sub120Knots samples sector161.left 131072 131072 = true := by decide +kernel
theorem tiles145AAAB_ok : tiles145AAAB.ok sector145 16384 0 16384 x145.left.left.left.right y145.left.left.left.left = true := by decide +kernel
theorem tiles113ABBCD_ok : tiles113ABBCD.ok sector113 90112 40960 8192 x113.left.right.left.right.right y113.left.left.right.left.right = true := by decide +kernel
theorem tiles113ABD_ok : tiles113ABD.ok sector113 98304 32768 32768 x113.left.right.right y113.left.left.right = true := by decide +kernel
theorem tiles161AACB_ok : tiles161AACB.ok sector161 49152 32768 16384 x161.left.left.right.right y161.left.left.right.left = true := by decide +kernel
theorem tiles145AAAACBB_ok : tiles145AAAACBB.ok sector145 12288 10240 2048 x145.left.left.left.left.right.right.left y145.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles81AAA_ok : tiles81AAA.ok sector81 0 0 32768 x81.left.left.left y81.left.left.left = true := by decide +kernel
theorem tiles129ABBAD_ok : tiles129ABBAD.ok sector129 73728 40960 8192 x129.left.right.left.left.right y129.left.left.right.left.right = true := by decide +kernel
theorem y161LLL_head : rootCheck sector161.right 0 32768 y161.left.left.left = true := by decide +kernel
theorem y145L_head : rootCheck sector145.right 0 131072 y145.left = true := by decide +kernel
theorem y145LLLLR_head : rootCheck sector145.right 8192 8192 y145.left.left.left.left.right = true := by decide +kernel
theorem y129LLLL_head : rootCheck sector129.right 0 16384 y129.left.left.left.left = true := by decide +kernel
theorem x161LLRRL_head : rootCheck sector161.left 49152 8192 x161.left.left.right.right.left = true := by decide +kernel
theorem x161LLLLRL_head : rootCheck sector161.left 8192 4096 x161.left.left.left.left.right.left = true := by decide +kernel
theorem y113LL_head : rootCheck sector113.right 0 65536 y113.left.left = true := by decide +kernel
theorem y113LLLR_head : rootCheck sector113.right 16384 16384 y113.left.left.left.right = true := by decide +kernel
theorem x145LLR_head : rootCheck sector145.left 32768 32768 x145.left.left.right = true := by decide +kernel
theorem x145LLLLRRR_head : rootCheck sector145.left 14336 2048 x145.left.left.left.left.right.right.right = true := by decide +kernel
theorem x129LRLL_head : rootCheck sector129.left 65536 16384 x129.left.right.left.left = true := by decide +kernel
theorem tiles33B_ok : tiles33B.ok sector33 131072 0 131072 x33.right y33.left = true := by decide +kernel
theorem y65LL_head : rootCheck sector65.right 0 65536 y65.left.left = true := by decide +kernel
theorem x113L_head : rootCheck sector113.left 0 131072 x113.left = true := by decide +kernel
theorem x113LLLR_head : rootCheck sector113.left 16384 16384 x113.left.left.left.right = true := by decide +kernel
theorem tiles129AABD_ok : tiles129AABD.ok sector129 49152 16384 16384 x129.left.left.right.right y129.left.left.left.right = true := by decide +kernel
theorem x97LLLR_head : rootCheck sector97.left 16384 16384 x97.left.left.left.right = true := by decide +kernel
theorem y49LLL_head : rootCheck sector49.right 0 32768 y49.left.left.left = true := by decide +kernel
theorem x81L_head : rootCheck sector81.left 0 131072 x81.left = true := by decide +kernel
theorem x81LLRL_head : rootCheck sector81.left 32768 16384 x81.left.left.right.left = true := by decide +kernel
theorem tiles129ABBAA_ok : tiles129ABBAA.ok sector129 65536 32768 8192 x129.left.right.left.left.left y129.left.left.right.left.left = true := by decide +kernel
theorem x49LRL_head : rootCheck sector49.left 65536 32768 x49.left.right.left = true := by decide +kernel
theorem tiles161C_ok : tiles161C.ok sector161 131072 131072 131072 x161.right y161.right = true := by decide +kernel
theorem x17_head : rootCheck sector17.left 0 262144 x17 = true := by decide +kernel
theorem tiles97ABDD_ok : tiles97ABDD.ok sector97 114688 49152 16384 x97.left.right.right.right y97.left.left.right.right = true := by decide +kernel
theorem tiles81C_ok : tiles81C.ok sector81 131072 131072 131072 x81.right y81.right = true := by decide +kernel
theorem tiles81AAC_ok : tiles81AAC.ok sector81 32768 32768 32768 x81.left.left.right y81.left.left.right = true := by decide +kernel
theorem tiles49ABB_ok : tiles49ABB.ok sector49 65536 32768 32768 x49.left.right.left y49.left.left.right = true := by decide +kernel
theorem tiles145AACBC_ok : tiles145AACBC.ok sector145 57344 32768 8192 x145.left.left.right.right.right y145.left.left.right.left.left = true := by decide +kernel
theorem tiles129ABBC_ok : tiles129ABBC.ok sector129 81920 32768 16384 x129.left.right.left.right y129.left.left.right.left = true := by decide +kernel
theorem tiles113AC_ok : tiles113AC.ok sector113 65536 65536 65536 x113.left.right y113.left.right = true := by decide +kernel
theorem tiles113AABBD_ok : tiles113AABBD.ok sector113 40960 24576 8192 x113.left.left.right.left.right y113.left.left.left.right.right = true := by decide +kernel
theorem y49LR_ok : y49.left.right.ok sub120Knots samples sector49.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
