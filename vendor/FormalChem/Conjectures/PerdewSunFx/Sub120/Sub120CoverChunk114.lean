import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x161LLLLRRLL_ok : x161.left.left.left.left.right.right.left.left.ok sub120Knots samples sector161.left 12288 1024 = true := by decide +kernel
theorem x161LRLL_ok : x161.left.right.left.left.ok sub120Knots samples sector161.left 65536 16384 = true := by decide +kernel
theorem y161LLRLLL_ok : y161.left.left.right.left.left.left.ok sub120Knots samples sector161.right 32768 4096 = true := by decide +kernel
theorem x113LLLRLRL_ok : x113.left.left.left.right.left.right.left.ok sub120Knots samples sector113.left 20480 2048 = true := by decide +kernel
theorem y145LLLRR_ok : y145.left.left.left.right.right.ok sub120Knots samples sector145.right 24576 8192 = true := by decide +kernel
theorem x145LRLLR_ok : x145.left.right.left.left.right.ok sub120Knots samples sector145.left 73728 8192 = true := by decide +kernel
theorem y113LLLRL_ok : y113.left.left.left.right.left.ok sub120Knots samples sector113.right 16384 8192 = true := by decide +kernel
theorem y97LLLRR_ok : y97.left.left.left.right.right.ok sub120Knots samples sector97.right 24576 8192 = true := by decide +kernel
theorem x129LLRRL_ok : x129.left.left.right.right.left.ok sub120Knots samples sector129.left 49152 8192 = true := by decide +kernel
theorem x113LRLRR_ok : x113.left.right.left.right.right.ok sub120Knots samples sector113.left 90112 8192 = true := by decide +kernel
theorem x65LLRL_ok : x65.left.left.right.left.ok sub120Knots samples sector65.left 32768 16384 = true := by decide +kernel
theorem x97LLRRL_ok : x97.left.left.right.right.left.ok sub120Knots samples sector97.left 49152 8192 = true := by decide +kernel
theorem x49R_ok : x49.right.ok sub120Knots samples sector49.left 131072 131072 = true := by decide +kernel
theorem y161LLLLLLLR_ok : y161.left.left.left.left.left.left.left.right.ok sub120Knots samples sector161.right 1024 1024 = true := by decide +kernel
theorem x113R_ok : x113.right.ok sub120Knots samples sector113.left 131072 131072 = true := by decide +kernel
theorem sector1_ok : sector1.ok ends = true := by decide +kernel
theorem x161LLLLRLRL_ok : x161.left.left.left.left.right.left.right.left.ok sub120Knots samples sector161.left 10240 1024 = true := by decide +kernel
theorem x49LRLL_ok : x49.left.right.left.left.ok sub120Knots samples sector49.left 65536 16384 = true := by decide +kernel
theorem x161LRLR_ok : x161.left.right.left.right.ok sub120Knots samples sector161.left 81920 16384 = true := by decide +kernel
theorem x145LLLLRL_ok : x145.left.left.left.left.right.left.ok sub120Knots samples sector145.left 8192 4096 = true := by decide +kernel
theorem y65LLR_ok : y65.left.left.right.ok sub120Knots samples sector65.right 32768 32768 = true := by decide +kernel
theorem tiles145AAACA_ok : tiles145AAACA.ok sector145 16384 16384 8192 x145.left.left.left.right.left y145.left.left.left.right.left = true := by decide +kernel
theorem tiles113AABBA_ok : tiles113AABBA.ok sector113 32768 16384 8192 x113.left.left.right.left.left y113.left.left.left.right.left = true := by decide +kernel
theorem tiles65ABA_ok : tiles65ABA.ok sector65 65536 0 32768 x65.left.right.left y65.left.left.left = true := by decide +kernel
theorem tiles97ABB_ok : tiles97ABB.ok sector97 65536 32768 32768 x97.left.right.left y97.left.left.right = true := by decide +kernel
theorem tiles161AAACAC_ok : tiles161AAACAC.ok sector161 20480 20480 4096 x161.left.left.left.right.left.right y161.left.left.left.right.left.right = true := by decide +kernel
theorem tiles161AAB_ok : tiles161AAB.ok sector161 32768 0 32768 x161.left.left.right y161.left.left.left = true := by decide +kernel
theorem y161LL_head : rootCheck sector161.right 0 65536 y161.left.left = true := by decide +kernel
theorem y161LLLLRL_head : rootCheck sector161.right 8192 4096 y161.left.left.left.left.right.left = true := by decide +kernel
theorem y145LLRL_head : rootCheck sector145.right 32768 16384 y145.left.left.right.left = true := by decide +kernel
theorem y129L_head : rootCheck sector129.right 0 131072 y129.left = true := by decide +kernel
theorem x161L_head : rootCheck sector161.left 0 131072 x161.left = true := by decide +kernel
theorem x161LLLR_head : rootCheck sector161.left 16384 16384 x161.left.left.left.right = true := by decide +kernel
theorem x161LLLLLLL_head : rootCheck sector161.left 0 2048 x161.left.left.left.left.left.left.left = true := by decide +kernel
theorem x145LR_head : rootCheck sector145.left 65536 65536 x145.left.right = true := by decide +kernel
theorem x145LLLRR_head : rootCheck sector145.left 24576 8192 x145.left.left.left.right.right = true := by decide +kernel
theorem y97LL_head : rootCheck sector97.right 0 65536 y97.left.left = true := by decide +kernel
theorem y97LLLLR_head : rootCheck sector97.right 8192 8192 y97.left.left.left.left.right = true := by decide +kernel
theorem x129LLL_head : rootCheck sector129.left 0 32768 x129.left.left.left = true := by decide +kernel
theorem y81LL_head : rootCheck sector81.right 0 65536 y81.left.left = true := by decide +kernel
theorem x113LRLR_head : rootCheck sector113.left 81920 16384 x113.left.right.left.right = true := by decide +kernel
theorem tiles161AACAC_ok : tiles161AACAC.ok sector161 40960 40960 8192 x161.left.left.right.left.right y161.left.left.right.left.right = true := by decide +kernel
theorem x97_head : rootCheck sector97.left 0 262144 x97 = true := by decide +kernel
theorem x97LRRL_head : rootCheck sector97.left 98304 16384 x97.left.right.right.left = true := by decide +kernel
theorem x97LLLRR_head : rootCheck sector97.left 24576 8192 x97.left.left.left.right.right = true := by decide +kernel
theorem x81LRR_head : rootCheck sector81.left 98304 32768 x81.left.right.right = true := by decide +kernel
theorem tiles97ABDC_ok : tiles97ABDC.ok sector97 114688 32768 16384 x97.left.right.right.right y97.left.left.right.left = true := by decide +kernel
theorem y1_ok : y1.ok sub120Knots samples sector1.right 0 262144 = true := by decide +kernel
theorem x49_head : rootCheck sector49.left 0 262144 x49 = true := by decide +kernel
theorem tiles145AACBB_ok : tiles145AACBB.ok sector145 49152 40960 8192 x145.left.left.right.right.left y145.left.left.right.left.right = true := by decide +kernel
theorem tiles97C_ok : tiles97C.ok sector97 131072 131072 131072 x97.right y97.right = true := by decide +kernel
theorem tiles97ABDB_ok : tiles97ABDB.ok sector97 98304 49152 16384 x97.left.right.right.left y97.left.left.right.right = true := by decide +kernel
theorem tiles81AC_ok : tiles81AC.ok sector81 65536 65536 65536 x81.left.right y81.left.right = true := by decide +kernel
theorem tiles81AABB_ok : tiles81AABB.ok sector81 32768 16384 16384 x81.left.left.right.left y81.left.left.left.right = true := by decide +kernel
theorem tiles33C_ok : tiles33C.ok sector33 131072 131072 131072 x33.right y33.right = true := by decide +kernel
theorem tiles145AABD_ok : tiles145AABD.ok sector145 49152 16384 16384 x145.left.left.right.right y145.left.left.left.right = true := by decide +kernel
theorem tiles129ABBAC_ok : tiles129ABBAC.ok sector129 73728 32768 8192 x129.left.right.left.left.right y129.left.left.right.left.left = true := by decide +kernel
theorem tiles113ABC_ok : tiles113ABC.ok sector113 98304 0 32768 x113.left.right.right y113.left.left.left = true := by decide +kernel
theorem tiles113AABBB_ok : tiles113AABBB.ok sector113 32768 24576 8192 x113.left.left.right.left.left y113.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
