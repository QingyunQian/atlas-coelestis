import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y161LLLLRR_ok : y161.left.left.left.left.right.right.ok sub120Knots samples sector161.right 12288 4096 = true := by decide +kernel
theorem y161LLLLRLRR_ok : y161.left.left.left.left.right.left.right.right.ok sub120Knots samples sector161.right 11264 1024 = true := by decide +kernel
theorem x129LLLL_ok : x129.left.left.left.left.ok sub120Knots samples sector129.left 0 16384 = true := by decide +kernel
theorem y113LLRLR_ok : y113.left.left.right.left.right.ok sub120Knots samples sector113.right 40960 8192 = true := by decide +kernel
theorem x113LLLRR_ok : x113.left.left.left.right.right.ok sub120Knots samples sector113.left 24576 8192 = true := by decide +kernel
theorem y145LLLRLR_ok : y145.left.left.left.right.left.right.ok sub120Knots samples sector145.right 20480 4096 = true := by decide +kernel
theorem x145LLRRR_ok : x145.left.left.right.right.right.ok sub120Knots samples sector145.left 57344 8192 = true := by decide +kernel
theorem y97LLLRL_ok : y97.left.left.left.right.left.ok sub120Knots samples sector97.right 16384 8192 = true := by decide +kernel
theorem x113LRLLR_ok : x113.left.right.left.left.right.ok sub120Knots samples sector113.left 73728 8192 = true := by decide +kernel
theorem y81LLR_ok : y81.left.left.right.ok sub120Knots samples sector81.right 32768 32768 = true := by decide +kernel
theorem x81R_ok : x81.right.ok sub120Knots samples sector81.left 131072 131072 = true := by decide +kernel
theorem x97LRLLL_ok : x97.left.right.left.left.left.ok sub120Knots samples sector97.left 65536 8192 = true := by decide +kernel
theorem x81LLRR_ok : x81.left.left.right.right.ok sub120Knots samples sector81.left 49152 16384 = true := by decide +kernel
theorem x97LLLRRR_ok : x97.left.left.left.right.right.right.ok sub120Knots samples sector97.left 28672 4096 = true := by decide +kernel
theorem x129LLLRLR_ok : x129.left.left.left.right.left.right.ok sub120Knots samples sector129.left 20480 4096 = true := by decide +kernel
theorem x65LRLR_ok : x65.left.right.left.right.ok sub120Knots samples sector65.left 81920 16384 = true := by decide +kernel
theorem x49LRRR_ok : x49.left.right.right.right.ok sub120Knots samples sector49.left 114688 16384 = true := by decide +kernel
theorem x145R_ok : x145.right.ok sub120Knots samples sector145.left 131072 131072 = true := by decide +kernel
theorem x33LRR_ok : x33.left.right.right.ok sub120Knots samples sector33.left 98304 32768 = true := by decide +kernel
theorem tiles97AAABD_ok : tiles97AAABD.ok sector97 24576 8192 8192 x97.left.left.left.right.right y97.left.left.left.left.right = true := by decide +kernel
theorem y161R_ok : y161.right.ok sub120Knots samples sector161.right 131072 131072 = true := by decide +kernel
theorem tiles113ABBAC_ok : tiles113ABBAC.ok sector113 73728 32768 8192 x113.left.right.left.left.right y113.left.left.right.left.left = true := by decide +kernel
theorem y97LR_ok : y97.left.right.ok sub120Knots samples sector97.right 65536 65536 = true := by decide +kernel
theorem tiles161AACAA_ok : tiles161AACAA.ok sector161 32768 32768 8192 x161.left.left.right.left.left y161.left.left.right.left.left = true := by decide +kernel
theorem tiles161AC_ok : tiles161AC.ok sector161 65536 65536 65536 x161.left.right y161.left.right = true := by decide +kernel
theorem tiles113ABBAA_ok : tiles113ABBAA.ok sector113 65536 32768 8192 x113.left.right.left.left.left y113.left.left.right.left.left = true := by decide +kernel
theorem tiles49AA_ok : tiles49AA.ok sector49 0 0 65536 x49.left.left y49.left.left = true := by decide +kernel
theorem y161LLR_head : rootCheck sector161.right 32768 32768 y161.left.left.right = true := by decide +kernel
theorem y161LLLLRLR_head : rootCheck sector161.right 10240 2048 y161.left.left.left.left.right.left.right = true := by decide +kernel
theorem y145LLRLL_head : rootCheck sector145.right 32768 8192 y145.left.left.right.left.left = true := by decide +kernel
theorem y129LL_head : rootCheck sector129.right 0 65536 y129.left.left = true := by decide +kernel
theorem x161LR_head : rootCheck sector161.left 65536 65536 x161.left.right = true := by decide +kernel
theorem x161LLLRL_head : rootCheck sector161.left 16384 8192 x161.left.left.left.right.left = true := by decide +kernel
theorem tiles49B_ok : tiles49B.ok sector49 131072 0 131072 x49.right y49.left = true := by decide +kernel
theorem x145LRL_head : rootCheck sector145.left 65536 32768 x145.left.right.left = true := by decide +kernel
theorem x145LLLL_head : rootCheck sector145.left 0 16384 x145.left.left.left.left = true := by decide +kernel
theorem y97LLL_head : rootCheck sector97.right 0 32768 y97.left.left.left = true := by decide +kernel
theorem x129_head : rootCheck sector129.left 0 262144 x129 = true := by decide +kernel
theorem x129LLLR_head : rootCheck sector129.left 16384 16384 x129.left.left.left.right = true := by decide +kernel
theorem y81LLLL_head : rootCheck sector81.right 0 16384 y81.left.left.left.left = true := by decide +kernel
theorem x113LL_head : rootCheck sector113.left 0 65536 x113.left.left = true := by decide +kernel
theorem tiles145AC_ok : tiles145AC.ok sector145 65536 65536 65536 x145.left.right y145.left.right = true := by decide +kernel
theorem x97LR_head : rootCheck sector97.left 65536 65536 x97.left.right = true := by decide +kernel
theorem x97LRLR_head : rootCheck sector97.left 81920 16384 x97.left.right.left.right = true := by decide +kernel
theorem tiles97AABB_ok : tiles97AABB.ok sector97 32768 16384 16384 x97.left.left.right.left y97.left.left.left.right = true := by decide +kernel
theorem x81LRL_head : rootCheck sector81.left 65536 32768 x81.left.right.left = true := by decide +kernel
theorem tiles129B_ok : tiles129B.ok sector129 131072 0 131072 x129.right y129.left = true := by decide +kernel
theorem tiles33AA_ok : tiles33AA.ok sector33 0 0 65536 x33.left.left y33.left.left = true := by decide +kernel
theorem x49LR_head : rootCheck sector49.left 65536 65536 x49.left.right = true := by decide +kernel
theorem x33L_head : rootCheck sector33.left 0 131072 x33.left = true := by decide +kernel
theorem tiles97ABABA_ok : tiles97ABABA.ok sector97 65536 16384 8192 x97.left.right.left.left.left y97.left.left.left.right.left = true := by decide +kernel
theorem tiles97ABC_ok : tiles97ABC.ok sector97 98304 0 32768 x97.left.right.right y97.left.left.left = true := by decide +kernel
theorem tiles81ABCD_ok : tiles81ABCD.ok sector81 114688 16384 16384 x81.left.right.right.right y81.left.left.left.right = true := by decide +kernel
theorem tiles65C_ok : tiles65C.ok sector65 131072 131072 131072 x65.right y65.right = true := by decide +kernel
theorem tiles33AC_ok : tiles33AC.ok sector33 65536 65536 65536 x33.left.right y33.left.right = true := by decide +kernel
theorem tiles145AABC_ok : tiles145AABC.ok sector145 49152 0 16384 x145.left.left.right.right y145.left.left.left.left = true := by decide +kernel
theorem tiles129ABA_ok : tiles129ABA.ok sector129 65536 0 32768 x129.left.right.left y129.left.left.left = true := by decide +kernel
theorem tiles113ABBD_ok : tiles113ABBD.ok sector113 81920 49152 16384 x113.left.right.left.right y113.left.left.right.right = true := by decide +kernel
theorem tiles113AAAC_ok : tiles113AAAC.ok sector113 16384 16384 16384 x113.left.left.left.right y113.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
