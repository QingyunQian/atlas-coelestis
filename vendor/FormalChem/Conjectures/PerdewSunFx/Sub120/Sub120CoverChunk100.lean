import Conjectures.PerdewSunFx.Sub120.Sub120CoverData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x161LLRLR_ok : x161.left.left.right.left.right.ok sub120Knots samples sector161.left 40960 8192 = true := by decide +kernel
theorem x145LLLLRRRL_ok : x145.left.left.left.left.right.right.right.left.ok sub120Knots samples sector145.left 14336 1024 = true := by decide +kernel
theorem x161LLLLRLRR_ok : x161.left.left.left.left.right.left.right.right.ok sub120Knots samples sector161.left 11264 1024 = true := by decide +kernel
theorem x161LLLLRRLR_ok : x161.left.left.left.left.right.right.left.right.ok sub120Knots samples sector161.left 13312 1024 = true := by decide +kernel
theorem x145LLLRRR_ok : x145.left.left.left.right.right.right.ok sub120Knots samples sector145.left 28672 4096 = true := by decide +kernel
theorem x161LLLRR_ok : x161.left.left.left.right.right.ok sub120Knots samples sector161.left 24576 8192 = true := by decide +kernel
theorem y113LLLRR_ok : y113.left.left.left.right.right.ok sub120Knots samples sector113.right 24576 8192 = true := by decide +kernel
theorem x161LLLRLR_ok : x161.left.left.left.right.left.right.ok sub120Knots samples sector161.left 20480 4096 = true := by decide +kernel
theorem x129LLLRR_ok : x129.left.left.left.right.right.ok sub120Knots samples sector129.left 24576 8192 = true := by decide +kernel
theorem x113LLRLR_ok : x113.left.left.right.left.right.ok sub120Knots samples sector113.left 40960 8192 = true := by decide +kernel
theorem x129LLLRLLR_ok : x129.left.left.left.right.left.left.right.ok sub120Knots samples sector129.left 18432 2048 = true := by decide +kernel
theorem x145LLLLRRRR_ok : x145.left.left.left.left.right.right.right.right.ok sub120Knots samples sector145.left 15360 1024 = true := by decide +kernel
theorem x81LRLL_ok : x81.left.right.left.left.ok sub120Knots samples sector81.left 65536 16384 = true := by decide +kernel
theorem y97LLLLRR_ok : y97.left.left.left.left.right.right.ok sub120Knots samples sector97.right 12288 4096 = true := by decide +kernel
theorem x129R_ok : x129.right.ok sub120Knots samples sector129.left 131072 131072 = true := by decide +kernel
theorem x65LRRL_ok : x65.left.right.right.left.ok sub120Knots samples sector65.left 98304 16384 = true := by decide +kernel
theorem x65LLRR_ok : x65.left.left.right.right.ok sub120Knots samples sector65.left 49152 16384 = true := by decide +kernel
theorem y113LLLLL_ok : y113.left.left.left.left.left.ok sub120Knots samples sector113.right 0 8192 = true := by decide +kernel
theorem x33R_ok : x33.right.ok sub120Knots samples sector33.left 131072 131072 = true := by decide +kernel
theorem tiles161AAAAA_ok : tiles161AAAAA.ok sector161 0 0 8192 x161.left.left.left.left.left y161.left.left.left.left.left = true := by decide +kernel
theorem tiles113AAABBA_ok : tiles113AAABBA.ok sector113 16384 8192 4096 x113.left.left.left.right.left.left y113.left.left.left.left.right.left = true := by decide +kernel
theorem tiles49ABC_ok : tiles49ABC.ok sector49 98304 0 32768 x49.left.right.right y49.left.left.left = true := by decide +kernel
theorem tiles81AABA_ok : tiles81AABA.ok sector81 32768 0 16384 x81.left.left.right.left y81.left.left.left.left = true := by decide +kernel
theorem tiles129ABBD_ok : tiles129ABBD.ok sector129 81920 49152 16384 x129.left.right.left.right y129.left.left.right.right = true := by decide +kernel
theorem tiles161AB_ok : tiles161AB.ok sector161 65536 0 65536 x161.left.right y161.left.left = true := by decide +kernel
theorem tiles113ABBCB_ok : tiles113ABBCB.ok sector113 81920 40960 8192 x113.left.right.left.right.left y113.left.left.right.left.right = true := by decide +kernel
theorem tiles97ABABB_ok : tiles97ABABB.ok sector97 65536 24576 8192 x97.left.right.left.left.left y97.left.left.left.right.right = true := by decide +kernel
theorem y161L_head : rootCheck sector161.right 0 131072 y161.left = true := by decide +kernel
theorem y161LLLLR_head : rootCheck sector161.right 8192 8192 y161.left.left.left.left.right = true := by decide +kernel
theorem y145LLRR_head : rootCheck sector145.right 49152 16384 y145.left.left.right.right = true := by decide +kernel
theorem y129_head : rootCheck sector129.right 0 262144 y129 = true := by decide +kernel
theorem x161_head : rootCheck sector161.left 0 262144 x161 = true := by decide +kernel
theorem x161LLL_head : rootCheck sector161.left 0 32768 x161.left.left.left = true := by decide +kernel
theorem x161LLLLLL_head : rootCheck sector161.left 0 4096 x161.left.left.left.left.left.left = true := by decide +kernel
theorem x145L_head : rootCheck sector145.left 0 131072 x145.left = true := by decide +kernel
theorem x145LLLR_head : rootCheck sector145.left 16384 16384 x145.left.left.left.right = true := by decide +kernel
theorem y97L_head : rootCheck sector97.right 0 131072 y97.left = true := by decide +kernel
theorem y97LLLL_head : rootCheck sector97.right 0 16384 y97.left.left.left.left = true := by decide +kernel
theorem x129LLRL_head : rootCheck sector129.left 32768 16384 x129.left.left.right.left = true := by decide +kernel
theorem y81L_head : rootCheck sector81.right 0 131072 y81.left = true := by decide +kernel
theorem x113LRL_head : rootCheck sector113.left 65536 32768 x113.left.right.left = true := by decide +kernel
theorem x113LLLRLR_head : rootCheck sector113.left 20480 4096 x113.left.left.left.right.left.right = true := by decide +kernel
theorem tiles113ABBCA_ok : tiles113ABBCA.ok sector113 81920 32768 8192 x113.left.right.left.right.left y113.left.left.right.left.left = true := by decide +kernel
theorem x97LLR_head : rootCheck sector97.left 32768 32768 x97.left.left.right = true := by decide +kernel
theorem tiles145AABBD_ok : tiles145AABBD.ok sector145 40960 24576 8192 x145.left.left.right.left.right y145.left.left.left.right.right = true := by decide +kernel
theorem x81LR_head : rootCheck sector81.left 65536 65536 x81.left.right = true := by decide +kernel
theorem tiles145AAAACA_ok : tiles145AAAACA.ok sector145 8192 8192 4096 x145.left.left.left.left.right.left y145.left.left.left.left.right.left = true := by decide +kernel
theorem tiles113AAAA_ok : tiles113AAAA.ok sector113 0 0 16384 x113.left.left.left.left y113.left.left.left.left = true := by decide +kernel
theorem tiles161AAAAB_ok : tiles161AAAAB.ok sector161 8192 0 8192 x161.left.left.left.left.right y161.left.left.left.left.left = true := by decide +kernel
theorem tiles97AAABA_ok : tiles97AAABA.ok sector97 16384 0 8192 x97.left.left.left.right.left y97.left.left.left.left.left = true := by decide +kernel
theorem tiles129AABBB_ok : tiles129AABBB.ok sector129 32768 24576 8192 x129.left.left.right.left.left y129.left.left.left.right.right = true := by decide +kernel
theorem tiles97AAAC_ok : tiles97AAAC.ok sector97 16384 16384 16384 x97.left.left.left.right y97.left.left.left.right = true := by decide +kernel
theorem tiles81ABAC_ok : tiles81ABAC.ok sector81 81920 0 16384 x81.left.right.left.right y81.left.left.left.left = true := by decide +kernel
theorem tiles49AC_ok : tiles49AC.ok sector49 65536 65536 65536 x49.left.right y49.left.right = true := by decide +kernel
theorem tiles145ABA_ok : tiles145ABA.ok sector145 65536 0 32768 x145.left.right.left y145.left.left.left = true := by decide +kernel
theorem tiles129C_ok : tiles129C.ok sector129 131072 131072 131072 x129.right y129.right = true := by decide +kernel
theorem tiles129AAABA_ok : tiles129AAABA.ok sector129 16384 0 8192 x129.left.left.left.right.left y129.left.left.left.left.left = true := by decide +kernel
theorem tiles113AABDC_ok : tiles113AABDC.ok sector113 57344 16384 8192 x113.left.left.right.right.right y113.left.left.left.right.left = true := by decide +kernel
theorem y65R_ok : y65.right.ok sub120Knots samples sector65.right 131072 131072 = true := by decide +kernel
theorem y113R_ok : y113.right.ok sub120Knots samples sector113.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
