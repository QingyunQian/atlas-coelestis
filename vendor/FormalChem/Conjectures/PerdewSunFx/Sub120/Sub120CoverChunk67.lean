import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x149LLLLRRRL_ok : x149.left.left.left.left.right.right.right.left.ok sub120Knots samples sector149.left 14336 1024 = true := by decide +kernel
theorem x165LRLL_ok : x165.left.right.left.left.ok sub120Knots samples sector165.left 65536 16384 = true := by decide +kernel
theorem y117LLLRL_ok : y117.left.left.left.right.left.ok sub120Knots samples sector117.right 16384 8192 = true := by decide +kernel
theorem y149LLLLRR_ok : y149.left.left.left.left.right.right.ok sub120Knots samples sector149.right 12288 4096 = true := by decide +kernel
theorem y149LLLRR_ok : y149.left.left.left.right.right.ok sub120Knots samples sector149.right 24576 8192 = true := by decide +kernel
theorem x165LLRRR_ok : x165.left.left.right.right.right.ok sub120Knots samples sector165.left 57344 8192 = true := by decide +kernel
theorem y117LLRLL_ok : y117.left.left.right.left.left.ok sub120Knots samples sector117.right 32768 8192 = true := by decide +kernel
theorem y149LLLLRLRR_ok : y149.left.left.left.left.right.left.right.right.ok sub120Knots samples sector149.right 11264 1024 = true := by decide +kernel
theorem y133LLLLRLL_ok : y133.left.left.left.left.right.left.left.ok sub120Knots samples sector133.right 8192 2048 = true := by decide +kernel
theorem x165LLLRLR_ok : x165.left.left.left.right.left.right.ok sub120Knots samples sector165.left 20480 4096 = true := by decide +kernel
theorem y37_ok : y37.ok sub120Knots samples sector37.right 0 262144 = true := by decide +kernel
theorem x101LRLLR_ok : x101.left.right.left.left.right.ok sub120Knots samples sector101.left 73728 8192 = true := by decide +kernel
theorem x133LRR_ok : x133.left.right.right.ok sub120Knots samples sector133.left 98304 32768 = true := by decide +kernel
theorem y101LLRLR_ok : y101.left.left.right.left.right.ok sub120Knots samples sector101.right 40960 8192 = true := by decide +kernel
theorem sector53_ok : sector53.ok ends = true := by decide +kernel
theorem x69LRLL_ok : x69.left.right.left.left.ok sub120Knots samples sector69.left 65536 16384 = true := by decide +kernel
theorem x101LLLRRLR_ok : x101.left.left.left.right.right.left.right.ok sub120Knots samples sector101.left 26624 2048 = true := by decide +kernel
theorem x53LRLR_ok : x53.left.right.left.right.ok sub120Knots samples sector53.left 81920 16384 = true := by decide +kernel
theorem tiles165AAAACA_ok : tiles165AAAACA.ok sector165 8192 8192 4096 x165.left.left.left.left.right.left y165.left.left.left.left.right.left = true := by decide +kernel
theorem x21R_ok : x21.right.ok sub120Knots samples sector21.left 131072 131072 = true := by decide +kernel
theorem y101LLRR_ok : y101.left.left.right.right.ok sub120Knots samples sector101.right 49152 16384 = true := by decide +kernel
theorem tiles85AAA_ok : tiles85AAA.ok sector85 0 0 32768 x85.left.left.left y85.left.left.left = true := by decide +kernel
theorem tiles165AAAACC_ok : tiles165AAAACC.ok sector165 12288 12288 4096 x165.left.left.left.left.right.right y165.left.left.left.left.right.right = true := by decide +kernel
theorem tiles117AABDD_ok : tiles117AABDD.ok sector117 57344 24576 8192 x117.left.left.right.right.right y117.left.left.left.right.right = true := by decide +kernel
theorem tiles149AACA_ok : tiles149AACA.ok sector149 32768 32768 16384 x149.left.left.right.left y149.left.left.right.left = true := by decide +kernel
theorem tiles165AACCC_ok : tiles165AACCC.ok sector165 57344 57344 8192 x165.left.left.right.right.right y165.left.left.right.right.right = true := by decide +kernel
theorem tiles101ABABD_ok : tiles101ABABD.ok sector101 73728 24576 8192 x101.left.right.left.left.right y101.left.left.left.right.right = true := by decide +kernel
theorem tiles165AB_ok : tiles165AB.ok sector165 65536 0 65536 x165.left.right y165.left.left = true := by decide +kernel
theorem y165LLRR_head : rootCheck sector165.right 49152 16384 y165.left.left.right.right = true := by decide +kernel
theorem y165LLLLLLL_head : rootCheck sector165.right 0 2048 y165.left.left.left.left.left.left.left = true := by decide +kernel
theorem y149LLLLR_head : rootCheck sector149.right 8192 8192 y149.left.left.left.left.right = true := by decide +kernel
theorem y133LLLL_head : rootCheck sector133.right 0 16384 y133.left.left.left.left = true := by decide +kernel
theorem x165LLRL_head : rootCheck sector165.left 32768 16384 x165.left.left.right.left = true := by decide +kernel
theorem x165LLLLLLL_head : rootCheck sector165.left 0 2048 x165.left.left.left.left.left.left.left = true := by decide +kernel
theorem y117LLLL_head : rootCheck sector117.right 0 16384 y117.left.left.left.left = true := by decide +kernel
theorem x149LLR_head : rootCheck sector149.left 32768 32768 x149.left.left.right = true := by decide +kernel
theorem x149LLLLRRL_head : rootCheck sector149.left 12288 2048 x149.left.left.left.left.right.right.left = true := by decide +kernel
theorem x133L_head : rootCheck sector133.left 0 131072 x133.left = true := by decide +kernel
theorem x133LLLRL_head : rootCheck sector133.left 16384 8192 x133.left.left.left.right.left = true := by decide +kernel
theorem y85L_head : rootCheck sector85.right 0 131072 y85.left = true := by decide +kernel
theorem y85LLLL_head : rootCheck sector85.right 0 16384 y85.left.left.left.left = true := by decide +kernel
theorem x117LLLRLR_head : rootCheck sector117.left 20480 4096 x117.left.left.left.right.left.right = true := by decide +kernel
theorem y69LLL_head : rootCheck sector69.right 0 32768 y69.left.left.left = true := by decide +kernel
theorem x101L_head : rootCheck sector101.left 0 131072 x101.left = true := by decide +kernel
theorem x101LLL_head : rootCheck sector101.left 0 32768 x101.left.left.left = true := by decide +kernel
theorem x85L_head : rootCheck sector85.left 0 131072 x85.left = true := by decide +kernel
theorem x85LLL_head : rootCheck sector85.left 0 32768 x85.left.left.left = true := by decide +kernel
theorem x69LL_head : rootCheck sector69.left 0 65536 x69.left.left = true := by decide +kernel
theorem tiles69AAA_ok : tiles69AAA.ok sector69 0 0 32768 x69.left.left.left y69.left.left.left = true := by decide +kernel
theorem tiles117AAC_ok : tiles117AAC.ok sector117 32768 32768 32768 x117.left.left.right y117.left.left.right = true := by decide +kernel
theorem tiles165ACC_ok : tiles165ACC.ok sector165 98304 98304 32768 x165.left.right.right y165.left.right.right = true := by decide +kernel
theorem tiles149ABBBC_ok : tiles149ABBBC.ok sector149 73728 49152 8192 x149.left.right.left.left.right y149.left.left.right.right.left = true := by decide +kernel
theorem x5_head : rootCheck sector5.left 0 262144 x5 = true := by decide +kernel
theorem tiles85ABB_ok : tiles85ABB.ok sector85 65536 32768 32768 x85.left.right.left y85.left.left.right = true := by decide +kernel
theorem tiles69AC_ok : tiles69AC.ok sector69 65536 65536 65536 x69.left.right y69.left.right = true := by decide +kernel
theorem tiles53ABD_ok : tiles53ABD.ok sector53 98304 32768 32768 x53.left.right.right y53.left.left.right = true := by decide +kernel
theorem tiles149ABBBB_ok : tiles149ABBBB.ok sector149 65536 57344 8192 x149.left.right.left.left.left y149.left.left.right.right.right = true := by decide +kernel
theorem tiles133AACC_ok : tiles133AACC.ok sector133 49152 49152 16384 x133.left.left.right.right y133.left.left.right.right = true := by decide +kernel
theorem tiles117ABBB_ok : tiles117ABBB.ok sector117 65536 49152 16384 x117.left.right.left.left y117.left.left.right.right = true := by decide +kernel
theorem tiles117AAABA_ok : tiles117AAABA.ok sector117 16384 0 8192 x117.left.left.left.right.left y117.left.left.left.left.left = true := by decide +kernel
theorem tiles101ABAC_ok : tiles101ABAC.ok sector101 81920 0 16384 x101.left.right.left.right y101.left.left.left.left = true := by decide +kernel
theorem y69R_ok : y69.right.ok sub120Knots samples sector69.right 131072 131072 = true := by decide +kernel
theorem y101R_ok : y101.right.ok sub120Knots samples sector101.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
