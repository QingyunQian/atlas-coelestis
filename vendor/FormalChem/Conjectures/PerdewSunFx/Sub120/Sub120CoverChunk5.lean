import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y165LLLRL_ok : y165.left.left.left.right.left.ok sub120Knots samples sector165.right 16384 8192 = true := by decide +kernel
theorem y165LLLLRLR_ok : y165.left.left.left.left.right.left.right.ok sub120Knots samples sector165.right 10240 2048 = true := by decide +kernel
theorem y117LLLLRLL_ok : y117.left.left.left.left.right.left.left.ok sub120Knots samples sector117.right 8192 2048 = true := by decide +kernel
theorem x133LLRRR_ok : x133.left.left.right.right.right.ok sub120Knots samples sector133.left 57344 8192 = true := by decide +kernel
theorem y165LLRRL_ok : y165.left.left.right.right.left.ok sub120Knots samples sector165.right 49152 8192 = true := by decide +kernel
theorem y133LLRLR_ok : y133.left.left.right.left.right.ok sub120Knots samples sector133.right 40960 8192 = true := by decide +kernel
theorem x149LLRLL_ok : x149.left.left.right.left.left.ok sub120Knots samples sector149.left 32768 8192 = true := by decide +kernel
theorem x165LLRLRR_ok : x165.left.left.right.left.right.right.ok sub120Knots samples sector165.left 45056 4096 = true := by decide +kernel
theorem x165LLLRLL_ok : x165.left.left.left.right.left.left.ok sub120Knots samples sector165.left 16384 4096 = true := by decide +kernel
theorem x165LLLLLR_ok : x165.left.left.left.left.left.right.ok sub120Knots samples sector165.left 4096 4096 = true := by decide +kernel
theorem y117LLRR_ok : y117.left.left.right.right.ok sub120Knots samples sector117.right 49152 16384 = true := by decide +kernel
theorem x101LRLRL_ok : x101.left.right.left.right.left.ok sub120Knots samples sector101.left 81920 8192 = true := by decide +kernel
theorem y101LLLLRLR_ok : y101.left.left.left.left.right.left.right.ok sub120Knots samples sector101.right 10240 2048 = true := by decide +kernel
theorem x69LRRR_ok : x69.left.right.right.right.ok sub120Knots samples sector69.left 114688 16384 = true := by decide +kernel
theorem sector165_ok : sector165.ok ends = true := by decide +kernel
theorem x101R_ok : x101.right.ok sub120Knots samples sector101.left 131072 131072 = true := by decide +kernel
theorem x69LLRLL_ok : x69.left.left.right.left.left.ok sub120Knots samples sector69.left 32768 8192 = true := by decide +kernel
theorem x85LLLRRL_ok : x85.left.left.left.right.right.left.ok sub120Knots samples sector85.left 24576 4096 = true := by decide +kernel
theorem x101LLLRRR_ok : x101.left.left.left.right.right.right.ok sub120Knots samples sector101.left 28672 4096 = true := by decide +kernel
theorem tiles101AAABD_ok : tiles101AAABD.ok sector101 24576 8192 8192 x101.left.left.left.right.right y101.left.left.left.left.right = true := by decide +kernel
theorem y101LR_ok : y101.left.right.ok sub120Knots samples sector101.right 65536 65536 = true := by decide +kernel
theorem tiles149AAB_ok : tiles149AAB.ok sector149 32768 0 32768 x149.left.left.right y149.left.left.left = true := by decide +kernel
theorem tiles117ABBAA_ok : tiles117ABBAA.ok sector117 65536 32768 8192 x117.left.right.left.left.left y117.left.left.right.left.left = true := by decide +kernel
theorem tiles149ABBBAA_ok : tiles149ABBBAA.ok sector149 65536 49152 4096 x149.left.right.left.left.left.left y149.left.left.right.right.left.left = true := by decide +kernel
theorem tiles69ABA_ok : tiles69ABA.ok sector69 65536 0 32768 x69.left.right.left y69.left.left.left = true := by decide +kernel
theorem tiles101ABBCC_ok : tiles101ABBCC.ok sector101 90112 32768 8192 x101.left.right.left.right.right y101.left.left.right.left.left = true := by decide +kernel
theorem tiles101AABA_ok : tiles101AABA.ok sector101 32768 0 16384 x101.left.left.right.left y101.left.left.left.left = true := by decide +kernel
theorem y165_head : rootCheck sector165.right 0 262144 y165 = true := by decide +kernel
theorem y165L_head : rootCheck sector165.right 0 131072 y165.left = true := by decide +kernel
theorem y165LLLLRL_head : rootCheck sector165.right 8192 4096 y165.left.left.left.left.right.left = true := by decide +kernel
theorem y149LLL_head : rootCheck sector149.right 0 32768 y149.left.left.left = true := by decide +kernel
theorem y133LLRL_head : rootCheck sector133.right 32768 16384 y133.left.left.right.left = true := by decide +kernel
theorem x165LL_head : rootCheck sector165.left 0 65536 x165.left.left = true := by decide +kernel
theorem x165LLLLRL_head : rootCheck sector165.left 8192 4096 x165.left.left.left.left.right.left = true := by decide +kernel
theorem y117LLR_head : rootCheck sector117.right 32768 32768 y117.left.left.right = true := by decide +kernel
theorem x149LR_head : rootCheck sector149.left 65536 65536 x149.left.right = true := by decide +kernel
theorem x149LLLL_head : rootCheck sector149.left 0 16384 x149.left.left.left.left = true := by decide +kernel
theorem y101LLLL_head : rootCheck sector101.right 0 16384 y101.left.left.left.left = true := by decide +kernel
theorem x133LLRR_head : rootCheck sector133.left 49152 16384 x133.left.left.right.right = true := by decide +kernel
theorem tiles21B_ok : tiles21B.ok sector21 131072 0 131072 x21.right y21.left = true := by decide +kernel
theorem x117LR_head : rootCheck sector117.left 65536 65536 x117.left.right = true := by decide +kernel
theorem x117LLRL_head : rootCheck sector117.left 32768 16384 x117.left.left.right.left = true := by decide +kernel
theorem tiles117AAAA_ok : tiles117AAAA.ok sector117 0 0 16384 x117.left.left.left.left y117.left.left.left.left = true := by decide +kernel
theorem x101LRLL_head : rootCheck sector101.left 65536 16384 x101.left.right.left.left = true := by decide +kernel
theorem tiles133AABBB_ok : tiles133AABBB.ok sector133 32768 24576 8192 x133.left.left.right.left.left y133.left.left.left.right.right = true := by decide +kernel
theorem x85LRLR_head : rootCheck sector85.left 81920 16384 x85.left.right.left.right = true := by decide +kernel
theorem tiles165AAAB_ok : tiles165AAAB.ok sector165 16384 0 16384 x165.left.left.left.right y165.left.left.left.left = true := by decide +kernel
theorem x69LRR_head : rootCheck sector69.left 98304 32768 x69.left.right.right = true := by decide +kernel
theorem tiles117AAAC_ok : tiles117AAAC.ok sector117 16384 16384 16384 x117.left.left.left.right y117.left.left.left.right = true := by decide +kernel
theorem x37_head : rootCheck sector37.left 0 262144 x37 = true := by decide +kernel
theorem x37L_head : rootCheck sector37.left 0 131072 x37.left = true := by decide +kernel
theorem tiles133AABD_ok : tiles133AABD.ok sector133 49152 16384 16384 x133.left.left.right.right y133.left.left.left.right = true := by decide +kernel
theorem tiles85AC_ok : tiles85AC.ok sector85 65536 65536 65536 x85.left.right y85.left.right = true := by decide +kernel
theorem tiles85ABADA_ok : tiles85ABADA.ok sector85 81920 16384 8192 x85.left.right.left.right.left y85.left.left.left.right.left = true := by decide +kernel
theorem tiles69ABB_ok : tiles69ABB.ok sector69 65536 32768 32768 x69.left.right.left y69.left.left.right = true := by decide +kernel
theorem tiles37ABD_ok : tiles37ABD.ok sector37 98304 32768 32768 x37.left.right.right y37.left.left.right = true := by decide +kernel
theorem tiles149AACBC_ok : tiles149AACBC.ok sector149 57344 32768 8192 x149.left.left.right.right.right y149.left.left.right.left.left = true := by decide +kernel
theorem tiles133AABBC_ok : tiles133AABBC.ok sector133 40960 16384 8192 x133.left.left.right.left.right y133.left.left.left.right.left = true := by decide +kernel
theorem tiles117AABDA_ok : tiles117AABDA.ok sector117 49152 16384 8192 x117.left.left.right.right.left y117.left.left.left.right.left = true := by decide +kernel
theorem tiles101ABC_ok : tiles101ABC.ok sector101 98304 0 32768 x101.left.right.right y101.left.left.left = true := by decide +kernel
theorem tiles101AAC_ok : tiles101AAC.ok sector101 32768 32768 32768 x101.left.left.right y101.left.left.right = true := by decide +kernel
theorem y133R_ok : y133.right.ok sub120Knots samples sector133.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
