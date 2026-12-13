import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x165LLLLLLLL_ok : x165.left.left.left.left.left.left.left.left.ok sub120Knots samples sector165.left 0 1024 = true := by decide +kernel
theorem y149LLRLR_ok : y149.left.left.right.left.right.ok sub120Knots samples sector149.right 40960 8192 = true := by decide +kernel
theorem y133LLRLL_ok : y133.left.left.right.left.left.ok sub120Knots samples sector133.right 32768 8192 = true := by decide +kernel
theorem x165LLLLLLR_ok : x165.left.left.left.left.left.left.right.ok sub120Knots samples sector165.left 2048 2048 = true := by decide +kernel
theorem y69LLLR_ok : y69.left.left.left.right.ok sub120Knots samples sector69.right 16384 16384 = true := by decide +kernel
theorem y165LLLRR_ok : y165.left.left.left.right.right.ok sub120Knots samples sector165.right 24576 8192 = true := by decide +kernel
theorem x165LLLLRR_ok : x165.left.left.left.left.right.right.ok sub120Knots samples sector165.left 12288 4096 = true := by decide +kernel
theorem y149LR_ok : y149.left.right.ok sub120Knots samples sector149.right 65536 65536 = true := by decide +kernel
theorem x133LLLRR_ok : x133.left.left.left.right.right.ok sub120Knots samples sector133.left 24576 8192 = true := by decide +kernel
theorem x117LRLLL_ok : x117.left.right.left.left.left.ok sub120Knots samples sector117.left 65536 8192 = true := by decide +kernel
theorem x85LLRR_ok : x85.left.left.right.right.ok sub120Knots samples sector85.left 49152 16384 = true := by decide +kernel
theorem x101LRLRR_ok : x101.left.right.left.right.right.ok sub120Knots samples sector101.left 90112 8192 = true := by decide +kernel
theorem x53LLR_ok : x53.left.left.right.ok sub120Knots samples sector53.left 32768 32768 = true := by decide +kernel
theorem x117LLLRLRR_ok : x117.left.left.left.right.left.right.right.ok sub120Knots samples sector117.left 22528 2048 = true := by decide +kernel
theorem sector117_ok : sector117.ok ends = true := by decide +kernel
theorem x133R_ok : x133.right.ok sub120Knots samples sector133.left 131072 131072 = true := by decide +kernel
theorem x133LLLRLR_ok : x133.left.left.left.right.left.right.ok sub120Knots samples sector133.left 20480 4096 = true := by decide +kernel
theorem y21_ok : y21.ok sub120Knots samples sector21.right 0 262144 = true := by decide +kernel
theorem x149LLLLRL_ok : x149.left.left.left.left.right.left.ok sub120Knots samples sector149.left 8192 4096 = true := by decide +kernel
theorem x165R_ok : x165.right.ok sub120Knots samples sector165.left 131072 131072 = true := by decide +kernel
theorem tiles149AAAB_ok : tiles149AAAB.ok sector149 16384 0 16384 x149.left.left.left.right y149.left.left.left.left = true := by decide +kernel
theorem tiles133AAAC_ok : tiles133AAAC.ok sector133 16384 16384 16384 x133.left.left.left.right y133.left.left.left.right = true := by decide +kernel
theorem tiles85AABA_ok : tiles85AABA.ok sector85 32768 0 16384 x85.left.left.right.left y85.left.left.left.left = true := by decide +kernel
theorem tiles165AAAAAC_ok : tiles165AAAAAC.ok sector165 4096 4096 4096 x165.left.left.left.left.left.right y165.left.left.left.left.left.right = true := by decide +kernel
theorem tiles53ABC_ok : tiles53ABC.ok sector53 98304 0 32768 x53.left.right.right y53.left.left.left = true := by decide +kernel
theorem tiles85ABADD_ok : tiles85ABADD.ok sector85 90112 24576 8192 x85.left.right.left.right.right y85.left.left.left.right.right = true := by decide +kernel
theorem tiles69AABA_ok : tiles69AABA.ok sector69 32768 0 16384 x69.left.left.right.left y69.left.left.left.left = true := by decide +kernel
theorem tiles149ABBBAD_ok : tiles149ABBBAD.ok sector149 69632 53248 4096 x149.left.right.left.left.left.right y149.left.left.right.right.left.right = true := by decide +kernel
theorem y165LLL_head : rootCheck sector165.right 0 32768 y165.left.left.left = true := by decide +kernel
theorem y149LL_head : rootCheck sector149.right 0 65536 y149.left.left = true := by decide +kernel
theorem y133_head : rootCheck sector133.right 0 262144 y133 = true := by decide +kernel
theorem x165_head : rootCheck sector165.left 0 262144 x165 = true := by decide +kernel
theorem x165LLLR_head : rootCheck sector165.left 16384 16384 x165.left.left.left.right = true := by decide +kernel
theorem tiles101AABB_ok : tiles101AABB.ok sector101 32768 16384 16384 x101.left.left.right.left y101.left.left.left.right = true := by decide +kernel
theorem x149_head : rootCheck sector149.left 0 262144 x149 = true := by decide +kernel
theorem x149L_head : rootCheck sector149.left 0 131072 x149.left = true := by decide +kernel
theorem x149LLLRL_head : rootCheck sector149.left 16384 8192 x149.left.left.left.right.left = true := by decide +kernel
theorem y101LLLR_head : rootCheck sector101.right 16384 16384 y101.left.left.left.right = true := by decide +kernel
theorem x133LLR_head : rootCheck sector133.left 32768 32768 x133.left.left.right = true := by decide +kernel
theorem tiles69B_ok : tiles69B.ok sector69 131072 0 131072 x69.right y69.left = true := by decide +kernel
theorem x117L_head : rootCheck sector117.left 0 131072 x117.left = true := by decide +kernel
theorem x117LLRR_head : rootCheck sector117.left 49152 16384 x117.left.left.right.right = true := by decide +kernel
theorem tiles149AACBA_ok : tiles149AACBA.ok sector149 49152 32768 8192 x149.left.left.right.right.left y149.left.left.right.left.left = true := by decide +kernel
theorem x101LRLR_head : rootCheck sector101.left 81920 16384 x101.left.right.left.right = true := by decide +kernel
theorem tiles149AAAACA_ok : tiles149AAAACA.ok sector149 8192 8192 4096 x149.left.left.left.left.right.left y149.left.left.left.left.right.left = true := by decide +kernel
theorem x85LRL_head : rootCheck sector85.left 65536 32768 x85.left.right.left = true := by decide +kernel
theorem tiles101AABDC_ok : tiles101AABDC.ok sector101 57344 16384 8192 x101.left.left.right.right.right y101.left.left.left.right.left = true := by decide +kernel
theorem tiles149ABBBAB_ok : tiles149ABBBAB.ok sector149 65536 53248 4096 x149.left.right.left.left.left.left y149.left.left.right.right.left.right = true := by decide +kernel
theorem tiles117AABBD_ok : tiles117AABBD.ok sector117 40960 24576 8192 x117.left.left.right.left.right y117.left.left.left.right.right = true := by decide +kernel
theorem tiles101AAAA_ok : tiles101AAAA.ok sector101 0 0 16384 x101.left.left.left.left y101.left.left.left.left = true := by decide +kernel
theorem tiles165C_ok : tiles165C.ok sector165 131072 131072 131072 x165.right y165.right = true := by decide +kernel
theorem x21_head : rootCheck sector21.left 0 262144 x21 = true := by decide +kernel
theorem tiles133ABD_ok : tiles133ABD.ok sector133 98304 32768 32768 x133.left.right.right y133.left.left.right = true := by decide +kernel
theorem tiles69ABCA_ok : tiles69ABCA.ok sector69 98304 0 16384 x69.left.right.right.left y69.left.left.left.left = true := by decide +kernel
theorem tiles37AC_ok : tiles37AC.ok sector37 65536 65536 65536 x37.left.right y37.left.right = true := by decide +kernel
theorem tiles149ABA_ok : tiles149ABA.ok sector149 65536 0 32768 x149.left.right.left y149.left.left.left = true := by decide +kernel
theorem tiles133AABC_ok : tiles133AABC.ok sector133 49152 0 16384 x133.left.left.right.right y133.left.left.left.left = true := by decide +kernel
theorem tiles117AABDC_ok : tiles117AABDC.ok sector117 57344 16384 8192 x117.left.left.right.right.right y117.left.left.left.right.left = true := by decide +kernel
theorem tiles101ABDB_ok : tiles101ABDB.ok sector101 98304 49152 16384 x101.left.right.right.left y101.left.left.right.right = true := by decide +kernel
theorem tiles101ABAA_ok : tiles101ABAA.ok sector101 65536 0 16384 x101.left.right.left.left y101.left.left.left.left = true := by decide +kernel
theorem y53LR_ok : y53.left.right.ok sub120Knots samples sector53.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
