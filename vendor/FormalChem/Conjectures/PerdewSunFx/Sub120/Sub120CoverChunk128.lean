import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y149LLLLL_ok : y149.left.left.left.left.left.ok sub120Knots samples sector149.right 0 8192 = true := by decide +kernel
theorem y165LLRLRL_ok : y165.left.left.right.left.right.left.ok sub120Knots samples sector165.right 40960 4096 = true := by decide +kernel
theorem y133LLRR_ok : y133.left.left.right.right.ok sub120Knots samples sector133.right 49152 16384 = true := by decide +kernel
theorem x165LLRLRL_ok : x165.left.left.right.left.right.left.ok sub120Knots samples sector165.left 40960 4096 = true := by decide +kernel
theorem y117LLRLR_ok : y117.left.left.right.left.right.ok sub120Knots samples sector117.right 40960 8192 = true := by decide +kernel
theorem y133LLLRR_ok : y133.left.left.left.right.right.ok sub120Knots samples sector133.right 24576 8192 = true := by decide +kernel
theorem x149LLLRLR_ok : x149.left.left.left.right.left.right.ok sub120Knots samples sector149.left 20480 4096 = true := by decide +kernel
theorem y101LLLRL_ok : y101.left.left.left.right.left.ok sub120Knots samples sector101.right 16384 8192 = true := by decide +kernel
theorem x133LLRLR_ok : x133.left.left.right.left.right.ok sub120Knots samples sector133.left 40960 8192 = true := by decide +kernel
theorem y133LLLLL_ok : y133.left.left.left.left.left.ok sub120Knots samples sector133.right 0 8192 = true := by decide +kernel
theorem x85LRRLR_ok : x85.left.right.right.left.right.ok sub120Knots samples sector85.left 106496 8192 = true := by decide +kernel
theorem x149LRLR_ok : x149.left.right.left.right.ok sub120Knots samples sector149.left 81920 16384 = true := by decide +kernel
theorem x85LRLRR_ok : x85.left.right.left.right.right.ok sub120Knots samples sector85.left 90112 8192 = true := by decide +kernel
theorem y117LLLLRR_ok : y117.left.left.left.left.right.right.ok sub120Knots samples sector117.right 12288 4096 = true := by decide +kernel
theorem sector85_ok : sector85.ok ends = true := by decide +kernel
theorem sector101_ok : sector101.ok ends = true := by decide +kernel
theorem x149R_ok : x149.right.ok sub120Knots samples sector149.left 131072 131072 = true := by decide +kernel
theorem x53LRRR_ok : x53.left.right.right.right.ok sub120Knots samples sector53.left 114688 16384 = true := by decide +kernel
theorem x117LLLRLLL_ok : x117.left.left.left.right.left.left.left.ok sub120Knots samples sector117.left 16384 2048 = true := by decide +kernel
theorem tiles149AAACA_ok : tiles149AAACA.ok sector149 16384 16384 8192 x149.left.left.left.right.left y149.left.left.left.right.left = true := by decide +kernel
theorem x21LRL_ok : x21.left.right.left.ok sub120Knots samples sector21.left 65536 32768 = true := by decide +kernel
theorem tiles165AAACC_ok : tiles165AAACC.ok sector165 24576 24576 8192 x165.left.left.left.right.right y165.left.left.left.right.right = true := by decide +kernel
theorem tiles133AABBA_ok : tiles133AABBA.ok sector133 32768 16384 8192 x133.left.left.right.left.left y133.left.left.left.right.left = true := by decide +kernel
theorem tiles101AAABB_ok : tiles101AAABB.ok sector101 16384 8192 8192 x101.left.left.left.right.left y101.left.left.left.left.right = true := by decide +kernel
theorem x5R_ok : x5.right.ok sub120Knots samples sector5.left 131072 131072 = true := by decide +kernel
theorem tiles133ABBD_ok : tiles133ABBD.ok sector133 81920 49152 16384 x133.left.right.left.right y133.left.left.right.right = true := by decide +kernel
theorem tiles53AA_ok : tiles53AA.ok sector53 0 0 65536 x53.left.left y53.left.left = true := by decide +kernel
theorem tiles85ABADB_ok : tiles85ABADB.ok sector85 81920 24576 8192 x85.left.right.left.right.left y85.left.left.left.right.right = true := by decide +kernel
theorem y165LLRLR_head : rootCheck sector165.right 40960 8192 y165.left.left.right.left.right = true := by decide +kernel
theorem y149L_head : rootCheck sector149.right 0 131072 y149.left = true := by decide +kernel
theorem y149LLLLRLR_head : rootCheck sector149.right 10240 2048 y149.left.left.left.left.right.left.right = true := by decide +kernel
theorem y133LLLLRL_head : rootCheck sector133.right 8192 4096 y133.left.left.left.left.right.left = true := by decide +kernel
theorem x165LLL_head : rootCheck sector165.left 0 32768 x165.left.left.left = true := by decide +kernel
theorem tiles37B_ok : tiles37B.ok sector37 131072 0 131072 x37.right y37.left = true := by decide +kernel
theorem tiles149AC_ok : tiles149AC.ok sector149 65536 65536 65536 x149.left.right y149.left.right = true := by decide +kernel
theorem x149LLLR_head : rootCheck sector149.left 16384 16384 x149.left.left.left.right = true := by decide +kernel
theorem y101LL_head : rootCheck sector101.right 0 65536 y101.left.left = true := by decide +kernel
theorem y101LLL_head : rootCheck sector101.right 0 32768 y101.left.left.left = true := by decide +kernel
theorem x133LL_head : rootCheck sector133.left 0 65536 x133.left.left = true := by decide +kernel
theorem y85LR_ok : y85.left.right.ok sub120Knots samples sector85.right 65536 65536 = true := by decide +kernel
theorem x117_head : rootCheck sector117.left 0 262144 x117 = true := by decide +kernel
theorem x117LLR_head : rootCheck sector117.left 32768 32768 x117.left.left.right = true := by decide +kernel
theorem tiles69AABC_ok : tiles69AABC.ok sector69 49152 0 16384 x69.left.left.right.right y69.left.left.left.left = true := by decide +kernel
theorem x101LRL_head : rootCheck sector101.left 65536 32768 x101.left.right.left = true := by decide +kernel
theorem x101LLLRRL_head : rootCheck sector101.left 24576 4096 x101.left.left.left.right.right.left = true := by decide +kernel
theorem x85LRRL_head : rootCheck sector85.left 98304 16384 x85.left.right.right.left = true := by decide +kernel
theorem tiles117B_ok : tiles117B.ok sector117 131072 0 131072 x117.right y117.left = true := by decide +kernel
theorem tiles133B_ok : tiles133B.ok sector133 131072 0 131072 x133.right y133.left = true := by decide +kernel
theorem x53_head : rootCheck sector53.left 0 262144 x53 = true := by decide +kernel
theorem x53LR_head : rootCheck sector53.left 65536 65536 x53.left.right = true := by decide +kernel
theorem tiles101ABDC_ok : tiles101ABDC.ok sector101 114688 32768 16384 x101.left.right.right.right y101.left.left.right.left = true := by decide +kernel
theorem tiles165ACB_ok : tiles165ACB.ok sector165 98304 65536 32768 x165.left.right.right y165.left.right.left = true := by decide +kernel
theorem tiles165AAAAAB_ok : tiles165AAAAAB.ok sector165 4096 0 4096 x165.left.left.left.left.left.right y165.left.left.left.left.left.left = true := by decide +kernel
theorem tiles69ABCC_ok : tiles69ABCC.ok sector69 114688 0 16384 x69.left.right.right.right y69.left.left.left.left = true := by decide +kernel
theorem tiles37C_ok : tiles37C.ok sector37 131072 131072 131072 x37.right y37.right = true := by decide +kernel
theorem tiles149ABBA_ok : tiles149ABBA.ok sector149 65536 32768 16384 x149.left.right.left.left y149.left.left.right.left = true := by decide +kernel
theorem tiles133AACA_ok : tiles133AACA.ok sector133 32768 32768 16384 x133.left.left.right.left y133.left.left.right.left = true := by decide +kernel
theorem tiles117ABA_ok : tiles117ABA.ok sector117 65536 0 32768 x117.left.right.left y117.left.left.left = true := by decide +kernel
theorem tiles101AC_ok : tiles101AC.ok sector101 65536 65536 65536 x101.left.right y101.left.right = true := by decide +kernel
theorem tiles101ABABA_ok : tiles101ABABA.ok sector101 65536 16384 8192 x101.left.right.left.left.left y101.left.left.left.right.left = true := by decide +kernel
theorem y53R_ok : y53.right.ok sub120Knots samples sector53.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
