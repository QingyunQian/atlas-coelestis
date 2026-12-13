import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y149LLLLRLRL_ok : y149.left.left.left.left.right.left.right.left.ok sub120Knots samples sector149.right 10240 1024 = true := by decide +kernel
theorem x133LLLLR_ok : x133.left.left.left.left.right.ok sub120Knots samples sector133.left 8192 8192 = true := by decide +kernel
theorem x149LLLLL_ok : x149.left.left.left.left.left.ok sub120Knots samples sector149.left 0 8192 = true := by decide +kernel
theorem x117LLLRLLR_ok : x117.left.left.left.right.left.left.right.ok sub120Knots samples sector117.left 18432 2048 = true := by decide +kernel
theorem x101LLLRL_ok : x101.left.left.left.right.left.ok sub120Knots samples sector101.left 16384 8192 = true := by decide +kernel
theorem y133LLLRL_ok : y133.left.left.left.right.left.ok sub120Knots samples sector133.right 16384 8192 = true := by decide +kernel
theorem y85LLR_ok : y85.left.left.right.ok sub120Knots samples sector85.right 32768 32768 = true := by decide +kernel
theorem x133LRLLR_ok : x133.left.right.left.left.right.ok sub120Knots samples sector133.left 73728 8192 = true := by decide +kernel
theorem x133LLRLL_ok : x133.left.left.right.left.left.ok sub120Knots samples sector133.left 32768 8192 = true := by decide +kernel
theorem x117LRLRL_ok : x117.left.right.left.right.left.ok sub120Knots samples sector117.left 81920 8192 = true := by decide +kernel
theorem x117LLRLL_ok : x117.left.left.right.left.left.ok sub120Knots samples sector117.left 32768 8192 = true := by decide +kernel
theorem x149LLLLRRLL_ok : x149.left.left.left.left.right.right.left.left.ok sub120Knots samples sector149.left 12288 1024 = true := by decide +kernel
theorem x85LRLRL_ok : x85.left.right.left.right.left.ok sub120Knots samples sector85.left 81920 8192 = true := by decide +kernel
theorem y53LLLR_ok : y53.left.left.left.right.ok sub120Knots samples sector53.right 16384 16384 = true := by decide +kernel
theorem sector69_ok : sector69.ok ends = true := by decide +kernel
theorem y165LLRLRR_ok : y165.left.left.right.left.right.right.ok sub120Knots samples sector165.right 45056 4096 = true := by decide +kernel
theorem x133LLLLL_ok : x133.left.left.left.left.left.ok sub120Knots samples sector133.left 0 8192 = true := by decide +kernel
theorem x37LRR_ok : x37.left.right.right.ok sub120Knots samples sector37.left 98304 32768 = true := by decide +kernel
theorem x165LRR_ok : x165.left.right.right.ok sub120Knots samples sector165.left 98304 32768 = true := by decide +kernel
theorem tiles133AAAB_ok : tiles133AAAB.ok sector133 16384 0 16384 x133.left.left.left.right y133.left.left.left.left = true := by decide +kernel
theorem tiles133AAAA_ok : tiles133AAAA.ok sector133 0 0 16384 x133.left.left.left.left y133.left.left.left.left = true := by decide +kernel
theorem tiles117ABBCB_ok : tiles117ABBCB.ok sector117 81920 40960 8192 x117.left.right.left.right.left y117.left.left.right.left.right = true := by decide +kernel
theorem tiles149AAAACBA_ok : tiles149AAAACBA.ok sector149 12288 8192 2048 x149.left.left.left.left.right.right.left y149.left.left.left.left.right.left.left = true := by decide +kernel
theorem x53LLL_ok : x53.left.left.left.ok sub120Knots samples sector53.left 0 32768 = true := by decide +kernel
theorem tiles165AAACAC_ok : tiles165AAACAC.ok sector165 20480 20480 4096 x165.left.left.left.right.left.right y165.left.left.left.right.left.right = true := by decide +kernel
theorem tiles21A_ok : tiles21A.ok sector21 0 0 131072 x21.left y21.left = true := by decide +kernel
theorem tiles101ABBCA_ok : tiles101ABBCA.ok sector101 81920 32768 8192 x101.left.right.left.right.left y101.left.left.right.left.left = true := by decide +kernel
theorem y5_ok : y5.ok sub120Knots samples sector5.right 0 262144 = true := by decide +kernel
theorem y165LL_head : rootCheck sector165.right 0 65536 y165.left.left = true := by decide +kernel
theorem y165LLLLL_head : rootCheck sector165.right 0 8192 y165.left.left.left.left.left = true := by decide +kernel
theorem y149LLLR_head : rootCheck sector149.right 16384 16384 y149.left.left.left.right = true := by decide +kernel
theorem y133LLL_head : rootCheck sector133.right 0 32768 y133.left.left.left = true := by decide +kernel
theorem x165LLR_head : rootCheck sector165.left 32768 32768 x165.left.left.right = true := by decide +kernel
theorem x165LLLLL_head : rootCheck sector165.left 0 8192 x165.left.left.left.left.left = true := by decide +kernel
theorem y117LLL_head : rootCheck sector117.right 0 32768 y117.left.left.left = true := by decide +kernel
theorem x149LRLL_head : rootCheck sector149.left 65536 16384 x149.left.right.left.left = true := by decide +kernel
theorem x149LLLLRR_head : rootCheck sector149.left 12288 4096 x149.left.left.left.left.right.right = true := by decide +kernel
theorem y101LLLLRL_head : rootCheck sector101.right 8192 4096 y101.left.left.left.left.right.left = true := by decide +kernel
theorem x133LLL_head : rootCheck sector133.left 0 32768 x133.left.left.left = true := by decide +kernel
theorem tiles165AAAACB_ok : tiles165AAAACB.ok sector165 12288 8192 4096 x165.left.left.left.left.right.right y165.left.left.left.left.right.left = true := by decide +kernel
theorem x117LRLR_head : rootCheck sector117.left 81920 16384 x117.left.right.left.right = true := by decide +kernel
theorem x117LLLR_head : rootCheck sector117.left 16384 16384 x117.left.left.left.right = true := by decide +kernel
theorem y69L_head : rootCheck sector69.right 0 131072 y69.left = true := by decide +kernel
theorem y53LLL_head : rootCheck sector53.right 0 32768 y53.left.left.left = true := by decide +kernel
theorem x101LLRR_head : rootCheck sector101.left 49152 16384 x101.left.left.right.right = true := by decide +kernel
theorem tiles101B_ok : tiles101B.ok sector101 131072 0 131072 x101.right y101.left = true := by decide +kernel
theorem tiles101AABDD_ok : tiles101AABDD.ok sector101 57344 24576 8192 x101.left.left.right.right.right y101.left.left.left.right.right = true := by decide +kernel
theorem x69LR_head : rootCheck sector69.left 65536 65536 x69.left.right = true := by decide +kernel
theorem tiles117ABBAD_ok : tiles117ABBAD.ok sector117 73728 40960 8192 x117.left.right.left.left.right y117.left.left.right.left.right = true := by decide +kernel
theorem x53LRL_head : rootCheck sector53.left 65536 32768 x53.left.right.left = true := by decide +kernel
theorem tiles149AAAAB_ok : tiles149AAAAB.ok sector149 8192 0 8192 x149.left.left.left.left.right y149.left.left.left.left.left = true := by decide +kernel
theorem x21LR_head : rootCheck sector21.left 65536 65536 x21.left.right = true := by decide +kernel
theorem tiles117AC_ok : tiles117AC.ok sector117 65536 65536 65536 x117.left.right y117.left.right = true := by decide +kernel
theorem tiles85AABB_ok : tiles85AABB.ok sector85 32768 16384 16384 x85.left.left.right.left y85.left.left.left.right = true := by decide +kernel
theorem tiles53C_ok : tiles53C.ok sector53 131072 131072 131072 x53.right y53.right = true := by decide +kernel
theorem tiles149ABC_ok : tiles149ABC.ok sector149 98304 0 32768 x149.left.right.right y149.left.left.left = true := by decide +kernel
theorem tiles133ABBC_ok : tiles133ABBC.ok sector133 81920 32768 16384 x133.left.right.left.right y133.left.left.right.left = true := by decide +kernel
theorem tiles117ABBCC_ok : tiles117ABBCC.ok sector117 90112 32768 8192 x117.left.right.left.right.right y117.left.left.right.left.left = true := by decide +kernel
theorem tiles117AAABC_ok : tiles117AAABC.ok sector117 24576 0 8192 x117.left.left.left.right.right y117.left.left.left.left.left = true := by decide +kernel
theorem tiles101ABBB_ok : tiles101ABBB.ok sector101 65536 49152 16384 x101.left.right.left.left y101.left.left.right.right = true := by decide +kernel
theorem tiles101AAABC_ok : tiles101AAABC.ok sector101 24576 0 8192 x101.left.left.left.right.right y101.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
