import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y165LR_ok : y165.left.right.ok sub120Knots samples sector165.right 65536 65536 = true := by decide +kernel
theorem y85LLLR_ok : y85.left.left.left.right.ok sub120Knots samples sector85.right 16384 16384 = true := by decide +kernel
theorem x117LLLRLRL_ok : x117.left.left.left.right.left.right.left.ok sub120Knots samples sector117.left 20480 2048 = true := by decide +kernel
theorem x165LLLLLLLR_ok : x165.left.left.left.left.left.left.left.right.ok sub120Knots samples sector165.left 1024 1024 = true := by decide +kernel
theorem y165LLRRR_ok : y165.left.left.right.right.right.ok sub120Knots samples sector165.right 57344 8192 = true := by decide +kernel
theorem y149LLRLL_ok : y149.left.left.right.left.left.ok sub120Knots samples sector149.right 32768 8192 = true := by decide +kernel
theorem x149LRLLR_ok : x149.left.right.left.left.right.ok sub120Knots samples sector149.left 73728 8192 = true := by decide +kernel
theorem x133LLRRL_ok : x133.left.left.right.right.left.ok sub120Knots samples sector133.left 49152 8192 = true := by decide +kernel
theorem x149LLLRLL_ok : x149.left.left.left.right.left.left.ok sub120Knots samples sector149.left 16384 4096 = true := by decide +kernel
theorem x117LRLLR_ok : x117.left.right.left.left.right.ok sub120Knots samples sector117.left 73728 8192 = true := by decide +kernel
theorem x165LLLLRLL_ok : x165.left.left.left.left.right.left.left.ok sub120Knots samples sector165.left 8192 2048 = true := by decide +kernel
theorem x101LLRLR_ok : x101.left.left.right.left.right.ok sub120Knots samples sector101.left 40960 8192 = true := by decide +kernel
theorem x85LRRLL_ok : x85.left.right.right.left.left.ok sub120Knots samples sector85.left 98304 8192 = true := by decide +kernel
theorem y133LLLLRR_ok : y133.left.left.left.left.right.right.ok sub120Knots samples sector133.right 12288 4096 = true := by decide +kernel
theorem sector5_ok : sector5.ok ends = true := by decide +kernel
theorem x69LRLR_ok : x69.left.right.left.right.ok sub120Knots samples sector69.left 81920 16384 = true := by decide +kernel
theorem x53LRLL_ok : x53.left.right.left.left.ok sub120Knots samples sector53.left 65536 16384 = true := by decide +kernel
theorem y101LLLLL_ok : y101.left.left.left.left.left.ok sub120Knots samples sector101.right 0 8192 = true := by decide +kernel
theorem tiles117AAABBA_ok : tiles117AAABBA.ok sector117 16384 8192 4096 x117.left.left.left.right.left.left y117.left.left.left.left.right.left = true := by decide +kernel
theorem x101LLLL_ok : x101.left.left.left.left.ok sub120Knots samples sector101.left 0 16384 = true := by decide +kernel
theorem y149R_ok : y149.right.ok sub120Knots samples sector149.right 131072 131072 = true := by decide +kernel
theorem tiles117AAABD_ok : tiles117AAABD.ok sector117 24576 8192 8192 x117.left.left.left.right.right y117.left.left.left.left.right = true := by decide +kernel
theorem tiles117ABBCD_ok : tiles117ABBCD.ok sector117 90112 40960 8192 x117.left.right.left.right.right y117.left.left.right.left.right = true := by decide +kernel
theorem tiles165AAACAB_ok : tiles165AAACAB.ok sector165 20480 16384 4096 x165.left.left.left.right.left.right y165.left.left.left.right.left.left = true := by decide +kernel
theorem tiles149AACBD_ok : tiles149AACBD.ok sector149 57344 40960 8192 x149.left.left.right.right.right y149.left.left.right.left.right = true := by decide +kernel
theorem tiles165AACCA_ok : tiles165AACCA.ok sector165 49152 49152 8192 x165.left.left.right.right.left y165.left.left.right.right.left = true := by decide +kernel
theorem tiles53B_ok : tiles53B.ok sector53 131072 0 131072 x53.right y53.left = true := by decide +kernel
theorem tiles133AABBD_ok : tiles133AABBD.ok sector133 40960 24576 8192 x133.left.left.right.left.right y133.left.left.left.right.right = true := by decide +kernel
theorem y165LLLR_head : rootCheck sector165.right 16384 16384 y165.left.left.left.right = true := by decide +kernel
theorem y149LLR_head : rootCheck sector149.right 32768 32768 y149.left.left.right = true := by decide +kernel
theorem y133L_head : rootCheck sector133.right 0 131072 y133.left = true := by decide +kernel
theorem x165L_head : rootCheck sector165.left 0 131072 x165.left = true := by decide +kernel
theorem x165LLLRL_head : rootCheck sector165.left 16384 8192 x165.left.left.left.right.left = true := by decide +kernel
theorem y117_head : rootCheck sector117.right 0 262144 y117 = true := by decide +kernel
theorem y117LLRL_head : rootCheck sector117.right 32768 16384 y117.left.left.right.left = true := by decide +kernel
theorem x149LRL_head : rootCheck sector149.left 65536 32768 x149.left.right.left = true := by decide +kernel
theorem x149LLLLR_head : rootCheck sector149.left 8192 8192 x149.left.left.left.left.right = true := by decide +kernel
theorem y101LLLLR_head : rootCheck sector101.right 8192 8192 y101.left.left.left.left.right = true := by decide +kernel
theorem x133LLRL_head : rootCheck sector133.left 32768 16384 x133.left.left.right.left = true := by decide +kernel
theorem tiles165AAACB_ok : tiles165AAACB.ok sector165 24576 16384 8192 x165.left.left.left.right.right y165.left.left.left.right.left = true := by decide +kernel
theorem x117LRL_head : rootCheck sector117.left 65536 32768 x117.left.right.left = true := by decide +kernel
theorem x117LLL_head : rootCheck sector117.left 0 32768 x117.left.left.left = true := by decide +kernel
theorem y69_head : rootCheck sector69.right 0 262144 y69 = true := by decide +kernel
theorem y53LL_head : rootCheck sector53.right 0 65536 y53.left.left = true := by decide +kernel
theorem x101LLR_head : rootCheck sector101.left 32768 32768 x101.left.left.right = true := by decide +kernel
theorem tiles37AA_ok : tiles37AA.ok sector37 0 0 65536 x37.left.left y37.left.left = true := by decide +kernel
theorem tiles133AC_ok : tiles133AC.ok sector133 65536 65536 65536 x133.left.right y133.left.right = true := by decide +kernel
theorem x69L_head : rootCheck sector69.left 0 131072 x69.left = true := by decide +kernel
theorem tiles149AAAACC_ok : tiles149AAAACC.ok sector149 12288 12288 4096 x149.left.left.left.left.right.right y149.left.left.left.left.right.right = true := by decide +kernel
theorem x53LRR_head : rootCheck sector53.left 98304 32768 x53.left.right.right = true := by decide +kernel
theorem tiles165AAAAB_ok : tiles165AAAAB.ok sector165 8192 0 8192 x165.left.left.left.left.right y165.left.left.left.left.left = true := by decide +kernel
theorem x21L_head : rootCheck sector21.left 0 131072 x21.left = true := by decide +kernel
theorem tiles165B_ok : tiles165B.ok sector165 131072 0 131072 x165.right y165.left = true := by decide +kernel
theorem tiles85AAC_ok : tiles85AAC.ok sector85 32768 32768 32768 x85.left.left.right y85.left.left.right = true := by decide +kernel
theorem tiles69AABB_ok : tiles69AABB.ok sector69 32768 16384 16384 x69.left.left.right.left y69.left.left.left.right = true := by decide +kernel
theorem tiles149ABD_ok : tiles149ABD.ok sector149 98304 32768 32768 x149.left.right.right y149.left.left.right = true := by decide +kernel
theorem tiles133ABC_ok : tiles133ABC.ok sector133 98304 0 32768 x133.left.right.right y133.left.left.left = true := by decide +kernel
theorem tiles117ABC_ok : tiles117ABC.ok sector117 98304 0 32768 x117.left.right.right y117.left.left.left = true := by decide +kernel
theorem tiles117AABA_ok : tiles117AABA.ok sector117 32768 0 16384 x117.left.left.right.left y117.left.left.left.left = true := by decide +kernel
theorem tiles101ABBCB_ok : tiles101ABBCB.ok sector101 81920 40960 8192 x101.left.right.left.right.left y101.left.left.right.left.right = true := by decide +kernel
theorem tiles101AAAC_ok : tiles101AAAC.ok sector101 16384 16384 16384 x101.left.left.left.right y101.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
