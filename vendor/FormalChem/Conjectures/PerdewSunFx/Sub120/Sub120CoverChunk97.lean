import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y149LLRRL_ok : y149.left.left.right.right.left.ok sub120Knots samples sector149.right 49152 8192 = true := by decide +kernel
theorem x149LRLLL_ok : x149.left.right.left.left.left.ok sub120Knots samples sector149.left 65536 8192 = true := by decide +kernel
theorem x117LLRLR_ok : x117.left.left.right.left.right.ok sub120Knots samples sector117.left 40960 8192 = true := by decide +kernel
theorem y165LLLLLLLR_ok : y165.left.left.left.left.left.left.left.right.ok sub120Knots samples sector165.right 1024 1024 = true := by decide +kernel
theorem y101LLLLRLL_ok : y101.left.left.left.left.right.left.left.ok sub120Knots samples sector101.right 8192 2048 = true := by decide +kernel
theorem x165LLRRL_ok : x165.left.left.right.right.left.ok sub120Knots samples sector165.left 49152 8192 = true := by decide +kernel
theorem y117LLLRR_ok : y117.left.left.left.right.right.ok sub120Knots samples sector117.right 24576 8192 = true := by decide +kernel
theorem y101LLLRR_ok : y101.left.left.left.right.right.ok sub120Knots samples sector101.right 24576 8192 = true := by decide +kernel
theorem x133LRLLL_ok : x133.left.right.left.left.left.ok sub120Knots samples sector133.left 65536 8192 = true := by decide +kernel
theorem x101LLLRRLL_ok : x101.left.left.left.right.right.left.left.ok sub120Knots samples sector101.left 24576 2048 = true := by decide +kernel
theorem y165LLLLRR_ok : y165.left.left.left.left.right.right.ok sub120Knots samples sector165.right 12288 4096 = true := by decide +kernel
theorem x101LRLLL_ok : x101.left.right.left.left.left.ok sub120Knots samples sector101.left 65536 8192 = true := by decide +kernel
theorem y117LLLLL_ok : y117.left.left.left.left.left.ok sub120Knots samples sector117.right 0 8192 = true := by decide +kernel
theorem x53R_ok : x53.right.ok sub120Knots samples sector53.left 131072 131072 = true := by decide +kernel
theorem sector133_ok : sector133.ok ends = true := by decide +kernel
theorem x149LLLLRRRR_ok : x149.left.left.left.left.right.right.right.right.ok sub120Knots samples sector149.left 15360 1024 = true := by decide +kernel
theorem x117LLLL_ok : x117.left.left.left.left.ok sub120Knots samples sector117.left 0 16384 = true := by decide +kernel
theorem x165LRLR_ok : x165.left.right.left.right.ok sub120Knots samples sector165.left 81920 16384 = true := by decide +kernel
theorem x101LRRR_ok : x101.left.right.right.right.ok sub120Knots samples sector101.left 114688 16384 = true := by decide +kernel
theorem y69LLR_ok : y69.left.left.right.ok sub120Knots samples sector69.right 32768 32768 = true := by decide +kernel
theorem tiles149AAACB_ok : tiles149AAACB.ok sector149 24576 16384 8192 x149.left.left.left.right.right y149.left.left.left.right.left = true := by decide +kernel
theorem tiles117AABBA_ok : tiles117AABBA.ok sector117 32768 16384 8192 x117.left.left.right.left.left y117.left.left.left.right.left = true := by decide +kernel
theorem tiles149ABBBD_ok : tiles149ABBBD.ok sector149 73728 57344 8192 x149.left.right.left.left.right y149.left.left.right.right.right = true := by decide +kernel
theorem tiles117AABDB_ok : tiles117AABDB.ok sector117 49152 24576 8192 x117.left.left.right.right.left y117.left.left.left.right.right = true := by decide +kernel
theorem tiles165AACAB_ok : tiles165AACAB.ok sector165 40960 32768 8192 x165.left.left.right.left.right y165.left.left.right.left.left = true := by decide +kernel
theorem x85LLLL_ok : x85.left.left.left.left.ok sub120Knots samples sector85.left 0 16384 = true := by decide +kernel
theorem tiles5_ok : tiles5.ok sector5 0 0 262144 x5 y5 = true := by decide +kernel
theorem tiles149AAAAA_ok : tiles149AAAAA.ok sector149 0 0 8192 x149.left.left.left.left.left y149.left.left.left.left.left = true := by decide +kernel
theorem y165LLLL_head : rootCheck sector165.right 0 16384 y165.left.left.left.left = true := by decide +kernel
theorem y149LLRR_head : rootCheck sector149.right 49152 16384 y149.left.left.right.right = true := by decide +kernel
theorem y133LL_head : rootCheck sector133.right 0 65536 y133.left.left = true := by decide +kernel
theorem x165LR_head : rootCheck sector165.left 65536 65536 x165.left.right = true := by decide +kernel
theorem x165LLLL_head : rootCheck sector165.left 0 16384 x165.left.left.left.left = true := by decide +kernel
theorem y117L_head : rootCheck sector117.right 0 131072 y117.left = true := by decide +kernel
theorem y117LLLLRL_head : rootCheck sector117.right 8192 4096 y117.left.left.left.left.right.left = true := by decide +kernel
theorem x149LLRL_head : rootCheck sector149.left 32768 16384 x149.left.left.right.left = true := by decide +kernel
theorem y101_head : rootCheck sector101.right 0 262144 y101 = true := by decide +kernel
theorem y101LLR_head : rootCheck sector101.right 32768 32768 y101.left.left.right = true := by decide +kernel
theorem x133LRL_head : rootCheck sector133.left 65536 32768 x133.left.right.left = true := by decide +kernel
theorem tiles165AACCB_ok : tiles165AACCB.ok sector165 57344 49152 8192 x165.left.left.right.right.right y165.left.left.right.right.left = true := by decide +kernel
theorem x117LRLL_head : rootCheck sector117.left 65536 16384 x117.left.right.left.left = true := by decide +kernel
theorem tiles85B_ok : tiles85B.ok sector85 131072 0 131072 x85.right y85.left = true := by decide +kernel
theorem tiles165AACB_ok : tiles165AACB.ok sector165 49152 32768 16384 x165.left.left.right.right y165.left.left.right.left = true := by decide +kernel
theorem x101LRR_head : rootCheck sector101.left 98304 32768 x101.left.right.right = true := by decide +kernel
theorem x101LLLRR_head : rootCheck sector101.left 24576 8192 x101.left.left.left.right.right = true := by decide +kernel
theorem x85LRR_head : rootCheck sector85.left 98304 32768 x85.left.right.right = true := by decide +kernel
theorem x85LLLRR_head : rootCheck sector85.left 24576 8192 x85.left.left.left.right.right = true := by decide +kernel
theorem x69LLRL_head : rootCheck sector69.left 32768 16384 x69.left.left.right.left = true := by decide +kernel
theorem tiles149AACC_ok : tiles149AACC.ok sector149 49152 49152 16384 x149.left.left.right.right y149.left.left.right.right = true := by decide +kernel
theorem tiles117ABBD_ok : tiles117ABBD.ok sector117 81920 49152 16384 x117.left.right.left.right y117.left.left.right.right = true := by decide +kernel
theorem x37LRL_head : rootCheck sector37.left 65536 32768 x37.left.right.left = true := by decide +kernel
theorem tiles101AAABA_ok : tiles101AAABA.ok sector101 16384 0 8192 x101.left.left.left.right.left y101.left.left.left.left.left = true := by decide +kernel
theorem tiles85ABDB_ok : tiles85ABDB.ok sector85 98304 49152 16384 x85.left.right.right.left y85.left.left.right.right = true := by decide +kernel
theorem tiles85ABAA_ok : tiles85ABAA.ok sector85 65536 0 16384 x85.left.right.left.left y85.left.left.left.left = true := by decide +kernel
theorem tiles69AABD_ok : tiles69AABD.ok sector69 49152 16384 16384 x69.left.left.right.right y69.left.left.left.right = true := by decide +kernel
theorem tiles21C_ok : tiles21C.ok sector21 131072 131072 131072 x21.right y21.right = true := by decide +kernel
theorem tiles133C_ok : tiles133C.ok sector133 131072 131072 131072 x133.right y133.right = true := by decide +kernel
theorem tiles117C_ok : tiles117C.ok sector117 131072 131072 131072 x117.right y117.right = true := by decide +kernel
theorem tiles117AABBB_ok : tiles117AABBB.ok sector117 32768 24576 8192 x117.left.left.right.left.left y117.left.left.left.right.right = true := by decide +kernel
theorem tiles101ABBCD_ok : tiles101ABBCD.ok sector101 90112 40960 8192 x101.left.right.left.right.right y101.left.left.right.left.right = true := by decide +kernel
theorem tiles101AABC_ok : tiles101AABC.ok sector101 49152 0 16384 x101.left.left.right.right y101.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
