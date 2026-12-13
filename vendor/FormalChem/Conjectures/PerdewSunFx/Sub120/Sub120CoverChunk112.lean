import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y149LLLRL_ok : y149.left.left.left.right.left.ok sub120Knots samples sector149.right 16384 8192 = true := by decide +kernel
theorem x149LLLLRRLR_ok : x149.left.left.left.left.right.right.left.right.ok sub120Knots samples sector149.left 13312 1024 = true := by decide +kernel
theorem y165LLRLL_ok : y165.left.left.right.left.left.ok sub120Knots samples sector165.right 32768 8192 = true := by decide +kernel
theorem y85LLLLR_ok : y85.left.left.left.left.right.ok sub120Knots samples sector85.right 8192 8192 = true := by decide +kernel
theorem y149LLLLRLL_ok : y149.left.left.left.left.right.left.left.ok sub120Knots samples sector149.right 8192 2048 = true := by decide +kernel
theorem x165LLRLL_ok : x165.left.left.right.left.left.ok sub120Knots samples sector165.left 32768 8192 = true := by decide +kernel
theorem y69LLLL_ok : y69.left.left.left.left.ok sub120Knots samples sector69.right 0 16384 = true := by decide +kernel
theorem y149LLRRR_ok : y149.left.left.right.right.right.ok sub120Knots samples sector149.right 57344 8192 = true := by decide +kernel
theorem x117LRR_ok : x117.left.right.right.ok sub120Knots samples sector117.left 98304 32768 = true := by decide +kernel
theorem x117LLRRR_ok : x117.left.left.right.right.right.ok sub120Knots samples sector117.left 57344 8192 = true := by decide +kernel
theorem x101LLRLL_ok : x101.left.left.right.left.left.ok sub120Knots samples sector101.left 32768 8192 = true := by decide +kernel
theorem y53LLLL_ok : y53.left.left.left.left.ok sub120Knots samples sector53.right 0 16384 = true := by decide +kernel
theorem x85LLLRRR_ok : x85.left.left.left.right.right.right.ok sub120Knots samples sector85.left 28672 4096 = true := by decide +kernel
theorem y101LLLLRR_ok : y101.left.left.left.left.right.right.ok sub120Knots samples sector101.right 12288 4096 = true := by decide +kernel
theorem sector37_ok : sector37.ok ends = true := by decide +kernel
theorem x69LLRLR_ok : x69.left.left.right.left.right.ok sub120Knots samples sector69.left 40960 8192 = true := by decide +kernel
theorem x37R_ok : x37.right.ok sub120Knots samples sector37.left 131072 131072 = true := by decide +kernel
theorem x53LRRL_ok : x53.left.right.right.left.ok sub120Knots samples sector53.left 98304 16384 = true := by decide +kernel
theorem tiles149AAAACBD_ok : tiles149AAAACBD.ok sector149 14336 10240 2048 x149.left.left.left.left.right.right.right y149.left.left.left.left.right.left.right = true := by decide +kernel
theorem x37LRLR_ok : x37.left.right.left.right.ok sub120Knots samples sector37.left 81920 16384 = true := by decide +kernel
theorem tiles165AAACAA_ok : tiles165AAACAA.ok sector165 16384 16384 4096 x165.left.left.left.right.left.left y165.left.left.left.right.left.left = true := by decide +kernel
theorem tiles117AABBC_ok : tiles117AABBC.ok sector117 40960 16384 8192 x117.left.left.right.left.right y117.left.left.left.right.left = true := by decide +kernel
theorem y53LLR_ok : y53.left.left.right.ok sub120Knots samples sector53.right 32768 32768 = true := by decide +kernel
theorem tiles85ABDA_ok : tiles85ABDA.ok sector85 98304 32768 16384 x85.left.right.right.left y85.left.left.right.left = true := by decide +kernel
theorem tiles53ABA_ok : tiles53ABA.ok sector53 65536 0 32768 x53.left.right.left y53.left.left.left = true := by decide +kernel
theorem tiles85ABC_ok : tiles85ABC.ok sector85 98304 0 32768 x85.left.right.right y85.left.left.left = true := by decide +kernel
theorem tiles85ABDC_ok : tiles85ABDC.ok sector85 114688 32768 16384 x85.left.right.right.right y85.left.left.right.left = true := by decide +kernel
theorem tiles133AACBC_ok : tiles133AACBC.ok sector133 57344 32768 8192 x133.left.left.right.right.right y133.left.left.right.left.left = true := by decide +kernel
theorem y165LLLLR_head : rootCheck sector165.right 8192 8192 y165.left.left.left.left.right = true := by decide +kernel
theorem y149LLRL_head : rootCheck sector149.right 32768 16384 y149.left.left.right.left = true := by decide +kernel
theorem y133LLR_head : rootCheck sector133.right 32768 32768 y133.left.left.right = true := by decide +kernel
theorem x165LRL_head : rootCheck sector165.left 65536 32768 x165.left.right.left = true := by decide +kernel
theorem x165LLLLR_head : rootCheck sector165.left 8192 8192 x165.left.left.left.left.right = true := by decide +kernel
theorem y117LL_head : rootCheck sector117.right 0 65536 y117.left.left = true := by decide +kernel
theorem tiles85ABAB_ok : tiles85ABAB.ok sector85 65536 16384 16384 x85.left.right.left.left y85.left.left.left.right = true := by decide +kernel
theorem x149LLL_head : rootCheck sector149.left 0 32768 x149.left.left.left = true := by decide +kernel
theorem y101L_head : rootCheck sector101.right 0 131072 y101.left = true := by decide +kernel
theorem y101LLRL_head : rootCheck sector101.right 32768 16384 y101.left.left.right.left = true := by decide +kernel
theorem x133LRLL_head : rootCheck sector133.left 65536 16384 x133.left.right.left.left = true := by decide +kernel
theorem tiles101AABDA_ok : tiles101AABDA.ok sector101 49152 16384 8192 x101.left.left.right.right.left y101.left.left.left.right.left = true := by decide +kernel
theorem x117LL_head : rootCheck sector117.left 0 65536 x117.left.left = true := by decide +kernel
theorem tiles69ABCD_ok : tiles69ABCD.ok sector69 114688 16384 16384 x69.left.right.right.right y69.left.left.left.right = true := by decide +kernel
theorem y53_head : rootCheck sector53.right 0 262144 y53 = true := by decide +kernel
theorem y53L_head : rootCheck sector53.right 0 131072 y53.left = true := by decide +kernel
theorem x101LL_head : rootCheck sector101.left 0 65536 x101.left.left = true := by decide +kernel
theorem x5L_ok : x5.left.ok sub120Knots samples sector5.left 0 131072 = true := by decide +kernel
theorem x85LL_head : rootCheck sector85.left 0 65536 x85.left.left = true := by decide +kernel
theorem x69_head : rootCheck sector69.left 0 262144 x69 = true := by decide +kernel
theorem tiles149AAACC_ok : tiles149AAACC.ok sector149 24576 24576 8192 x149.left.left.left.right.right y149.left.left.left.right.right = true := by decide +kernel
theorem x53L_head : rootCheck sector53.left 0 131072 x53.left = true := by decide +kernel
theorem tiles149ABBD_ok : tiles149ABBD.ok sector149 81920 49152 16384 x149.left.right.left.right y149.left.left.right.right = true := by decide +kernel
theorem tiles101ABDD_ok : tiles101ABDD.ok sector101 114688 49152 16384 x101.left.right.right.right y101.left.left.right.right = true := by decide +kernel
theorem tiles85C_ok : tiles85C.ok sector85 131072 131072 131072 x85.right y85.right = true := by decide +kernel
theorem tiles85ABADC_ok : tiles85ABADC.ok sector85 90112 16384 8192 x85.left.right.left.right.right y85.left.left.left.right.left = true := by decide +kernel
theorem tiles69ABD_ok : tiles69ABD.ok sector69 98304 32768 32768 x69.left.right.right y69.left.left.right = true := by decide +kernel
theorem tiles53ABB_ok : tiles53ABB.ok sector53 65536 32768 32768 x53.left.right.left y53.left.left.right = true := by decide +kernel
theorem tiles149ABBBAC_ok : tiles149ABBBAC.ok sector149 69632 49152 4096 x149.left.right.left.left.left.right y149.left.left.right.right.left.left = true := by decide +kernel
theorem tiles133AACBB_ok : tiles133AACBB.ok sector133 49152 40960 8192 x133.left.left.right.right.left y133.left.left.right.left.right = true := by decide +kernel
theorem tiles117ABBAB_ok : tiles117ABBAB.ok sector117 65536 40960 8192 x117.left.right.left.left.left y117.left.left.right.left.right = true := by decide +kernel
theorem tiles101C_ok : tiles101C.ok sector101 131072 131072 131072 x101.right y101.right = true := by decide +kernel
theorem tiles101ABABC_ok : tiles101ABABC.ok sector101 73728 16384 8192 x101.left.right.left.left.right y101.left.left.left.right.left = true := by decide +kernel
theorem y69LR_ok : y69.left.right.ok sub120Knots samples sector69.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
