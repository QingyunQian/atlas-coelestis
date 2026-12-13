import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x165LLLLRLR_ok : x165.left.left.left.left.right.left.right.ok sub120Knots samples sector165.left 10240 2048 = true := by decide +kernel
theorem x149LLRRR_ok : x149.left.left.right.right.right.ok sub120Knots samples sector149.left 57344 8192 = true := by decide +kernel
theorem x133LRLR_ok : x133.left.right.left.right.ok sub120Knots samples sector133.left 81920 16384 = true := by decide +kernel
theorem y117LLLLRLR_ok : y117.left.left.left.left.right.left.right.ok sub120Knots samples sector117.right 10240 2048 = true := by decide +kernel
theorem x149LLLRR_ok : x149.left.left.left.right.right.ok sub120Knots samples sector149.left 24576 8192 = true := by decide +kernel
theorem y133LLLLRLR_ok : y133.left.left.left.left.right.left.right.ok sub120Knots samples sector133.right 10240 2048 = true := by decide +kernel
theorem x85LLRL_ok : x85.left.left.right.left.ok sub120Knots samples sector85.left 32768 16384 = true := by decide +kernel
theorem x149LLRRL_ok : x149.left.left.right.right.left.ok sub120Knots samples sector149.left 49152 8192 = true := by decide +kernel
theorem x117LLLRR_ok : x117.left.left.left.right.right.ok sub120Knots samples sector117.left 24576 8192 = true := by decide +kernel
theorem x117LLRRL_ok : x117.left.left.right.right.left.ok sub120Knots samples sector117.left 49152 8192 = true := by decide +kernel
theorem x117LRLRR_ok : x117.left.right.left.right.right.ok sub120Knots samples sector117.left 90112 8192 = true := by decide +kernel
theorem x85R_ok : x85.right.ok sub120Knots samples sector85.left 131072 131072 = true := by decide +kernel
theorem x69R_ok : x69.right.ok sub120Knots samples sector69.left 131072 131072 = true := by decide +kernel
theorem x85LRLL_ok : x85.left.right.left.left.ok sub120Knots samples sector85.left 65536 16384 = true := by decide +kernel
theorem sector149_ok : sector149.ok ends = true := by decide +kernel
theorem x69LLRR_ok : x69.left.left.right.right.ok sub120Knots samples sector69.left 49152 16384 = true := by decide +kernel
theorem y117LR_ok : y117.left.right.ok sub120Knots samples sector117.right 65536 65536 = true := by decide +kernel
theorem tiles149AAAACBB_ok : tiles149AAAACBB.ok sector149 12288 10240 2048 x149.left.left.left.left.right.right.left y149.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles117AAABBC_ok : tiles117AAABBC.ok sector117 20480 8192 4096 x117.left.left.left.right.left.right y117.left.left.left.left.right.left = true := by decide +kernel
theorem y85LLLLL_ok : y85.left.left.left.left.left.ok sub120Knots samples sector85.right 0 8192 = true := by decide +kernel
theorem x37LL_ok : x37.left.left.ok sub120Knots samples sector37.left 0 65536 = true := by decide +kernel
theorem tiles165AACAC_ok : tiles165AACAC.ok sector165 40960 40960 8192 x165.left.left.right.left.right y165.left.left.right.left.right = true := by decide +kernel
theorem x85LLLRL_ok : x85.left.left.left.right.left.ok sub120Knots samples sector85.left 16384 8192 = true := by decide +kernel
theorem tiles117ABBAC_ok : tiles117ABBAC.ok sector117 73728 32768 8192 x117.left.right.left.left.right y117.left.left.right.left.left = true := by decide +kernel
theorem tiles37ABA_ok : tiles37ABA.ok sector37 65536 0 32768 x37.left.right.left y37.left.left.left = true := by decide +kernel
theorem tiles165AACAA_ok : tiles165AACAA.ok sector165 32768 32768 8192 x165.left.left.right.left.left y165.left.left.right.left.left = true := by decide +kernel
theorem tiles133AACBA_ok : tiles133AACBA.ok sector133 49152 32768 8192 x133.left.left.right.right.left y133.left.left.right.left.left = true := by decide +kernel
theorem tiles37ABC_ok : tiles37ABC.ok sector37 98304 0 32768 x37.left.right.right y37.left.left.left = true := by decide +kernel
theorem y165LLR_head : rootCheck sector165.right 32768 32768 y165.left.left.right = true := by decide +kernel
theorem y165LLLLLL_head : rootCheck sector165.right 0 4096 y165.left.left.left.left.left.left = true := by decide +kernel
theorem y149LLLL_head : rootCheck sector149.right 0 16384 y149.left.left.left.left = true := by decide +kernel
theorem y133LLLR_head : rootCheck sector133.right 16384 16384 y133.left.left.left.right = true := by decide +kernel
theorem x165LLRR_head : rootCheck sector165.left 49152 16384 x165.left.left.right.right = true := by decide +kernel
theorem x165LLLLLL_head : rootCheck sector165.left 0 4096 x165.left.left.left.left.left.left = true := by decide +kernel
theorem y117LLLR_head : rootCheck sector117.right 16384 16384 y117.left.left.left.right = true := by decide +kernel
theorem x149LL_head : rootCheck sector149.left 0 65536 x149.left.left = true := by decide +kernel
theorem x149LLLLRRR_head : rootCheck sector149.left 14336 2048 x149.left.left.left.left.right.right.right = true := by decide +kernel
theorem x133_head : rootCheck sector133.left 0 262144 x133 = true := by decide +kernel
theorem x133LLLR_head : rootCheck sector133.left 16384 16384 x133.left.left.left.right = true := by decide +kernel
theorem y85_head : rootCheck sector85.right 0 262144 y85 = true := by decide +kernel
theorem y85LLL_head : rootCheck sector85.right 0 32768 y85.left.left.left = true := by decide +kernel
theorem x117LLLRL_head : rootCheck sector117.left 16384 8192 x117.left.left.left.right.left = true := by decide +kernel
theorem y69LL_head : rootCheck sector69.right 0 65536 y69.left.left = true := by decide +kernel
theorem x101_head : rootCheck sector101.left 0 262144 x101 = true := by decide +kernel
theorem x101LLRL_head : rootCheck sector101.left 32768 16384 x101.left.left.right.left = true := by decide +kernel
theorem x85_head : rootCheck sector85.left 0 262144 x85 = true := by decide +kernel
theorem x85LLR_head : rootCheck sector85.left 32768 32768 x85.left.left.right = true := by decide +kernel
theorem x69LRL_head : rootCheck sector69.left 65536 32768 x69.left.right.left = true := by decide +kernel
theorem tiles85AABC_ok : tiles85AABC.ok sector85 49152 0 16384 x85.left.left.right.right y85.left.left.left.left = true := by decide +kernel
theorem x53LL_head : rootCheck sector53.left 0 65536 x53.left.left = true := by decide +kernel
theorem tiles133AACBD_ok : tiles133AACBD.ok sector133 57344 40960 8192 x133.left.left.right.right.right y133.left.left.right.left.right = true := by decide +kernel
theorem tiles149C_ok : tiles149C.ok sector149 131072 131072 131072 x149.right y149.right = true := by decide +kernel
theorem tiles101ABAD_ok : tiles101ABAD.ok sector101 81920 16384 16384 x101.left.right.left.right y101.left.left.left.right = true := by decide +kernel
theorem tiles69C_ok : tiles69C.ok sector69 131072 131072 131072 x69.right y69.right = true := by decide +kernel
theorem tiles53AC_ok : tiles53AC.ok sector53 65536 65536 65536 x53.left.right y53.left.right = true := by decide +kernel
theorem tiles149ABBC_ok : tiles149ABBC.ok sector149 81920 32768 16384 x149.left.right.left.right y149.left.left.right.left = true := by decide +kernel
theorem tiles133ABA_ok : tiles133ABA.ok sector133 65536 0 32768 x133.left.right.left y133.left.left.left = true := by decide +kernel
theorem tiles117ABBCA_ok : tiles117ABBCA.ok sector117 81920 32768 8192 x117.left.right.left.right.left y117.left.left.right.left.left = true := by decide +kernel
theorem tiles117AAABBB_ok : tiles117AAABBB.ok sector117 16384 12288 4096 x117.left.left.left.right.left.left y117.left.left.left.left.right.right = true := by decide +kernel
theorem tiles101ABBA_ok : tiles101ABBA.ok sector101 65536 32768 16384 x101.left.right.left.left y101.left.left.right.left = true := by decide +kernel
theorem y85R_ok : y85.right.ok sub120Knots samples sector85.right 131072 131072 = true := by decide +kernel
theorem y117R_ok : y117.right.ok sub120Knots samples sector117.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
