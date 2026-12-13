import Conjectures.PerdewSunFx.Sub120.Sub120CoverData5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y165LLLLLLLL_ok : y165.left.left.left.left.left.left.left.left.ok sub120Knots samples sector165.right 0 1024 = true := by decide +kernel
theorem x133LLLRLL_ok : x133.left.left.left.right.left.left.ok sub120Knots samples sector133.left 16384 4096 = true := by decide +kernel
theorem y165LLLLRLL_ok : y165.left.left.left.left.right.left.left.ok sub120Knots samples sector165.right 8192 2048 = true := by decide +kernel
theorem y165LLLLLLR_ok : y165.left.left.left.left.left.left.right.ok sub120Knots samples sector165.right 2048 2048 = true := by decide +kernel
theorem x101LRRL_ok : x101.left.right.right.left.ok sub120Knots samples sector101.left 98304 16384 = true := by decide +kernel
theorem x165LLLRR_ok : x165.left.left.left.right.right.ok sub120Knots samples sector165.left 24576 8192 = true := by decide +kernel
theorem y101LLRLL_ok : y101.left.left.right.left.left.ok sub120Knots samples sector101.right 32768 8192 = true := by decide +kernel
theorem x149LLRLR_ok : x149.left.left.right.left.right.ok sub120Knots samples sector149.left 40960 8192 = true := by decide +kernel
theorem y165LLLLLR_ok : y165.left.left.left.left.left.right.ok sub120Knots samples sector165.right 4096 4096 = true := by decide +kernel
theorem x69LRRL_ok : x69.left.right.right.left.ok sub120Knots samples sector69.left 98304 16384 = true := by decide +kernel
theorem y133LR_ok : y133.left.right.ok sub120Knots samples sector133.right 65536 65536 = true := by decide +kernel
theorem x101LLRRR_ok : x101.left.left.right.right.right.ok sub120Knots samples sector101.left 57344 8192 = true := by decide +kernel
theorem x85LRRR_ok : x85.left.right.right.right.ok sub120Knots samples sector85.left 114688 16384 = true := by decide +kernel
theorem x101LLRRL_ok : x101.left.left.right.right.left.ok sub120Knots samples sector101.left 49152 8192 = true := by decide +kernel
theorem sector21_ok : sector21.ok ends = true := by decide +kernel
theorem x117R_ok : x117.right.ok sub120Knots samples sector117.left 131072 131072 = true := by decide +kernel
theorem x149LRR_ok : x149.left.right.right.ok sub120Knots samples sector149.left 98304 32768 = true := by decide +kernel
theorem tiles165AAAAAA_ok : tiles165AAAAAA.ok sector165 0 0 4096 x165.left.left.left.left.left.left y165.left.left.left.left.left.left = true := by decide +kernel
theorem y165R_ok : y165.right.ok sub120Knots samples sector165.right 131072 131072 = true := by decide +kernel
theorem x37LRLL_ok : x37.left.right.left.left.ok sub120Knots samples sector37.left 65536 16384 = true := by decide +kernel
theorem x69LLL_ok : x69.left.left.left.ok sub120Knots samples sector69.left 0 32768 = true := by decide +kernel
theorem x21LRR_ok : x21.left.right.right.ok sub120Knots samples sector21.left 98304 32768 = true := by decide +kernel
theorem tiles101ABDA_ok : tiles101ABDA.ok sector101 98304 32768 16384 x101.left.right.right.left y101.left.left.right.left = true := by decide +kernel
theorem tiles165ACA_ok : tiles165ACA.ok sector165 65536 65536 32768 x165.left.right.left y165.left.right.left = true := by decide +kernel
theorem tiles133ABBA_ok : tiles133ABBA.ok sector133 65536 32768 16384 x133.left.right.left.left y133.left.left.right.left = true := by decide +kernel
theorem tiles117ABD_ok : tiles117ABD.ok sector117 98304 32768 32768 x117.left.right.right y117.left.left.right = true := by decide +kernel
theorem tiles101ABABB_ok : tiles101ABABB.ok sector101 65536 24576 8192 x101.left.right.left.left.left y101.left.left.left.right.right = true := by decide +kernel
theorem tiles133ABBB_ok : tiles133ABBB.ok sector133 65536 49152 16384 x133.left.right.left.left y133.left.left.right.right = true := by decide +kernel
theorem y165LLRL_head : rootCheck sector165.right 32768 16384 y165.left.left.right.left = true := by decide +kernel
theorem y149_head : rootCheck sector149.right 0 262144 y149 = true := by decide +kernel
theorem y149LLLLRL_head : rootCheck sector149.right 8192 4096 y149.left.left.left.left.right.left = true := by decide +kernel
theorem y133LLLLR_head : rootCheck sector133.right 8192 8192 y133.left.left.left.left.right = true := by decide +kernel
theorem x165LLRLR_head : rootCheck sector165.left 40960 8192 x165.left.left.right.left.right = true := by decide +kernel
theorem tiles69ABCB_ok : tiles69ABCB.ok sector69 98304 16384 16384 x69.left.right.right.left y69.left.left.left.right = true := by decide +kernel
theorem y117LLLLR_head : rootCheck sector117.right 8192 8192 y117.left.left.left.left.right = true := by decide +kernel
theorem x149LLRR_head : rootCheck sector149.left 49152 16384 x149.left.left.right.right = true := by decide +kernel
theorem tiles149AACBB_ok : tiles149AACBB.ok sector149 49152 40960 8192 x149.left.left.right.right.left y149.left.left.right.left.right = true := by decide +kernel
theorem x133LR_head : rootCheck sector133.left 65536 65536 x133.left.right = true := by decide +kernel
theorem x133LLLL_head : rootCheck sector133.left 0 16384 x133.left.left.left.left = true := by decide +kernel
theorem y85LL_head : rootCheck sector85.right 0 65536 y85.left.left = true := by decide +kernel
theorem x21LL_ok : x21.left.left.ok sub120Knots samples sector21.left 0 65536 = true := by decide +kernel
theorem x117LLLRLL_head : rootCheck sector117.left 16384 4096 x117.left.left.left.right.left.left = true := by decide +kernel
theorem tiles85AABD_ok : tiles85AABD.ok sector85 49152 16384 16384 x85.left.left.right.right y85.left.left.left.right = true := by decide +kernel
theorem x101LR_head : rootCheck sector101.left 65536 65536 x101.left.right = true := by decide +kernel
theorem x101LLLR_head : rootCheck sector101.left 16384 16384 x101.left.left.left.right = true := by decide +kernel
theorem x85LR_head : rootCheck sector85.left 65536 65536 x85.left.right = true := by decide +kernel
theorem x85LLLR_head : rootCheck sector85.left 16384 16384 x85.left.left.left.right = true := by decide +kernel
theorem x69LLR_head : rootCheck sector69.left 32768 32768 x69.left.left.right = true := by decide +kernel
theorem tiles165AAB_ok : tiles165AAB.ok sector165 32768 0 32768 x165.left.left.right y165.left.left.left = true := by decide +kernel
theorem tiles149B_ok : tiles149B.ok sector149 131072 0 131072 x149.right y149.left = true := by decide +kernel
theorem x37LR_head : rootCheck sector37.left 65536 65536 x37.left.right = true := by decide +kernel
theorem tiles117AAABBD_ok : tiles117AAABBD.ok sector117 20480 12288 4096 x117.left.left.left.right.left.right y117.left.left.left.left.right.right = true := by decide +kernel
theorem tiles85ABDD_ok : tiles85ABDD.ok sector85 114688 49152 16384 x85.left.right.right.right y85.left.left.right.right = true := by decide +kernel
theorem tiles85ABAC_ok : tiles85ABAC.ok sector85 81920 0 16384 x85.left.right.left.right y85.left.left.left.left = true := by decide +kernel
theorem tiles69AAC_ok : tiles69AAC.ok sector69 32768 32768 32768 x69.left.left.right y69.left.left.right = true := by decide +kernel
theorem tiles37ABB_ok : tiles37ABB.ok sector37 65536 32768 32768 x37.left.right.left y37.left.left.right = true := by decide +kernel
theorem tiles149AAAACBC_ok : tiles149AAAACBC.ok sector149 14336 8192 2048 x149.left.left.left.left.right.right.right y149.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles133AABA_ok : tiles133AABA.ok sector133 32768 0 16384 x133.left.left.right.left y133.left.left.left.left = true := by decide +kernel
theorem tiles117AABC_ok : tiles117AABC.ok sector117 49152 0 16384 x117.left.left.right.right y117.left.left.left.left = true := by decide +kernel
theorem tiles101ABBD_ok : tiles101ABBD.ok sector101 81920 49152 16384 x101.left.right.left.right y101.left.left.right.right = true := by decide +kernel
theorem tiles101AABDB_ok : tiles101AABDB.ok sector101 49152 24576 8192 x101.left.left.right.right.left y101.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
