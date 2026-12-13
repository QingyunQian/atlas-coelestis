import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y156LLLLRLRL_ok : y156.left.left.left.left.right.left.right.left.ok sub120Knots samples sector156.right 10240 1024 = true := by decide +kernel
theorem y92LLLLRL_ok : y92.left.left.left.left.right.left.ok sub120Knots samples sector92.right 8192 4096 = true := by decide +kernel
theorem x140LRLLL_ok : x140.left.right.left.left.left.ok sub120Knots samples sector140.left 65536 8192 = true := by decide +kernel
theorem y156LLRLRL_ok : y156.left.left.right.left.right.left.ok sub120Knots samples sector156.right 40960 4096 = true := by decide +kernel
theorem y156LR_ok : y156.left.right.ok sub120Knots samples sector156.right 65536 65536 = true := by decide +kernel
theorem y108LLLRL_ok : y108.left.left.left.right.left.ok sub120Knots samples sector108.right 16384 8192 = true := by decide +kernel
theorem x92LLRR_ok : x92.left.left.right.right.ok sub120Knots samples sector92.left 49152 16384 = true := by decide +kernel
theorem x140LLRRR_ok : x140.left.left.right.right.right.ok sub120Knots samples sector140.left 57344 8192 = true := by decide +kernel
theorem x124LLRLL_ok : x124.left.left.right.left.left.ok sub120Knots samples sector124.left 32768 8192 = true := by decide +kernel
theorem x108LRLLR_ok : x108.left.right.left.left.right.ok sub120Knots samples sector108.left 73728 8192 = true := by decide +kernel
theorem x108LLRLL_ok : x108.left.left.right.left.left.ok sub120Knots samples sector108.left 32768 8192 = true := by decide +kernel
theorem x124LRLRLL_ok : x124.left.right.left.right.left.left.ok sub120Knots samples sector124.left 81920 4096 = true := by decide +kernel
theorem x76LRRR_ok : x76.left.right.right.right.ok sub120Knots samples sector76.left 114688 16384 = true := by decide +kernel
theorem x76LRLR_ok : x76.left.right.left.right.ok sub120Knots samples sector76.left 81920 16384 = true := by decide +kernel
theorem x124LLLL_ok : x124.left.left.left.left.ok sub120Knots samples sector124.left 0 16384 = true := by decide +kernel
theorem x92LLLRRLR_ok : x92.left.left.left.right.right.left.right.ok sub120Knots samples sector92.left 26624 2048 = true := by decide +kernel
theorem x60LRRL_ok : x60.left.right.right.left.ok sub120Knots samples sector60.left 98304 16384 = true := by decide +kernel
theorem x156LRR_ok : x156.left.right.right.ok sub120Knots samples sector156.left 98304 32768 = true := by decide +kernel
theorem x28LRL_ok : x28.left.right.left.ok sub120Knots samples sector28.left 65536 32768 = true := by decide +kernel
theorem x44LRRL_ok : x44.left.right.right.left.ok sub120Knots samples sector44.left 98304 16384 = true := by decide +kernel
theorem x12R_ok : x12.right.ok sub120Knots samples sector12.left 131072 131072 = true := by decide +kernel
theorem tiles76AABA_ok : tiles76AABA.ok sector76 32768 0 16384 x76.left.left.right.left y76.left.left.left.left = true := by decide +kernel
theorem y92LR_ok : y92.left.right.ok sub120Knots samples sector92.right 65536 65536 = true := by decide +kernel
theorem tiles92ABAD_ok : tiles92ABAD.ok sector92 81920 16384 16384 x92.left.right.left.right y92.left.left.left.right = true := by decide +kernel
theorem tiles156AAAACC_ok : tiles156AAAACC.ok sector156 12288 12288 4096 x156.left.left.left.left.right.right y156.left.left.left.left.right.right = true := by decide +kernel
theorem tiles156AC_ok : tiles156AC.ok sector156 65536 65536 65536 x156.left.right y156.left.right = true := by decide +kernel
theorem tiles92ABABD_ok : tiles92ABABD.ok sector92 73728 24576 8192 x92.left.right.left.left.right y92.left.left.left.right.right = true := by decide +kernel
theorem y156LL_head : rootCheck sector156.right 0 65536 y156.left.left = true := by decide +kernel
theorem y156LLLRL_head : rootCheck sector156.right 16384 8192 y156.left.left.left.right.left = true := by decide +kernel
theorem y140LL_head : rootCheck sector140.right 0 65536 y140.left.left = true := by decide +kernel
theorem tiles76ABCD_ok : tiles76ABCD.ok sector76 114688 16384 16384 x76.left.right.right.right y76.left.left.left.right = true := by decide +kernel
theorem y124LLL_head : rootCheck sector124.right 0 32768 y124.left.left.left = true := by decide +kernel
theorem x156LL_head : rootCheck sector156.left 0 65536 x156.left.left = true := by decide +kernel
theorem x156LLLRLR_head : rootCheck sector156.left 20480 4096 x156.left.left.left.right.left.right = true := by decide +kernel
theorem y108_head : rootCheck sector108.right 0 262144 y108 = true := by decide +kernel
theorem y108LLLR_head : rootCheck sector108.right 16384 16384 y108.left.left.left.right = true := by decide +kernel
theorem x140LRL_head : rootCheck sector140.left 65536 32768 x140.left.right.left = true := by decide +kernel
theorem x140LLLL_head : rootCheck sector140.left 0 16384 x140.left.left.left.left = true := by decide +kernel
theorem y92LL_head : rootCheck sector92.right 0 65536 y92.left.left = true := by decide +kernel
theorem x124LR_head : rootCheck sector124.left 65536 65536 x124.left.right = true := by decide +kernel
theorem x124LLRRR_head : rootCheck sector124.left 57344 8192 x124.left.left.right.right.right = true := by decide +kernel
theorem tiles92B_ok : tiles92B.ok sector92 131072 0 131072 x92.right y92.left = true := by decide +kernel
theorem x108LRLRR_head : rootCheck sector108.left 90112 8192 x108.left.right.left.right.right = true := by decide +kernel
theorem x108LLLRLR_head : rootCheck sector108.left 20480 4096 x108.left.left.left.right.left.right = true := by decide +kernel
theorem x92L_head : rootCheck sector92.left 0 131072 x92.left = true := by decide +kernel
theorem x92LRR_head : rootCheck sector92.left 98304 32768 x92.left.right.right = true := by decide +kernel
theorem x92LLLRR_head : rootCheck sector92.left 24576 8192 x92.left.left.left.right.right = true := by decide +kernel
theorem x76LLR_head : rootCheck sector76.left 32768 32768 x76.left.left.right = true := by decide +kernel
theorem x60LL_head : rootCheck sector60.left 0 65536 x60.left.left = true := by decide +kernel
theorem x44LR_head : rootCheck sector44.left 65536 65536 x44.left.right = true := by decide +kernel
theorem tiles92AAABA_ok : tiles92AAABA.ok sector92 16384 0 8192 x92.left.left.left.right.left y92.left.left.left.left.left = true := by decide +kernel
theorem tiles156AAACAC_ok : tiles156AAACAC.ok sector156 20480 20480 4096 x156.left.left.left.right.left.right y156.left.left.left.right.left.right = true := by decide +kernel
theorem x12_head : rootCheck sector12.left 0 262144 x12 = true := by decide +kernel
theorem tiles92AAAC_ok : tiles92AAAC.ok sector92 16384 16384 16384 x92.left.left.left.right y92.left.left.left.right = true := by decide +kernel
theorem tiles76ABAA_ok : tiles76ABAA.ok sector76 65536 0 16384 x76.left.right.left.left y76.left.left.left.left = true := by decide +kernel
theorem tiles44ABB_ok : tiles44ABB.ok sector44 65536 32768 32768 x44.left.right.left y44.left.left.right = true := by decide +kernel
theorem tiles156AACCC_ok : tiles156AACCC.ok sector156 57344 57344 8192 x156.left.left.right.right.right y156.left.left.right.right.right = true := by decide +kernel
theorem tiles140ABC_ok : tiles140ABC.ok sector140 98304 0 32768 x140.left.right.right y140.left.left.left = true := by decide +kernel
theorem tiles140AAAACC_ok : tiles140AAAACC.ok sector140 12288 12288 4096 x140.left.left.left.left.right.right y140.left.left.left.left.right.right = true := by decide +kernel
theorem tiles124AABBB_ok : tiles124AABBB.ok sector124 32768 24576 8192 x124.left.left.right.left.left y124.left.left.left.right.right = true := by decide +kernel
theorem tiles108ABBCB_ok : tiles108ABBCB.ok sector108 81920 40960 8192 x108.left.right.left.right.left y108.left.left.right.left.right = true := by decide +kernel
theorem y60R_ok : y60.right.ok sub120Knots samples sector60.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
