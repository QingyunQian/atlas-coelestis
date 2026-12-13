import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x156LLRRL_ok : x156.left.left.right.right.left.ok sub120Knots samples sector156.left 49152 8192 = true := by decide +kernel
theorem x156LLRLLL_ok : x156.left.left.right.left.left.left.ok sub120Knots samples sector156.left 32768 4096 = true := by decide +kernel
theorem x156LLRRRL_ok : x156.left.left.right.right.right.left.ok sub120Knots samples sector156.left 57344 4096 = true := by decide +kernel
theorem x108LRLRL_ok : x108.left.right.left.right.left.ok sub120Knots samples sector108.left 81920 8192 = true := by decide +kernel
theorem y156LLLRRL_ok : y156.left.left.left.right.right.left.ok sub120Knots samples sector156.right 24576 4096 = true := by decide +kernel
theorem y156LLLRRR_ok : y156.left.left.left.right.right.right.ok sub120Knots samples sector156.right 28672 4096 = true := by decide +kernel
theorem x156LLRRRR_ok : x156.left.left.right.right.right.right.ok sub120Knots samples sector156.left 61440 4096 = true := by decide +kernel
theorem x140LLRLL_ok : x140.left.left.right.left.left.ok sub120Knots samples sector140.left 32768 8192 = true := by decide +kernel
theorem y140LR_ok : y140.left.right.ok sub120Knots samples sector140.right 65536 65536 = true := by decide +kernel
theorem x76LLRLL_ok : x76.left.left.right.left.left.ok sub120Knots samples sector76.left 32768 8192 = true := by decide +kernel
theorem y60LLLL_ok : y60.left.left.left.left.ok sub120Knots samples sector60.right 0 16384 = true := by decide +kernel
theorem x92LRLLL_ok : x92.left.right.left.left.left.ok sub120Knots samples sector92.left 65536 8192 = true := by decide +kernel
theorem x156LLRLLR_ok : x156.left.left.right.left.left.right.ok sub120Knots samples sector156.left 36864 4096 = true := by decide +kernel
theorem x76LRRLR_ok : x76.left.right.right.left.right.ok sub120Knots samples sector76.left 106496 8192 = true := by decide +kernel
theorem x124R_ok : x124.right.ok sub120Knots samples sector124.left 131072 131072 = true := by decide +kernel
theorem sector108_ok : sector108.ok ends = true := by decide +kernel
theorem x124LLRRRL_ok : x124.left.left.right.right.right.left.ok sub120Knots samples sector124.left 57344 4096 = true := by decide +kernel
theorem x76LLL_ok : x76.left.left.left.ok sub120Knots samples sector76.left 0 32768 = true := by decide +kernel
theorem x44LL_ok : x44.left.left.ok sub120Knots samples sector44.left 0 65536 = true := by decide +kernel
theorem x44LRLL_ok : x44.left.right.left.left.ok sub120Knots samples sector44.left 65536 16384 = true := by decide +kernel
theorem tiles140AAAB_ok : tiles140AAAB.ok sector140 16384 0 16384 x140.left.left.left.right y140.left.left.left.left = true := by decide +kernel
theorem tiles156AAB_ok : tiles156AAB.ok sector156 32768 0 32768 x156.left.left.right y156.left.left.left = true := by decide +kernel
theorem tiles156AACBB_ok : tiles156AACBB.ok sector156 49152 40960 8192 x156.left.left.right.right.left y156.left.left.right.left.right = true := by decide +kernel
theorem tiles156AAAAA_ok : tiles156AAAAA.ok sector156 0 0 8192 x156.left.left.left.left.left y156.left.left.left.left.left = true := by decide +kernel
theorem tiles156AAACC_ok : tiles156AAACC.ok sector156 24576 24576 8192 x156.left.left.left.right.right y156.left.left.left.right.right = true := by decide +kernel
theorem tiles140AABBB_ok : tiles140AABBB.ok sector140 32768 24576 8192 x140.left.left.right.left.left y140.left.left.left.right.right = true := by decide +kernel
theorem tiles140AACBA_ok : tiles140AACBA.ok sector140 49152 32768 8192 x140.left.left.right.right.left y140.left.left.right.left.left = true := by decide +kernel
theorem y140R_ok : y140.right.ok sub120Knots samples sector140.right 131072 131072 = true := by decide +kernel
theorem y156LLRLR_head : rootCheck sector156.right 40960 8192 y156.left.left.right.left.right = true := by decide +kernel
theorem y156LLLLRLR_head : rootCheck sector156.right 10240 2048 y156.left.left.left.left.right.left.right = true := by decide +kernel
theorem y140LLLR_head : rootCheck sector140.right 16384 16384 y140.left.left.left.right = true := by decide +kernel
theorem y124LL_head : rootCheck sector124.right 0 65536 y124.left.left = true := by decide +kernel
theorem x156_head : rootCheck sector156.left 0 262144 x156 = true := by decide +kernel
theorem x156LLRLR_head : rootCheck sector156.left 40960 8192 x156.left.left.right.left.right = true := by decide +kernel
theorem x156LLLLL_head : rootCheck sector156.left 0 8192 x156.left.left.left.left.left = true := by decide +kernel
theorem y108LLRLR_head : rootCheck sector108.right 40960 8192 y108.left.left.right.left.right = true := by decide +kernel
theorem x140L_head : rootCheck sector140.left 0 131072 x140.left = true := by decide +kernel
theorem x140LLLR_head : rootCheck sector140.left 16384 16384 x140.left.left.left.right = true := by decide +kernel
theorem y92_head : rootCheck sector92.right 0 262144 y92 = true := by decide +kernel
theorem x124_head : rootCheck sector124.left 0 262144 x124 = true := by decide +kernel
theorem x124LLR_head : rootCheck sector124.left 32768 32768 x124.left.left.right = true := by decide +kernel
theorem y76LL_head : rootCheck sector76.right 0 65536 y76.left.left = true := by decide +kernel
theorem x108LRL_head : rootCheck sector108.left 65536 32768 x108.left.right.left = true := by decide +kernel
theorem x108LLLRR_head : rootCheck sector108.left 24576 8192 x108.left.left.left.right.right = true := by decide +kernel
theorem tiles140ABBA_ok : tiles140ABBA.ok sector140 65536 32768 16384 x140.left.right.left.left y140.left.left.right.left = true := by decide +kernel
theorem x92LRLL_head : rootCheck sector92.left 65536 16384 x92.left.right.left.left = true := by decide +kernel
theorem tiles92ABDC_ok : tiles92ABDC.ok sector92 114688 32768 16384 x92.left.right.right.right y92.left.left.right.left = true := by decide +kernel
theorem x76LRL_head : rootCheck sector76.left 65536 32768 x76.left.right.left = true := by decide +kernel
theorem x60LRR_head : rootCheck sector60.left 98304 32768 x60.left.right.right = true := by decide +kernel
theorem x44_head : rootCheck sector44.left 0 262144 x44 = true := by decide +kernel
theorem tiles92AAABB_ok : tiles92AAABB.ok sector92 16384 8192 8192 x92.left.left.left.right.left y92.left.left.left.left.right = true := by decide +kernel
theorem tiles140AAAACA_ok : tiles140AAAACA.ok sector140 8192 8192 4096 x140.left.left.left.left.right.left y140.left.left.left.left.right.left = true := by decide +kernel
theorem tiles140ABBBD_ok : tiles140ABBBD.ok sector140 73728 57344 8192 x140.left.right.left.left.right y140.left.left.right.right.right = true := by decide +kernel
theorem tiles92AABC_ok : tiles92AABC.ok sector92 49152 0 16384 x92.left.left.right.right y92.left.left.left.left = true := by decide +kernel
theorem tiles76ABAC_ok : tiles76ABAC.ok sector76 81920 0 16384 x76.left.right.left.right y76.left.left.left.left = true := by decide +kernel
theorem tiles44ABD_ok : tiles44ABD.ok sector44 98304 32768 32768 x44.left.right.right y44.left.left.right = true := by decide +kernel
theorem tiles156ABA_ok : tiles156ABA.ok sector156 65536 0 32768 x156.left.right.left y156.left.left.left = true := by decide +kernel
theorem tiles140ABD_ok : tiles140ABD.ok sector140 98304 32768 32768 x140.left.right.right y140.left.left.right = true := by decide +kernel
theorem tiles140AABA_ok : tiles140AABA.ok sector140 32768 0 16384 x140.left.left.right.left y140.left.left.left.left = true := by decide +kernel
theorem tiles124AABC_ok : tiles124AABC.ok sector124 49152 0 16384 x124.left.left.right.right y124.left.left.left.left = true := by decide +kernel
theorem tiles108ABBD_ok : tiles108ABBD.ok sector108 81920 49152 16384 x108.left.right.left.right y108.left.left.right.right = true := by decide +kernel
theorem y76LR_ok : y76.left.right.ok sub120Knots samples sector76.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
