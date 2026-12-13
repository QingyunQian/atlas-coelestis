import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y156LLRRLL_ok : y156.left.left.right.right.left.left.ok sub120Knots samples sector156.right 49152 4096 = true := by decide +kernel
theorem y156LLRLLR_ok : y156.left.left.right.left.left.right.ok sub120Knots samples sector156.right 36864 4096 = true := by decide +kernel
theorem x124LRLLRL_ok : x124.left.right.left.left.right.left.ok sub120Knots samples sector124.left 73728 4096 = true := by decide +kernel
theorem x124LRLLLL_ok : x124.left.right.left.left.left.left.ok sub120Knots samples sector124.left 65536 4096 = true := by decide +kernel
theorem y156LLLLRR_ok : y156.left.left.left.left.right.right.ok sub120Knots samples sector156.right 12288 4096 = true := by decide +kernel
theorem y140LLRLR_ok : y140.left.left.right.left.right.ok sub120Knots samples sector140.right 40960 8192 = true := by decide +kernel
theorem x108LLLRLRR_ok : x108.left.left.left.right.left.right.right.ok sub120Knots samples sector108.left 22528 2048 = true := by decide +kernel
theorem y156LLLLRLL_ok : y156.left.left.left.left.right.left.left.ok sub120Knots samples sector156.right 8192 2048 = true := by decide +kernel
theorem x108LLLRRL_ok : x108.left.left.left.right.right.left.ok sub120Knots samples sector108.left 24576 4096 = true := by decide +kernel
theorem x108LLRRR_ok : x108.left.left.right.right.right.ok sub120Knots samples sector108.left 57344 8192 = true := by decide +kernel
theorem x124LRR_ok : x124.left.right.right.ok sub120Knots samples sector124.left 98304 32768 = true := by decide +kernel
theorem x92R_ok : x92.right.ok sub120Knots samples sector92.left 131072 131072 = true := by decide +kernel
theorem x140LLLLRRL_ok : x140.left.left.left.left.right.right.left.ok sub120Knots samples sector140.left 12288 2048 = true := by decide +kernel
theorem y124LR_ok : y124.left.right.ok sub120Knots samples sector124.right 65536 65536 = true := by decide +kernel
theorem sector44_ok : sector44.ok ends = true := by decide +kernel
theorem y140LLLLRLRR_ok : y140.left.left.left.left.right.left.right.right.ok sub120Knots samples sector140.right 11264 1024 = true := by decide +kernel
theorem x92LLLRL_ok : x92.left.left.left.right.left.ok sub120Knots samples sector92.left 16384 8192 = true := by decide +kernel
theorem x108LRRLR_ok : x108.left.right.right.left.right.ok sub120Knots samples sector108.left 106496 8192 = true := by decide +kernel
theorem x60LLRR_ok : x60.left.left.right.right.ok sub120Knots samples sector60.left 49152 16384 = true := by decide +kernel
theorem tiles156AAAACBBA_ok : tiles156AAAACBBA.ok sector156 12288 10240 1024 x156.left.left.left.left.right.right.left.left y156.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem tiles140AAAACBD_ok : tiles140AAAACBD.ok sector140 14336 10240 2048 x140.left.left.left.left.right.right.right y140.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles140AABBD_ok : tiles140AABBD.ok sector140 40960 24576 8192 x140.left.left.right.left.right y140.left.left.left.right.right = true := by decide +kernel
theorem tiles44ABC_ok : tiles44ABC.ok sector44 98304 0 32768 x44.left.right.right y44.left.left.left = true := by decide +kernel
theorem tiles60ABC_ok : tiles60ABC.ok sector60 98304 0 32768 x60.left.right.right y60.left.left.left = true := by decide +kernel
theorem tiles156AACABA_ok : tiles156AACABA.ok sector156 40960 32768 4096 x156.left.left.right.left.right.left y156.left.left.right.left.left.left = true := by decide +kernel
theorem tiles12_ok : tiles12.ok sector12 0 0 262144 x12 y12 = true := by decide +kernel
theorem tiles76ABAD_ok : tiles76ABAD.ok sector76 81920 16384 16384 x76.left.right.left.right y76.left.left.left.right = true := by decide +kernel
theorem tiles124AAAA_ok : tiles124AAAA.ok sector124 0 0 16384 x124.left.left.left.left y124.left.left.left.left = true := by decide +kernel
theorem y156LLRLL_head : rootCheck sector156.right 32768 8192 y156.left.left.right.left.left = true := by decide +kernel
theorem y156LLLLL_head : rootCheck sector156.right 0 8192 y156.left.left.left.left.left = true := by decide +kernel
theorem y140LLLL_head : rootCheck sector140.right 0 16384 y140.left.left.left.left = true := by decide +kernel
theorem y124LLR_head : rootCheck sector124.right 32768 32768 y124.left.left.right = true := by decide +kernel
theorem x156L_head : rootCheck sector156.left 0 131072 x156.left = true := by decide +kernel
theorem x156LLRLL_head : rootCheck sector156.left 32768 8192 x156.left.left.right.left.left = true := by decide +kernel
theorem tiles156AAACAA_ok : tiles156AAACAA.ok sector156 16384 16384 4096 x156.left.left.left.right.left.left y156.left.left.left.right.left.left = true := by decide +kernel
theorem y108LLL_head : rootCheck sector108.right 0 32768 y108.left.left.left = true := by decide +kernel
theorem x140LR_head : rootCheck sector140.left 65536 65536 x140.left.right = true := by decide +kernel
theorem x140LLLRL_head : rootCheck sector140.left 16384 8192 x140.left.left.left.right.left = true := by decide +kernel
theorem y92L_head : rootCheck sector92.right 0 131072 y92.left = true := by decide +kernel
theorem x124L_head : rootCheck sector124.left 0 131072 x124.left = true := by decide +kernel
theorem x124LLRR_head : rootCheck sector124.left 49152 16384 x124.left.left.right.right = true := by decide +kernel
theorem y76LLL_head : rootCheck sector76.right 0 32768 y76.left.left.left = true := by decide +kernel
theorem x108LRLR_head : rootCheck sector108.left 81920 16384 x108.left.right.left.right = true := by decide +kernel
theorem x108LLLRL_head : rootCheck sector108.left 16384 8192 x108.left.left.left.right.left = true := by decide +kernel
theorem x92_head : rootCheck sector92.left 0 262144 x92 = true := by decide +kernel
theorem x92LR_head : rootCheck sector92.left 65536 65536 x92.left.right = true := by decide +kernel
theorem x92LLLR_head : rootCheck sector92.left 16384 16384 x92.left.left.left.right = true := by decide +kernel
theorem x76LL_head : rootCheck sector76.left 0 65536 x76.left.left = true := by decide +kernel
theorem x60LRL_head : rootCheck sector60.left 65536 32768 x60.left.right.left = true := by decide +kernel
theorem x44L_head : rootCheck sector44.left 0 131072 x44.left = true := by decide +kernel
theorem tiles76ABD_ok : tiles76ABD.ok sector76 98304 32768 32768 x76.left.right.right y76.left.left.right = true := by decide +kernel
theorem tiles108AAABA_ok : tiles108AAABA.ok sector108 16384 0 8192 x108.left.left.left.right.left y108.left.left.left.left.left = true := by decide +kernel
theorem tiles92C_ok : tiles92C.ok sector92 131072 131072 131072 x92.right y92.right = true := by decide +kernel
theorem tiles92ABDAB_ok : tiles92ABDAB.ok sector92 98304 40960 8192 x92.left.right.right.left.left y92.left.left.right.left.right = true := by decide +kernel
theorem tiles76AC_ok : tiles76AC.ok sector76 65536 65536 65536 x76.left.right y76.left.right = true := by decide +kernel
theorem tiles60C_ok : tiles60C.ok sector60 131072 131072 131072 x60.right y60.right = true := by decide +kernel
theorem tiles156ABD_ok : tiles156ABD.ok sector156 98304 32768 32768 x156.left.right.right y156.left.left.right = true := by decide +kernel
theorem tiles156AACBC_ok : tiles156AACBC.ok sector156 57344 32768 8192 x156.left.left.right.right.right y156.left.left.right.left.left = true := by decide +kernel
theorem tiles140ABA_ok : tiles140ABA.ok sector140 65536 0 32768 x140.left.right.left y140.left.left.left = true := by decide +kernel
theorem tiles124ABC_ok : tiles124ABC.ok sector124 98304 0 32768 x124.left.right.right y124.left.left.left = true := by decide +kernel
theorem tiles124AAABBB_ok : tiles124AAABBB.ok sector124 16384 12288 4096 x124.left.left.left.right.left.left y124.left.left.left.left.right.right = true := by decide +kernel
theorem tiles108AABDC_ok : tiles108AABDC.ok sector108 57344 16384 8192 x108.left.left.right.right.right y108.left.left.left.right.left = true := by decide +kernel
end PerdewSunFx.Sub120
