import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x156LLLLRRLL_ok : x156.left.left.left.left.right.right.left.left.ok sub120Knots samples sector156.left 12288 1024 = true := by decide +kernel
theorem y140LLLLRLRL_ok : y140.left.left.left.left.right.left.right.left.ok sub120Knots samples sector140.right 10240 1024 = true := by decide +kernel
theorem x108LRLRRR_ok : x108.left.right.left.right.right.right.ok sub120Knots samples sector108.left 94208 4096 = true := by decide +kernel
theorem y124LLLLRLR_ok : y124.left.left.left.left.right.left.right.ok sub120Knots samples sector124.right 10240 2048 = true := by decide +kernel
theorem x108LRRLL_ok : x108.left.right.right.left.left.ok sub120Knots samples sector108.left 98304 8192 = true := by decide +kernel
theorem x124LRLLRR_ok : x124.left.right.left.left.right.right.ok sub120Knots samples sector124.left 77824 4096 = true := by decide +kernel
theorem y156LLRRR_ok : y156.left.left.right.right.right.ok sub120Knots samples sector156.right 57344 8192 = true := by decide +kernel
theorem y44_ok : y44.ok sub120Knots samples sector44.right 0 262144 = true := by decide +kernel
theorem x92LRRLL_ok : x92.left.right.right.left.left.ok sub120Knots samples sector92.left 98304 8192 = true := by decide +kernel
theorem y124LLRLRR_ok : y124.left.left.right.left.right.right.ok sub120Knots samples sector124.right 45056 4096 = true := by decide +kernel
theorem x92LRRLR_ok : x92.left.right.right.left.right.ok sub120Knots samples sector92.left 106496 8192 = true := by decide +kernel
theorem y140LLLLRR_ok : y140.left.left.left.left.right.right.ok sub120Knots samples sector140.right 12288 4096 = true := by decide +kernel
theorem x156LLLRLRR_ok : x156.left.left.left.right.left.right.right.ok sub120Knots samples sector156.left 22528 2048 = true := by decide +kernel
theorem x76LRLL_ok : x76.left.right.left.left.ok sub120Knots samples sector76.left 65536 16384 = true := by decide +kernel
theorem sector60_ok : sector60.ok ends = true := by decide +kernel
theorem x140LLLRLR_ok : x140.left.left.left.right.left.right.ok sub120Knots samples sector140.left 20480 4096 = true := by decide +kernel
theorem x60LRRR_ok : x60.left.right.right.right.ok sub120Knots samples sector60.left 114688 16384 = true := by decide +kernel
theorem x108LLLRRR_ok : x108.left.left.left.right.right.right.ok sub120Knots samples sector108.left 28672 4096 = true := by decide +kernel
theorem y108LLRLRR_ok : y108.left.left.right.left.right.right.ok sub120Knots samples sector108.right 45056 4096 = true := by decide +kernel
theorem tiles140AAAC_ok : tiles140AAAC.ok sector140 16384 16384 16384 x140.left.left.left.right y140.left.left.left.right = true := by decide +kernel
theorem tiles92AAABD_ok : tiles92AAABD.ok sector92 24576 8192 8192 x92.left.left.left.right.right y92.left.left.left.left.right = true := by decide +kernel
theorem tiles156AAAACA_ok : tiles156AAAACA.ok sector156 8192 8192 4096 x156.left.left.left.left.right.left y156.left.left.left.left.right.left = true := by decide +kernel
theorem x60LLL_ok : x60.left.left.left.ok sub120Knots samples sector60.left 0 32768 = true := by decide +kernel
theorem tiles92AABD_ok : tiles92AABD.ok sector92 49152 16384 16384 x92.left.left.right.right y92.left.left.left.right = true := by decide +kernel
theorem tiles108ABBCA_ok : tiles108ABBCA.ok sector108 81920 32768 8192 x108.left.right.left.right.left y108.left.left.right.left.left = true := by decide +kernel
theorem tiles108ABBA_ok : tiles108ABBA.ok sector108 65536 32768 16384 x108.left.right.left.left y108.left.left.right.left = true := by decide +kernel
theorem tiles108AABDD_ok : tiles108AABDD.ok sector108 57344 24576 8192 x108.left.left.right.right.right y108.left.left.left.right.right = true := by decide +kernel
theorem y156LLR_head : rootCheck sector156.right 32768 32768 y156.left.left.right = true := by decide +kernel
theorem y156LLLRLL_head : rootCheck sector156.right 16384 4096 y156.left.left.left.right.left.left = true := by decide +kernel
theorem y140LLR_head : rootCheck sector140.right 32768 32768 y140.left.left.right = true := by decide +kernel
theorem tiles140AACBD_ok : tiles140AACBD.ok sector140 57344 40960 8192 x140.left.left.right.right.right y140.left.left.right.left.right = true := by decide +kernel
theorem y124LLLR_head : rootCheck sector124.right 16384 16384 y124.left.left.left.right = true := by decide +kernel
theorem x156LLR_head : rootCheck sector156.left 32768 32768 x156.left.left.right = true := by decide +kernel
theorem x156LLLL_head : rootCheck sector156.left 0 16384 x156.left.left.left.left = true := by decide +kernel
theorem y108L_head : rootCheck sector108.right 0 131072 y108.left = true := by decide +kernel
theorem y108LLLL_head : rootCheck sector108.right 0 16384 y108.left.left.left.left = true := by decide +kernel
theorem x140LRLL_head : rootCheck sector140.left 65536 16384 x140.left.right.left.left = true := by decide +kernel
theorem x140LLLLR_head : rootCheck sector140.left 8192 8192 x140.left.left.left.left.right = true := by decide +kernel
theorem y92LLL_head : rootCheck sector92.right 0 32768 y92.left.left.left = true := by decide +kernel
theorem x124LRL_head : rootCheck sector124.left 65536 32768 x124.left.right.left = true := by decide +kernel
theorem x124LLRRL_head : rootCheck sector124.left 49152 8192 x124.left.left.right.right.left = true := by decide +kernel
theorem tiles124AABBC_ok : tiles124AABBC.ok sector124 40960 16384 8192 x124.left.left.right.left.right y124.left.left.left.right.left = true := by decide +kernel
theorem x108LRLL_head : rootCheck sector108.left 65536 16384 x108.left.right.left.left = true := by decide +kernel
theorem y60_head : rootCheck sector60.right 0 262144 y60 = true := by decide +kernel
theorem y60LL_head : rootCheck sector60.right 0 65536 y60.left.left = true := by decide +kernel
theorem x92LL_head : rootCheck sector92.left 0 65536 x92.left.left = true := by decide +kernel
theorem tiles124B_ok : tiles124B.ok sector124 131072 0 131072 x124.right y124.left = true := by decide +kernel
theorem x76LLRL_head : rootCheck sector76.left 32768 16384 x76.left.left.right.left = true := by decide +kernel
theorem x60LLR_head : rootCheck sector60.left 32768 32768 x60.left.left.right = true := by decide +kernel
theorem x44LRR_head : rootCheck sector44.left 98304 32768 x44.left.right.right = true := by decide +kernel
theorem x28_head : rootCheck sector28.left 0 262144 x28 = true := by decide +kernel
theorem tiles92AAAA_ok : tiles92AAAA.ok sector92 0 0 16384 x92.left.left.left.left y92.left.left.left.left = true := by decide +kernel
theorem tiles92AC_ok : tiles92AC.ok sector92 65536 65536 65536 x92.left.right y92.left.right = true := by decide +kernel
theorem tiles92ABC_ok : tiles92ABC.ok sector92 98304 0 32768 x92.left.right.right y92.left.left.left = true := by decide +kernel
theorem tiles76ABCC_ok : tiles76ABCC.ok sector76 114688 0 16384 x76.left.right.right.right y76.left.left.left.left = true := by decide +kernel
theorem tiles60AC_ok : tiles60AC.ok sector60 65536 65536 65536 x60.left.right y60.left.right = true := by decide +kernel
theorem tiles156ABC_ok : tiles156ABC.ok sector156 98304 0 32768 x156.left.right.right y156.left.left.left = true := by decide +kernel
theorem tiles156AACBA_ok : tiles156AACBA.ok sector156 49152 32768 8192 x156.left.left.right.right.left y156.left.left.right.left.left = true := by decide +kernel
theorem tiles140AACC_ok : tiles140AACC.ok sector140 49152 49152 16384 x140.left.left.right.right y140.left.left.right.right = true := by decide +kernel
theorem tiles124ABBB_ok : tiles124ABBB.ok sector124 65536 49152 16384 x124.left.right.left.left y124.left.left.right.right = true := by decide +kernel
theorem tiles124AAABA_ok : tiles124AAABA.ok sector124 16384 0 8192 x124.left.left.left.right.left y124.left.left.left.left.left = true := by decide +kernel
theorem tiles108AABC_ok : tiles108AABC.ok sector108 49152 0 16384 x108.left.left.right.right y108.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
