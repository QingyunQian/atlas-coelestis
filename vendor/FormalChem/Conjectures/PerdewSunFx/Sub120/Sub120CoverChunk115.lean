import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y124LLLRR_ok : y124.left.left.left.right.right.ok sub120Knots samples sector124.right 24576 8192 = true := by decide +kernel
theorem x156LLRLRR_ok : x156.left.left.right.left.right.right.ok sub120Knots samples sector156.left 45056 4096 = true := by decide +kernel
theorem y124LLRLLR_ok : y124.left.left.right.left.left.right.ok sub120Knots samples sector124.right 36864 4096 = true := by decide +kernel
theorem y156LLLRLLL_ok : y156.left.left.left.right.left.left.left.ok sub120Knots samples sector156.right 16384 2048 = true := by decide +kernel
theorem y76LLLL_ok : y76.left.left.left.left.ok sub120Knots samples sector76.right 0 16384 = true := by decide +kernel
theorem y140LLLRR_ok : y140.left.left.left.right.right.ok sub120Knots samples sector140.right 24576 8192 = true := by decide +kernel
theorem y108LLLRR_ok : y108.left.left.left.right.right.ok sub120Knots samples sector108.right 24576 8192 = true := by decide +kernel
theorem y92LLLRR_ok : y92.left.left.left.right.right.ok sub120Knots samples sector92.right 24576 8192 = true := by decide +kernel
theorem y156LLRRLR_ok : y156.left.left.right.right.left.right.ok sub120Knots samples sector156.right 53248 4096 = true := by decide +kernel
theorem x108LLRLR_ok : x108.left.left.right.left.right.ok sub120Knots samples sector108.left 40960 8192 = true := by decide +kernel
theorem x92LLRLR_ok : x92.left.left.right.left.right.ok sub120Knots samples sector92.left 40960 8192 = true := by decide +kernel
theorem x92LRLRR_ok : x92.left.right.left.right.right.ok sub120Knots samples sector92.left 90112 8192 = true := by decide +kernel
theorem y124LLLLL_ok : y124.left.left.left.left.left.ok sub120Knots samples sector124.right 0 8192 = true := by decide +kernel
theorem y76LLR_ok : y76.left.left.right.ok sub120Knots samples sector76.right 32768 32768 = true := by decide +kernel
theorem sector76_ok : sector76.ok ends = true := by decide +kernel
theorem sector124_ok : sector124.ok ends = true := by decide +kernel
theorem x60LRLL_ok : x60.left.right.left.left.ok sub120Knots samples sector60.left 65536 16384 = true := by decide +kernel
theorem x44LRRR_ok : x44.left.right.right.right.ok sub120Knots samples sector44.left 114688 16384 = true := by decide +kernel
theorem y108LLRR_ok : y108.left.left.right.right.ok sub120Knots samples sector108.right 49152 16384 = true := by decide +kernel
theorem x108LLLRLL_ok : x108.left.left.left.right.left.left.ok sub120Knots samples sector108.left 16384 4096 = true := by decide +kernel
theorem y156R_ok : y156.right.ok sub120Knots samples sector156.right 131072 131072 = true := by decide +kernel
theorem tiles156AAACB_ok : tiles156AAACB.ok sector156 24576 16384 8192 x156.left.left.left.right.right y156.left.left.left.right.left = true := by decide +kernel
theorem tiles124AABD_ok : tiles124AABD.ok sector124 49152 16384 16384 x124.left.left.right.right y124.left.left.left.right = true := by decide +kernel
theorem tiles124AAC_ok : tiles124AAC.ok sector124 32768 32768 32768 x124.left.left.right y124.left.left.right = true := by decide +kernel
theorem tiles140ABBBC_ok : tiles140ABBBC.ok sector140 73728 49152 8192 x140.left.right.left.left.right y140.left.left.right.right.left = true := by decide +kernel
theorem tiles124AAABD_ok : tiles124AAABD.ok sector124 24576 8192 8192 x124.left.left.left.right.right y124.left.left.left.left.right = true := by decide +kernel
theorem tiles124AAAC_ok : tiles124AAAC.ok sector124 16384 16384 16384 x124.left.left.left.right y124.left.left.left.right = true := by decide +kernel
theorem y156_head : rootCheck sector156.right 0 262144 y156 = true := by decide +kernel
theorem y156LLRL_head : rootCheck sector156.right 32768 16384 y156.left.left.right.left = true := by decide +kernel
theorem y156LLLLRL_head : rootCheck sector156.right 8192 4096 y156.left.left.left.left.right.left = true := by decide +kernel
theorem y140LLL_head : rootCheck sector140.right 0 32768 y140.left.left.left = true := by decide +kernel
theorem y124L_head : rootCheck sector124.right 0 131072 y124.left = true := by decide +kernel
theorem y124LLLLRL_head : rootCheck sector124.right 8192 4096 y124.left.left.left.left.right.left = true := by decide +kernel
theorem x156LLRL_head : rootCheck sector156.left 32768 16384 x156.left.left.right.left = true := by decide +kernel
theorem x156LLLLRRL_head : rootCheck sector156.left 12288 2048 x156.left.left.left.left.right.right.left = true := by decide +kernel
theorem y108LLRL_head : rootCheck sector108.right 32768 16384 y108.left.left.right.left = true := by decide +kernel
theorem x140_head : rootCheck sector140.left 0 262144 x140 = true := by decide +kernel
theorem x140LLL_head : rootCheck sector140.left 0 32768 x140.left.left.left = true := by decide +kernel
theorem tiles124AABBD_ok : tiles124AABBD.ok sector124 40960 24576 8192 x124.left.left.right.left.right y124.left.left.left.right.right = true := by decide +kernel
theorem x124LL_head : rootCheck sector124.left 0 65536 x124.left.left = true := by decide +kernel
theorem y76_head : rootCheck sector76.right 0 262144 y76 = true := by decide +kernel
theorem y76L_head : rootCheck sector76.right 0 131072 y76.left = true := by decide +kernel
theorem x108LRRL_head : rootCheck sector108.left 98304 16384 x108.left.right.right.left = true := by decide +kernel
theorem x108LLLR_head : rootCheck sector108.left 16384 16384 x108.left.left.left.right = true := by decide +kernel
theorem tiles140AC_ok : tiles140AC.ok sector140 65536 65536 65536 x140.left.right y140.left.right = true := by decide +kernel
theorem x92LRLR_head : rootCheck sector92.left 81920 16384 x92.left.right.left.right = true := by decide +kernel
theorem tiles156AACABB_ok : tiles156AACABB.ok sector156 40960 36864 4096 x156.left.left.right.left.right.left y156.left.left.right.left.left.right = true := by decide +kernel
theorem tiles92ABABB_ok : tiles92ABABB.ok sector92 65536 24576 8192 x92.left.right.left.left.left y92.left.left.left.right.right = true := by decide +kernel
theorem x60L_head : rootCheck sector60.left 0 131072 x60.left = true := by decide +kernel
theorem tiles108ABDD_ok : tiles108ABDD.ok sector108 114688 49152 16384 x108.left.right.right.right y108.left.left.right.right = true := by decide +kernel
theorem tiles108AABDB_ok : tiles108AABDB.ok sector108 49152 24576 8192 x108.left.left.right.right.left y108.left.left.left.right.right = true := by decide +kernel
theorem tiles124ABBAAA_ok : tiles124ABBAAA.ok sector124 65536 32768 4096 x124.left.right.left.left.left.left y124.left.left.right.left.left.left = true := by decide +kernel
theorem tiles140C_ok : tiles140C.ok sector140 131072 131072 131072 x140.right y140.right = true := by decide +kernel
theorem tiles92AAC_ok : tiles92AAC.ok sector92 32768 32768 32768 x92.left.left.right y92.left.left.right = true := by decide +kernel
theorem tiles76ABB_ok : tiles76ABB.ok sector76 65536 32768 32768 x76.left.right.left y76.left.left.right = true := by decide +kernel
theorem tiles44AC_ok : tiles44AC.ok sector44 65536 65536 65536 x44.left.right y44.left.right = true := by decide +kernel
theorem tiles156ABBA_ok : tiles156ABBA.ok sector156 65536 32768 16384 x156.left.right.left.left y156.left.left.right.left = true := by decide +kernel
theorem tiles156AAAACBA_ok : tiles156AAAACBA.ok sector156 12288 8192 2048 x156.left.left.left.left.right.right.left y156.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles140AABBC_ok : tiles140AABBC.ok sector140 40960 16384 8192 x140.left.left.right.left.right y140.left.left.left.right.left = true := by decide +kernel
theorem tiles124ABA_ok : tiles124ABA.ok sector124 65536 0 32768 x124.left.right.left y124.left.left.left = true := by decide +kernel
theorem tiles108ABC_ok : tiles108ABC.ok sector108 98304 0 32768 x108.left.right.right y108.left.left.left = true := by decide +kernel
theorem y76R_ok : y76.right.ok sub120Knots samples sector76.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
