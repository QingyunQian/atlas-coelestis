import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x156LLLLLL_ok : x156.left.left.left.left.left.left.ok sub120Knots samples sector156.left 0 4096 = true := by decide +kernel
theorem y92LLR_ok : y92.left.left.right.ok sub120Knots samples sector92.right 32768 32768 = true := by decide +kernel
theorem y76LLLR_ok : y76.left.left.left.right.ok sub120Knots samples sector76.right 16384 16384 = true := by decide +kernel
theorem y124LLLRL_ok : y124.left.left.left.right.left.ok sub120Knots samples sector124.right 16384 8192 = true := by decide +kernel
theorem x140LRLLR_ok : x140.left.right.left.left.right.ok sub120Knots samples sector140.left 73728 8192 = true := by decide +kernel
theorem x124LLRRRR_ok : x124.left.left.right.right.right.right.ok sub120Knots samples sector124.left 61440 4096 = true := by decide +kernel
theorem y140LLLLL_ok : y140.left.left.left.left.left.ok sub120Knots samples sector140.right 0 8192 = true := by decide +kernel
theorem y124LLRLLL_ok : y124.left.left.right.left.left.left.ok sub120Knots samples sector124.right 32768 4096 = true := by decide +kernel
theorem x124LLRRLL_ok : x124.left.left.right.right.left.left.ok sub120Knots samples sector124.left 49152 4096 = true := by decide +kernel
theorem y156LLRLRR_ok : y156.left.left.right.left.right.right.ok sub120Knots samples sector156.right 45056 4096 = true := by decide +kernel
theorem x140LLLLL_ok : x140.left.left.left.left.left.ok sub120Knots samples sector140.left 0 8192 = true := by decide +kernel
theorem x124LLRRLR_ok : x124.left.left.right.right.left.right.ok sub120Knots samples sector124.left 53248 4096 = true := by decide +kernel
theorem y156LLLRLR_ok : y156.left.left.left.right.left.right.ok sub120Knots samples sector156.right 20480 4096 = true := by decide +kernel
theorem y156LLLRLLR_ok : y156.left.left.left.right.left.left.right.ok sub120Knots samples sector156.right 18432 2048 = true := by decide +kernel
theorem sector92_ok : sector92.ok ends = true := by decide +kernel
theorem sector12_ok : sector12.ok ends = true := by decide +kernel
theorem x60LRLR_ok : x60.left.right.left.right.ok sub120Knots samples sector60.left 81920 16384 = true := by decide +kernel
theorem tiles156AAACAB_ok : tiles156AAACAB.ok sector156 20480 16384 4096 x156.left.left.left.right.left.right y156.left.left.left.right.left.left = true := by decide +kernel
theorem y92LLLLL_ok : y92.left.left.left.left.left.ok sub120Knots samples sector92.right 0 8192 = true := by decide +kernel
theorem x28LRR_ok : x28.left.right.right.ok sub120Knots samples sector28.left 98304 32768 = true := by decide +kernel
theorem x92LLLL_ok : x92.left.left.left.left.ok sub120Knots samples sector92.left 0 16384 = true := by decide +kernel
theorem tiles156AAAACBBD_ok : tiles156AAAACBBD.ok sector156 13312 11264 1024 x156.left.left.left.left.right.right.left.right y156.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles108AABB_ok : tiles108AABB.ok sector108 32768 16384 16384 x108.left.left.right.left y108.left.left.left.right = true := by decide +kernel
theorem tiles76ABCBD_ok : tiles76ABCBD.ok sector76 106496 24576 8192 x76.left.right.right.left.right y76.left.left.left.right.right = true := by decide +kernel
theorem tiles124ABBC_ok : tiles124ABBC.ok sector124 81920 32768 16384 x124.left.right.left.right y124.left.left.right.left = true := by decide +kernel
theorem tiles156AACCBA_ok : tiles156AACCBA.ok sector156 57344 49152 4096 x156.left.left.right.right.right.left y156.left.left.right.right.left.left = true := by decide +kernel
theorem tiles44ABA_ok : tiles44ABA.ok sector44 65536 0 32768 x44.left.right.left y44.left.left.left = true := by decide +kernel
theorem y156L_head : rootCheck sector156.right 0 131072 y156.left = true := by decide +kernel
theorem y156LLL_head : rootCheck sector156.right 0 32768 y156.left.left.left = true := by decide +kernel
theorem y156LLLLLL_head : rootCheck sector156.right 0 4096 y156.left.left.left.left.left.left = true := by decide +kernel
theorem y140LLLLR_head : rootCheck sector140.right 8192 8192 y140.left.left.left.left.right = true := by decide +kernel
theorem y124LLRL_head : rootCheck sector124.right 32768 16384 y124.left.left.right.left = true := by decide +kernel
theorem x156LR_head : rootCheck sector156.left 65536 65536 x156.left.right = true := by decide +kernel
theorem x156LLL_head : rootCheck sector156.left 0 32768 x156.left.left.left = true := by decide +kernel
theorem tiles140AABBA_ok : tiles140AABBA.ok sector140 32768 16384 8192 x140.left.left.right.left.left y140.left.left.left.right.left = true := by decide +kernel
theorem y108LLLLR_head : rootCheck sector108.right 8192 8192 y108.left.left.left.left.right = true := by decide +kernel
theorem x140LL_head : rootCheck sector140.left 0 65536 x140.left.left = true := by decide +kernel
theorem x140LLLLRR_head : rootCheck sector140.left 12288 4096 x140.left.left.left.left.right.right = true := by decide +kernel
theorem y92LLLR_head : rootCheck sector92.right 16384 16384 y92.left.left.left.right = true := by decide +kernel
theorem x124LRLR_head : rootCheck sector124.left 81920 16384 x124.left.right.left.right = true := by decide +kernel
theorem x124LLRL_head : rootCheck sector124.left 32768 16384 x124.left.left.right.left = true := by decide +kernel
theorem tiles124AAABBD_ok : tiles124AAABBD.ok sector124 20480 12288 4096 x124.left.left.left.right.left.right y124.left.left.left.left.right.right = true := by decide +kernel
theorem x108LL_head : rootCheck sector108.left 0 65536 x108.left.left = true := by decide +kernel
theorem y60L_head : rootCheck sector60.right 0 131072 y60.left = true := by decide +kernel
theorem y60LLL_head : rootCheck sector60.right 0 32768 y60.left.left.left = true := by decide +kernel
theorem x92LLR_head : rootCheck sector92.left 32768 32768 x92.left.left.right = true := by decide +kernel
theorem tiles124ABD_ok : tiles124ABD.ok sector124 98304 32768 32768 x124.left.right.right y124.left.left.right = true := by decide +kernel
theorem x76LRRL_head : rootCheck sector76.left 98304 16384 x76.left.right.right.left = true := by decide +kernel
theorem x60LR_head : rootCheck sector60.left 65536 65536 x60.left.right = true := by decide +kernel
theorem tiles156AAAAB_ok : tiles156AAAAB.ok sector156 8192 0 8192 x156.left.left.left.left.right y156.left.left.left.left.left = true := by decide +kernel
theorem x28L_head : rootCheck sector28.left 0 131072 x28.left = true := by decide +kernel
theorem tiles76AABD_ok : tiles76AABD.ok sector76 49152 16384 16384 x76.left.left.right.right y76.left.left.left.right = true := by decide +kernel
theorem tiles92ABDD_ok : tiles92ABDD.ok sector92 114688 49152 16384 x92.left.right.right.right y92.left.left.right.right = true := by decide +kernel
theorem tiles92ABAC_ok : tiles92ABAC.ok sector92 81920 0 16384 x92.left.right.left.right y92.left.left.left.left = true := by decide +kernel
theorem tiles76ABCBC_ok : tiles76ABCBC.ok sector76 106496 16384 8192 x76.left.right.right.left.right y76.left.left.left.right.left = true := by decide +kernel
theorem tiles60ABD_ok : tiles60ABD.ok sector60 98304 32768 32768 x60.left.right.right y60.left.left.right = true := by decide +kernel
theorem tiles156ABBD_ok : tiles156ABBD.ok sector156 81920 49152 16384 x156.left.right.left.right y156.left.left.right.right = true := by decide +kernel
theorem tiles156AACABC_ok : tiles156AACABC.ok sector156 45056 32768 4096 x156.left.left.right.left.right.right y156.left.left.right.left.left.left = true := by decide +kernel
theorem tiles140AACBB_ok : tiles140AACBB.ok sector140 49152 40960 8192 x140.left.left.right.right.left y140.left.left.right.left.right = true := by decide +kernel
theorem tiles124ABBADB_ok : tiles124ABBADB.ok sector124 73728 45056 4096 x124.left.right.left.left.right.left y124.left.left.right.left.right.right = true := by decide +kernel
theorem tiles108C_ok : tiles108C.ok sector108 131072 131072 131072 x108.right y108.right = true := by decide +kernel
theorem tiles108AAAC_ok : tiles108AAAC.ok sector108 16384 16384 16384 x108.left.left.left.right y108.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
