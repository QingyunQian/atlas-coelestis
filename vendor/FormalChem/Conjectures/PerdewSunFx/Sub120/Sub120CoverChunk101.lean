import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y124LLRLRL_ok : y124.left.left.right.left.right.left.ok sub120Knots samples sector124.right 40960 4096 = true := by decide +kernel
theorem y140LLLRL_ok : y140.left.left.left.right.left.ok sub120Knots samples sector140.right 16384 8192 = true := by decide +kernel
theorem x140LLLLRRRL_ok : x140.left.left.left.left.right.right.right.left.ok sub120Knots samples sector140.left 14336 1024 = true := by decide +kernel
theorem x124LLLRLLR_ok : x124.left.left.left.right.left.left.right.ok sub120Knots samples sector124.left 18432 2048 = true := by decide +kernel
theorem y140LLLLRLL_ok : y140.left.left.left.left.right.left.left.ok sub120Knots samples sector140.right 8192 2048 = true := by decide +kernel
theorem y140LLRLL_ok : y140.left.left.right.left.left.ok sub120Knots samples sector140.right 32768 8192 = true := by decide +kernel
theorem x140LRLR_ok : x140.left.right.left.right.ok sub120Knots samples sector140.left 81920 16384 = true := by decide +kernel
theorem x140LLRLR_ok : x140.left.left.right.left.right.ok sub120Knots samples sector140.left 40960 8192 = true := by decide +kernel
theorem y92LLLRL_ok : y92.left.left.left.right.left.ok sub120Knots samples sector92.right 16384 8192 = true := by decide +kernel
theorem x156LLLRLL_ok : x156.left.left.left.right.left.left.ok sub120Knots samples sector156.left 16384 4096 = true := by decide +kernel
theorem x92LLRLL_ok : x92.left.left.right.left.left.ok sub120Knots samples sector92.left 32768 8192 = true := by decide +kernel
theorem x92LRLRL_ok : x92.left.right.left.right.left.ok sub120Knots samples sector92.left 81920 8192 = true := by decide +kernel
theorem x156LRLR_ok : x156.left.right.left.right.ok sub120Knots samples sector156.left 81920 16384 = true := by decide +kernel
theorem x108R_ok : x108.right.ok sub120Knots samples sector108.left 131072 131072 = true := by decide +kernel
theorem sector28_ok : sector28.ok ends = true := by decide +kernel
theorem y92LLLLRR_ok : y92.left.left.left.left.right.right.ok sub120Knots samples sector92.right 12288 4096 = true := by decide +kernel
theorem y156LLLLLR_ok : y156.left.left.left.left.left.right.ok sub120Knots samples sector156.right 4096 4096 = true := by decide +kernel
theorem x92LRRR_ok : x92.left.right.right.right.ok sub120Knots samples sector92.left 114688 16384 = true := by decide +kernel
theorem tiles108AAABB_ok : tiles108AAABB.ok sector108 16384 8192 8192 x108.left.left.left.right.left y108.left.left.left.left.right = true := by decide +kernel
theorem tiles124AAABBA_ok : tiles124AAABBA.ok sector124 16384 8192 4096 x124.left.left.left.right.left.left y124.left.left.left.left.right.left = true := by decide +kernel
theorem y12_ok : y12.ok sub120Knots samples sector12.right 0 262144 = true := by decide +kernel
theorem tiles108AAABD_ok : tiles108AAABD.ok sector108 24576 8192 8192 x108.left.left.left.right.right y108.left.left.left.left.right = true := by decide +kernel
theorem tiles28AB_ok : tiles28AB.ok sector28 65536 0 65536 x28.left.right y28.left.left = true := by decide +kernel
theorem tiles124AABBA_ok : tiles124AABBA.ok sector124 32768 16384 8192 x124.left.left.right.left.left y124.left.left.left.right.left = true := by decide +kernel
theorem tiles60ABA_ok : tiles60ABA.ok sector60 65536 0 32768 x60.left.right.left y60.left.left.left = true := by decide +kernel
theorem tiles76ABCBB_ok : tiles76ABCBB.ok sector76 98304 24576 8192 x76.left.right.right.left.left y76.left.left.left.right.right = true := by decide +kernel
theorem tiles108AABA_ok : tiles108AABA.ok sector108 32768 0 16384 x108.left.left.right.left y108.left.left.left.left = true := by decide +kernel
theorem y156LLRR_head : rootCheck sector156.right 49152 16384 y156.left.left.right.right = true := by decide +kernel
theorem y156LLLL_head : rootCheck sector156.right 0 16384 y156.left.left.left.left = true := by decide +kernel
theorem y140LLRR_head : rootCheck sector140.right 49152 16384 y140.left.left.right.right = true := by decide +kernel
theorem tiles124AAABBC_ok : tiles124AAABBC.ok sector124 20480 8192 4096 x124.left.left.left.right.left.right y124.left.left.left.left.right.left = true := by decide +kernel
theorem y124LLLL_head : rootCheck sector124.right 0 16384 y124.left.left.left.left = true := by decide +kernel
theorem x156LLRR_head : rootCheck sector156.left 49152 16384 x156.left.left.right.right = true := by decide +kernel
theorem x156LLLLR_head : rootCheck sector156.left 8192 8192 x156.left.left.left.left.right = true := by decide +kernel
theorem y108LL_head : rootCheck sector108.right 0 65536 y108.left.left = true := by decide +kernel
theorem tiles140ABBBA_ok : tiles140ABBBA.ok sector140 65536 49152 8192 x140.left.right.left.left.left y140.left.left.right.right.left = true := by decide +kernel
theorem x140LLRL_head : rootCheck sector140.left 32768 16384 x140.left.left.right.left = true := by decide +kernel
theorem tiles28B_ok : tiles28B.ok sector28 131072 0 131072 x28.right y28.left = true := by decide +kernel
theorem tiles124ABBADC_ok : tiles124ABBADC.ok sector124 77824 40960 4096 x124.left.right.left.left.right.right y124.left.left.right.left.right.left = true := by decide +kernel
theorem x124LRLLL_head : rootCheck sector124.left 65536 8192 x124.left.right.left.left.left = true := by decide +kernel
theorem x124LLLRLL_head : rootCheck sector124.left 16384 4096 x124.left.left.left.right.left.left = true := by decide +kernel
theorem tiles108ABBCC_ok : tiles108ABBCC.ok sector108 90112 32768 8192 x108.left.right.left.right.right y108.left.left.right.left.left = true := by decide +kernel
theorem x108LRR_head : rootCheck sector108.left 98304 32768 x108.left.right.right = true := by decide +kernel
theorem x108LLL_head : rootCheck sector108.left 0 32768 x108.left.left.left = true := by decide +kernel
theorem tiles156AACCBD_ok : tiles156AACCBD.ok sector156 61440 53248 4096 x156.left.left.right.right.right.right y156.left.left.right.right.left.right = true := by decide +kernel
theorem x92LRL_head : rootCheck sector92.left 65536 32768 x92.left.right.left = true := by decide +kernel
theorem tiles156ABBBA_ok : tiles156ABBBA.ok sector156 65536 49152 8192 x156.left.right.left.left.left y156.left.left.right.right.left = true := by decide +kernel
theorem tiles156AACAA_ok : tiles156AACAA.ok sector156 32768 32768 8192 x156.left.left.right.left.left y156.left.left.right.left.left = true := by decide +kernel
theorem tiles92AABB_ok : tiles92AABB.ok sector92 32768 16384 16384 x92.left.left.right.left y92.left.left.left.right = true := by decide +kernel
theorem tiles108AAAA_ok : tiles108AAAA.ok sector108 0 0 16384 x108.left.left.left.left y108.left.left.left.left = true := by decide +kernel
theorem tiles124ABBADD_ok : tiles124ABBADD.ok sector124 77824 45056 4096 x124.left.right.left.left.right.right y124.left.left.right.left.right.right = true := by decide +kernel
theorem tiles140AACBC_ok : tiles140AACBC.ok sector140 57344 32768 8192 x140.left.left.right.right.right y140.left.left.right.left.left = true := by decide +kernel
theorem tiles108ABDB_ok : tiles108ABDB.ok sector108 98304 49152 16384 x108.left.right.right.left y108.left.left.right.right = true := by decide +kernel
theorem tiles76C_ok : tiles76C.ok sector76 131072 131072 131072 x76.right y76.right = true := by decide +kernel
theorem tiles76AABB_ok : tiles76AABB.ok sector76 32768 16384 16384 x76.left.left.right.left y76.left.left.left.right = true := by decide +kernel
theorem tiles28AC_ok : tiles28AC.ok sector28 65536 65536 65536 x28.left.right y28.left.right = true := by decide +kernel
theorem tiles156AACCA_ok : tiles156AACCA.ok sector156 49152 49152 8192 x156.left.left.right.right.left y156.left.left.right.right.left = true := by decide +kernel
theorem tiles140ABBBB_ok : tiles140ABBBB.ok sector140 65536 57344 8192 x140.left.right.left.left.left y140.left.left.right.right.right = true := by decide +kernel
theorem tiles124C_ok : tiles124C.ok sector124 131072 131072 131072 x124.right y124.right = true := by decide +kernel
theorem tiles124AAABC_ok : tiles124AAABC.ok sector124 24576 0 8192 x124.left.left.left.right.right y124.left.left.left.left.left = true := by decide +kernel
theorem tiles108AAC_ok : tiles108AAC.ok sector108 32768 32768 32768 x108.left.left.right y108.left.left.right = true := by decide +kernel
theorem y108R_ok : y108.right.ok sub120Knots samples sector108.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
