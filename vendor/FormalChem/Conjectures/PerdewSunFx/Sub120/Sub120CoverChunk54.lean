import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y108LLRLRL_ok : y108.left.left.right.left.right.left.ok sub120Knots samples sector108.right 40960 4096 = true := by decide +kernel
theorem y140LLRRL_ok : y140.left.left.right.right.left.ok sub120Knots samples sector140.right 49152 8192 = true := by decide +kernel
theorem x156LLRLRL_ok : x156.left.left.right.left.right.left.ok sub120Knots samples sector156.left 40960 4096 = true := by decide +kernel
theorem x140LLLRR_ok : x140.left.left.left.right.right.ok sub120Knots samples sector140.left 24576 8192 = true := by decide +kernel
theorem x140LLLRLL_ok : x140.left.left.left.right.left.left.ok sub120Knots samples sector140.left 16384 4096 = true := by decide +kernel
theorem x124LLLRR_ok : x124.left.left.left.right.right.ok sub120Knots samples sector124.left 24576 8192 = true := by decide +kernel
theorem x124LRLRLR_ok : x124.left.right.left.right.left.right.ok sub120Knots samples sector124.left 86016 4096 = true := by decide +kernel
theorem x156LLLLRRR_ok : x156.left.left.left.left.right.right.right.ok sub120Knots samples sector156.left 14336 2048 = true := by decide +kernel
theorem x124LLRLR_ok : x124.left.left.right.left.right.ok sub120Knots samples sector124.left 40960 8192 = true := by decide +kernel
theorem y140LLRRR_ok : y140.left.left.right.right.right.ok sub120Knots samples sector140.right 57344 8192 = true := by decide +kernel
theorem x124LLLRLR_ok : x124.left.left.left.right.left.right.ok sub120Knots samples sector124.left 20480 4096 = true := by decide +kernel
theorem x60R_ok : x60.right.ok sub120Knots samples sector60.left 131072 131072 = true := by decide +kernel
theorem y60LLLR_ok : y60.left.left.left.right.ok sub120Knots samples sector60.right 16384 16384 = true := by decide +kernel
theorem x92LLLRRLL_ok : x92.left.left.left.right.right.left.left.ok sub120Knots samples sector92.left 24576 2048 = true := by decide +kernel
theorem x76LLRR_ok : x76.left.left.right.right.ok sub120Knots samples sector76.left 49152 16384 = true := by decide +kernel
theorem x76LRRLL_ok : x76.left.right.right.left.left.ok sub120Knots samples sector76.left 98304 8192 = true := by decide +kernel
theorem x140LRR_ok : x140.left.right.right.ok sub120Knots samples sector140.left 98304 32768 = true := by decide +kernel
theorem x76LLRLR_ok : x76.left.left.right.left.right.ok sub120Knots samples sector76.left 40960 8192 = true := by decide +kernel
theorem x108LRRR_ok : x108.left.right.right.right.ok sub120Knots samples sector108.left 114688 16384 = true := by decide +kernel
theorem x156R_ok : x156.right.ok sub120Knots samples sector156.left 131072 131072 = true := by decide +kernel
theorem tiles108ABBCD_ok : tiles108ABBCD.ok sector108 90112 40960 8192 x108.left.right.left.right.right y108.left.left.right.left.right = true := by decide +kernel
theorem tiles108ABDA_ok : tiles108ABDA.ok sector108 98304 32768 16384 x108.left.right.right.left y108.left.left.right.left = true := by decide +kernel
theorem tiles92ABDAA_ok : tiles92ABDAA.ok sector92 98304 32768 8192 x92.left.right.right.left.left y92.left.left.right.left.left = true := by decide +kernel
theorem tiles124ABBAAB_ok : tiles124ABBAAB.ok sector124 65536 36864 4096 x124.left.right.left.left.left.left y124.left.left.right.left.left.right = true := by decide +kernel
theorem tiles124ABBD_ok : tiles124ABBD.ok sector124 81920 49152 16384 x124.left.right.left.right y124.left.left.right.right = true := by decide +kernel
theorem tiles124ABBAAD_ok : tiles124ABBAAD.ok sector124 69632 36864 4096 x124.left.right.left.left.left.right y124.left.left.right.left.left.right = true := by decide +kernel
theorem tiles156ABBBB_ok : tiles156ABBBB.ok sector156 65536 57344 8192 x156.left.right.left.left.left y156.left.left.right.right.right = true := by decide +kernel
theorem tiles76ABAB_ok : tiles76ABAB.ok sector76 65536 16384 16384 x76.left.right.left.left y76.left.left.left.right = true := by decide +kernel
theorem y156LLLR_head : rootCheck sector156.right 16384 16384 y156.left.left.left.right = true := by decide +kernel
theorem y140_head : rootCheck sector140.right 0 262144 y140 = true := by decide +kernel
theorem y140LLLLRL_head : rootCheck sector140.right 8192 4096 y140.left.left.left.left.right.left = true := by decide +kernel
theorem y124LLRLR_head : rootCheck sector124.right 40960 8192 y124.left.left.right.left.right = true := by decide +kernel
theorem x156LRL_head : rootCheck sector156.left 65536 32768 x156.left.right.left = true := by decide +kernel
theorem x156LLLR_head : rootCheck sector156.left 16384 16384 x156.left.left.left.right = true := by decide +kernel
theorem tiles140AAAACBC_ok : tiles140AAAACBC.ok sector140 14336 8192 2048 x140.left.left.left.left.right.right.right y140.left.left.left.left.right.left.left = true := by decide +kernel
theorem y108LLLLRL_head : rootCheck sector108.right 8192 4096 y108.left.left.left.left.right.left = true := by decide +kernel
theorem x140LLR_head : rootCheck sector140.left 32768 32768 x140.left.left.right = true := by decide +kernel
theorem x140LLLLRRR_head : rootCheck sector140.left 14336 2048 x140.left.left.left.left.right.right.right = true := by decide +kernel
theorem y92LLLL_head : rootCheck sector92.right 0 16384 y92.left.left.left.left = true := by decide +kernel
theorem x124LRLRL_head : rootCheck sector124.left 81920 8192 x124.left.right.left.right.left = true := by decide +kernel
theorem x124LLL_head : rootCheck sector124.left 0 32768 x124.left.left.left = true := by decide +kernel
theorem tiles76AABC_ok : tiles76AABC.ok sector76 49152 0 16384 x76.left.left.right.right y76.left.left.left.left = true := by decide +kernel
theorem x108_head : rootCheck sector108.left 0 262144 x108 = true := by decide +kernel
theorem x108LLR_head : rootCheck sector108.left 32768 32768 x108.left.left.right = true := by decide +kernel
theorem tiles156ABBBD_ok : tiles156ABBBD.ok sector156 73728 57344 8192 x156.left.right.left.left.right y156.left.left.right.right.right = true := by decide +kernel
theorem x92LLRL_head : rootCheck sector92.left 32768 16384 x92.left.left.right.left = true := by decide +kernel
theorem x76_head : rootCheck sector76.left 0 262144 x76 = true := by decide +kernel
theorem x76LR_head : rootCheck sector76.left 65536 65536 x76.left.right = true := by decide +kernel
theorem tiles156AAAACBD_ok : tiles156AAAACBD.ok sector156 14336 10240 2048 x156.left.left.left.left.right.right.right y156.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles140AACA_ok : tiles140AACA.ok sector140 32768 32768 16384 x140.left.left.right.left y140.left.left.right.left = true := by decide +kernel
theorem x28LR_head : rootCheck sector28.left 65536 65536 x28.left.right = true := by decide +kernel
theorem tiles156AACAC_ok : tiles156AACAC.ok sector156 40960 40960 8192 x156.left.left.right.left.right y156.left.left.right.left.right = true := by decide +kernel
theorem tiles92ABDB_ok : tiles92ABDB.ok sector92 98304 49152 16384 x92.left.right.right.left y92.left.left.right.right = true := by decide +kernel
theorem tiles92ABABC_ok : tiles92ABABC.ok sector92 73728 16384 8192 x92.left.right.left.left.right y92.left.left.left.right.left = true := by decide +kernel
theorem tiles76ABCBA_ok : tiles76ABCBA.ok sector76 98304 16384 8192 x76.left.right.right.left.left y76.left.left.left.right.left = true := by decide +kernel
theorem tiles60ABB_ok : tiles60ABB.ok sector60 65536 32768 32768 x60.left.right.left y60.left.left.right = true := by decide +kernel
theorem tiles156ABBC_ok : tiles156ABBC.ok sector156 81920 32768 16384 x156.left.right.left.right y156.left.left.right.left = true := by decide +kernel
theorem tiles156AAAACBC_ok : tiles156AAAACBC.ok sector156 14336 8192 2048 x156.left.left.left.left.right.right.right y156.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles140AABD_ok : tiles140AABD.ok sector140 49152 16384 16384 x140.left.left.right.right y140.left.left.left.right = true := by decide +kernel
theorem tiles124ABBAC_ok : tiles124ABBAC.ok sector124 73728 32768 8192 x124.left.right.left.left.right y124.left.left.right.left.left = true := by decide +kernel
theorem tiles108AC_ok : tiles108AC.ok sector108 65536 65536 65536 x108.left.right y108.left.right = true := by decide +kernel
theorem tiles108AAABC_ok : tiles108AAABC.ok sector108 24576 0 8192 x108.left.left.left.right.right y108.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
