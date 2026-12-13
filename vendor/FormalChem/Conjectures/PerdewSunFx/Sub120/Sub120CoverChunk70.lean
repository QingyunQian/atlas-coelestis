import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x156LLLRR_ok : x156.left.left.left.right.right.ok sub120Knots samples sector156.left 24576 8192 = true := by decide +kernel
theorem y156LLLLLLL_ok : y156.left.left.left.left.left.left.left.ok sub120Knots samples sector156.right 0 2048 = true := by decide +kernel
theorem x124LRLLLR_ok : x124.left.right.left.left.left.right.ok sub120Knots samples sector124.left 69632 4096 = true := by decide +kernel
theorem y124LLRR_ok : y124.left.left.right.right.ok sub120Knots samples sector124.right 49152 16384 = true := by decide +kernel
theorem x108LRLRRL_ok : x108.left.right.left.right.right.left.ok sub120Knots samples sector108.left 90112 4096 = true := by decide +kernel
theorem y156LLLLRLRR_ok : y156.left.left.left.left.right.left.right.right.ok sub120Knots samples sector156.right 11264 1024 = true := by decide +kernel
theorem x156LLLLRL_ok : x156.left.left.left.left.right.left.ok sub120Knots samples sector156.left 8192 4096 = true := by decide +kernel
theorem y108LLLLRLR_ok : y108.left.left.left.left.right.left.right.ok sub120Knots samples sector108.right 10240 2048 = true := by decide +kernel
theorem x108LLLRLRL_ok : x108.left.left.left.right.left.right.left.ok sub120Knots samples sector108.left 20480 2048 = true := by decide +kernel
theorem x108LLRRL_ok : x108.left.left.right.right.left.ok sub120Knots samples sector108.left 49152 8192 = true := by decide +kernel
theorem x92LRLLR_ok : x92.left.right.left.left.right.ok sub120Knots samples sector92.left 73728 8192 = true := by decide +kernel
theorem x156LRLLR_ok : x156.left.right.left.left.right.ok sub120Knots samples sector156.left 73728 8192 = true := by decide +kernel
theorem x92LLLRRR_ok : x92.left.left.left.right.right.right.ok sub120Knots samples sector92.left 28672 4096 = true := by decide +kernel
theorem y124LLLLRR_ok : y124.left.left.left.left.right.right.ok sub120Knots samples sector124.right 12288 4096 = true := by decide +kernel
theorem sector156_ok : sector156.ok ends = true := by decide +kernel
theorem y108LLLLRR_ok : y108.left.left.left.left.right.right.ok sub120Knots samples sector108.right 12288 4096 = true := by decide +kernel
theorem x60LLRL_ok : x60.left.left.right.left.ok sub120Knots samples sector60.left 32768 16384 = true := by decide +kernel
theorem y156LLLLLLR_ok : y156.left.left.left.left.left.left.right.ok sub120Knots samples sector156.right 2048 2048 = true := by decide +kernel
theorem x28R_ok : x28.right.ok sub120Knots samples sector28.left 131072 131072 = true := by decide +kernel
theorem x156LLLLLR_ok : x156.left.left.left.left.left.right.ok sub120Knots samples sector156.left 4096 4096 = true := by decide +kernel
theorem y108LR_ok : y108.left.right.ok sub120Knots samples sector108.right 65536 65536 = true := by decide +kernel
theorem tiles156AAAB_ok : tiles156AAAB.ok sector156 16384 0 16384 x156.left.left.left.right y156.left.left.left.left = true := by decide +kernel
theorem tiles156AACABD_ok : tiles156AACABD.ok sector156 45056 36864 4096 x156.left.left.right.left.right.right y156.left.left.right.left.left.right = true := by decide +kernel
theorem tiles60AA_ok : tiles60AA.ok sector60 0 0 65536 x60.left.left y60.left.left = true := by decide +kernel
theorem tiles124ABBADA_ok : tiles124ABBADA.ok sector124 73728 40960 4096 x124.left.right.left.left.right.left y124.left.left.right.left.right.left = true := by decide +kernel
theorem tiles140AAAACBA_ok : tiles140AAAACBA.ok sector140 12288 8192 2048 x140.left.left.left.left.right.right.left y140.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles156AACCBC_ok : tiles156AACCBC.ok sector156 61440 49152 4096 x156.left.left.right.right.right.right y156.left.left.right.right.left.left = true := by decide +kernel
theorem tiles140ABBD_ok : tiles140ABBD.ok sector140 81920 49152 16384 x140.left.right.left.right y140.left.left.right.right = true := by decide +kernel
theorem y156LLLRR_head : rootCheck sector156.right 24576 8192 y156.left.left.left.right.right = true := by decide +kernel
theorem y140L_head : rootCheck sector140.right 0 131072 y140.left = true := by decide +kernel
theorem y140LLLLRLR_head : rootCheck sector140.right 10240 2048 y140.left.left.left.left.right.left.right = true := by decide +kernel
theorem y124LLRLL_head : rootCheck sector124.right 32768 8192 y124.left.left.right.left.left = true := by decide +kernel
theorem x156LRLL_head : rootCheck sector156.left 65536 16384 x156.left.right.left.left = true := by decide +kernel
theorem x156LLLRL_head : rootCheck sector156.left 16384 8192 x156.left.left.left.right.left = true := by decide +kernel
theorem tiles108AABDA_ok : tiles108AABDA.ok sector108 49152 16384 8192 x108.left.left.right.right.left y108.left.left.left.right.left = true := by decide +kernel
theorem tiles76B_ok : tiles76B.ok sector76 131072 0 131072 x76.right y76.left = true := by decide +kernel
theorem x140LLRR_head : rootCheck sector140.left 49152 16384 x140.left.left.right.right = true := by decide +kernel
theorem tiles92ABB_ok : tiles92ABB.ok sector92 65536 32768 32768 x92.left.right.left y92.left.left.right = true := by decide +kernel
theorem y92LLLLR_head : rootCheck sector92.right 8192 8192 y92.left.left.left.left.right = true := by decide +kernel
theorem x124LRLL_head : rootCheck sector124.left 65536 16384 x124.left.right.left.left = true := by decide +kernel
theorem x124LLLR_head : rootCheck sector124.left 16384 16384 x124.left.left.left.right = true := by decide +kernel
theorem tiles76AAA_ok : tiles76AAA.ok sector76 0 0 32768 x76.left.left.left y76.left.left.left = true := by decide +kernel
theorem x108L_head : rootCheck sector108.left 0 131072 x108.left = true := by decide +kernel
theorem x108LLRR_head : rootCheck sector108.left 49152 16384 x108.left.left.right.right = true := by decide +kernel
theorem tiles108B_ok : tiles108B.ok sector108 131072 0 131072 x108.right y108.left = true := by decide +kernel
theorem x92LLL_head : rootCheck sector92.left 0 32768 x92.left.left.left = true := by decide +kernel
theorem x76L_head : rootCheck sector76.left 0 131072 x76.left = true := by decide +kernel
theorem x76LRR_head : rootCheck sector76.left 98304 32768 x76.left.right.right = true := by decide +kernel
theorem x60_head : rootCheck sector60.left 0 262144 x60 = true := by decide +kernel
theorem tiles140AAAAB_ok : tiles140AAAAB.ok sector140 8192 0 8192 x140.left.left.left.left.right y140.left.left.left.left.left = true := by decide +kernel
theorem tiles28AA_ok : tiles28AA.ok sector28 0 0 65536 x28.left.left y28.left.left = true := by decide +kernel
theorem tiles124AC_ok : tiles124AC.ok sector124 65536 65536 65536 x124.left.right y124.left.right = true := by decide +kernel
theorem tiles92ABDAD_ok : tiles92ABDAD.ok sector92 106496 40960 8192 x92.left.right.right.left.right y92.left.left.right.left.right = true := by decide +kernel
theorem tiles92ABAA_ok : tiles92ABAA.ok sector92 65536 0 16384 x92.left.right.left.left y92.left.left.left.left = true := by decide +kernel
theorem tiles76ABCA_ok : tiles76ABCA.ok sector76 98304 0 16384 x76.left.right.right.left y76.left.left.left.left = true := by decide +kernel
theorem tiles44C_ok : tiles44C.ok sector44 131072 131072 131072 x44.right y44.right = true := by decide +kernel
theorem tiles156ABBBC_ok : tiles156ABBBC.ok sector156 73728 49152 8192 x156.left.right.left.left.right y156.left.left.right.right.left = true := by decide +kernel
theorem tiles156AAAACBBB_ok : tiles156AAAACBBB.ok sector156 12288 11264 1024 x156.left.left.left.left.right.right.left.left y156.left.left.left.left.right.left.right.right = true := by decide +kernel
theorem tiles140AABC_ok : tiles140AABC.ok sector140 49152 0 16384 x140.left.left.right.right y140.left.left.left.left = true := by decide +kernel
theorem tiles124ABBAAC_ok : tiles124ABBAAC.ok sector124 69632 32768 4096 x124.left.right.left.left.left.right y124.left.left.right.left.left.left = true := by decide +kernel
theorem tiles108ABDC_ok : tiles108ABDC.ok sector108 114688 32768 16384 x108.left.right.right.right y108.left.left.right.left = true := by decide +kernel
theorem y92R_ok : y92.right.ok sub120Knots samples sector92.right 131072 131072 = true := by decide +kernel
theorem y60LR_ok : y60.left.right.ok sub120Knots samples sector60.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
