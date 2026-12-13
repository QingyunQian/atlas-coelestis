import Conjectures.PerdewSunFx.Sub120.Sub120CoverData12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y108LLRLL_ok : y108.left.left.right.left.left.ok sub120Knots samples sector108.right 32768 8192 = true := by decide +kernel
theorem x156LLLLRRLR_ok : x156.left.left.left.left.right.right.left.right.ok sub120Knots samples sector156.left 13312 1024 = true := by decide +kernel
theorem y156LLRLLL_ok : y156.left.left.right.left.left.left.ok sub120Knots samples sector156.right 32768 4096 = true := by decide +kernel
theorem x156LLLRLRL_ok : x156.left.left.left.right.left.right.left.ok sub120Knots samples sector156.left 20480 2048 = true := by decide +kernel
theorem y108LLLLRLL_ok : y108.left.left.left.left.right.left.left.ok sub120Knots samples sector108.right 8192 2048 = true := by decide +kernel
theorem y124LLLLRLL_ok : y124.left.left.left.left.right.left.left.ok sub120Knots samples sector124.right 8192 2048 = true := by decide +kernel
theorem x156LRLLL_ok : x156.left.right.left.left.left.ok sub120Knots samples sector156.left 65536 8192 = true := by decide +kernel
theorem x140LLRRL_ok : x140.left.left.right.right.left.ok sub120Knots samples sector140.left 49152 8192 = true := by decide +kernel
theorem x124LLLRLLL_ok : x124.left.left.left.right.left.left.left.ok sub120Knots samples sector124.left 16384 2048 = true := by decide +kernel
theorem x108LRLLL_ok : x108.left.right.left.left.left.ok sub120Knots samples sector108.left 65536 8192 = true := by decide +kernel
theorem x140LLLLRRRR_ok : x140.left.left.left.left.right.right.right.right.ok sub120Knots samples sector140.left 15360 1024 = true := by decide +kernel
theorem x124LRLRR_ok : x124.left.right.left.right.right.ok sub120Knots samples sector124.left 90112 8192 = true := by decide +kernel
theorem x76R_ok : x76.right.ok sub120Knots samples sector76.left 131072 131072 = true := by decide +kernel
theorem x44R_ok : x44.right.ok sub120Knots samples sector44.left 131072 131072 = true := by decide +kernel
theorem sector140_ok : sector140.ok ends = true := by decide +kernel
theorem y108LLLLL_ok : y108.left.left.left.left.left.ok sub120Knots samples sector108.right 0 8192 = true := by decide +kernel
theorem x140R_ok : x140.right.ok sub120Knots samples sector140.left 131072 131072 = true := by decide +kernel
theorem y28_ok : y28.ok sub120Knots samples sector28.right 0 262144 = true := by decide +kernel
theorem x108LLLL_ok : x108.left.left.left.left.ok sub120Knots samples sector108.left 0 16384 = true := by decide +kernel
theorem x44LRLR_ok : x44.left.right.left.right.ok sub120Knots samples sector44.left 81920 16384 = true := by decide +kernel
theorem x140LLLLRL_ok : x140.left.left.left.left.right.left.ok sub120Knots samples sector140.left 8192 4096 = true := by decide +kernel
theorem x12L_ok : x12.left.ok sub120Knots samples sector12.left 0 131072 = true := by decide +kernel
theorem tiles92AABA_ok : tiles92AABA.ok sector92 32768 0 16384 x92.left.left.right.left y92.left.left.left.left = true := by decide +kernel
theorem x28LL_ok : x28.left.left.ok sub120Knots samples sector28.left 0 65536 = true := by decide +kernel
theorem y60LLR_ok : y60.left.left.right.ok sub120Knots samples sector60.right 32768 32768 = true := by decide +kernel
theorem tiles108ABA_ok : tiles108ABA.ok sector108 65536 0 32768 x108.left.right.left y108.left.left.left = true := by decide +kernel
theorem tiles92ABDAC_ok : tiles92ABDAC.ok sector92 106496 32768 8192 x92.left.right.right.left.right y92.left.left.right.left.left = true := by decide +kernel
theorem tiles44B_ok : tiles44B.ok sector44 131072 0 131072 x44.right y44.left = true := by decide +kernel
theorem y156LLRRL_head : rootCheck sector156.right 49152 8192 y156.left.left.right.right.left = true := by decide +kernel
theorem y156LLLLR_head : rootCheck sector156.right 8192 8192 y156.left.left.left.left.right = true := by decide +kernel
theorem y140LLRL_head : rootCheck sector140.right 32768 16384 y140.left.left.right.left = true := by decide +kernel
theorem y124_head : rootCheck sector124.right 0 262144 y124 = true := by decide +kernel
theorem y124LLLLR_head : rootCheck sector124.right 8192 8192 y124.left.left.left.left.right = true := by decide +kernel
theorem x156LLRRR_head : rootCheck sector156.left 57344 8192 x156.left.left.right.right.right = true := by decide +kernel
theorem x156LLLLRR_head : rootCheck sector156.left 12288 4096 x156.left.left.left.left.right.right = true := by decide +kernel
theorem y108LLR_head : rootCheck sector108.right 32768 32768 y108.left.left.right = true := by decide +kernel
theorem tiles140AAAAA_ok : tiles140AAAAA.ok sector140 0 0 8192 x140.left.left.left.left.left y140.left.left.left.left.left = true := by decide +kernel
theorem tiles60B_ok : tiles60B.ok sector60 131072 0 131072 x60.right y60.left = true := by decide +kernel
theorem tiles44AA_ok : tiles44AA.ok sector44 0 0 65536 x44.left.left y44.left.left = true := by decide +kernel
theorem x124LRLLR_head : rootCheck sector124.left 73728 8192 x124.left.right.left.left.right = true := by decide +kernel
theorem x124LLLRL_head : rootCheck sector124.left 16384 8192 x124.left.left.left.right.left = true := by decide +kernel
theorem tiles156AAAACBBC_ok : tiles156AAAACBBC.ok sector156 13312 10240 1024 x156.left.left.left.left.right.right.left.right y156.left.left.left.left.right.left.right.left = true := by decide +kernel
theorem x108LR_head : rootCheck sector108.left 65536 65536 x108.left.right = true := by decide +kernel
theorem x108LLRL_head : rootCheck sector108.left 32768 16384 x108.left.left.right.left = true := by decide +kernel
theorem tiles92ABABA_ok : tiles92ABABA.ok sector92 65536 16384 8192 x92.left.right.left.left.left y92.left.left.left.right.left = true := by decide +kernel
theorem x92LRRL_head : rootCheck sector92.left 98304 16384 x92.left.right.right.left = true := by decide +kernel
theorem x92LLLRRL_head : rootCheck sector92.left 24576 4096 x92.left.left.left.right.right.left = true := by decide +kernel
theorem tiles156AACBD_ok : tiles156AACBD.ok sector156 57344 40960 8192 x156.left.left.right.right.right y156.left.left.right.left.right = true := by decide +kernel
theorem tiles140B_ok : tiles140B.ok sector140 131072 0 131072 x140.right y140.left = true := by decide +kernel
theorem x44LRL_head : rootCheck sector44.left 65536 32768 x44.left.right.left = true := by decide +kernel
theorem tiles156B_ok : tiles156B.ok sector156 131072 0 131072 x156.right y156.left = true := by decide +kernel
theorem tiles156C_ok : tiles156C.ok sector156 131072 131072 131072 x156.right y156.right = true := by decide +kernel
theorem tiles124ABBAB_ok : tiles124ABBAB.ok sector124 65536 40960 8192 x124.left.right.left.left.left y124.left.left.right.left.right = true := by decide +kernel
theorem tiles92AAABC_ok : tiles92AAABC.ok sector92 24576 0 8192 x92.left.left.left.right.right y92.left.left.left.left.left = true := by decide +kernel
theorem tiles76AAC_ok : tiles76AAC.ok sector76 32768 32768 32768 x76.left.left.right y76.left.left.right = true := by decide +kernel
theorem tiles28C_ok : tiles28C.ok sector28 131072 131072 131072 x28.right y28.right = true := by decide +kernel
theorem tiles156AACCBB_ok : tiles156AACCBB.ok sector156 57344 53248 4096 x156.left.left.right.right.right.left y156.left.left.right.right.left.right = true := by decide +kernel
theorem tiles140ABBC_ok : tiles140ABBC.ok sector140 81920 32768 16384 x140.left.right.left.right y140.left.left.right.left = true := by decide +kernel
theorem tiles140AAAACBB_ok : tiles140AAAACBB.ok sector140 12288 10240 2048 x140.left.left.left.left.right.right.left y140.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles124AABA_ok : tiles124AABA.ok sector124 32768 0 16384 x124.left.left.right.left y124.left.left.left.left = true := by decide +kernel
theorem tiles108ABBB_ok : tiles108ABBB.ok sector108 65536 49152 16384 x108.left.right.left.left y108.left.left.right.right = true := by decide +kernel
theorem y124R_ok : y124.right.ok sub120Knots samples sector124.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
