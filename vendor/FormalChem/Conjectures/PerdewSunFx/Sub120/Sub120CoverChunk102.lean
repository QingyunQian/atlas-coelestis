import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y90LLR_ok : y90.left.left.right.ok sub120Knots samples sector90.right 32768 32768 = true := by decide +kernel
theorem x106LRRL_ok : x106.left.right.right.left.ok sub120Knots samples sector106.left 98304 16384 = true := by decide +kernel
theorem x138LLLLRRRL_ok : x138.left.left.left.left.right.right.right.left.ok sub120Knots samples sector138.left 14336 1024 = true := by decide +kernel
theorem y154LLRLR_ok : y154.left.left.right.left.right.ok sub120Knots samples sector154.right 40960 8192 = true := by decide +kernel
theorem x154LLRRR_ok : x154.left.left.right.right.right.ok sub120Knots samples sector154.left 57344 8192 = true := by decide +kernel
theorem y106LLRLL_ok : y106.left.left.right.left.left.ok sub120Knots samples sector106.right 32768 8192 = true := by decide +kernel
theorem x138LLLRR_ok : x138.left.left.left.right.right.ok sub120Knots samples sector138.left 24576 8192 = true := by decide +kernel
theorem x122LLLRLLL_ok : x122.left.left.left.right.left.left.left.ok sub120Knots samples sector122.left 16384 2048 = true := by decide +kernel
theorem x106LRLRL_ok : x106.left.right.left.right.left.ok sub120Knots samples sector106.left 81920 8192 = true := by decide +kernel
theorem x106LRLLL_ok : x106.left.right.left.left.left.ok sub120Knots samples sector106.left 65536 8192 = true := by decide +kernel
theorem x90LLLRRR_ok : x90.left.left.left.right.right.right.ok sub120Knots samples sector90.left 28672 4096 = true := by decide +kernel
theorem x138LLLLRRL_ok : x138.left.left.left.left.right.right.left.ok sub120Knots samples sector138.left 12288 2048 = true := by decide +kernel
theorem x90LRLLL_ok : x90.left.right.left.left.left.ok sub120Knots samples sector90.left 65536 8192 = true := by decide +kernel
theorem x138LRR_ok : x138.left.right.right.ok sub120Knots samples sector138.left 98304 32768 = true := by decide +kernel
theorem sector122_ok : sector122.ok ends = true := by decide +kernel
theorem x138LLLRLR_ok : x138.left.left.left.right.left.right.ok sub120Knots samples sector138.left 20480 4096 = true := by decide +kernel
theorem y138LLLLRLRR_ok : y138.left.left.left.left.right.left.right.right.ok sub120Knots samples sector138.right 11264 1024 = true := by decide +kernel
theorem x58LLRL_ok : x58.left.left.right.left.ok sub120Knots samples sector58.left 32768 16384 = true := by decide +kernel
theorem tiles154AAAACB_ok : tiles154AAAACB.ok sector154 12288 8192 4096 x154.left.left.left.left.right.right y154.left.left.left.left.right.left = true := by decide +kernel
theorem tiles138AAAB_ok : tiles138AAAB.ok sector138 16384 0 16384 x138.left.left.left.right y138.left.left.left.left = true := by decide +kernel
theorem y58LLR_ok : y58.left.left.right.ok sub120Knots samples sector58.right 32768 32768 = true := by decide +kernel
theorem y154R_ok : y154.right.ok sub120Knots samples sector154.right 131072 131072 = true := by decide +kernel
theorem tiles58AA_ok : tiles58AA.ok sector58 0 0 65536 x58.left.left y58.left.left = true := by decide +kernel
theorem tiles154AAAAA_ok : tiles154AAAAA.ok sector154 0 0 8192 x154.left.left.left.left.left y154.left.left.left.left.left = true := by decide +kernel
theorem tiles154AACB_ok : tiles154AACB.ok sector154 49152 32768 16384 x154.left.left.right.right y154.left.left.right.left = true := by decide +kernel
theorem tiles106AABA_ok : tiles106AABA.ok sector106 32768 0 16384 x106.left.left.right.left y106.left.left.left.left = true := by decide +kernel
theorem tiles58B_ok : tiles58B.ok sector58 131072 0 131072 x58.right y58.left = true := by decide +kernel
theorem y138R_ok : y138.right.ok sub120Knots samples sector138.right 131072 131072 = true := by decide +kernel
theorem y154LLLLRLR_head : rootCheck sector154.right 10240 2048 y154.left.left.left.left.right.left.right = true := by decide +kernel
theorem y138LLLR_head : rootCheck sector138.right 16384 16384 y138.left.left.left.right = true := by decide +kernel
theorem y122LLR_head : rootCheck sector122.right 32768 32768 y122.left.left.right = true := by decide +kernel
theorem y122LLLLRL_head : rootCheck sector122.right 8192 4096 y122.left.left.left.left.right.left = true := by decide +kernel
theorem x154LLRL_head : rootCheck sector154.left 32768 16384 x154.left.left.right.left = true := by decide +kernel
theorem x154LLLLL_head : rootCheck sector154.left 0 8192 x154.left.left.left.left.left = true := by decide +kernel
theorem y106LLLR_head : rootCheck sector106.right 16384 16384 y106.left.left.left.right = true := by decide +kernel
theorem x138LL_head : rootCheck sector138.left 0 65536 x138.left.left = true := by decide +kernel
theorem x138LLLLRR_head : rootCheck sector138.left 12288 4096 x138.left.left.left.left.right.right = true := by decide +kernel
theorem x122_head : rootCheck sector122.left 0 262144 x122 = true := by decide +kernel
theorem x122LLRL_head : rootCheck sector122.left 32768 16384 x122.left.left.right.left = true := by decide +kernel
theorem y74_head : rootCheck sector74.right 0 262144 y74 = true := by decide +kernel
theorem y74LL_head : rootCheck sector74.right 0 65536 y74.left.left = true := by decide +kernel
theorem x106LRLL_head : rootCheck sector106.left 65536 16384 x106.left.right.left.left = true := by decide +kernel
theorem x106LLLRLR_head : rootCheck sector106.left 20480 4096 x106.left.left.left.right.left.right = true := by decide +kernel
theorem x90LRR_head : rootCheck sector90.left 98304 32768 x90.left.right.right = true := by decide +kernel
theorem x90LRLL_head : rootCheck sector90.left 65536 16384 x90.left.right.left.left = true := by decide +kernel
theorem tiles122B_ok : tiles122B.ok sector122 131072 0 131072 x122.right y122.left = true := by decide +kernel
theorem tiles138B_ok : tiles138B.ok sector138 131072 0 131072 x138.right y138.left = true := by decide +kernel
theorem x58LRR_head : rootCheck sector58.left 98304 32768 x58.left.right.right = true := by decide +kernel
theorem tiles138AAAAB_ok : tiles138AAAAB.ok sector138 8192 0 8192 x138.left.left.left.left.right y138.left.left.left.left.left = true := by decide +kernel
theorem tiles90AABC_ok : tiles90AABC.ok sector90 49152 0 16384 x90.left.left.right.right y90.left.left.left.left = true := by decide +kernel
theorem tiles138AAAACA_ok : tiles138AAAACA.ok sector138 8192 8192 4096 x138.left.left.left.left.right.left y138.left.left.left.left.right.left = true := by decide +kernel
theorem tiles74C_ok : tiles74C.ok sector74 131072 131072 131072 x74.right y74.right = true := by decide +kernel
theorem tiles58C_ok : tiles58C.ok sector58 131072 131072 131072 x58.right y58.right = true := by decide +kernel
theorem tiles154ABD_ok : tiles154ABD.ok sector154 98304 32768 32768 x154.left.right.right y154.left.left.right = true := by decide +kernel
theorem tiles138ABC_ok : tiles138ABC.ok sector138 98304 0 32768 x138.left.right.right y138.left.left.left = true := by decide +kernel
theorem tiles138AAAACC_ok : tiles138AAAACC.ok sector138 12288 12288 4096 x138.left.left.left.left.right.right y138.left.left.left.left.right.right = true := by decide +kernel
theorem tiles122AABA_ok : tiles122AABA.ok sector122 32768 0 16384 x122.left.left.right.left y122.left.left.left.left = true := by decide +kernel
theorem tiles106ABBCB_ok : tiles106ABBCB.ok sector106 81920 40960 8192 x106.left.right.left.right.left y106.left.left.right.left.right = true := by decide +kernel
theorem y74LR_ok : y74.left.right.ok sub120Knots samples sector74.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
