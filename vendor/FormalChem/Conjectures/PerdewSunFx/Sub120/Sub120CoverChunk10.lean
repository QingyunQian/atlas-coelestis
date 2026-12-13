import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y154LLRLL_ok : y154.left.left.right.left.left.ok sub120Knots samples sector154.right 32768 8192 = true := by decide +kernel
theorem x106LLLRRL_ok : x106.left.left.left.right.right.left.ok sub120Knots samples sector106.left 24576 4096 = true := by decide +kernel
theorem y106LLLRL_ok : y106.left.left.left.right.left.ok sub120Knots samples sector106.right 16384 8192 = true := by decide +kernel
theorem y74LLLL_ok : y74.left.left.left.left.ok sub120Knots samples sector74.right 0 16384 = true := by decide +kernel
theorem y122LLLRL_ok : y122.left.left.left.right.left.ok sub120Knots samples sector122.right 16384 8192 = true := by decide +kernel
theorem y122LLLLRLL_ok : y122.left.left.left.left.right.left.left.ok sub120Knots samples sector122.right 8192 2048 = true := by decide +kernel
theorem y138LLLLL_ok : y138.left.left.left.left.left.ok sub120Knots samples sector138.right 0 8192 = true := by decide +kernel
theorem x154LLLLRRR_ok : x154.left.left.left.left.right.right.right.ok sub120Knots samples sector154.left 14336 2048 = true := by decide +kernel
theorem x90LRRLRL_ok : x90.left.right.right.left.right.left.ok sub120Knots samples sector90.left 106496 4096 = true := by decide +kernel
theorem x106LLRRR_ok : x106.left.left.right.right.right.ok sub120Knots samples sector106.left 57344 8192 = true := by decide +kernel
theorem x74LRRL_ok : x74.left.right.right.left.ok sub120Knots samples sector74.left 98304 16384 = true := by decide +kernel
theorem y90LLLLRR_ok : y90.left.left.left.left.right.right.ok sub120Knots samples sector90.right 12288 4096 = true := by decide +kernel
theorem x154LLLLRL_ok : x154.left.left.left.left.right.left.ok sub120Knots samples sector154.left 8192 4096 = true := by decide +kernel
theorem x74LRLL_ok : x74.left.right.left.left.ok sub120Knots samples sector74.left 65536 16384 = true := by decide +kernel
theorem sector90_ok : sector90.ok ends = true := by decide +kernel
theorem sector10_ok : sector10.ok ends = true := by decide +kernel
theorem x106LLLRRR_ok : x106.left.left.left.right.right.right.ok sub120Knots samples sector106.left 28672 4096 = true := by decide +kernel
theorem x42LRRR_ok : x42.left.right.right.right.ok sub120Knots samples sector42.left 114688 16384 = true := by decide +kernel
theorem x26LRR_ok : x26.left.right.right.ok sub120Knots samples sector26.left 98304 32768 = true := by decide +kernel
theorem x138LLLLRL_ok : x138.left.left.left.left.right.left.ok sub120Knots samples sector138.left 8192 4096 = true := by decide +kernel
theorem x10L_ok : x10.left.ok sub120Knots samples sector10.left 0 131072 = true := by decide +kernel
theorem tiles154AACAB_ok : tiles154AACAB.ok sector154 40960 32768 8192 x154.left.left.right.left.right y154.left.left.right.left.left = true := by decide +kernel
theorem tiles58ABA_ok : tiles58ABA.ok sector58 65536 0 32768 x58.left.right.left y58.left.left.left = true := by decide +kernel
theorem tiles74AABA_ok : tiles74AABA.ok sector74 32768 0 16384 x74.left.left.right.left y74.left.left.left.left = true := by decide +kernel
theorem tiles122ABBAD_ok : tiles122ABBAD.ok sector122 73728 40960 8192 x122.left.right.left.left.right y122.left.left.right.left.right = true := by decide +kernel
theorem tiles106AABDA_ok : tiles106AABDA.ok sector106 49152 16384 8192 x106.left.left.right.right.left y106.left.left.left.right.left = true := by decide +kernel
theorem tiles106ABBCC_ok : tiles106ABBCC.ok sector106 90112 32768 8192 x106.left.right.left.right.right y106.left.left.right.left.left = true := by decide +kernel
theorem y154LLR_head : rootCheck sector154.right 32768 32768 y154.left.left.right = true := by decide +kernel
theorem y154LLLL_head : rootCheck sector154.right 0 16384 y154.left.left.left.left = true := by decide +kernel
theorem y138LLRR_head : rootCheck sector138.right 49152 16384 y138.left.left.right.right = true := by decide +kernel
theorem y122_head : rootCheck sector122.right 0 262144 y122 = true := by decide +kernel
theorem y122LLLR_head : rootCheck sector122.right 16384 16384 y122.left.left.left.right = true := by decide +kernel
theorem x154LL_head : rootCheck sector154.left 0 65536 x154.left.left = true := by decide +kernel
theorem x154LLLLR_head : rootCheck sector154.left 8192 8192 x154.left.left.left.left.right = true := by decide +kernel
theorem y106LL_head : rootCheck sector106.right 0 65536 y106.left.left = true := by decide +kernel
theorem x138L_head : rootCheck sector138.left 0 131072 x138.left = true := by decide +kernel
theorem x138LLLR_head : rootCheck sector138.left 16384 16384 x138.left.left.left.right = true := by decide +kernel
theorem y90LLL_head : rootCheck sector90.right 0 32768 y90.left.left.left = true := by decide +kernel
theorem x122LRLL_head : rootCheck sector122.left 65536 16384 x122.left.right.left.left = true := by decide +kernel
theorem tiles74B_ok : tiles74B.ok sector74 131072 0 131072 x74.right y74.left = true := by decide +kernel
theorem x106LRR_head : rootCheck sector106.left 98304 32768 x106.left.right.right = true := by decide +kernel
theorem x106LLRL_head : rootCheck sector106.left 32768 16384 x106.left.left.right.left = true := by decide +kernel
theorem y58LL_head : rootCheck sector58.right 0 65536 y58.left.left = true := by decide +kernel
theorem tiles138AACBC_ok : tiles138AACBC.ok sector138 57344 32768 8192 x138.left.left.right.right.right y138.left.left.right.left.left = true := by decide +kernel
theorem x90LLL_head : rootCheck sector90.left 0 32768 x90.left.left.left = true := by decide +kernel
theorem tiles122AABBC_ok : tiles122AABBC.ok sector122 40960 16384 8192 x122.left.left.right.left.right y122.left.left.left.right.left = true := by decide +kernel
theorem x74LRL_head : rootCheck sector74.left 65536 32768 x74.left.right.left = true := by decide +kernel
theorem x58LLR_head : rootCheck sector58.left 32768 32768 x58.left.left.right = true := by decide +kernel
theorem x26_head : rootCheck sector26.left 0 262144 x26 = true := by decide +kernel
theorem x26L_head : rootCheck sector26.left 0 131072 x26.left = true := by decide +kernel
theorem tiles106AABDC_ok : tiles106AABDC.ok sector106 57344 16384 8192 x106.left.left.right.right.right y106.left.left.left.right.left = true := by decide +kernel
theorem tiles90AAC_ok : tiles90AAC.ok sector90 32768 32768 32768 x90.left.left.right y90.left.left.right = true := by decide +kernel
theorem tiles74AABD_ok : tiles74AABD.ok sector74 49152 16384 16384 x74.left.left.right.right y74.left.left.left.right = true := by decide +kernel
theorem tiles42ABB_ok : tiles42ABB.ok sector42 65536 32768 32768 x42.left.right.left y42.left.left.right = true := by decide +kernel
theorem tiles154AACAC_ok : tiles154AACAC.ok sector154 40960 40960 8192 x154.left.left.right.left.right y154.left.left.right.left.right = true := by decide +kernel
theorem tiles138AABBC_ok : tiles138AABBC.ok sector138 40960 16384 8192 x138.left.left.right.left.right y138.left.left.left.right.left = true := by decide +kernel
theorem tiles122AABC_ok : tiles122AABC.ok sector122 49152 0 16384 x122.left.left.right.right y122.left.left.left.left = true := by decide +kernel
theorem tiles106ABC_ok : tiles106ABC.ok sector106 98304 0 32768 x106.left.right.right y106.left.left.left = true := by decide +kernel
theorem y90R_ok : y90.right.ok sub120Knots samples sector90.right 131072 131072 = true := by decide +kernel
theorem y122R_ok : y122.right.ok sub120Knots samples sector122.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
