import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x138LLLRLL_ok : x138.left.left.left.right.left.left.ok sub120Knots samples sector138.left 16384 4096 = true := by decide +kernel
theorem x138LLLLRRRR_ok : x138.left.left.left.left.right.right.right.right.ok sub120Knots samples sector138.left 15360 1024 = true := by decide +kernel
theorem x154LLLRLR_ok : x154.left.left.left.right.left.right.ok sub120Knots samples sector154.left 20480 4096 = true := by decide +kernel
theorem y154LLRRL_ok : y154.left.left.right.right.left.ok sub120Knots samples sector154.right 49152 8192 = true := by decide +kernel
theorem y122LLLLRLR_ok : y122.left.left.left.left.right.left.right.ok sub120Knots samples sector122.right 10240 2048 = true := by decide +kernel
theorem x154LLRLRL_ok : x154.left.left.right.left.right.left.ok sub120Knots samples sector154.left 40960 4096 = true := by decide +kernel
theorem x122LRLRL_ok : x122.left.right.left.right.left.ok sub120Knots samples sector122.left 81920 8192 = true := by decide +kernel
theorem x122LLRLL_ok : x122.left.left.right.left.left.ok sub120Knots samples sector122.left 32768 8192 = true := by decide +kernel
theorem y154LLLLRLL_ok : y154.left.left.left.left.right.left.left.ok sub120Knots samples sector154.right 8192 2048 = true := by decide +kernel
theorem y90LLLRR_ok : y90.left.left.left.right.right.ok sub120Knots samples sector90.right 24576 8192 = true := by decide +kernel
theorem y138LLLLRR_ok : y138.left.left.left.left.right.right.ok sub120Knots samples sector138.right 12288 4096 = true := by decide +kernel
theorem x90LRLRL_ok : x90.left.right.left.right.left.ok sub120Knots samples sector90.left 81920 8192 = true := by decide +kernel
theorem x154LLLRLL_ok : x154.left.left.left.right.left.left.ok sub120Knots samples sector154.left 16384 4096 = true := by decide +kernel
theorem x42LRL_ok : x42.left.right.left.ok sub120Knots samples sector42.left 65536 32768 = true := by decide +kernel
theorem sector42_ok : sector42.ok ends = true := by decide +kernel
theorem x138R_ok : x138.right.ok sub120Knots samples sector138.left 131072 131072 = true := by decide +kernel
theorem y122LR_ok : y122.left.right.ok sub120Knots samples sector122.right 65536 65536 = true := by decide +kernel
theorem y106LLRR_ok : y106.left.left.right.right.ok sub120Knots samples sector106.right 49152 16384 = true := by decide +kernel
theorem y154LLLLLR_ok : y154.left.left.left.left.left.right.ok sub120Knots samples sector154.right 4096 4096 = true := by decide +kernel
theorem tiles138AAAC_ok : tiles138AAAC.ok sector138 16384 16384 16384 x138.left.left.left.right y138.left.left.left.right = true := by decide +kernel
theorem tiles90AAA_ok : tiles90AAA.ok sector90 0 0 32768 x90.left.left.left y90.left.left.left = true := by decide +kernel
theorem tiles138AAAACBC_ok : tiles138AAAACBC.ok sector138 14336 8192 2048 x138.left.left.left.left.right.right.right y138.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles122AABD_ok : tiles122AABD.ok sector122 49152 16384 16384 x122.left.left.right.right y122.left.left.left.right = true := by decide +kernel
theorem tiles138AABBA_ok : tiles138AABBA.ok sector138 32768 16384 8192 x138.left.left.right.left.left y138.left.left.left.right.left = true := by decide +kernel
theorem tiles122ABBAA_ok : tiles122ABBAA.ok sector122 65536 32768 8192 x122.left.right.left.left.left y122.left.left.right.left.left = true := by decide +kernel
theorem tiles90ABADB_ok : tiles90ABADB.ok sector90 81920 24576 8192 x90.left.right.left.right.left y90.left.left.left.right.right = true := by decide +kernel
theorem tiles138AABBB_ok : tiles138AABBB.ok sector138 32768 24576 8192 x138.left.left.right.left.left y138.left.left.left.right.right = true := by decide +kernel
theorem y154LLRR_head : rootCheck sector154.right 49152 16384 y154.left.left.right.right = true := by decide +kernel
theorem y154LLLLR_head : rootCheck sector154.right 8192 8192 y154.left.left.left.left.right = true := by decide +kernel
theorem y138LLRL_head : rootCheck sector138.right 32768 16384 y138.left.left.right.left = true := by decide +kernel
theorem y122L_head : rootCheck sector122.right 0 131072 y122.left = true := by decide +kernel
theorem y122LLLL_head : rootCheck sector122.right 0 16384 y122.left.left.left.left = true := by decide +kernel
theorem x154LLR_head : rootCheck sector154.left 32768 32768 x154.left.left.right = true := by decide +kernel
theorem x154LLLLRR_head : rootCheck sector154.left 12288 4096 x154.left.left.left.left.right.right = true := by decide +kernel
theorem y106LLR_head : rootCheck sector106.right 32768 32768 y106.left.left.right = true := by decide +kernel
theorem x138LR_head : rootCheck sector138.left 65536 65536 x138.left.right = true := by decide +kernel
theorem x138LLLRL_head : rootCheck sector138.left 16384 8192 x138.left.left.left.right.left = true := by decide +kernel
theorem y90LLLR_head : rootCheck sector90.right 16384 16384 y90.left.left.left.right = true := by decide +kernel
theorem x122LL_head : rootCheck sector122.left 0 65536 x122.left.left = true := by decide +kernel
theorem tiles106ABBA_ok : tiles106ABBA.ok sector106 65536 32768 16384 x106.left.right.left.left y106.left.left.right.left = true := by decide +kernel
theorem x106LRL_head : rootCheck sector106.left 65536 32768 x106.left.right.left = true := by decide +kernel
theorem x106LLL_head : rootCheck sector106.left 0 32768 x106.left.left.left = true := by decide +kernel
theorem y58LLL_head : rootCheck sector58.right 0 32768 y58.left.left.left = true := by decide +kernel
theorem tiles138AAAAA_ok : tiles138AAAAA.ok sector138 0 0 8192 x138.left.left.left.left.left y138.left.left.left.left.left = true := by decide +kernel
theorem x90LLLR_head : rootCheck sector90.left 16384 16384 x90.left.left.left.right = true := by decide +kernel
theorem x74_head : rootCheck sector74.left 0 262144 x74 = true := by decide +kernel
theorem x74L_head : rootCheck sector74.left 0 131072 x74.left = true := by decide +kernel
theorem x58LR_head : rootCheck sector58.left 65536 65536 x58.left.right = true := by decide +kernel
theorem x42_head : rootCheck sector42.left 0 262144 x42 = true := by decide +kernel
theorem tiles122ABBAC_ok : tiles122ABBAC.ok sector122 73728 32768 8192 x122.left.right.left.left.right y122.left.left.right.left.left = true := by decide +kernel
theorem tiles90ABDB_ok : tiles90ABDB.ok sector90 98304 49152 16384 x90.left.right.right.left y90.left.left.right.right = true := by decide +kernel
theorem tiles90ABADC_ok : tiles90ABADC.ok sector90 90112 16384 8192 x90.left.right.left.right.right y90.left.left.left.right.left = true := by decide +kernel
theorem tiles74ABCC_ok : tiles74ABCC.ok sector74 114688 0 16384 x74.left.right.right.right y74.left.left.left.left = true := by decide +kernel
theorem tiles58ABB_ok : tiles58ABB.ok sector58 65536 32768 32768 x58.left.right.left y58.left.left.right = true := by decide +kernel
theorem tiles154ABBC_ok : tiles154ABBC.ok sector154 81920 32768 16384 x154.left.right.left.right y154.left.left.right.left = true := by decide +kernel
theorem tiles138AACC_ok : tiles138AACC.ok sector138 49152 49152 16384 x138.left.left.right.right y138.left.left.right.right = true := by decide +kernel
theorem tiles122ABC_ok : tiles122ABC.ok sector122 98304 0 32768 x122.left.right.right y122.left.left.left = true := by decide +kernel
theorem tiles122AAABA_ok : tiles122AAABA.ok sector122 16384 0 8192 x122.left.left.left.right.left y122.left.left.left.left.left = true := by decide +kernel
theorem tiles106AABDB_ok : tiles106AABDB.ok sector106 49152 24576 8192 x106.left.left.right.right.left y106.left.left.left.right.right = true := by decide +kernel
theorem y106R_ok : y106.right.ok sub120Knots samples sector106.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
