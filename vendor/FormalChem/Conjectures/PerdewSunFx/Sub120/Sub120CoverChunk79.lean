import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y138LLRLR_ok : y138.left.left.right.left.right.ok sub120Knots samples sector138.right 40960 8192 = true := by decide +kernel
theorem y154LLLLRLRL_ok : y154.left.left.left.left.right.left.right.left.ok sub120Knots samples sector154.right 10240 1024 = true := by decide +kernel
theorem y154LR_ok : y154.left.right.ok sub120Knots samples sector154.right 65536 65536 = true := by decide +kernel
theorem y154LLLRR_ok : y154.left.left.left.right.right.ok sub120Knots samples sector154.right 24576 8192 = true := by decide +kernel
theorem x154LLRRL_ok : x154.left.left.right.right.left.ok sub120Knots samples sector154.left 49152 8192 = true := by decide +kernel
theorem y106LLLRR_ok : y106.left.left.left.right.right.ok sub120Knots samples sector106.right 24576 8192 = true := by decide +kernel
theorem x74LLRL_ok : x74.left.left.right.left.ok sub120Knots samples sector74.left 32768 16384 = true := by decide +kernel
theorem y106LLLLRLR_ok : y106.left.left.left.left.right.left.right.ok sub120Knots samples sector106.right 10240 2048 = true := by decide +kernel
theorem y42_ok : y42.ok sub120Knots samples sector42.right 0 262144 = true := by decide +kernel
theorem x154LLRLRR_ok : x154.left.left.right.left.right.right.ok sub120Knots samples sector154.left 45056 4096 = true := by decide +kernel
theorem y138LLRRR_ok : y138.left.left.right.right.right.ok sub120Knots samples sector138.right 57344 8192 = true := by decide +kernel
theorem x90LRLRR_ok : x90.left.right.left.right.right.ok sub120Knots samples sector90.left 90112 8192 = true := by decide +kernel
theorem y122LLLLL_ok : y122.left.left.left.left.left.ok sub120Knots samples sector122.right 0 8192 = true := by decide +kernel
theorem x42R_ok : x42.right.ok sub120Knots samples sector42.left 131072 131072 = true := by decide +kernel
theorem sector58_ok : sector58.ok ends = true := by decide +kernel
theorem y106LLLLRR_ok : y106.left.left.left.left.right.right.ok sub120Knots samples sector106.right 12288 4096 = true := by decide +kernel
theorem x58LRLL_ok : x58.left.right.left.left.ok sub120Knots samples sector58.left 65536 16384 = true := by decide +kernel
theorem x26R_ok : x26.right.ok sub120Knots samples sector26.left 131072 131072 = true := by decide +kernel
theorem x106LLLL_ok : x106.left.left.left.left.ok sub120Knots samples sector106.left 0 16384 = true := by decide +kernel
theorem tiles154AAACA_ok : tiles154AAACA.ok sector154 16384 16384 8192 x154.left.left.left.right.left y154.left.left.left.right.left = true := by decide +kernel
theorem x90LLLRL_ok : x90.left.left.left.right.left.ok sub120Knots samples sector90.left 16384 8192 = true := by decide +kernel
theorem x58LLL_ok : x58.left.left.left.ok sub120Knots samples sector58.left 0 32768 = true := by decide +kernel
theorem tiles106ABA_ok : tiles106ABA.ok sector106 65536 0 32768 x106.left.right.left y106.left.left.left = true := by decide +kernel
theorem tiles106AABB_ok : tiles106AABB.ok sector106 32768 16384 16384 x106.left.left.right.left y106.left.left.left.right = true := by decide +kernel
theorem tiles154AAAB_ok : tiles154AAAB.ok sector154 16384 0 16384 x154.left.left.left.right y154.left.left.left.left = true := by decide +kernel
theorem tiles90ABDAA_ok : tiles90ABDAA.ok sector90 98304 32768 8192 x90.left.right.right.left.left y90.left.left.right.left.left = true := by decide +kernel
theorem tiles42ABA_ok : tiles42ABA.ok sector42 65536 0 32768 x42.left.right.left y42.left.left.left = true := by decide +kernel
theorem tiles154AAACC_ok : tiles154AAACC.ok sector154 24576 24576 8192 x154.left.left.left.right.right y154.left.left.left.right.right = true := by decide +kernel
theorem y138_head : rootCheck sector138.right 0 262144 y138 = true := by decide +kernel
theorem y138LLLLR_head : rootCheck sector138.right 8192 8192 y138.left.left.left.left.right = true := by decide +kernel
theorem y122LLL_head : rootCheck sector122.right 0 32768 y122.left.left.left = true := by decide +kernel
theorem x154LRLL_head : rootCheck sector154.left 65536 16384 x154.left.right.left.left = true := by decide +kernel
theorem x154LLLL_head : rootCheck sector154.left 0 16384 x154.left.left.left.left = true := by decide +kernel
theorem y106_head : rootCheck sector106.right 0 262144 y106 = true := by decide +kernel
theorem y106L_head : rootCheck sector106.right 0 131072 y106.left = true := by decide +kernel
theorem x138_head : rootCheck sector138.left 0 262144 x138 = true := by decide +kernel
theorem x138LLL_head : rootCheck sector138.left 0 32768 x138.left.left.left = true := by decide +kernel
theorem y90_head : rootCheck sector90.right 0 262144 y90 = true := by decide +kernel
theorem x122LR_head : rootCheck sector122.left 65536 65536 x122.left.right = true := by decide +kernel
theorem x122LLLR_head : rootCheck sector122.left 16384 16384 x122.left.left.left.right = true := by decide +kernel
theorem x106_head : rootCheck sector106.left 0 262144 x106 = true := by decide +kernel
theorem x106LRLR_head : rootCheck sector106.left 81920 16384 x106.left.right.left.right = true := by decide +kernel
theorem x106LLLRL_head : rootCheck sector106.left 16384 8192 x106.left.left.left.right.left = true := by decide +kernel
theorem x90LR_head : rootCheck sector90.left 65536 65536 x90.left.right = true := by decide +kernel
theorem x90LRLR_head : rootCheck sector90.left 81920 16384 x90.left.right.left.right = true := by decide +kernel
theorem tiles154ABBBA_ok : tiles154ABBBA.ok sector154 65536 49152 8192 x154.left.right.left.left.left y154.left.left.right.right.left = true := by decide +kernel
theorem tiles74AAA_ok : tiles74AAA.ok sector74 0 0 32768 x74.left.left.left y74.left.left.left = true := by decide +kernel
theorem tiles154AAAAB_ok : tiles154AAAAB.ok sector154 8192 0 8192 x154.left.left.left.left.right y154.left.left.left.left.left = true := by decide +kernel
theorem x42L_head : rootCheck sector42.left 0 131072 x42.left = true := by decide +kernel
theorem tiles90ABC_ok : tiles90ABC.ok sector90 98304 0 32768 x90.left.right.right y90.left.left.left = true := by decide +kernel
theorem tiles90C_ok : tiles90C.ok sector90 131072 131072 131072 x90.right y90.right = true := by decide +kernel
theorem tiles90ABDAD_ok : tiles90ABDAD.ok sector90 106496 40960 8192 x90.left.right.right.left.right y90.left.left.right.left.right = true := by decide +kernel
theorem tiles90AABB_ok : tiles90AABB.ok sector90 32768 16384 16384 x90.left.left.right.left y90.left.left.left.right = true := by decide +kernel
theorem tiles74AABB_ok : tiles74AABB.ok sector74 32768 16384 16384 x74.left.left.right.left y74.left.left.left.right = true := by decide +kernel
theorem tiles26C_ok : tiles26C.ok sector26 131072 131072 131072 x26.right y26.right = true := by decide +kernel
theorem tiles138ABD_ok : tiles138ABD.ok sector138 98304 32768 32768 x138.left.right.right y138.left.left.right = true := by decide +kernel
theorem tiles138AABA_ok : tiles138AABA.ok sector138 32768 0 16384 x138.left.left.right.left y138.left.left.left.left = true := by decide +kernel
theorem tiles122AABBB_ok : tiles122AABBB.ok sector122 32768 24576 8192 x122.left.left.right.left.left y122.left.left.left.right.right = true := by decide +kernel
theorem tiles106ABBD_ok : tiles106ABBD.ok sector106 81920 49152 16384 x106.left.right.left.right y106.left.left.right.right = true := by decide +kernel
theorem y74R_ok : y74.right.ok sub120Knots samples sector74.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
