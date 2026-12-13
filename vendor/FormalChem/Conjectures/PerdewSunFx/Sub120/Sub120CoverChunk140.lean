import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y138LLLLRLL_ok : y138.left.left.left.left.right.left.left.ok sub120Knots samples sector138.right 8192 2048 = true := by decide +kernel
theorem y122LLRLR_ok : y122.left.left.right.left.right.ok sub120Knots samples sector122.right 40960 8192 = true := by decide +kernel
theorem x122LLLRLLR_ok : x122.left.left.left.right.left.left.right.ok sub120Knots samples sector122.left 18432 2048 = true := by decide +kernel
theorem y138LLRRL_ok : y138.left.left.right.right.left.ok sub120Knots samples sector138.right 49152 8192 = true := by decide +kernel
theorem x154LLRLL_ok : x154.left.left.right.left.left.ok sub120Knots samples sector154.left 32768 8192 = true := by decide +kernel
theorem x138LRLLR_ok : x138.left.right.left.left.right.ok sub120Knots samples sector138.left 73728 8192 = true := by decide +kernel
theorem y122LLRR_ok : y122.left.left.right.right.ok sub120Knots samples sector122.right 49152 16384 = true := by decide +kernel
theorem x106LLRLR_ok : x106.left.left.right.left.right.ok sub120Knots samples sector106.left 40960 8192 = true := by decide +kernel
theorem x106LRLRR_ok : x106.left.right.left.right.right.ok sub120Knots samples sector106.left 90112 8192 = true := by decide +kernel
theorem x106LRLLR_ok : x106.left.right.left.left.right.ok sub120Knots samples sector106.left 73728 8192 = true := by decide +kernel
theorem x90LLRLL_ok : x90.left.left.right.left.left.ok sub120Knots samples sector90.left 32768 8192 = true := by decide +kernel
theorem x122LRLRR_ok : x122.left.right.left.right.right.ok sub120Knots samples sector122.left 90112 8192 = true := by decide +kernel
theorem x90LLLRRL_ok : x90.left.left.left.right.right.left.ok sub120Knots samples sector90.left 24576 4096 = true := by decide +kernel
theorem x90R_ok : x90.right.ok sub120Knots samples sector90.left 131072 131072 = true := by decide +kernel
theorem sector154_ok : sector154.ok ends = true := by decide +kernel
theorem x90LRLLR_ok : x90.left.right.left.left.right.ok sub120Knots samples sector90.left 73728 8192 = true := by decide +kernel
theorem x58LRRL_ok : x58.left.right.right.left.ok sub120Knots samples sector58.left 98304 16384 = true := by decide +kernel
theorem y90LLLLL_ok : y90.left.left.left.left.left.ok sub120Knots samples sector90.right 0 8192 = true := by decide +kernel
theorem y74LLR_ok : y74.left.left.right.ok sub120Knots samples sector74.right 32768 32768 = true := by decide +kernel
theorem y106LR_ok : y106.left.right.ok sub120Knots samples sector106.right 65536 65536 = true := by decide +kernel
theorem x106LLLRLL_ok : x106.left.left.left.right.left.left.ok sub120Knots samples sector106.left 16384 4096 = true := by decide +kernel
theorem tiles138ABBB_ok : tiles138ABBB.ok sector138 65536 49152 16384 x138.left.right.left.left y138.left.left.right.right = true := by decide +kernel
theorem tiles90ABDAC_ok : tiles90ABDAC.ok sector90 106496 32768 8192 x90.left.right.right.left.right y90.left.left.right.left.left = true := by decide +kernel
theorem tiles10_ok : tiles10.ok sector10 0 0 262144 x10 y10 = true := by decide +kernel
theorem tiles154AAAACA_ok : tiles154AAAACA.ok sector154 8192 8192 4096 x154.left.left.left.left.right.left y154.left.left.left.left.right.left = true := by decide +kernel
theorem tiles138ABBD_ok : tiles138ABBD.ok sector138 81920 49152 16384 x138.left.right.left.right y138.left.left.right.right = true := by decide +kernel
theorem tiles122AAAA_ok : tiles122AAAA.ok sector122 0 0 16384 x122.left.left.left.left y122.left.left.left.left = true := by decide +kernel
theorem y154L_head : rootCheck sector154.right 0 131072 y154.left = true := by decide +kernel
theorem y154LLLR_head : rootCheck sector154.right 16384 16384 y154.left.left.left.right = true := by decide +kernel
theorem y138LL_head : rootCheck sector138.right 0 65536 y138.left.left = true := by decide +kernel
theorem y138LLLLRLR_head : rootCheck sector138.right 10240 2048 y138.left.left.left.left.right.left.right = true := by decide +kernel
theorem x154L_head : rootCheck sector154.left 0 131072 x154.left = true := by decide +kernel
theorem x154LLL_head : rootCheck sector154.left 0 32768 x154.left.left.left = true := by decide +kernel
theorem tiles154AC_ok : tiles154AC.ok sector154 65536 65536 65536 x154.left.right y154.left.right = true := by decide +kernel
theorem y106LLLLR_head : rootCheck sector106.right 8192 8192 y106.left.left.left.left.right = true := by decide +kernel
theorem x138LLRR_head : rootCheck sector138.left 49152 16384 x138.left.left.right.right = true := by decide +kernel
theorem y90LR_ok : y90.left.right.ok sub120Knots samples sector90.right 65536 65536 = true := by decide +kernel
theorem y90L_head : rootCheck sector90.right 0 131072 y90.left = true := by decide +kernel
theorem x122LRL_head : rootCheck sector122.left 65536 32768 x122.left.right.left = true := by decide +kernel
theorem x122LLLRL_head : rootCheck sector122.left 16384 8192 x122.left.left.left.right.left = true := by decide +kernel
theorem x106L_head : rootCheck sector106.left 0 131072 x106.left = true := by decide +kernel
theorem x106LLR_head : rootCheck sector106.left 32768 32768 x106.left.left.right = true := by decide +kernel
theorem y58_head : rootCheck sector58.right 0 262144 y58 = true := by decide +kernel
theorem tiles90B_ok : tiles90B.ok sector90 131072 0 131072 x90.right y90.left = true := by decide +kernel
theorem x90LLR_head : rootCheck sector90.left 32768 32768 x90.left.left.right = true := by decide +kernel
theorem tiles154ABBBB_ok : tiles154ABBBB.ok sector154 65536 57344 8192 x154.left.right.left.left.left y154.left.left.right.right.right = true := by decide +kernel
theorem x74LR_head : rootCheck sector74.left 65536 65536 x74.left.right = true := by decide +kernel
theorem x58LRL_head : rootCheck sector58.left 65536 32768 x58.left.right.left = true := by decide +kernel
theorem tiles154B_ok : tiles154B.ok sector154 131072 0 131072 x154.right y154.left = true := by decide +kernel
theorem x26LR_head : rootCheck sector26.left 65536 65536 x26.left.right = true := by decide +kernel
theorem tiles90AC_ok : tiles90AC.ok sector90 65536 65536 65536 x90.left.right y90.left.right = true := by decide +kernel
theorem tiles90ABDAB_ok : tiles90ABDAB.ok sector90 98304 40960 8192 x90.left.right.right.left.left y90.left.left.right.left.right = true := by decide +kernel
theorem tiles74AC_ok : tiles74AC.ok sector74 65536 65536 65536 x74.left.right y74.left.right = true := by decide +kernel
theorem tiles58AC_ok : tiles58AC.ok sector58 65536 65536 65536 x58.left.right y58.left.right = true := by decide +kernel
theorem tiles154ABC_ok : tiles154ABC.ok sector154 98304 0 32768 x154.left.right.right y154.left.left.left = true := by decide +kernel
theorem tiles138ABBC_ok : tiles138ABBC.ok sector138 81920 32768 16384 x138.left.right.left.right y138.left.left.right.left = true := by decide +kernel
theorem tiles138AAAACBB_ok : tiles138AAAACBB.ok sector138 12288 10240 2048 x138.left.left.left.left.right.right.left y138.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles122AAABC_ok : tiles122AAABC.ok sector122 24576 0 8192 x122.left.left.left.right.right y122.left.left.left.left.left = true := by decide +kernel
theorem tiles106ABBB_ok : tiles106ABBB.ok sector106 65536 49152 16384 x106.left.right.left.left y106.left.left.right.right = true := by decide +kernel
theorem y58R_ok : y58.right.ok sub120Knots samples sector58.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
