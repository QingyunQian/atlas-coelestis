import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y154LLLLLL_ok : y154.left.left.left.left.left.left.ok sub120Knots samples sector154.right 0 4096 = true := by decide +kernel
theorem x122LRLLR_ok : x122.left.right.left.left.right.ok sub120Knots samples sector122.left 73728 8192 = true := by decide +kernel
theorem y138LLRLL_ok : y138.left.left.right.left.left.ok sub120Knots samples sector138.right 32768 8192 = true := by decide +kernel
theorem y122LLRLL_ok : y122.left.left.right.left.left.ok sub120Knots samples sector122.right 32768 8192 = true := by decide +kernel
theorem y122LLLRR_ok : y122.left.left.left.right.right.ok sub120Knots samples sector122.right 24576 8192 = true := by decide +kernel
theorem x138LLRRL_ok : x138.left.left.right.right.left.ok sub120Knots samples sector138.left 49152 8192 = true := by decide +kernel
theorem x122LLRRL_ok : x122.left.left.right.right.left.ok sub120Knots samples sector122.left 49152 8192 = true := by decide +kernel
theorem x154LLLLRRLL_ok : x154.left.left.left.left.right.right.left.left.ok sub120Knots samples sector154.left 12288 1024 = true := by decide +kernel
theorem x90LLRR_ok : x90.left.left.right.right.ok sub120Knots samples sector90.left 49152 16384 = true := by decide +kernel
theorem x106LLRRL_ok : x106.left.left.right.right.left.ok sub120Knots samples sector106.left 49152 8192 = true := by decide +kernel
theorem y90LLLRL_ok : y90.left.left.left.right.left.ok sub120Knots samples sector90.right 16384 8192 = true := by decide +kernel
theorem x106LLLRLRL_ok : x106.left.left.left.right.left.right.left.ok sub120Knots samples sector106.left 20480 2048 = true := by decide +kernel
theorem y122LLLLRR_ok : y122.left.left.left.left.right.right.ok sub120Knots samples sector122.right 12288 4096 = true := by decide +kernel
theorem x106R_ok : x106.right.ok sub120Knots samples sector106.left 131072 131072 = true := by decide +kernel
theorem sector26_ok : sector26.ok ends = true := by decide +kernel
theorem x154LRLR_ok : x154.left.right.left.right.ok sub120Knots samples sector154.left 81920 16384 = true := by decide +kernel
theorem x58LRLR_ok : x58.left.right.left.right.ok sub120Knots samples sector58.left 81920 16384 = true := by decide +kernel
theorem x154LRR_ok : x154.left.right.right.ok sub120Knots samples sector154.left 98304 32768 = true := by decide +kernel
theorem tiles122AAABBA_ok : tiles122AAABBA.ok sector122 16384 8192 4096 x122.left.left.left.right.left.left y122.left.left.left.left.right.left = true := by decide +kernel
theorem x26LRL_ok : x26.left.right.left.ok sub120Knots samples sector26.left 65536 32768 = true := by decide +kernel
theorem tiles106AAABD_ok : tiles106AAABD.ok sector106 24576 8192 8192 x106.left.left.left.right.right y106.left.left.left.left.right = true := by decide +kernel
theorem tiles26A_ok : tiles26A.ok sector26 0 0 131072 x26.left y26.left = true := by decide +kernel
theorem tiles58ABC_ok : tiles58ABC.ok sector58 98304 0 32768 x58.left.right.right y58.left.left.left = true := by decide +kernel
theorem tiles122AABBA_ok : tiles122AABBA.ok sector122 32768 16384 8192 x122.left.left.right.left.left y122.left.left.left.right.left = true := by decide +kernel
theorem tiles106ABBCA_ok : tiles106ABBCA.ok sector106 81920 32768 8192 x106.left.right.left.right.left y106.left.left.right.left.left = true := by decide +kernel
theorem tiles74ABCB_ok : tiles74ABCB.ok sector74 98304 16384 16384 x74.left.right.right.left y74.left.left.left.right = true := by decide +kernel
theorem tiles90AABD_ok : tiles90AABD.ok sector90 49152 16384 16384 x90.left.left.right.right y90.left.left.left.right = true := by decide +kernel
theorem tiles154AAB_ok : tiles154AAB.ok sector154 32768 0 32768 x154.left.left.right y154.left.left.left = true := by decide +kernel
theorem y154LLLLL_head : rootCheck sector154.right 0 8192 y154.left.left.left.left.left = true := by decide +kernel
theorem y138LLLL_head : rootCheck sector138.right 0 16384 y138.left.left.left.left = true := by decide +kernel
theorem y122LLRL_head : rootCheck sector122.right 32768 16384 y122.left.left.right.left = true := by decide +kernel
theorem x154LRL_head : rootCheck sector154.left 65536 32768 x154.left.right.left = true := by decide +kernel
theorem x154LLLRL_head : rootCheck sector154.left 16384 8192 x154.left.left.left.right.left = true := by decide +kernel
theorem tiles122AAC_ok : tiles122AAC.ok sector122 32768 32768 32768 x122.left.left.right y122.left.left.right = true := by decide +kernel
theorem y106LLL_head : rootCheck sector106.right 0 32768 y106.left.left.left = true := by decide +kernel
theorem x138LRLL_head : rootCheck sector138.left 65536 16384 x138.left.right.left.left = true := by decide +kernel
theorem x138LLLLR_head : rootCheck sector138.left 8192 8192 x138.left.left.left.left.right = true := by decide +kernel
theorem y90LLLLR_head : rootCheck sector90.right 8192 8192 y90.left.left.left.left.right = true := by decide +kernel
theorem x122LLRR_head : rootCheck sector122.left 49152 16384 x122.left.left.right.right = true := by decide +kernel
theorem tiles26B_ok : tiles26B.ok sector26 131072 0 131072 x26.right y26.left = true := by decide +kernel
theorem tiles122AAABBD_ok : tiles122AAABBD.ok sector122 20480 12288 4096 x122.left.left.left.right.left.right y122.left.left.left.left.right.right = true := by decide +kernel
theorem x106LLLRR_head : rootCheck sector106.left 24576 8192 x106.left.left.left.right.right = true := by decide +kernel
theorem tiles106B_ok : tiles106B.ok sector106 131072 0 131072 x106.right y106.left = true := by decide +kernel
theorem x90L_head : rootCheck sector90.left 0 131072 x90.left = true := by decide +kernel
theorem x90LRL_head : rootCheck sector90.left 65536 32768 x90.left.right.left = true := by decide +kernel
theorem tiles154ABBBD_ok : tiles154ABBBD.ok sector154 73728 57344 8192 x154.left.right.left.left.right y154.left.left.right.right.right = true := by decide +kernel
theorem x74LLR_head : rootCheck sector74.left 32768 32768 x74.left.left.right = true := by decide +kernel
theorem tiles106ABBCD_ok : tiles106ABBCD.ok sector106 90112 40960 8192 x106.left.right.left.right.right y106.left.left.right.left.right = true := by decide +kernel
theorem x42LRR_head : rootCheck sector42.left 98304 32768 x42.left.right.right = true := by decide +kernel
theorem tiles138AACA_ok : tiles138AACA.ok sector138 32768 32768 16384 x138.left.left.right.left y138.left.left.right.left = true := by decide +kernel
theorem tiles106ABDC_ok : tiles106ABDC.ok sector106 114688 32768 16384 x106.left.right.right.right y106.left.left.right.left = true := by decide +kernel
theorem tiles90ABAC_ok : tiles90ABAC.ok sector90 81920 0 16384 x90.left.right.left.right y90.left.left.left.left = true := by decide +kernel
theorem tiles74ABB_ok : tiles74ABB.ok sector74 65536 32768 32768 x74.left.right.left y74.left.left.right = true := by decide +kernel
theorem tiles42AC_ok : tiles42AC.ok sector42 65536 65536 65536 x42.left.right y42.left.right = true := by decide +kernel
theorem tiles154ABBA_ok : tiles154ABBA.ok sector154 65536 32768 16384 x154.left.right.left.left y154.left.left.right.left = true := by decide +kernel
theorem tiles138AABD_ok : tiles138AABD.ok sector138 49152 16384 16384 x138.left.left.right.right y138.left.left.left.right = true := by decide +kernel
theorem tiles122ABBAB_ok : tiles122ABBAB.ok sector122 65536 40960 8192 x122.left.right.left.left.left y122.left.left.right.left.right = true := by decide +kernel
theorem tiles106AC_ok : tiles106AC.ok sector106 65536 65536 65536 x106.left.right y106.left.right = true := by decide +kernel
theorem tiles106AAAC_ok : tiles106AAAC.ok sector106 16384 16384 16384 x106.left.left.left.right y106.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
