import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x154LLLRR_ok : x154.left.left.left.right.right.ok sub120Knots samples sector154.left 24576 8192 = true := by decide +kernel
theorem y138LLLLRLRL_ok : y138.left.left.left.left.right.left.right.left.ok sub120Knots samples sector138.right 10240 1024 = true := by decide +kernel
theorem y154LLLRLL_ok : y154.left.left.left.right.left.left.ok sub120Knots samples sector154.right 16384 4096 = true := by decide +kernel
theorem y90LLLLRL_ok : y90.left.left.left.left.right.left.ok sub120Knots samples sector90.right 8192 4096 = true := by decide +kernel
theorem y74LLLR_ok : y74.left.left.left.right.ok sub120Knots samples sector74.right 16384 16384 = true := by decide +kernel
theorem x138LRLLL_ok : x138.left.right.left.left.left.ok sub120Knots samples sector138.left 65536 8192 = true := by decide +kernel
theorem x122LRR_ok : x122.left.right.right.ok sub120Knots samples sector122.left 98304 32768 = true := by decide +kernel
theorem x122LLRLR_ok : x122.left.left.right.left.right.ok sub120Knots samples sector122.left 40960 8192 = true := by decide +kernel
theorem y154LLLLRLRR_ok : y154.left.left.left.left.right.left.right.right.ok sub120Knots samples sector154.right 11264 1024 = true := by decide +kernel
theorem y106LLRLR_ok : y106.left.left.right.left.right.ok sub120Knots samples sector106.right 40960 8192 = true := by decide +kernel
theorem x90LLRLR_ok : x90.left.left.right.left.right.ok sub120Knots samples sector90.left 40960 8192 = true := by decide +kernel
theorem x74R_ok : x74.right.ok sub120Knots samples sector74.left 131072 131072 = true := by decide +kernel
theorem x122R_ok : x122.right.ok sub120Knots samples sector122.left 131072 131072 = true := by decide +kernel
theorem y154LLLLRR_ok : y154.left.left.left.left.right.right.ok sub120Knots samples sector154.right 12288 4096 = true := by decide +kernel
theorem sector138_ok : sector138.ok ends = true := by decide +kernel
theorem x58LLRR_ok : x58.left.left.right.right.ok sub120Knots samples sector58.left 49152 16384 = true := by decide +kernel
theorem x58LRRR_ok : x58.left.right.right.right.ok sub120Knots samples sector58.left 114688 16384 = true := by decide +kernel
theorem y106LLLLL_ok : y106.left.left.left.left.left.ok sub120Knots samples sector106.right 0 8192 = true := by decide +kernel
theorem x74LLL_ok : x74.left.left.left.ok sub120Knots samples sector74.left 0 32768 = true := by decide +kernel
theorem x154LLLLLR_ok : x154.left.left.left.left.left.right.ok sub120Knots samples sector154.left 4096 4096 = true := by decide +kernel
theorem y10_ok : y10.ok sub120Knots samples sector10.right 0 262144 = true := by decide +kernel
theorem x90LLLL_ok : x90.left.left.left.left.ok sub120Knots samples sector90.left 0 16384 = true := by decide +kernel
theorem tiles138AACBD_ok : tiles138AACBD.ok sector138 57344 40960 8192 x138.left.left.right.right.right y138.left.left.right.left.right = true := by decide +kernel
theorem tiles74ABA_ok : tiles74ABA.ok sector74 65536 0 32768 x74.left.right.left y74.left.left.left = true := by decide +kernel
theorem tiles122AAABD_ok : tiles122AAABD.ok sector122 24576 8192 8192 x122.left.left.left.right.right y122.left.left.left.left.right = true := by decide +kernel
theorem tiles90ABADD_ok : tiles90ABADD.ok sector90 90112 24576 8192 x90.left.right.left.right.right y90.left.left.left.right.right = true := by decide +kernel
theorem tiles138ABBA_ok : tiles138ABBA.ok sector138 65536 32768 16384 x138.left.right.left.left y138.left.left.right.left = true := by decide +kernel
theorem y154LL_head : rootCheck sector154.right 0 65536 y154.left.left = true := by decide +kernel
theorem y154LLLRL_head : rootCheck sector154.right 16384 8192 y154.left.left.left.right.left = true := by decide +kernel
theorem y138LLR_head : rootCheck sector138.right 32768 32768 y138.left.left.right = true := by decide +kernel
theorem tiles74ABCD_ok : tiles74ABCD.ok sector74 114688 16384 16384 x74.left.right.right.right y74.left.left.left.right = true := by decide +kernel
theorem x154LR_head : rootCheck sector154.left 65536 65536 x154.left.right = true := by decide +kernel
theorem x154LLLR_head : rootCheck sector154.left 16384 16384 x154.left.left.left.right = true := by decide +kernel
theorem tiles122AAABBC_ok : tiles122AAABBC.ok sector122 20480 8192 4096 x122.left.left.left.right.left.right y122.left.left.left.left.right.left = true := by decide +kernel
theorem y106LLLLRL_head : rootCheck sector106.right 8192 4096 y106.left.left.left.left.right.left = true := by decide +kernel
theorem x138LLRL_head : rootCheck sector138.left 32768 16384 x138.left.left.right.left = true := by decide +kernel
theorem tiles154AAAACC_ok : tiles154AAAACC.ok sector154 12288 12288 4096 x154.left.left.left.left.right.right y154.left.left.left.left.right.right = true := by decide +kernel
theorem y90LL_head : rootCheck sector90.right 0 65536 y90.left.left = true := by decide +kernel
theorem x122LRLR_head : rootCheck sector122.left 81920 16384 x122.left.right.left.right = true := by decide +kernel
theorem x122LLLRLL_head : rootCheck sector122.left 16384 4096 x122.left.left.left.right.left.left = true := by decide +kernel
theorem x106LR_head : rootCheck sector106.left 65536 65536 x106.left.right = true := by decide +kernel
theorem x106LLRR_head : rootCheck sector106.left 49152 16384 x106.left.left.right.right = true := by decide +kernel
theorem y58L_head : rootCheck sector58.right 0 131072 y58.left = true := by decide +kernel
theorem tiles90ABDC_ok : tiles90ABDC.ok sector90 114688 32768 16384 x90.left.right.right.right y90.left.left.right.left = true := by decide +kernel
theorem x90LLRL_head : rootCheck sector90.left 32768 16384 x90.left.left.right.left = true := by decide +kernel
theorem tiles138AC_ok : tiles138AC.ok sector138 65536 65536 65536 x138.left.right y138.left.right = true := by decide +kernel
theorem x74LRR_head : rootCheck sector74.left 98304 32768 x74.left.right.right = true := by decide +kernel
theorem x58LL_head : rootCheck sector58.left 0 65536 x58.left.left = true := by decide +kernel
theorem tiles106AAABA_ok : tiles106AAABA.ok sector106 16384 0 8192 x106.left.left.left.right.left y106.left.left.left.left.left = true := by decide +kernel
theorem tiles122AC_ok : tiles122AC.ok sector122 65536 65536 65536 x122.left.right y122.left.right = true := by decide +kernel
theorem tiles90ABDD_ok : tiles90ABDD.ok sector90 114688 49152 16384 x90.left.right.right.right y90.left.left.right.right = true := by decide +kernel
theorem tiles90ABB_ok : tiles90ABB.ok sector90 65536 32768 32768 x90.left.right.left y90.left.left.right = true := by decide +kernel
theorem tiles74ABD_ok : tiles74ABD.ok sector74 98304 32768 32768 x74.left.right.right y74.left.left.right = true := by decide +kernel
theorem tiles58ABD_ok : tiles58ABD.ok sector58 98304 32768 32768 x58.left.right.right y58.left.left.right = true := by decide +kernel
theorem tiles154ABBD_ok : tiles154ABBD.ok sector154 81920 49152 16384 x154.left.right.left.right y154.left.left.right.right = true := by decide +kernel
theorem tiles138ABA_ok : tiles138ABA.ok sector138 65536 0 32768 x138.left.right.left y138.left.left.left = true := by decide +kernel
theorem tiles122C_ok : tiles122C.ok sector122 131072 131072 131072 x122.right y122.right = true := by decide +kernel
theorem tiles122AAABBB_ok : tiles122AAABBB.ok sector122 16384 12288 4096 x122.left.left.left.right.left.left y122.left.left.left.left.right.right = true := by decide +kernel
theorem tiles106AAC_ok : tiles106AAC.ok sector106 32768 32768 32768 x106.left.left.right y106.left.left.right = true := by decide +kernel
theorem y58LR_ok : y58.left.right.ok sub120Knots samples sector58.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
