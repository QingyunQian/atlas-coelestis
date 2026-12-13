import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x154LLLLLL_ok : x154.left.left.left.left.left.left.ok sub120Knots samples sector154.left 0 4096 = true := by decide +kernel
theorem y106LLLLRLL_ok : y106.left.left.left.left.right.left.left.ok sub120Knots samples sector106.right 8192 2048 = true := by decide +kernel
theorem y154LLRRR_ok : y154.left.left.right.right.right.ok sub120Knots samples sector154.right 57344 8192 = true := by decide +kernel
theorem y138LLLRL_ok : y138.left.left.left.right.left.ok sub120Knots samples sector138.right 16384 8192 = true := by decide +kernel
theorem x138LRLR_ok : x138.left.right.left.right.ok sub120Knots samples sector138.left 81920 16384 = true := by decide +kernel
theorem x138LLRLR_ok : x138.left.left.right.left.right.ok sub120Knots samples sector138.left 40960 8192 = true := by decide +kernel
theorem x122LRLLL_ok : x122.left.right.left.left.left.ok sub120Knots samples sector122.left 65536 8192 = true := by decide +kernel
theorem x122LLLRR_ok : x122.left.left.left.right.right.ok sub120Knots samples sector122.left 24576 8192 = true := by decide +kernel
theorem y138LR_ok : y138.left.right.ok sub120Knots samples sector138.right 65536 65536 = true := by decide +kernel
theorem x154LRLLR_ok : x154.left.right.left.left.right.ok sub120Knots samples sector154.left 73728 8192 = true := by decide +kernel
theorem y154LLLRLR_ok : y154.left.left.left.right.left.right.ok sub120Knots samples sector154.right 20480 4096 = true := by decide +kernel
theorem x90LRRLL_ok : x90.left.right.right.left.left.ok sub120Knots samples sector90.left 98304 8192 = true := by decide +kernel
theorem y58LLLR_ok : y58.left.left.left.right.ok sub120Knots samples sector58.right 16384 16384 = true := by decide +kernel
theorem x74LLRR_ok : x74.left.left.right.right.ok sub120Knots samples sector74.left 49152 16384 = true := by decide +kernel
theorem sector74_ok : sector74.ok ends = true := by decide +kernel
theorem x90LRRR_ok : x90.left.right.right.right.ok sub120Knots samples sector90.left 114688 16384 = true := by decide +kernel
theorem y26_ok : y26.ok sub120Knots samples sector26.right 0 262144 = true := by decide +kernel
theorem x154R_ok : x154.right.ok sub120Knots samples sector154.left 131072 131072 = true := by decide +kernel
theorem x42LL_ok : x42.left.left.ok sub120Knots samples sector42.left 0 65536 = true := by decide +kernel
theorem tiles106AAABB_ok : tiles106AAABB.ok sector106 16384 8192 8192 x106.left.left.left.right.left y106.left.left.left.left.right = true := by decide +kernel
theorem tiles90AABA_ok : tiles90AABA.ok sector90 32768 0 16384 x90.left.left.right.left y90.left.left.left.left = true := by decide +kernel
theorem tiles154AAACB_ok : tiles154AAACB.ok sector154 24576 16384 8192 x154.left.left.left.right.right y154.left.left.left.right.left = true := by decide +kernel
theorem tiles138AABBD_ok : tiles138AABBD.ok sector138 40960 24576 8192 x138.left.left.right.left.right y138.left.left.left.right.right = true := by decide +kernel
theorem tiles138AACBA_ok : tiles138AACBA.ok sector138 49152 32768 8192 x138.left.left.right.right.left y138.left.left.right.left.left = true := by decide +kernel
theorem tiles138AAAACBA_ok : tiles138AAAACBA.ok sector138 12288 8192 2048 x138.left.left.left.left.right.right.left y138.left.left.left.left.right.left.left = true := by decide +kernel
theorem x26LL_ok : x26.left.left.ok sub120Knots samples sector26.left 0 65536 = true := by decide +kernel
theorem tiles106AABDD_ok : tiles106AABDD.ok sector106 57344 24576 8192 x106.left.left.right.right.right y106.left.left.left.right.right = true := by decide +kernel
theorem y154LLRL_head : rootCheck sector154.right 32768 16384 y154.left.left.right.left = true := by decide +kernel
theorem y154LLLLRL_head : rootCheck sector154.right 8192 4096 y154.left.left.left.left.right.left = true := by decide +kernel
theorem y138LLL_head : rootCheck sector138.right 0 32768 y138.left.left.left = true := by decide +kernel
theorem y122LL_head : rootCheck sector122.right 0 65536 y122.left.left = true := by decide +kernel
theorem y122LLLLR_head : rootCheck sector122.right 8192 8192 y122.left.left.left.left.right = true := by decide +kernel
theorem x154LLRR_head : rootCheck sector154.left 49152 16384 x154.left.left.right.right = true := by decide +kernel
theorem x154LLLLRRL_head : rootCheck sector154.left 12288 2048 x154.left.left.left.left.right.right.left = true := by decide +kernel
theorem y106LLRL_head : rootCheck sector106.right 32768 16384 y106.left.left.right.left = true := by decide +kernel
theorem x138LRL_head : rootCheck sector138.left 65536 32768 x138.left.right.left = true := by decide +kernel
theorem x138LLLL_head : rootCheck sector138.left 0 16384 x138.left.left.left.left = true := by decide +kernel
theorem y90LLLL_head : rootCheck sector90.right 0 16384 y90.left.left.left.left = true := by decide +kernel
theorem x122LLR_head : rootCheck sector122.left 32768 32768 x122.left.left.right = true := by decide +kernel
theorem tiles42AA_ok : tiles42AA.ok sector42 0 0 65536 x42.left.left y42.left.left = true := by decide +kernel
theorem tiles74AABC_ok : tiles74AABC.ok sector74 49152 0 16384 x74.left.left.right.right y74.left.left.left.left = true := by decide +kernel
theorem x106LLLR_head : rootCheck sector106.left 16384 16384 x106.left.left.left.right = true := by decide +kernel
theorem tiles154AACC_ok : tiles154AACC.ok sector154 49152 49152 16384 x154.left.left.right.right y154.left.left.right.right = true := by decide +kernel
theorem x90_head : rootCheck sector90.left 0 262144 x90 = true := by decide +kernel
theorem x90LRRLR_head : rootCheck sector90.left 106496 8192 x90.left.right.right.left.right = true := by decide +kernel
theorem x90LLLRR_head : rootCheck sector90.left 24576 8192 x90.left.left.left.right.right = true := by decide +kernel
theorem x74LL_head : rootCheck sector74.left 0 65536 x74.left.left = true := by decide +kernel
theorem tiles106ABDD_ok : tiles106ABDD.ok sector106 114688 49152 16384 x106.left.right.right.right y106.left.left.right.right = true := by decide +kernel
theorem x42LR_head : rootCheck sector42.left 65536 65536 x42.left.right = true := by decide +kernel
theorem tiles154AACAA_ok : tiles154AACAA.ok sector154 32768 32768 8192 x154.left.left.right.left.left y154.left.left.right.left.left = true := by decide +kernel
theorem tiles138C_ok : tiles138C.ok sector138 131072 131072 131072 x138.right y138.right = true := by decide +kernel
theorem tiles90ABADA_ok : tiles90ABADA.ok sector90 81920 16384 8192 x90.left.right.left.right.left y90.left.left.left.right.left = true := by decide +kernel
theorem tiles74ABCA_ok : tiles74ABCA.ok sector74 98304 0 16384 x74.left.right.right.left y74.left.left.left.left = true := by decide +kernel
theorem tiles42C_ok : tiles42C.ok sector42 131072 131072 131072 x42.right y42.right = true := by decide +kernel
theorem tiles154ABBBC_ok : tiles154ABBBC.ok sector154 73728 49152 8192 x154.left.right.left.left.right y154.left.left.right.right.left = true := by decide +kernel
theorem tiles138AACBB_ok : tiles138AACBB.ok sector138 49152 40960 8192 x138.left.left.right.right.left y138.left.left.right.left.right = true := by decide +kernel
theorem tiles122ABBB_ok : tiles122ABBB.ok sector122 65536 49152 16384 x122.left.right.left.left y122.left.left.right.right = true := by decide +kernel
theorem tiles106C_ok : tiles106C.ok sector106 131072 131072 131072 x106.right y106.right = true := by decide +kernel
theorem tiles106AABC_ok : tiles106AABC.ok sector106 49152 0 16384 x106.left.left.right.right y106.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
