import Conjectures.PerdewSunFx.Sub120.Sub120CoverData10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x138LLRRR_ok : x138.left.left.right.right.right.ok sub120Knots samples sector138.left 57344 8192 = true := by decide +kernel
theorem x154LRLLL_ok : x154.left.right.left.left.left.ok sub120Knots samples sector154.left 65536 8192 = true := by decide +kernel
theorem x106LLLRLRR_ok : x106.left.left.left.right.left.right.right.ok sub120Knots samples sector106.left 22528 2048 = true := by decide +kernel
theorem y138LLLRR_ok : y138.left.left.left.right.right.ok sub120Knots samples sector138.right 24576 8192 = true := by decide +kernel
theorem x154LLLLRRLR_ok : x154.left.left.left.left.right.right.left.right.ok sub120Knots samples sector154.left 13312 1024 = true := by decide +kernel
theorem x138LLRLL_ok : x138.left.left.right.left.left.ok sub120Knots samples sector138.left 32768 8192 = true := by decide +kernel
theorem x122LLRRR_ok : x122.left.left.right.right.right.ok sub120Knots samples sector122.left 57344 8192 = true := by decide +kernel
theorem x122LLLRLR_ok : x122.left.left.left.right.left.right.ok sub120Knots samples sector122.left 20480 4096 = true := by decide +kernel
theorem y58LLLL_ok : y58.left.left.left.left.ok sub120Knots samples sector58.right 0 16384 = true := by decide +kernel
theorem x106LLRLL_ok : x106.left.left.right.left.left.ok sub120Knots samples sector106.left 32768 8192 = true := by decide +kernel
theorem x138LLLLL_ok : x138.left.left.left.left.left.ok sub120Knots samples sector138.left 0 8192 = true := by decide +kernel
theorem x58R_ok : x58.right.ok sub120Knots samples sector58.left 131072 131072 = true := by decide +kernel
theorem x74LRRR_ok : x74.left.right.right.right.ok sub120Knots samples sector74.left 114688 16384 = true := by decide +kernel
theorem x74LRLR_ok : x74.left.right.left.right.ok sub120Knots samples sector74.left 81920 16384 = true := by decide +kernel
theorem x122LLLL_ok : x122.left.left.left.left.ok sub120Knots samples sector122.left 0 16384 = true := by decide +kernel
theorem sector106_ok : sector106.ok ends = true := by decide +kernel
theorem x90LRRLRR_ok : x90.left.right.right.left.right.right.ok sub120Knots samples sector90.left 110592 4096 = true := by decide +kernel
theorem x106LRRR_ok : x106.left.right.right.right.ok sub120Knots samples sector106.left 114688 16384 = true := by decide +kernel
theorem x42LRRL_ok : x42.left.right.right.left.ok sub120Knots samples sector42.left 98304 16384 = true := by decide +kernel
theorem tiles138AAAACBD_ok : tiles138AAAACBD.ok sector138 14336 10240 2048 x138.left.left.left.left.right.right.right y138.left.left.left.left.right.left.right = true := by decide +kernel
theorem x10R_ok : x10.right.ok sub120Knots samples sector10.left 131072 131072 = true := by decide +kernel
theorem tiles106ABDA_ok : tiles106ABDA.ok sector106 98304 32768 16384 x106.left.right.right.left y106.left.left.right.left = true := by decide +kernel
theorem tiles42ABC_ok : tiles42ABC.ok sector42 98304 0 32768 x42.left.right.right y42.left.left.left = true := by decide +kernel
theorem tiles90ABAB_ok : tiles90ABAB.ok sector90 65536 16384 16384 x90.left.right.left.left y90.left.left.left.right = true := by decide +kernel
theorem tiles122ABBC_ok : tiles122ABBC.ok sector122 81920 32768 16384 x122.left.right.left.right y122.left.left.right.left = true := by decide +kernel
theorem tiles122AAAC_ok : tiles122AAAC.ok sector122 16384 16384 16384 x122.left.left.left.right y122.left.left.left.right = true := by decide +kernel
theorem tiles122ABBD_ok : tiles122ABBD.ok sector122 81920 49152 16384 x122.left.right.left.right y122.left.left.right.right = true := by decide +kernel
theorem y154_head : rootCheck sector154.right 0 262144 y154 = true := by decide +kernel
theorem y154LLL_head : rootCheck sector154.right 0 32768 y154.left.left.left = true := by decide +kernel
theorem y138L_head : rootCheck sector138.right 0 131072 y138.left = true := by decide +kernel
theorem y138LLLLRL_head : rootCheck sector138.right 8192 4096 y138.left.left.left.left.right.left = true := by decide +kernel
theorem x154_head : rootCheck sector154.left 0 262144 x154 = true := by decide +kernel
theorem x154LLRLR_head : rootCheck sector154.left 40960 8192 x154.left.left.right.left.right = true := by decide +kernel
theorem tiles42B_ok : tiles42B.ok sector42 131072 0 131072 x42.right y42.left = true := by decide +kernel
theorem y106LLLL_head : rootCheck sector106.right 0 16384 y106.left.left.left.left = true := by decide +kernel
theorem x138LLR_head : rootCheck sector138.left 32768 32768 x138.left.left.right = true := by decide +kernel
theorem x138LLLLRRR_head : rootCheck sector138.left 14336 2048 x138.left.left.left.left.right.right.right = true := by decide +kernel
theorem x122L_head : rootCheck sector122.left 0 131072 x122.left = true := by decide +kernel
theorem x122LLL_head : rootCheck sector122.left 0 32768 x122.left.left.left = true := by decide +kernel
theorem y74L_head : rootCheck sector74.right 0 131072 y74.left = true := by decide +kernel
theorem y74LLL_head : rootCheck sector74.right 0 32768 y74.left.left.left = true := by decide +kernel
theorem x106LL_head : rootCheck sector106.left 0 65536 x106.left.left = true := by decide +kernel
theorem tiles122ABD_ok : tiles122ABD.ok sector122 98304 32768 32768 x122.left.right.right y122.left.left.right = true := by decide +kernel
theorem x90LRRL_head : rootCheck sector90.left 98304 16384 x90.left.right.right.left = true := by decide +kernel
theorem x90LL_head : rootCheck sector90.left 0 65536 x90.left.left = true := by decide +kernel
theorem tiles122AABBD_ok : tiles122AABBD.ok sector122 40960 24576 8192 x122.left.left.right.left.right y122.left.left.left.right.right = true := by decide +kernel
theorem x58_head : rootCheck sector58.left 0 262144 x58 = true := by decide +kernel
theorem x58L_head : rootCheck sector58.left 0 131072 x58.left = true := by decide +kernel
theorem tiles106AAAA_ok : tiles106AAAA.ok sector106 0 0 16384 x106.left.left.left.left y106.left.left.left.left = true := by decide +kernel
theorem tiles154C_ok : tiles154C.ok sector154 131072 131072 131072 x154.right y154.right = true := by decide +kernel
theorem x10_head : rootCheck sector10.left 0 262144 x10 = true := by decide +kernel
theorem tiles90ABAA_ok : tiles90ABAA.ok sector90 65536 0 16384 x90.left.right.left.left y90.left.left.left.left = true := by decide +kernel
theorem tiles74AAC_ok : tiles74AAC.ok sector74 32768 32768 32768 x74.left.left.right y74.left.left.right = true := by decide +kernel
theorem tiles42ABD_ok : tiles42ABD.ok sector42 98304 32768 32768 x42.left.right.right y42.left.left.right = true := by decide +kernel
theorem tiles154ABA_ok : tiles154ABA.ok sector154 65536 0 32768 x154.left.right.left y154.left.left.left = true := by decide +kernel
theorem tiles138AABC_ok : tiles138AABC.ok sector138 49152 0 16384 x138.left.left.right.right y138.left.left.left.left = true := by decide +kernel
theorem tiles122ABA_ok : tiles122ABA.ok sector122 65536 0 32768 x122.left.right.left y122.left.left.left = true := by decide +kernel
theorem tiles106ABDB_ok : tiles106ABDB.ok sector106 98304 49152 16384 x106.left.right.right.left y106.left.left.right.right = true := by decide +kernel
theorem tiles106AAABC_ok : tiles106AAABC.ok sector106 24576 0 8192 x106.left.left.left.right.right y106.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
