import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y163LLLLRLR_ok : y163.left.left.left.left.right.left.right.ok sub120Knots samples sector163.right 10240 2048 = true := by decide +kernel
theorem y147LLRLR_ok : y147.left.left.right.left.right.ok sub120Knots samples sector147.right 40960 8192 = true := by decide +kernel
theorem y83LLLL_ok : y83.left.left.left.left.ok sub120Knots samples sector83.right 0 16384 = true := by decide +kernel
theorem y131LLLLRLR_ok : y131.left.left.left.left.right.left.right.ok sub120Knots samples sector131.right 10240 2048 = true := by decide +kernel
theorem x147LLLLL_ok : x147.left.left.left.left.left.ok sub120Knots samples sector147.left 0 8192 = true := by decide +kernel
theorem y115LLRLL_ok : y115.left.left.right.left.left.ok sub120Knots samples sector115.right 32768 8192 = true := by decide +kernel
theorem y115LLLRL_ok : y115.left.left.left.right.left.ok sub120Knots samples sector115.right 16384 8192 = true := by decide +kernel
theorem y67LLLR_ok : y67.left.left.left.right.ok sub120Knots samples sector67.right 16384 16384 = true := by decide +kernel
theorem x115LRLRL_ok : x115.left.right.left.right.left.ok sub120Knots samples sector115.left 81920 8192 = true := by decide +kernel
theorem y83LLR_ok : y83.left.left.right.ok sub120Knots samples sector83.right 32768 32768 = true := by decide +kernel
theorem x147LLRLLR_ok : x147.left.left.right.left.left.right.ok sub120Knots samples sector147.left 36864 4096 = true := by decide +kernel
theorem x147LLLLRRLL_ok : x147.left.left.left.left.right.right.left.left.ok sub120Knots samples sector147.left 12288 1024 = true := by decide +kernel
theorem y99LLLLRLR_ok : y99.left.left.left.left.right.left.right.ok sub120Knots samples sector99.right 10240 2048 = true := by decide +kernel
theorem sector163_ok : sector163.ok ends = true := by decide +kernel
theorem x115R_ok : x115.right.ok sub120Knots samples sector115.left 131072 131072 = true := by decide +kernel
theorem x163LRLR_ok : x163.left.right.left.right.ok sub120Knots samples sector163.left 81920 16384 = true := by decide +kernel
theorem x51LRLR_ok : x51.left.right.left.right.ok sub120Knots samples sector51.left 81920 16384 = true := by decide +kernel
theorem tiles99AAABDA_ok : tiles99AAABDA.ok sector99 24576 8192 4096 x99.left.left.left.right.right.left y99.left.left.left.left.right.left = true := by decide +kernel
theorem x99LLLL_ok : x99.left.left.left.left.ok sub120Knots samples sector99.left 0 16384 = true := by decide +kernel
theorem tiles147ABBBA_ok : tiles147ABBBA.ok sector147 65536 49152 8192 x147.left.right.left.left.left y147.left.left.right.right.left = true := by decide +kernel
theorem tiles163AAAACC_ok : tiles163AAAACC.ok sector163 12288 12288 4096 x163.left.left.left.left.right.right y163.left.left.left.left.right.right = true := by decide +kernel
theorem tiles67ABC_ok : tiles67ABC.ok sector67 98304 0 32768 x67.left.right.right y67.left.left.left = true := by decide +kernel
theorem tiles163AACAB_ok : tiles163AACAB.ok sector163 40960 32768 8192 x163.left.left.right.left.right y163.left.left.right.left.left = true := by decide +kernel
theorem tiles131AACBA_ok : tiles131AACBA.ok sector131 49152 32768 8192 x131.left.left.right.right.left y131.left.left.right.left.left = true := by decide +kernel
theorem tiles83ABAB_ok : tiles83ABAB.ok sector83 65536 16384 16384 x83.left.right.left.left y83.left.left.left.right = true := by decide +kernel
theorem y163LLLR_head : rootCheck sector163.right 16384 16384 y163.left.left.left.right = true := by decide +kernel
theorem y147LLR_head : rootCheck sector147.right 32768 32768 y147.left.left.right = true := by decide +kernel
theorem y131L_head : rootCheck sector131.right 0 131072 y131.left = true := by decide +kernel
theorem x163LR_head : rootCheck sector163.left 65536 65536 x163.left.right = true := by decide +kernel
theorem x163LLLL_head : rootCheck sector163.left 0 16384 x163.left.left.left.left = true := by decide +kernel
theorem tiles163AACB_ok : tiles163AACB.ok sector163 49152 32768 16384 x163.left.left.right.right y163.left.left.right.left = true := by decide +kernel
theorem x147_head : rootCheck sector147.left 0 262144 x147 = true := by decide +kernel
theorem x147LLL_head : rootCheck sector147.left 0 32768 x147.left.left.left = true := by decide +kernel
theorem tiles115ABBCB_ok : tiles115ABBCB.ok sector115 81920 40960 8192 x115.left.right.left.right.left y115.left.left.right.left.right = true := by decide +kernel
theorem x131_head : rootCheck sector131.left 0 262144 x131 = true := by decide +kernel
theorem x131L_head : rootCheck sector131.left 0 131072 x131.left = true := by decide +kernel
theorem x131LLLRLL_head : rootCheck sector131.left 16384 4096 x131.left.left.left.right.left.left = true := by decide +kernel
theorem x115LRL_head : rootCheck sector115.left 65536 32768 x115.left.right.left = true := by decide +kernel
theorem tiles99AAABDC_ok : tiles99AAABDC.ok sector99 28672 8192 4096 x99.left.left.left.right.right.right y99.left.left.left.left.right.left = true := by decide +kernel
theorem y51LL_head : rootCheck sector51.right 0 65536 y51.left.left = true := by decide +kernel
theorem x99LR_head : rootCheck sector99.left 65536 65536 x99.left.right = true := by decide +kernel
theorem x99LLL_head : rootCheck sector99.left 0 32768 x99.left.left.left = true := by decide +kernel
theorem tiles163AAAB_ok : tiles163AAAB.ok sector163 16384 0 16384 x163.left.left.left.right y163.left.left.left.left = true := by decide +kernel
theorem tiles99ABDC_ok : tiles99ABDC.ok sector99 114688 32768 16384 x99.left.right.right.right y99.left.left.right.left = true := by decide +kernel
theorem x51_head : rootCheck sector51.left 0 262144 x51 = true := by decide +kernel
theorem x35_head : rootCheck sector35.left 0 262144 x35 = true := by decide +kernel
theorem tiles163C_ok : tiles163C.ok sector163 131072 131072 131072 x163.right y163.right = true := by decide +kernel
theorem tiles99C_ok : tiles99C.ok sector99 131072 131072 131072 x99.right y99.right = true := by decide +kernel
theorem tiles99ABBD_ok : tiles99ABBD.ok sector99 81920 49152 16384 x99.left.right.left.right y99.left.left.right.right = true := by decide +kernel
theorem tiles99AABC_ok : tiles99AABC.ok sector99 49152 0 16384 x99.left.left.right.right y99.left.left.left.left = true := by decide +kernel
theorem tiles83AABB_ok : tiles83AABB.ok sector83 32768 16384 16384 x83.left.left.right.left y83.left.left.left.right = true := by decide +kernel
theorem tiles35AC_ok : tiles35AC.ok sector35 65536 65536 65536 x35.left.right y35.left.right = true := by decide +kernel
theorem tiles147AABD_ok : tiles147AABD.ok sector147 49152 16384 16384 x147.left.left.right.right y147.left.left.left.right = true := by decide +kernel
theorem tiles131AACC_ok : tiles131AACC.ok sector131 49152 49152 16384 x131.left.left.right.right y131.left.left.right.right = true := by decide +kernel
theorem tiles115AC_ok : tiles115AC.ok sector115 65536 65536 65536 x115.left.right y115.left.right = true := by decide +kernel
theorem tiles115AAABC_ok : tiles115AAABC.ok sector115 24576 0 8192 x115.left.left.left.right.right y115.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
