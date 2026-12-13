import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y163LR_ok : y163.left.right.ok sub120Knots samples sector163.right 65536 65536 = true := by decide +kernel
theorem y163LLLLLLLL_ok : y163.left.left.left.left.left.left.left.left.ok sub120Knots samples sector163.right 0 1024 = true := by decide +kernel
theorem x163LLRLLR_ok : x163.left.left.right.left.left.right.ok sub120Knots samples sector163.left 36864 4096 = true := by decide +kernel
theorem y163LLRLLL_ok : y163.left.left.right.left.left.left.ok sub120Knots samples sector163.right 32768 4096 = true := by decide +kernel
theorem y163LLRLLR_ok : y163.left.left.right.left.left.right.ok sub120Knots samples sector163.right 36864 4096 = true := by decide +kernel
theorem y163LLLRLL_ok : y163.left.left.left.right.left.left.ok sub120Knots samples sector163.right 16384 4096 = true := by decide +kernel
theorem x99LLLRRLL_ok : x99.left.left.left.right.right.left.left.ok sub120Knots samples sector99.left 24576 2048 = true := by decide +kernel
theorem y147LR_ok : y147.left.right.ok sub120Knots samples sector147.right 65536 65536 = true := by decide +kernel
theorem x115LLRRL_ok : x115.left.left.right.right.left.ok sub120Knots samples sector115.left 49152 8192 = true := by decide +kernel
theorem x67LLRL_ok : x67.left.left.right.left.ok sub120Knots samples sector67.left 32768 16384 = true := by decide +kernel
theorem x99LLRRR_ok : x99.left.left.right.right.right.ok sub120Knots samples sector99.left 57344 8192 = true := by decide +kernel
theorem x83LRRLL_ok : x83.left.right.right.left.left.ok sub120Knots samples sector83.left 98304 8192 = true := by decide +kernel
theorem x83LLRR_ok : x83.left.left.right.right.ok sub120Knots samples sector83.left 49152 16384 = true := by decide +kernel
theorem sector51_ok : sector51.ok ends = true := by decide +kernel
theorem x99LRRLLR_ok : x99.left.right.right.left.left.right.ok sub120Knots samples sector99.left 102400 4096 = true := by decide +kernel
theorem x147LRR_ok : x147.left.right.right.ok sub120Knots samples sector147.left 98304 32768 = true := by decide +kernel
theorem tiles163AAAAA_ok : tiles163AAAAA.ok sector163 0 0 8192 x163.left.left.left.left.left y163.left.left.left.left.left = true := by decide +kernel
theorem y99LLLLL_ok : y99.left.left.left.left.left.ok sub120Knots samples sector99.right 0 8192 = true := by decide +kernel
theorem x35LL_ok : x35.left.left.ok sub120Knots samples sector35.left 0 65536 = true := by decide +kernel
theorem tiles131AAAC_ok : tiles131AAAC.ok sector131 16384 16384 16384 x131.left.left.left.right y131.left.left.left.right = true := by decide +kernel
theorem tiles131AABBA_ok : tiles131AABBA.ok sector131 32768 16384 8192 x131.left.left.right.left.left y131.left.left.left.right.left = true := by decide +kernel
theorem tiles163AACAA_ok : tiles163AACAA.ok sector163 32768 32768 8192 x163.left.left.right.left.left y163.left.left.right.left.left = true := by decide +kernel
theorem tiles147ABBBD_ok : tiles147ABBBD.ok sector147 73728 57344 8192 x147.left.right.left.left.right y147.left.left.right.right.right = true := by decide +kernel
theorem tiles99ABABB_ok : tiles99ABABB.ok sector99 65536 24576 8192 x99.left.right.left.left.left y99.left.left.left.right.right = true := by decide +kernel
theorem y163LL_head : rootCheck sector163.right 0 65536 y163.left.left = true := by decide +kernel
theorem y163LLRL_head : rootCheck sector163.right 32768 16384 y163.left.left.right.left = true := by decide +kernel
theorem y147_head : rootCheck sector147.right 0 262144 y147 = true := by decide +kernel
theorem y147LLLLRL_head : rootCheck sector147.right 8192 4096 y147.left.left.left.left.right.left = true := by decide +kernel
theorem y131LLLLRL_head : rootCheck sector131.right 8192 4096 y131.left.left.left.left.right.left = true := by decide +kernel
theorem x163LLL_head : rootCheck sector163.left 0 32768 x163.left.left.left = true := by decide +kernel
theorem tiles99AABDA_ok : tiles99AABDA.ok sector99 49152 16384 8192 x99.left.left.right.right.left y99.left.left.left.right.left = true := by decide +kernel
theorem y115LLRL_head : rootCheck sector115.right 32768 16384 y115.left.left.right.left = true := by decide +kernel
theorem x147LL_head : rootCheck sector147.left 0 65536 x147.left.left = true := by decide +kernel
theorem x147LLLLRR_head : rootCheck sector147.left 12288 4096 x147.left.left.left.left.right.right = true := by decide +kernel
theorem y99LLLR_head : rootCheck sector99.right 16384 16384 y99.left.left.left.right = true := by decide +kernel
theorem x131LL_head : rootCheck sector131.left 0 65536 x131.left.left = true := by decide +kernel
theorem tiles131AAABD_ok : tiles131AAABD.ok sector131 24576 8192 8192 x131.left.left.left.right.right y131.left.left.left.left.right = true := by decide +kernel
theorem x115LLR_head : rootCheck sector115.left 32768 32768 x115.left.left.right = true := by decide +kernel
theorem y67LL_head : rootCheck sector67.right 0 65536 y67.left.left = true := by decide +kernel
theorem tiles3_ok : tiles3.ok sector3 0 0 262144 x3 y3 = true := by decide +kernel
theorem x99LRLR_head : rootCheck sector99.left 81920 16384 x99.left.right.left.right = true := by decide +kernel
theorem x83_head : rootCheck sector83.left 0 262144 x83 = true := by decide +kernel
theorem x83LRRL_head : rootCheck sector83.left 98304 16384 x83.left.right.right.left = true := by decide +kernel
theorem tiles131B_ok : tiles131B.ok sector131 131072 0 131072 x131.right y131.left = true := by decide +kernel
theorem tiles67AAA_ok : tiles67AAA.ok sector67 0 0 32768 x67.left.left.left y67.left.left.left = true := by decide +kernel
theorem x35LR_head : rootCheck sector35.left 65536 65536 x35.left.right = true := by decide +kernel
theorem tiles115ABA_ok : tiles115ABA.ok sector115 65536 0 32768 x115.left.right.left y115.left.left.left = true := by decide +kernel
theorem tiles115AABDA_ok : tiles115AABDA.ok sector115 49152 16384 8192 x115.left.left.right.right.left y115.left.left.left.right.left = true := by decide +kernel
theorem tiles99ABABA_ok : tiles99ABABA.ok sector99 65536 16384 8192 x99.left.right.left.left.left y99.left.left.left.right.left = true := by decide +kernel
theorem tiles83ABADC_ok : tiles83ABADC.ok sector83 90112 16384 8192 x83.left.right.left.right.right y83.left.left.left.right.left = true := by decide +kernel
theorem tiles51AC_ok : tiles51AC.ok sector51 65536 65536 65536 x51.left.right y51.left.right = true := by decide +kernel
theorem tiles147ABBBB_ok : tiles147ABBBB.ok sector147 65536 57344 8192 x147.left.right.left.left.left y147.left.left.right.right.right = true := by decide +kernel
theorem tiles131ABC_ok : tiles131ABC.ok sector131 98304 0 32768 x131.left.right.right y131.left.left.left = true := by decide +kernel
theorem tiles131AAABC_ok : tiles131AAABC.ok sector131 24576 0 8192 x131.left.left.left.right.right y131.left.left.left.left.left = true := by decide +kernel
theorem tiles115AAC_ok : tiles115AAC.ok sector115 32768 32768 32768 x115.left.left.right y115.left.left.right = true := by decide +kernel
theorem y115R_ok : y115.right.ok sub120Knots samples sector115.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
