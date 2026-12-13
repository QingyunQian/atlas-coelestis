import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y163LLRLR_ok : y163.left.left.right.left.right.ok sub120Knots samples sector163.right 40960 8192 = true := by decide +kernel
theorem x131LLRRL_ok : x131.left.left.right.right.left.ok sub120Knots samples sector131.left 49152 8192 = true := by decide +kernel
theorem y131LLLRR_ok : y131.left.left.left.right.right.ok sub120Knots samples sector131.right 24576 8192 = true := by decide +kernel
theorem y147LLLLRR_ok : y147.left.left.left.left.right.right.ok sub120Knots samples sector147.right 12288 4096 = true := by decide +kernel
theorem x147LLLRLR_ok : x147.left.left.left.right.left.right.ok sub120Knots samples sector147.left 20480 4096 = true := by decide +kernel
theorem x115LLLRLL_ok : x115.left.left.left.right.left.left.ok sub120Knots samples sector115.left 16384 4096 = true := by decide +kernel
theorem y115LLLLRLL_ok : y115.left.left.left.left.right.left.left.ok sub120Knots samples sector115.right 8192 2048 = true := by decide +kernel
theorem x115LLLRR_ok : x115.left.left.left.right.right.ok sub120Knots samples sector115.left 24576 8192 = true := by decide +kernel
theorem x115LLRLL_ok : x115.left.left.right.left.left.ok sub120Knots samples sector115.left 32768 8192 = true := by decide +kernel
theorem x163LLLLLR_ok : x163.left.left.left.left.left.right.ok sub120Knots samples sector163.left 4096 4096 = true := by decide +kernel
theorem x99LRLRL_ok : x99.left.right.left.right.left.ok sub120Knots samples sector99.left 81920 8192 = true := by decide +kernel
theorem y35_ok : y35.ok sub120Knots samples sector35.right 0 262144 = true := by decide +kernel
theorem x99LLRRL_ok : x99.left.left.right.right.left.ok sub120Knots samples sector99.left 49152 8192 = true := by decide +kernel
theorem y115LLLLRR_ok : y115.left.left.left.left.right.right.ok sub120Knots samples sector115.right 12288 4096 = true := by decide +kernel
theorem x67LRRL_ok : x67.left.right.right.left.ok sub120Knots samples sector67.left 98304 16384 = true := by decide +kernel
theorem x99LLLRRLR_ok : x99.left.left.left.right.right.left.right.ok sub120Knots samples sector99.left 26624 2048 = true := by decide +kernel
theorem tiles131AAABBA_ok : tiles131AAABBA.ok sector131 16384 8192 4096 x131.left.left.left.right.left.left y131.left.left.left.left.right.left = true := by decide +kernel
theorem x83LLRLR_ok : x83.left.left.right.left.right.ok sub120Knots samples sector83.left 40960 8192 = true := by decide +kernel
theorem tiles147AAAB_ok : tiles147AAAB.ok sector147 16384 0 16384 x147.left.left.left.right y147.left.left.left.left = true := by decide +kernel
theorem y99LLRR_ok : y99.left.left.right.right.ok sub120Knots samples sector99.right 49152 16384 = true := by decide +kernel
theorem tiles163AC_ok : tiles163AC.ok sector163 65536 65536 65536 x163.left.right y163.left.right = true := by decide +kernel
theorem tiles163AAAACB_ok : tiles163AAAACB.ok sector163 12288 8192 4096 x163.left.left.left.left.right.right y163.left.left.left.left.right.left = true := by decide +kernel
theorem tiles163AB_ok : tiles163AB.ok sector163 65536 0 65536 x163.left.right y163.left.left = true := by decide +kernel
theorem tiles163AACCB_ok : tiles163AACCB.ok sector163 57344 49152 8192 x163.left.left.right.right.right y163.left.left.right.right.left = true := by decide +kernel
theorem tiles115AABDD_ok : tiles115AABDD.ok sector115 57344 24576 8192 x115.left.left.right.right.right y115.left.left.left.right.right = true := by decide +kernel
theorem y163LLLLR_head : rootCheck sector163.right 8192 8192 y163.left.left.left.left.right = true := by decide +kernel
theorem y147LLL_head : rootCheck sector147.right 0 32768 y147.left.left.left = true := by decide +kernel
theorem y131LLRL_head : rootCheck sector131.right 32768 16384 y131.left.left.right.left = true := by decide +kernel
theorem x163LLR_head : rootCheck sector163.left 32768 32768 x163.left.left.right = true := by decide +kernel
theorem x163LLLLL_head : rootCheck sector163.left 0 8192 x163.left.left.left.left.left = true := by decide +kernel
theorem y115_head : rootCheck sector115.right 0 262144 y115 = true := by decide +kernel
theorem y115LLL_head : rootCheck sector115.right 0 32768 y115.left.left.left = true := by decide +kernel
theorem x147LLR_head : rootCheck sector147.left 32768 32768 x147.left.left.right = true := by decide +kernel
theorem x147LLLLRRR_head : rootCheck sector147.left 14336 2048 x147.left.left.left.left.right.right.right = true := by decide +kernel
theorem y99LLLLR_head : rootCheck sector99.right 8192 8192 y99.left.left.left.left.right = true := by decide +kernel
theorem x131LLRR_head : rootCheck sector131.left 49152 16384 x131.left.left.right.right = true := by decide +kernel
theorem x19LL_ok : x19.left.left.ok sub120Knots samples sector19.left 0 65536 = true := by decide +kernel
theorem y83LLL_head : rootCheck sector83.right 0 32768 y83.left.left.left = true := by decide +kernel
theorem x115LLL_head : rootCheck sector115.left 0 32768 x115.left.left.left = true := by decide +kernel
theorem tiles99B_ok : tiles99B.ok sector99 131072 0 131072 x99.right y99.left = true := by decide +kernel
theorem x99LRRLL_head : rootCheck sector99.left 98304 8192 x99.left.right.right.left.left = true := by decide +kernel
theorem x99LLLRRL_head : rootCheck sector99.left 24576 4096 x99.left.left.left.right.right.left = true := by decide +kernel
theorem tiles147ABBBC_ok : tiles147ABBBC.ok sector147 73728 49152 8192 x147.left.right.left.left.right y147.left.left.right.right.left = true := by decide +kernel
theorem x67LL_head : rootCheck sector67.left 0 65536 x67.left.left = true := by decide +kernel
theorem tiles147B_ok : tiles147B.ok sector147 131072 0 131072 x147.right y147.left = true := by decide +kernel
theorem tiles99AAABA_ok : tiles99AAABA.ok sector99 16384 0 8192 x99.left.left.left.right.left y99.left.left.left.left.left = true := by decide +kernel
theorem tiles83ABADA_ok : tiles83ABADA.ok sector83 81920 16384 8192 x83.left.right.left.right.left y83.left.left.left.right.left = true := by decide +kernel
theorem tiles147AAAACC_ok : tiles147AAAACC.ok sector147 12288 12288 4096 x147.left.left.left.left.right.right y147.left.left.left.left.right.right = true := by decide +kernel
theorem tiles99AAC_ok : tiles99AAC.ok sector99 32768 32768 32768 x99.left.left.right y99.left.left.right = true := by decide +kernel
theorem tiles83ABAA_ok : tiles83ABAA.ok sector83 65536 0 16384 x83.left.right.left.left y83.left.left.left.left = true := by decide +kernel
theorem tiles51ABB_ok : tiles51ABB.ok sector51 65536 32768 32768 x51.left.right.left y51.left.left.right = true := by decide +kernel
theorem tiles147ABA_ok : tiles147ABA.ok sector147 65536 0 32768 x147.left.right.left y147.left.left.left = true := by decide +kernel
theorem tiles131ABBAC_ok : tiles131ABBAC.ok sector131 73728 32768 8192 x131.left.right.left.left.right y131.left.left.right.left.left = true := by decide +kernel
theorem tiles131AAABA_ok : tiles131AAABA.ok sector131 16384 0 8192 x131.left.left.left.right.left y131.left.left.left.left.left = true := by decide +kernel
theorem tiles115AABC_ok : tiles115AABC.ok sector115 49152 0 16384 x115.left.left.right.right y115.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
