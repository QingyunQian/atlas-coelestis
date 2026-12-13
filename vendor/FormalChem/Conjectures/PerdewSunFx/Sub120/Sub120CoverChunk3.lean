import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y147LLRLL_ok : y147.left.left.right.left.left.ok sub120Knots samples sector147.right 32768 8192 = true := by decide +kernel
theorem x163LLLLLLLL_ok : x163.left.left.left.left.left.left.left.left.ok sub120Knots samples sector163.left 0 1024 = true := by decide +kernel
theorem y99LLRLL_ok : y99.left.left.right.left.left.ok sub120Knots samples sector99.right 32768 8192 = true := by decide +kernel
theorem x115LRLRR_ok : x115.left.right.left.right.right.ok sub120Knots samples sector115.left 90112 8192 = true := by decide +kernel
theorem y163LLRRL_ok : y163.left.left.right.right.left.ok sub120Knots samples sector163.right 49152 8192 = true := by decide +kernel
theorem x163LLRRL_ok : x163.left.left.right.right.left.ok sub120Knots samples sector163.left 49152 8192 = true := by decide +kernel
theorem y163LLLLLLR_ok : y163.left.left.left.left.left.left.right.ok sub120Knots samples sector163.right 2048 2048 = true := by decide +kernel
theorem x131LRLLL_ok : x131.left.right.left.left.left.ok sub120Knots samples sector131.left 65536 8192 = true := by decide +kernel
theorem x99LLLRL_ok : x99.left.left.left.right.left.ok sub120Knots samples sector99.left 16384 8192 = true := by decide +kernel
theorem y51LLLL_ok : y51.left.left.left.left.ok sub120Knots samples sector51.right 0 16384 = true := by decide +kernel
theorem x99LRRLLL_ok : x99.left.right.right.left.left.left.ok sub120Knots samples sector99.left 98304 4096 = true := by decide +kernel
theorem x51LLR_ok : x51.left.left.right.ok sub120Knots samples sector51.left 32768 32768 = true := by decide +kernel
theorem x83LRRR_ok : x83.left.right.right.right.ok sub120Knots samples sector83.left 114688 16384 = true := by decide +kernel
theorem sector83_ok : sector83.ok ends = true := by decide +kernel
theorem sector115_ok : sector115.ok ends = true := by decide +kernel
theorem x147R_ok : x147.right.ok sub120Knots samples sector147.left 131072 131072 = true := by decide +kernel
theorem x51LRRR_ok : x51.left.right.right.right.ok sub120Knots samples sector51.left 114688 16384 = true := by decide +kernel
theorem tiles163AAAACA_ok : tiles163AAAACA.ok sector163 8192 8192 4096 x163.left.left.left.left.right.left y163.left.left.left.left.right.left = true := by decide +kernel
theorem tiles147AAACB_ok : tiles147AAACB.ok sector147 24576 16384 8192 x147.left.left.left.right.right y147.left.left.left.right.left = true := by decide +kernel
theorem y99LR_ok : y99.left.right.ok sub120Knots samples sector99.right 65536 65536 = true := by decide +kernel
theorem tiles163AAACC_ok : tiles163AAACC.ok sector163 24576 24576 8192 x163.left.left.left.right.right y163.left.left.left.right.right = true := by decide +kernel
theorem tiles83ABD_ok : tiles83ABD.ok sector83 98304 32768 32768 x83.left.right.right y83.left.left.right = true := by decide +kernel
theorem tiles99ABBCC_ok : tiles99ABBCC.ok sector99 90112 32768 8192 x99.left.right.left.right.right y99.left.left.right.left.left = true := by decide +kernel
theorem tiles99AABA_ok : tiles99AABA.ok sector99 32768 0 16384 x99.left.left.right.left y99.left.left.left.left = true := by decide +kernel
theorem y163_head : rootCheck sector163.right 0 262144 y163 = true := by decide +kernel
theorem y163LLR_head : rootCheck sector163.right 32768 32768 y163.left.left.right = true := by decide +kernel
theorem y163LLLLLL_head : rootCheck sector163.right 0 4096 y163.left.left.left.left.left.left = true := by decide +kernel
theorem y147LLLL_head : rootCheck sector147.right 0 16384 y147.left.left.left.left = true := by decide +kernel
theorem y131LLLL_head : rootCheck sector131.right 0 16384 y131.left.left.left.left = true := by decide +kernel
theorem x163LLRLR_head : rootCheck sector163.left 40960 8192 x163.left.left.right.left.right = true := by decide +kernel
theorem tiles115ABBAA_ok : tiles115ABBAA.ok sector115 65536 32768 8192 x115.left.right.left.left.left y115.left.left.right.left.left = true := by decide +kernel
theorem x147L_head : rootCheck sector147.left 0 131072 x147.left = true := by decide +kernel
theorem x147LLLR_head : rootCheck sector147.left 16384 16384 x147.left.left.left.right = true := by decide +kernel
theorem y99_head : rootCheck sector99.right 0 262144 y99 = true := by decide +kernel
theorem y99LLR_head : rootCheck sector99.right 32768 32768 y99.left.left.right = true := by decide +kernel
theorem x131LR_head : rootCheck sector131.left 65536 65536 x131.left.right = true := by decide +kernel
theorem x131LLLL_head : rootCheck sector131.left 0 16384 x131.left.left.left.left = true := by decide +kernel
theorem x115LRLR_head : rootCheck sector115.left 81920 16384 x115.left.right.left.right = true := by decide +kernel
theorem tiles147AABBD_ok : tiles147AABBD.ok sector147 40960 24576 8192 x147.left.left.right.left.right y147.left.left.left.right.right = true := by decide +kernel
theorem y51LLL_head : rootCheck sector51.right 0 32768 y51.left.left.left = true := by decide +kernel
theorem x99LRR_head : rootCheck sector99.left 98304 32768 x99.left.right.right = true := by decide +kernel
theorem x99LLLR_head : rootCheck sector99.left 16384 16384 x99.left.left.left.right = true := by decide +kernel
theorem tiles115B_ok : tiles115B.ok sector115 131072 0 131072 x115.right y115.left = true := by decide +kernel
theorem tiles115AAAA_ok : tiles115AAAA.ok sector115 0 0 16384 x115.left.left.left.left y115.left.left.left.left = true := by decide +kernel
theorem x51L_head : rootCheck sector51.left 0 131072 x51.left = true := by decide +kernel
theorem x35L_head : rootCheck sector35.left 0 131072 x35.left = true := by decide +kernel
theorem tiles131ABBAA_ok : tiles131ABBAA.ok sector131 65536 32768 8192 x131.left.right.left.left.left y131.left.left.right.left.left = true := by decide +kernel
theorem tiles99AC_ok : tiles99AC.ok sector99 65536 65536 65536 x99.left.right y99.left.right = true := by decide +kernel
theorem tiles99ABBCD_ok : tiles99ABBCD.ok sector99 90112 40960 8192 x99.left.right.left.right.right y99.left.left.right.left.right = true := by decide +kernel
theorem tiles99AAAC_ok : tiles99AAAC.ok sector99 16384 16384 16384 x99.left.left.left.right y99.left.left.left.right = true := by decide +kernel
theorem tiles67C_ok : tiles67C.ok sector67 131072 131072 131072 x67.right y67.right = true := by decide +kernel
theorem tiles35ABD_ok : tiles35ABD.ok sector35 98304 32768 32768 x35.left.right.right y35.left.left.right = true := by decide +kernel
theorem tiles147AABC_ok : tiles147AABC.ok sector147 49152 0 16384 x147.left.left.right.right y147.left.left.left.left = true := by decide +kernel
theorem tiles131AACBD_ok : tiles131AACBD.ok sector131 57344 40960 8192 x131.left.left.right.right.right y131.left.left.right.left.right = true := by decide +kernel
theorem tiles115ABC_ok : tiles115ABC.ok sector115 98304 0 32768 x115.left.right.right y115.left.left.left = true := by decide +kernel
theorem y99R_ok : y99.right.ok sub120Knots samples sector99.right 131072 131072 = true := by decide +kernel
theorem y51R_ok : y51.right.ok sub120Knots samples sector51.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
