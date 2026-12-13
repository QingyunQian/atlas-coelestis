import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x163LLLLRR_ok : x163.left.left.left.left.right.right.ok sub120Knots samples sector163.left 12288 4096 = true := by decide +kernel
theorem x163LLRLRL_ok : x163.left.left.right.left.right.left.ok sub120Knots samples sector163.left 40960 4096 = true := by decide +kernel
theorem x131LLLRLLL_ok : x131.left.left.left.right.left.left.left.ok sub120Knots samples sector131.left 16384 2048 = true := by decide +kernel
theorem x163LLLRLR_ok : x163.left.left.left.right.left.right.ok sub120Knots samples sector163.left 20480 4096 = true := by decide +kernel
theorem x115LRR_ok : x115.left.right.right.ok sub120Knots samples sector115.left 98304 32768 = true := by decide +kernel
theorem y115LLLRR_ok : y115.left.left.left.right.right.ok sub120Knots samples sector115.right 24576 8192 = true := by decide +kernel
theorem x147LLLRR_ok : x147.left.left.left.right.right.ok sub120Knots samples sector147.left 24576 8192 = true := by decide +kernel
theorem y163LLLLLR_ok : y163.left.left.left.left.left.right.ok sub120Knots samples sector163.right 4096 4096 = true := by decide +kernel
theorem x115LLRRR_ok : x115.left.left.right.right.right.ok sub120Knots samples sector115.left 57344 8192 = true := by decide +kernel
theorem x163LLLRLL_ok : x163.left.left.left.right.left.left.ok sub120Knots samples sector163.left 16384 4096 = true := by decide +kernel
theorem y131LLLLRR_ok : y131.left.left.left.left.right.right.ok sub120Knots samples sector131.right 12288 4096 = true := by decide +kernel
theorem x83LRLL_ok : x83.left.right.left.left.ok sub120Knots samples sector83.left 65536 16384 = true := by decide +kernel
theorem y51LLLR_ok : y51.left.left.left.right.ok sub120Knots samples sector51.right 16384 16384 = true := by decide +kernel
theorem y115LLRR_ok : y115.left.left.right.right.ok sub120Knots samples sector115.right 49152 16384 = true := by decide +kernel
theorem x67LRRR_ok : x67.left.right.right.right.ok sub120Knots samples sector67.left 114688 16384 = true := by decide +kernel
theorem x147LLRLRL_ok : x147.left.left.right.left.right.left.ok sub120Knots samples sector147.left 40960 4096 = true := by decide +kernel
theorem y115LR_ok : y115.left.right.ok sub120Knots samples sector115.right 65536 65536 = true := by decide +kernel
theorem x115LLLL_ok : x115.left.left.left.left.ok sub120Knots samples sector115.left 0 16384 = true := by decide +kernel
theorem tiles147AAACA_ok : tiles147AAACA.ok sector147 16384 16384 8192 x147.left.left.left.right.left y147.left.left.left.right.left = true := by decide +kernel
theorem tiles163AAACAA_ok : tiles163AAACAA.ok sector163 16384 16384 4096 x163.left.left.left.right.left.left y163.left.left.left.right.left.left = true := by decide +kernel
theorem tiles115AAABD_ok : tiles115AAABD.ok sector115 24576 8192 8192 x115.left.left.left.right.right y115.left.left.left.left.right = true := by decide +kernel
theorem tiles131ABBAB_ok : tiles131ABBAB.ok sector131 65536 40960 8192 x131.left.right.left.left.left y131.left.left.right.left.right = true := by decide +kernel
theorem tiles163AACAC_ok : tiles163AACAC.ok sector163 40960 40960 8192 x163.left.left.right.left.right y163.left.left.right.left.right = true := by decide +kernel
theorem tiles131ABBAD_ok : tiles131ABBAD.ok sector131 73728 40960 8192 x131.left.right.left.left.right y131.left.left.right.left.right = true := by decide +kernel
theorem y163L_head : rootCheck sector163.right 0 131072 y163.left = true := by decide +kernel
theorem y163LLRR_head : rootCheck sector163.right 49152 16384 y163.left.left.right.right = true := by decide +kernel
theorem y163LLLLLLL_head : rootCheck sector163.right 0 2048 y163.left.left.left.left.left.left.left = true := by decide +kernel
theorem y147LLLLR_head : rootCheck sector147.right 8192 8192 y147.left.left.left.left.right = true := by decide +kernel
theorem y131LLLLR_head : rootCheck sector131.right 8192 8192 y131.left.left.left.left.right = true := by decide +kernel
theorem x163LLRLL_head : rootCheck sector163.left 32768 8192 x163.left.left.right.left.left = true := by decide +kernel
theorem tiles99ABBCA_ok : tiles99ABBCA.ok sector99 81920 32768 8192 x99.left.right.left.right.left y99.left.left.right.left.left = true := by decide +kernel
theorem y115LLR_head : rootCheck sector115.right 32768 32768 y115.left.left.right = true := by decide +kernel
theorem x147LRLL_head : rootCheck sector147.left 65536 16384 x147.left.right.left.left = true := by decide +kernel
theorem x147LLLLR_head : rootCheck sector147.left 8192 8192 x147.left.left.left.left.right = true := by decide +kernel
theorem y99LLL_head : rootCheck sector99.right 0 32768 y99.left.left.left = true := by decide +kernel
theorem x131LRLL_head : rootCheck sector131.left 65536 16384 x131.left.right.left.left = true := by decide +kernel
theorem tiles147AACBB_ok : tiles147AACBB.ok sector147 49152 40960 8192 x147.left.left.right.right.left y147.left.left.right.left.right = true := by decide +kernel
theorem x115LL_head : rootCheck sector115.left 0 65536 x115.left.left = true := by decide +kernel
theorem y67L_head : rootCheck sector67.right 0 131072 y67.left = true := by decide +kernel
theorem tiles147AAAACA_ok : tiles147AAAACA.ok sector147 8192 8192 4096 x147.left.left.left.left.right.left y147.left.left.left.left.right.left = true := by decide +kernel
theorem x99LLR_head : rootCheck sector99.left 32768 32768 x99.left.left.right = true := by decide +kernel
theorem x83LRR_head : rootCheck sector83.left 98304 32768 x83.left.right.right = true := by decide +kernel
theorem x83LLR_head : rootCheck sector83.left 32768 32768 x83.left.left.right = true := by decide +kernel
theorem x67LRR_head : rootCheck sector67.left 98304 32768 x67.left.right.right = true := by decide +kernel
theorem tiles35AA_ok : tiles35AA.ok sector35 0 0 65536 x35.left.left y35.left.left = true := by decide +kernel
theorem tiles131AAABBB_ok : tiles131AAABBB.ok sector131 16384 12288 4096 x131.left.left.left.right.left.left y131.left.left.left.left.right.right = true := by decide +kernel
theorem x19L_head : rootCheck sector19.left 0 131072 x19.left = true := by decide +kernel
theorem tiles147C_ok : tiles147C.ok sector147 131072 131072 131072 x147.right y147.right = true := by decide +kernel
theorem tiles99ABABC_ok : tiles99ABABC.ok sector99 73728 16384 8192 x99.left.right.left.left.right y99.left.left.left.right.left = true := by decide +kernel
theorem tiles83ABB_ok : tiles83ABB.ok sector83 65536 32768 32768 x83.left.right.left y83.left.left.right = true := by decide +kernel
theorem tiles51C_ok : tiles51C.ok sector51 131072 131072 131072 x51.right y51.right = true := by decide +kernel
theorem tiles147ABBC_ok : tiles147ABBC.ok sector147 81920 32768 16384 x147.left.right.left.right y147.left.left.right.left = true := by decide +kernel
theorem tiles131C_ok : tiles131C.ok sector131 131072 131072 131072 x131.right y131.right = true := by decide +kernel
theorem tiles131AABA_ok : tiles131AABA.ok sector131 32768 0 16384 x131.left.left.right.left y131.left.left.left.left = true := by decide +kernel
theorem tiles115ABBAB_ok : tiles115ABBAB.ok sector115 65536 40960 8192 x115.left.right.left.left.left y115.left.left.right.left.right = true := by decide +kernel
theorem y131R_ok : y131.right.ok sub120Knots samples sector131.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
