import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y147LLRRL_ok : y147.left.left.right.right.left.ok sub120Knots samples sector147.right 49152 8192 = true := by decide +kernel
theorem x147LLRRL_ok : x147.left.left.right.right.left.ok sub120Knots samples sector147.left 49152 8192 = true := by decide +kernel
theorem y147LLLRL_ok : y147.left.left.left.right.left.ok sub120Knots samples sector147.right 16384 8192 = true := by decide +kernel
theorem x147LLRLLL_ok : x147.left.left.right.left.left.left.ok sub120Knots samples sector147.left 32768 4096 = true := by decide +kernel
theorem y163LLRRR_ok : y163.left.left.right.right.right.ok sub120Knots samples sector163.right 57344 8192 = true := by decide +kernel
theorem y131LLLRL_ok : y131.left.left.left.right.left.ok sub120Knots samples sector131.right 16384 8192 = true := by decide +kernel
theorem y99LLLRR_ok : y99.left.left.left.right.right.ok sub120Knots samples sector99.right 24576 8192 = true := by decide +kernel
theorem y115LLLLRLR_ok : y115.left.left.left.left.right.left.right.ok sub120Knots samples sector115.right 10240 2048 = true := by decide +kernel
theorem x115LRLLR_ok : x115.left.right.left.left.right.ok sub120Knots samples sector115.left 73728 8192 = true := by decide +kernel
theorem y163LLLLLLLR_ok : y163.left.left.left.left.left.left.left.right.ok sub120Knots samples sector163.right 1024 1024 = true := by decide +kernel
theorem x83LLRLL_ok : x83.left.left.right.left.left.ok sub120Knots samples sector83.left 32768 8192 = true := by decide +kernel
theorem x99R_ok : x99.right.ok sub120Knots samples sector99.left 131072 131072 = true := by decide +kernel
theorem y99LLRLR_ok : y99.left.left.right.left.right.ok sub120Knots samples sector99.right 40960 8192 = true := by decide +kernel
theorem sector35_ok : sector35.ok ends = true := by decide +kernel
theorem x163LLRLLL_ok : x163.left.left.right.left.left.left.ok sub120Knots samples sector163.left 32768 4096 = true := by decide +kernel
theorem x35LRL_ok : x35.left.right.left.ok sub120Knots samples sector35.left 65536 32768 = true := by decide +kernel
theorem x99LRRR_ok : x99.left.right.right.right.ok sub120Knots samples sector99.left 114688 16384 = true := by decide +kernel
theorem tiles115AAABB_ok : tiles115AAABB.ok sector115 16384 8192 8192 x115.left.left.left.right.left y115.left.left.left.left.right = true := by decide +kernel
theorem y67LLR_ok : y67.left.left.right.ok sub120Knots samples sector67.right 32768 32768 = true := by decide +kernel
theorem tiles131AACBC_ok : tiles131AACBC.ok sector131 57344 32768 8192 x131.left.left.right.right.right y131.left.left.right.left.left = true := by decide +kernel
theorem tiles67AAB_ok : tiles67AAB.ok sector67 32768 0 32768 x67.left.left.right y67.left.left.left = true := by decide +kernel
theorem x51LLL_ok : x51.left.left.left.ok sub120Knots samples sector51.left 0 32768 = true := by decide +kernel
theorem tiles83ABC_ok : tiles83ABC.ok sector83 98304 0 32768 x83.left.right.right y83.left.left.left = true := by decide +kernel
theorem tiles51AA_ok : tiles51AA.ok sector51 0 0 65536 x51.left.left y51.left.left = true := by decide +kernel
theorem tiles51B_ok : tiles51B.ok sector51 131072 0 131072 x51.right y51.left = true := by decide +kernel
theorem y163LLLLRL_head : rootCheck sector163.right 8192 4096 y163.left.left.left.left.right.left = true := by decide +kernel
theorem y147LLLR_head : rootCheck sector147.right 16384 16384 y147.left.left.left.right = true := by decide +kernel
theorem y131LLL_head : rootCheck sector131.right 0 32768 y131.left.left.left = true := by decide +kernel
theorem x163LLRR_head : rootCheck sector163.left 49152 16384 x163.left.left.right.right = true := by decide +kernel
theorem x163LLLLLL_head : rootCheck sector163.left 0 4096 x163.left.left.left.left.left.left = true := by decide +kernel
theorem y115L_head : rootCheck sector115.right 0 131072 y115.left = true := by decide +kernel
theorem y115LLLR_head : rootCheck sector115.right 16384 16384 y115.left.left.left.right = true := by decide +kernel
theorem x147LLRR_head : rootCheck sector147.left 49152 16384 x147.left.left.right.right = true := by decide +kernel
theorem x147LLLLRRL_head : rootCheck sector147.left 12288 2048 x147.left.left.left.left.right.right.left = true := by decide +kernel
theorem y99LLLLRL_head : rootCheck sector99.right 8192 4096 y99.left.left.left.left.right.left = true := by decide +kernel
theorem x131LLRL_head : rootCheck sector131.left 32768 16384 x131.left.left.right.left = true := by decide +kernel
theorem tiles99ABDAD_ok : tiles99ABDAD.ok sector99 106496 40960 8192 x99.left.right.right.left.right y99.left.left.right.left.right = true := by decide +kernel
theorem x115_head : rootCheck sector115.left 0 262144 x115 = true := by decide +kernel
theorem x115LLLR_head : rootCheck sector115.left 16384 16384 x115.left.left.left.right = true := by decide +kernel
theorem tiles83AABD_ok : tiles83AABD.ok sector83 49152 16384 16384 x83.left.left.right.right y83.left.left.left.right = true := by decide +kernel
theorem x99LRL_head : rootCheck sector99.left 65536 32768 x99.left.right.left = true := by decide +kernel
theorem tiles99ABAD_ok : tiles99ABAD.ok sector99 81920 16384 16384 x99.left.right.left.right y99.left.left.left.right = true := by decide +kernel
theorem x83LRL_head : rootCheck sector83.left 65536 32768 x83.left.right.left = true := by decide +kernel
theorem x67_head : rootCheck sector67.left 0 262144 x67 = true := by decide +kernel
theorem x51LR_head : rootCheck sector51.left 65536 65536 x51.left.right = true := by decide +kernel
theorem tiles83AABC_ok : tiles83AABC.ok sector83 49152 0 16384 x83.left.left.right.right y83.left.left.left.left = true := by decide +kernel
theorem tiles163B_ok : tiles163B.ok sector163 131072 0 131072 x163.right y163.left = true := by decide +kernel
theorem tiles115AAABA_ok : tiles115AAABA.ok sector115 16384 0 8192 x115.left.left.left.right.left y115.left.left.left.left.left = true := by decide +kernel
theorem tiles99AABDB_ok : tiles99AABDB.ok sector99 49152 24576 8192 x99.left.left.right.right.left y99.left.left.left.right.right = true := by decide +kernel
theorem tiles83AAC_ok : tiles83AAC.ok sector83 32768 32768 32768 x83.left.left.right y83.left.left.right = true := by decide +kernel
theorem tiles35C_ok : tiles35C.ok sector35 131072 131072 131072 x35.right y35.right = true := by decide +kernel
theorem tiles147AACBC_ok : tiles147AACBC.ok sector147 57344 32768 8192 x147.left.left.right.right.right y147.left.left.right.left.left = true := by decide +kernel
theorem tiles131ABA_ok : tiles131ABA.ok sector131 65536 0 32768 x131.left.right.left y131.left.left.left = true := by decide +kernel
theorem tiles115C_ok : tiles115C.ok sector115 131072 131072 131072 x115.right y115.right = true := by decide +kernel
theorem tiles115AAAC_ok : tiles115AAAC.ok sector115 16384 16384 16384 x115.left.left.left.right y115.left.left.left.right = true := by decide +kernel
end PerdewSunFx.Sub120
