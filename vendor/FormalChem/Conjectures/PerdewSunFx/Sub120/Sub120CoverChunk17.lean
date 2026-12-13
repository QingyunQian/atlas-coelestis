import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y131LLRLL_ok : y131.left.left.right.left.left.ok sub120Knots samples sector131.right 32768 8192 = true := by decide +kernel
theorem y83LLLR_ok : y83.left.left.left.right.ok sub120Knots samples sector83.right 16384 16384 = true := by decide +kernel
theorem x131LLLLR_ok : x131.left.left.left.left.right.ok sub120Knots samples sector131.left 8192 8192 = true := by decide +kernel
theorem y115LLRLR_ok : y115.left.left.right.left.right.ok sub120Knots samples sector115.right 40960 8192 = true := by decide +kernel
theorem y163LLLRR_ok : y163.left.left.left.right.right.ok sub120Knots samples sector163.right 24576 8192 = true := by decide +kernel
theorem x163LLLRR_ok : x163.left.left.left.right.right.ok sub120Knots samples sector163.left 24576 8192 = true := by decide +kernel
theorem y131LLLLL_ok : y131.left.left.left.left.left.ok sub120Knots samples sector131.right 0 8192 = true := by decide +kernel
theorem x131LLLRR_ok : x131.left.left.left.right.right.ok sub120Knots samples sector131.left 24576 8192 = true := by decide +kernel
theorem x131LLLRLLR_ok : x131.left.left.left.right.left.left.right.ok sub120Knots samples sector131.left 18432 2048 = true := by decide +kernel
theorem x67R_ok : x67.right.ok sub120Knots samples sector67.left 131072 131072 = true := by decide +kernel
theorem x99LRLLL_ok : x99.left.right.left.left.left.ok sub120Knots samples sector99.left 65536 8192 = true := by decide +kernel
theorem x83LRRLR_ok : x83.left.right.right.left.right.ok sub120Knots samples sector83.left 106496 8192 = true := by decide +kernel
theorem x83LRLRR_ok : x83.left.right.left.right.right.ok sub120Knots samples sector83.left 90112 8192 = true := by decide +kernel
theorem sector67_ok : sector67.ok ends = true := by decide +kernel
theorem y147LLLRRR_ok : y147.left.left.left.right.right.right.ok sub120Knots samples sector147.right 28672 4096 = true := by decide +kernel
theorem x131R_ok : x131.right.ok sub120Knots samples sector131.left 131072 131072 = true := by decide +kernel
theorem x147LLLLRL_ok : x147.left.left.left.left.right.left.ok sub120Knots samples sector147.left 8192 4096 = true := by decide +kernel
theorem x19LR_ok : x19.left.right.ok sub120Knots samples sector19.left 65536 65536 = true := by decide +kernel
theorem x163R_ok : x163.right.ok sub120Knots samples sector163.left 131072 131072 = true := by decide +kernel
theorem tiles163AAACAC_ok : tiles163AAACAC.ok sector163 20480 20480 4096 x163.left.left.left.right.left.right y163.left.left.left.right.left.right = true := by decide +kernel
theorem tiles163AAACAB_ok : tiles163AAACAB.ok sector163 20480 16384 4096 x163.left.left.left.right.left.right y163.left.left.left.right.left.left = true := by decide +kernel
theorem tiles147AACA_ok : tiles147AACA.ok sector147 32768 32768 16384 x147.left.left.right.left y147.left.left.right.left = true := by decide +kernel
theorem tiles99ABABD_ok : tiles99ABABD.ok sector99 73728 24576 8192 x99.left.right.left.left.right y99.left.left.left.right.right = true := by decide +kernel
theorem tiles115ABBCD_ok : tiles115ABBCD.ok sector115 90112 40960 8192 x115.left.right.left.right.right y115.left.left.right.left.right = true := by decide +kernel
theorem tiles19A_ok : tiles19A.ok sector19 0 0 131072 x19.left y19.left = true := by decide +kernel
theorem y163LLLRL_head : rootCheck sector163.right 16384 8192 y163.left.left.left.right.left = true := by decide +kernel
theorem y147LLRR_head : rootCheck sector147.right 49152 16384 y147.left.left.right.right = true := by decide +kernel
theorem y131LL_head : rootCheck sector131.right 0 65536 y131.left.left = true := by decide +kernel
theorem x163LRL_head : rootCheck sector163.left 65536 32768 x163.left.right.left = true := by decide +kernel
theorem x163LLLLR_head : rootCheck sector163.left 8192 8192 x163.left.left.left.left.right = true := by decide +kernel
theorem tiles147AACBA_ok : tiles147AACBA.ok sector147 49152 32768 8192 x147.left.left.right.right.left y147.left.left.right.left.left = true := by decide +kernel
theorem x147LR_head : rootCheck sector147.left 65536 65536 x147.left.right = true := by decide +kernel
theorem x147LLLRL_head : rootCheck sector147.left 16384 8192 x147.left.left.left.right.left = true := by decide +kernel
theorem y99L_head : rootCheck sector99.right 0 131072 y99.left = true := by decide +kernel
theorem y99LLRL_head : rootCheck sector99.right 32768 16384 y99.left.left.right.left = true := by decide +kernel
theorem x131LRL_head : rootCheck sector131.left 65536 32768 x131.left.right.left = true := by decide +kernel
theorem tiles83B_ok : tiles83B.ok sector83 131072 0 131072 x83.right y83.left = true := by decide +kernel
theorem x115LRLL_head : rootCheck sector115.left 65536 16384 x115.left.right.left.left = true := by decide +kernel
theorem y67_head : rootCheck sector67.right 0 262144 y67 = true := by decide +kernel
theorem tiles19B_ok : tiles19B.ok sector19 131072 0 131072 x19.right y19.left = true := by decide +kernel
theorem x99LL_head : rootCheck sector99.left 0 65536 x99.left.left = true := by decide +kernel
theorem x83LR_head : rootCheck sector83.left 65536 65536 x83.left.right = true := by decide +kernel
theorem x83LL_head : rootCheck sector83.left 0 65536 x83.left.left = true := by decide +kernel
theorem x67LR_head : rootCheck sector67.left 65536 65536 x67.left.right = true := by decide +kernel
theorem x51LL_head : rootCheck sector51.left 0 65536 x51.left.left = true := by decide +kernel
theorem tiles131AABBB_ok : tiles131AABBB.ok sector131 32768 24576 8192 x131.left.left.right.left.left y131.left.left.left.right.right = true := by decide +kernel
theorem x19_head : rootCheck sector19.left 0 262144 x19 = true := by decide +kernel
theorem tiles99ABDAC_ok : tiles99ABDAC.ok sector99 106496 32768 8192 x99.left.right.right.left.right y99.left.left.right.left.left = true := by decide +kernel
theorem tiles99ABAC_ok : tiles99ABAC.ok sector99 81920 0 16384 x99.left.right.left.right y99.left.left.left.left = true := by decide +kernel
theorem tiles83AC_ok : tiles83AC.ok sector83 65536 65536 65536 x83.left.right y83.left.right = true := by decide +kernel
theorem tiles67AAC_ok : tiles67AAC.ok sector67 32768 32768 32768 x67.left.left.right y67.left.left.right = true := by decide +kernel
theorem tiles147ABC_ok : tiles147ABC.ok sector147 98304 0 32768 x147.left.right.right y147.left.left.left = true := by decide +kernel
theorem tiles147AAAACBC_ok : tiles147AAAACBC.ok sector147 14336 8192 2048 x147.left.left.left.left.right.right.right y147.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles131AABBC_ok : tiles131AABBC.ok sector131 40960 16384 8192 x131.left.left.right.left.right y131.left.left.left.right.left = true := by decide +kernel
theorem tiles115ABBAD_ok : tiles115ABBAD.ok sector115 73728 40960 8192 x115.left.right.left.left.right y115.left.left.right.left.right = true := by decide +kernel
theorem y51LR_ok : y51.left.right.ok sub120Knots samples sector51.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
