import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x147LLLLRRLR_ok : x147.left.left.left.left.right.right.left.right.ok sub120Knots samples sector147.left 13312 1024 = true := by decide +kernel
theorem x131LRLR_ok : x131.left.right.left.right.ok sub120Knots samples sector131.left 81920 16384 = true := by decide +kernel
theorem x131LLRRR_ok : x131.left.left.right.right.right.ok sub120Knots samples sector131.left 57344 8192 = true := by decide +kernel
theorem y99LLLLRLL_ok : y99.left.left.left.left.right.left.left.ok sub120Knots samples sector99.right 8192 2048 = true := by decide +kernel
theorem x147LLLRLL_ok : x147.left.left.left.right.left.left.ok sub120Knots samples sector147.left 16384 4096 = true := by decide +kernel
theorem y163LLLLRLL_ok : y163.left.left.left.left.right.left.left.ok sub120Knots samples sector163.right 8192 2048 = true := by decide +kernel
theorem x147LLRRR_ok : x147.left.left.right.right.right.ok sub120Knots samples sector147.left 57344 8192 = true := by decide +kernel
theorem y163LLLRLR_ok : y163.left.left.left.right.left.right.ok sub120Knots samples sector163.right 20480 4096 = true := by decide +kernel
theorem x163LLLLLLR_ok : x163.left.left.left.left.left.left.right.ok sub120Knots samples sector163.left 2048 2048 = true := by decide +kernel
theorem x99LLRLL_ok : x99.left.left.right.left.left.ok sub120Knots samples sector99.left 32768 8192 = true := by decide +kernel
theorem x99LRLRR_ok : x99.left.right.left.right.right.ok sub120Knots samples sector99.left 90112 8192 = true := by decide +kernel
theorem x131LRR_ok : x131.left.right.right.ok sub120Knots samples sector131.left 98304 32768 = true := by decide +kernel
theorem x131LLLRLR_ok : x131.left.left.left.right.left.right.ok sub120Knots samples sector131.left 20480 4096 = true := by decide +kernel
theorem sector99_ok : sector99.ok ends = true := by decide +kernel
theorem sector131_ok : sector131.ok ends = true := by decide +kernel
theorem y115LLLLL_ok : y115.left.left.left.left.left.ok sub120Knots samples sector115.right 0 8192 = true := by decide +kernel
theorem tiles147AAAACBD_ok : tiles147AAAACBD.ok sector147 14336 10240 2048 x147.left.left.left.left.right.right.right y147.left.left.left.left.right.left.right = true := by decide +kernel
theorem x131LLLLL_ok : x131.left.left.left.left.left.ok sub120Knots samples sector131.left 0 8192 = true := by decide +kernel
theorem x67LLL_ok : x67.left.left.left.ok sub120Knots samples sector67.left 0 32768 = true := by decide +kernel
theorem tiles147AABBB_ok : tiles147AABBB.ok sector147 32768 24576 8192 x147.left.left.right.left.left y147.left.left.left.right.right = true := by decide +kernel
theorem tiles115AABB_ok : tiles115AABB.ok sector115 32768 16384 16384 x115.left.left.right.left y115.left.left.left.right = true := by decide +kernel
theorem tiles99AAABB_ok : tiles99AAABB.ok sector99 16384 8192 8192 x99.left.left.left.right.left y99.left.left.left.left.right = true := by decide +kernel
theorem tiles83AABA_ok : tiles83AABA.ok sector83 32768 0 16384 x83.left.left.right.left y83.left.left.left.left = true := by decide +kernel
theorem tiles115ABBAC_ok : tiles115ABBAC.ok sector115 73728 32768 8192 x115.left.right.left.left.right y115.left.left.right.left.left = true := by decide +kernel
theorem tiles99AABDC_ok : tiles99AABDC.ok sector99 57344 16384 8192 x99.left.left.right.right.right y99.left.left.left.right.left = true := by decide +kernel
theorem y163LLL_head : rootCheck sector163.right 0 32768 y163.left.left.left = true := by decide +kernel
theorem y147LL_head : rootCheck sector147.right 0 65536 y147.left.left = true := by decide +kernel
theorem y131_head : rootCheck sector131.right 0 262144 y131 = true := by decide +kernel
theorem x163L_head : rootCheck sector163.left 0 131072 x163.left = true := by decide +kernel
theorem x163LLLRL_head : rootCheck sector163.left 16384 8192 x163.left.left.left.right.left = true := by decide +kernel
theorem tiles163AACCA_ok : tiles163AACCA.ok sector163 49152 49152 8192 x163.left.left.right.right.left y163.left.left.right.right.left = true := by decide +kernel
theorem y115LLLLRL_head : rootCheck sector115.right 8192 4096 y115.left.left.left.left.right.left = true := by decide +kernel
theorem x147LLRLL_head : rootCheck sector147.left 32768 8192 x147.left.left.right.left.left = true := by decide +kernel
theorem tiles163AACCC_ok : tiles163AACCC.ok sector163 57344 57344 8192 x163.left.left.right.right.right y163.left.left.right.right.right = true := by decide +kernel
theorem tiles147AC_ok : tiles147AC.ok sector147 65536 65536 65536 x147.left.right y147.left.right = true := by decide +kernel
theorem x131LLLRL_head : rootCheck sector131.left 16384 8192 x131.left.left.left.right.left = true := by decide +kernel
theorem y83_head : rootCheck sector83.right 0 262144 y83 = true := by decide +kernel
theorem y83L_head : rootCheck sector83.right 0 131072 y83.left = true := by decide +kernel
theorem x115LLRR_head : rootCheck sector115.left 49152 16384 x115.left.left.right.right = true := by decide +kernel
theorem y67LLL_head : rootCheck sector67.right 0 32768 y67.left.left.left = true := by decide +kernel
theorem x99LRLL_head : rootCheck sector99.left 65536 16384 x99.left.right.left.left = true := by decide +kernel
theorem x83L_head : rootCheck sector83.left 0 131072 x83.left = true := by decide +kernel
theorem x83LRLR_head : rootCheck sector83.left 81920 16384 x83.left.right.left.right = true := by decide +kernel
theorem x67L_head : rootCheck sector67.left 0 131072 x67.left = true := by decide +kernel
theorem x51LRL_head : rootCheck sector51.left 65536 32768 x51.left.right.left = true := by decide +kernel
theorem tiles147AAAAB_ok : tiles147AAAAB.ok sector147 8192 0 8192 x147.left.left.left.left.right y147.left.left.left.left.left = true := by decide +kernel
theorem tiles115AABA_ok : tiles115AABA.ok sector115 32768 0 16384 x115.left.left.right.left y115.left.left.left.left = true := by decide +kernel
theorem tiles99ABC_ok : tiles99ABC.ok sector99 98304 0 32768 x99.left.right.right y99.left.left.left = true := by decide +kernel
theorem tiles99ABBA_ok : tiles99ABBA.ok sector99 65536 32768 16384 x99.left.right.left.left y99.left.left.right.left = true := by decide +kernel
theorem tiles83C_ok : tiles83C.ok sector83 131072 131072 131072 x83.right y83.right = true := by decide +kernel
theorem tiles67ABB_ok : tiles67ABB.ok sector67 65536 32768 32768 x67.left.right.left y67.left.left.right = true := by decide +kernel
theorem tiles147ABD_ok : tiles147ABD.ok sector147 98304 32768 32768 x147.left.right.right y147.left.left.right = true := by decide +kernel
theorem tiles147AABA_ok : tiles147AABA.ok sector147 32768 0 16384 x147.left.left.right.left y147.left.left.left.left = true := by decide +kernel
theorem tiles131AABC_ok : tiles131AABC.ok sector131 49152 0 16384 x131.left.left.right.right y131.left.left.left.left = true := by decide +kernel
theorem tiles115ABBB_ok : tiles115ABBB.ok sector115 65536 49152 16384 x115.left.right.left.left y115.left.left.right.right = true := by decide +kernel
theorem y67LR_ok : y67.left.right.ok sub120Knots samples sector67.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
