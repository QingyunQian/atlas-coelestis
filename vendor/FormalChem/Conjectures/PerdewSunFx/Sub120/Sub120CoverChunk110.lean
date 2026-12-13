import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x163LRLL_ok : x163.left.right.left.left.ok sub120Knots samples sector163.left 65536 16384 = true := by decide +kernel
theorem x147LLLLRRRL_ok : x147.left.left.left.left.right.right.right.left.ok sub120Knots samples sector147.left 14336 1024 = true := by decide +kernel
theorem y147LLLLRLL_ok : y147.left.left.left.left.right.left.left.ok sub120Knots samples sector147.right 8192 2048 = true := by decide +kernel
theorem x131LLRLR_ok : x131.left.left.right.left.right.ok sub120Knots samples sector131.left 40960 8192 = true := by decide +kernel
theorem x147LRLLR_ok : x147.left.right.left.left.right.ok sub120Knots samples sector147.left 73728 8192 = true := by decide +kernel
theorem x163LLRRR_ok : x163.left.left.right.right.right.ok sub120Knots samples sector163.left 57344 8192 = true := by decide +kernel
theorem y99LLLRL_ok : y99.left.left.left.right.left.ok sub120Knots samples sector99.right 16384 8192 = true := by decide +kernel
theorem y147LLLLRLRR_ok : y147.left.left.left.left.right.left.right.right.ok sub120Knots samples sector147.right 11264 1024 = true := by decide +kernel
theorem x115LLRLR_ok : x115.left.left.right.left.right.ok sub120Knots samples sector115.left 40960 8192 = true := by decide +kernel
theorem x83R_ok : x83.right.ok sub120Knots samples sector83.left 131072 131072 = true := by decide +kernel
theorem x99LRLLR_ok : x99.left.right.left.left.right.ok sub120Knots samples sector99.left 73728 8192 = true := by decide +kernel
theorem x147LLLLRRRR_ok : x147.left.left.left.left.right.right.right.right.ok sub120Knots samples sector147.left 15360 1024 = true := by decide +kernel
theorem y99LLLLRR_ok : y99.left.left.left.left.right.right.ok sub120Knots samples sector99.right 12288 4096 = true := by decide +kernel
theorem sector19_ok : sector19.ok ends = true := by decide +kernel
theorem x163LLLLRLL_ok : x163.left.left.left.left.right.left.left.ok sub120Knots samples sector163.left 8192 2048 = true := by decide +kernel
theorem x115LLLRLRR_ok : x115.left.left.left.right.left.right.right.ok sub120Knots samples sector115.left 22528 2048 = true := by decide +kernel
theorem x51LRLL_ok : x51.left.right.left.left.ok sub120Knots samples sector51.left 65536 16384 = true := by decide +kernel
theorem y19_ok : y19.ok sub120Knots samples sector19.right 0 262144 = true := by decide +kernel
theorem y163R_ok : y163.right.ok sub120Knots samples sector163.right 131072 131072 = true := by decide +kernel
theorem tiles147AAAACBA_ok : tiles147AAAACBA.ok sector147 12288 8192 2048 x147.left.left.left.left.right.right.left y147.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles51ABC_ok : tiles51ABC.ok sector51 98304 0 32768 x51.left.right.right y51.left.left.left = true := by decide +kernel
theorem tiles131AAABBD_ok : tiles131AAABBD.ok sector131 20480 12288 4096 x131.left.left.left.right.left.right y131.left.left.left.left.right.right = true := by decide +kernel
theorem y51LLR_ok : y51.left.left.right.ok sub120Knots samples sector51.right 32768 32768 = true := by decide +kernel
theorem tiles147AAAAA_ok : tiles147AAAAA.ok sector147 0 0 8192 x147.left.left.left.left.left y147.left.left.left.left.left = true := by decide +kernel
theorem tiles83ABADD_ok : tiles83ABADD.ok sector83 90112 24576 8192 x83.left.right.left.right.right y83.left.left.left.right.right = true := by decide +kernel
theorem y163LLRLL_head : rootCheck sector163.right 32768 8192 y163.left.left.right.left.left = true := by decide +kernel
theorem y147L_head : rootCheck sector147.right 0 131072 y147.left = true := by decide +kernel
theorem y147LLLLRLR_head : rootCheck sector147.right 10240 2048 y147.left.left.left.left.right.left.right = true := by decide +kernel
theorem x163_head : rootCheck sector163.left 0 262144 x163 = true := by decide +kernel
theorem x163LLLR_head : rootCheck sector163.left 16384 16384 x163.left.left.left.right = true := by decide +kernel
theorem tiles67B_ok : tiles67B.ok sector67 131072 0 131072 x67.right y67.left = true := by decide +kernel
theorem y115LLLL_head : rootCheck sector115.right 0 16384 y115.left.left.left.left = true := by decide +kernel
theorem x147LLRL_head : rootCheck sector147.left 32768 16384 x147.left.left.right.left = true := by decide +kernel
theorem tiles35B_ok : tiles35B.ok sector35 131072 0 131072 x35.right y35.left = true := by decide +kernel
theorem tiles99AABB_ok : tiles99AABB.ok sector99 32768 16384 16384 x99.left.left.right.left y99.left.left.left.right = true := by decide +kernel
theorem x131LLL_head : rootCheck sector131.left 0 32768 x131.left.left.left = true := by decide +kernel
theorem tiles131ABBB_ok : tiles131ABBB.ok sector131 65536 49152 16384 x131.left.right.left.left y131.left.left.right.right = true := by decide +kernel
theorem x115L_head : rootCheck sector115.left 0 131072 x115.left = true := by decide +kernel
theorem x115LLLRL_head : rootCheck sector115.left 16384 8192 x115.left.left.left.right.left = true := by decide +kernel
theorem y51_head : rootCheck sector51.right 0 262144 y51 = true := by decide +kernel
theorem x99_head : rootCheck sector99.left 0 262144 x99 = true := by decide +kernel
theorem x99LLRR_head : rootCheck sector99.left 49152 16384 x99.left.left.right.right = true := by decide +kernel
theorem x83LLRL_head : rootCheck sector83.left 32768 16384 x83.left.left.right.left = true := by decide +kernel
theorem x67LLR_head : rootCheck sector67.left 32768 32768 x67.left.left.right = true := by decide +kernel
theorem tiles99AAAA_ok : tiles99AAAA.ok sector99 0 0 16384 x99.left.left.left.left y99.left.left.left.left = true := by decide +kernel
theorem tiles131ABD_ok : tiles131ABD.ok sector131 98304 32768 32768 x131.left.right.right y131.left.left.right = true := by decide +kernel
theorem tiles147AACC_ok : tiles147AACC.ok sector147 49152 49152 16384 x147.left.left.right.right y147.left.left.right.right = true := by decide +kernel
theorem tiles99ABDD_ok : tiles99ABDD.ok sector99 114688 49152 16384 x99.left.right.right.right y99.left.left.right.right = true := by decide +kernel
theorem tiles99ABBCB_ok : tiles99ABBCB.ok sector99 81920 40960 8192 x99.left.right.left.right.left y99.left.left.right.left.right = true := by decide +kernel
theorem tiles99AAABDB_ok : tiles99AAABDB.ok sector99 24576 12288 4096 x99.left.left.left.right.right.left y99.left.left.left.left.right.right = true := by decide +kernel
theorem tiles67AC_ok : tiles67AC.ok sector67 65536 65536 65536 x67.left.right y67.left.right = true := by decide +kernel
theorem tiles35ABB_ok : tiles35ABB.ok sector35 65536 32768 32768 x35.left.right.left y35.left.left.right = true := by decide +kernel
theorem tiles147AABBC_ok : tiles147AABBC.ok sector147 40960 16384 8192 x147.left.left.right.left.right y147.left.left.left.right.left = true := by decide +kernel
theorem tiles131AACBB_ok : tiles131AACBB.ok sector131 49152 40960 8192 x131.left.left.right.right.left y131.left.left.right.left.right = true := by decide +kernel
theorem tiles115ABBD_ok : tiles115ABBD.ok sector115 81920 49152 16384 x115.left.right.left.right y115.left.left.right.right = true := by decide +kernel
theorem y83R_ok : y83.right.ok sub120Knots samples sector83.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
