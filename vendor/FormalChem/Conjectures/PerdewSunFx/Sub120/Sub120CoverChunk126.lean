import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x147LRLLL_ok : x147.left.right.left.left.left.ok sub120Knots samples sector147.left 65536 8192 = true := by decide +kernel
theorem y131LLRR_ok : y131.left.left.right.right.ok sub120Knots samples sector131.right 49152 16384 = true := by decide +kernel
theorem y147LLLRRL_ok : y147.left.left.left.right.right.left.ok sub120Knots samples sector147.right 24576 4096 = true := by decide +kernel
theorem x147LLRLRR_ok : x147.left.left.right.left.right.right.ok sub120Knots samples sector147.left 45056 4096 = true := by decide +kernel
theorem x131LRLLR_ok : x131.left.right.left.left.right.ok sub120Knots samples sector131.left 73728 8192 = true := by decide +kernel
theorem x115LLLRLRL_ok : x115.left.left.left.right.left.right.left.ok sub120Knots samples sector115.left 20480 2048 = true := by decide +kernel
theorem x83LLL_ok : x83.left.left.left.ok sub120Knots samples sector83.left 0 32768 = true := by decide +kernel
theorem x131LLRLL_ok : x131.left.left.right.left.left.ok sub120Knots samples sector131.left 32768 8192 = true := by decide +kernel
theorem x147LRLR_ok : x147.left.right.left.right.ok sub120Knots samples sector147.left 81920 16384 = true := by decide +kernel
theorem x163LLLLLLLR_ok : x163.left.left.left.left.left.left.left.right.ok sub120Knots samples sector163.left 1024 1024 = true := by decide +kernel
theorem x99LLLRRR_ok : x99.left.left.left.right.right.right.ok sub120Knots samples sector99.left 28672 4096 = true := by decide +kernel
theorem x51R_ok : x51.right.ok sub120Knots samples sector51.left 131072 131072 = true := by decide +kernel
theorem x67LRLR_ok : x67.left.right.left.right.ok sub120Knots samples sector67.left 81920 16384 = true := by decide +kernel
theorem sector147_ok : sector147.ok ends = true := by decide +kernel
theorem x83LRLRL_ok : x83.left.right.left.right.left.ok sub120Knots samples sector83.left 81920 8192 = true := by decide +kernel
theorem x99LRRLR_ok : x99.left.right.right.left.right.ok sub120Knots samples sector99.left 106496 8192 = true := by decide +kernel
theorem x51LRRL_ok : x51.left.right.right.left.ok sub120Knots samples sector51.left 98304 16384 = true := by decide +kernel
theorem x163LRR_ok : x163.left.right.right.ok sub120Knots samples sector163.left 98304 32768 = true := by decide +kernel
theorem x19R_ok : x19.right.ok sub120Knots samples sector19.left 131072 131072 = true := by decide +kernel
theorem tiles131ABBD_ok : tiles131ABBD.ok sector131 81920 49152 16384 x131.left.right.left.right y131.left.left.right.right = true := by decide +kernel
theorem tiles99ABDAA_ok : tiles99ABDAA.ok sector99 98304 32768 8192 x99.left.right.right.left.left y99.left.left.right.left.left = true := by decide +kernel
theorem tiles67ABA_ok : tiles67ABA.ok sector67 65536 0 32768 x67.left.right.left y67.left.left.left = true := by decide +kernel
theorem tiles51ABA_ok : tiles51ABA.ok sector51 65536 0 32768 x51.left.right.left y51.left.left.left = true := by decide +kernel
theorem x3_ok : x3.ok sub120Knots samples sector3.left 0 262144 = true := by decide +kernel
theorem tiles163AAACB_ok : tiles163AAACB.ok sector163 24576 16384 8192 x163.left.left.left.right.right y163.left.left.left.right.left = true := by decide +kernel
theorem y163LLLLL_head : rootCheck sector163.right 0 8192 y163.left.left.left.left.left = true := by decide +kernel
theorem y147LLLRR_head : rootCheck sector147.right 24576 8192 y147.left.left.left.right.right = true := by decide +kernel
theorem y131LLLR_head : rootCheck sector131.right 16384 16384 y131.left.left.left.right = true := by decide +kernel
theorem x163LLRL_head : rootCheck sector163.left 32768 16384 x163.left.left.right.left = true := by decide +kernel
theorem x163LLLLLLL_head : rootCheck sector163.left 0 2048 x163.left.left.left.left.left.left.left = true := by decide +kernel
theorem y115LL_head : rootCheck sector115.right 0 65536 y115.left.left = true := by decide +kernel
theorem y115LLLLR_head : rootCheck sector115.right 8192 8192 y115.left.left.left.left.right = true := by decide +kernel
theorem x147LLRLR_head : rootCheck sector147.left 40960 8192 x147.left.left.right.left.right = true := by decide +kernel
theorem tiles35ABC_ok : tiles35ABC.ok sector35 98304 0 32768 x35.left.right.right y35.left.left.left = true := by decide +kernel
theorem tiles83ABADB_ok : tiles83ABADB.ok sector83 81920 24576 8192 x83.left.right.left.right.left y83.left.left.left.right.right = true := by decide +kernel
theorem x131LLLR_head : rootCheck sector131.left 16384 16384 x131.left.left.left.right = true := by decide +kernel
theorem tiles131AABD_ok : tiles131AABD.ok sector131 49152 16384 16384 x131.left.left.right.right y131.left.left.left.right = true := by decide +kernel
theorem x115LR_head : rootCheck sector115.left 65536 65536 x115.left.right = true := by decide +kernel
theorem x115LLLRLR_head : rootCheck sector115.left 20480 4096 x115.left.left.left.right.left.right = true := by decide +kernel
theorem y51L_head : rootCheck sector51.right 0 131072 y51.left = true := by decide +kernel
theorem x99L_head : rootCheck sector99.left 0 131072 x99.left = true := by decide +kernel
theorem x99LLRL_head : rootCheck sector99.left 32768 16384 x99.left.left.right.left = true := by decide +kernel
theorem tiles163AAB_ok : tiles163AAB.ok sector163 32768 0 32768 x163.left.left.right y163.left.left.left = true := by decide +kernel
theorem tiles131AC_ok : tiles131AC.ok sector131 65536 65536 65536 x131.left.right y131.left.right = true := by decide +kernel
theorem x51LRR_head : rootCheck sector51.left 98304 32768 x51.left.right.right = true := by decide +kernel
theorem tiles99AAABDD_ok : tiles99AAABDD.ok sector99 28672 12288 4096 x99.left.left.left.right.right.right y99.left.left.left.left.right.right = true := by decide +kernel
theorem tiles115ABBCA_ok : tiles115ABBCA.ok sector115 81920 32768 8192 x115.left.right.left.right.left y115.left.left.right.left.left = true := by decide +kernel
theorem tiles99ABDB_ok : tiles99ABDB.ok sector99 98304 49152 16384 x99.left.right.right.left y99.left.left.right.right = true := by decide +kernel
theorem tiles99ABBB_ok : tiles99ABBB.ok sector99 65536 49152 16384 x99.left.right.left.left y99.left.left.right.right = true := by decide +kernel
theorem tiles99AAABC_ok : tiles99AAABC.ok sector99 24576 0 8192 x99.left.left.left.right.right y99.left.left.left.left.left = true := by decide +kernel
theorem tiles67ABD_ok : tiles67ABD.ok sector67 98304 32768 32768 x67.left.right.right y67.left.left.right = true := by decide +kernel
theorem tiles19C_ok : tiles19C.ok sector19 131072 131072 131072 x19.right y19.right = true := by decide +kernel
theorem tiles147AABBA_ok : tiles147AABBA.ok sector147 32768 16384 8192 x147.left.left.right.left.left y147.left.left.left.right.left = true := by decide +kernel
theorem tiles131AACA_ok : tiles131AACA.ok sector131 32768 32768 16384 x131.left.left.right.left y131.left.left.right.left = true := by decide +kernel
theorem tiles115ABBCC_ok : tiles115ABBCC.ok sector115 90112 32768 8192 x115.left.right.left.right.right y115.left.left.right.left.left = true := by decide +kernel
theorem y67R_ok : y67.right.ok sub120Knots samples sector67.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
