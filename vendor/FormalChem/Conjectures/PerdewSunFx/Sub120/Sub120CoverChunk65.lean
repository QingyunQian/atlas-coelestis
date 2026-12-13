import Conjectures.PerdewSunFx.Sub120.Sub120CoverData3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y147LLLLRLRL_ok : y147.left.left.left.left.right.left.right.left.ok sub120Knots samples sector147.right 10240 1024 = true := by decide +kernel
theorem y147LLLLL_ok : y147.left.left.left.left.left.ok sub120Knots samples sector147.right 0 8192 = true := by decide +kernel
theorem x163LLLLRLR_ok : x163.left.left.left.left.right.left.right.ok sub120Knots samples sector163.left 10240 2048 = true := by decide +kernel
theorem y131LLLLRLL_ok : y131.left.left.left.left.right.left.left.ok sub120Knots samples sector131.right 8192 2048 = true := by decide +kernel
theorem y147LLRRR_ok : y147.left.left.right.right.right.ok sub120Knots samples sector147.right 57344 8192 = true := by decide +kernel
theorem y131LLRLR_ok : y131.left.left.right.left.right.ok sub120Knots samples sector131.right 40960 8192 = true := by decide +kernel
theorem y67LLLL_ok : y67.left.left.left.left.ok sub120Knots samples sector67.right 0 16384 = true := by decide +kernel
theorem y163LLLLRR_ok : y163.left.left.left.left.right.right.ok sub120Knots samples sector163.right 12288 4096 = true := by decide +kernel
theorem x115LRLLL_ok : x115.left.right.left.left.left.ok sub120Knots samples sector115.left 65536 8192 = true := by decide +kernel
theorem x99LLRLR_ok : x99.left.left.right.left.right.ok sub120Knots samples sector99.left 40960 8192 = true := by decide +kernel
theorem y131LR_ok : y131.left.right.ok sub120Knots samples sector131.right 65536 65536 = true := by decide +kernel
theorem x163LLRLRR_ok : x163.left.left.right.left.right.right.ok sub120Knots samples sector163.left 45056 4096 = true := by decide +kernel
theorem x67LRLL_ok : x67.left.right.left.left.ok sub120Knots samples sector67.left 65536 16384 = true := by decide +kernel
theorem sector3_ok : sector3.ok ends = true := by decide +kernel
theorem x67LLRR_ok : x67.left.left.right.right.ok sub120Knots samples sector67.left 49152 16384 = true := by decide +kernel
theorem x35R_ok : x35.right.ok sub120Knots samples sector35.left 131072 131072 = true := by decide +kernel
theorem x35LRR_ok : x35.left.right.right.ok sub120Knots samples sector35.left 98304 32768 = true := by decide +kernel
theorem tiles147AAAACBB_ok : tiles147AAAACBB.ok sector147 12288 10240 2048 x147.left.left.left.left.right.right.left y147.left.left.left.left.right.left.right = true := by decide +kernel
theorem tiles131AAAA_ok : tiles131AAAA.ok sector131 0 0 16384 x131.left.left.left.left y131.left.left.left.left = true := by decide +kernel
theorem tiles131AABBD_ok : tiles131AABBD.ok sector131 40960 24576 8192 x131.left.left.right.left.right y131.left.left.left.right.right = true := by decide +kernel
theorem y147R_ok : y147.right.ok sub120Knots samples sector147.right 131072 131072 = true := by decide +kernel
theorem tiles147AACBD_ok : tiles147AACBD.ok sector147 57344 40960 8192 x147.left.left.right.right.right y147.left.left.right.left.right = true := by decide +kernel
theorem tiles83AAA_ok : tiles83AAA.ok sector83 0 0 32768 x83.left.left.left y83.left.left.left = true := by decide +kernel
theorem tiles35ABA_ok : tiles35ABA.ok sector35 65536 0 32768 x35.left.right.left y35.left.left.left = true := by decide +kernel
theorem tiles115ABD_ok : tiles115ABD.ok sector115 98304 32768 32768 x115.left.right.right y115.left.left.right = true := by decide +kernel
theorem y163LLLL_head : rootCheck sector163.right 0 16384 y163.left.left.left.left = true := by decide +kernel
theorem y147LLRL_head : rootCheck sector147.right 32768 16384 y147.left.left.right.left = true := by decide +kernel
theorem y131LLR_head : rootCheck sector131.right 32768 32768 y131.left.left.right = true := by decide +kernel
theorem x163LL_head : rootCheck sector163.left 0 65536 x163.left.left = true := by decide +kernel
theorem x163LLLLRL_head : rootCheck sector163.left 8192 4096 x163.left.left.left.left.right.left = true := by decide +kernel
theorem tiles115AABDB_ok : tiles115AABDB.ok sector115 49152 24576 8192 x115.left.left.right.right.left y115.left.left.left.right.right = true := by decide +kernel
theorem x147LRL_head : rootCheck sector147.left 65536 32768 x147.left.right.left = true := by decide +kernel
theorem x147LLLL_head : rootCheck sector147.left 0 16384 x147.left.left.left.left = true := by decide +kernel
theorem y99LL_head : rootCheck sector99.right 0 65536 y99.left.left = true := by decide +kernel
theorem y99LLLL_head : rootCheck sector99.right 0 16384 y99.left.left.left.left = true := by decide +kernel
theorem x131LLR_head : rootCheck sector131.left 32768 32768 x131.left.left.right = true := by decide +kernel
theorem y83LR_ok : y83.left.right.ok sub120Knots samples sector83.right 65536 65536 = true := by decide +kernel
theorem y83LL_head : rootCheck sector83.right 0 65536 y83.left.left = true := by decide +kernel
theorem x115LLRL_head : rootCheck sector115.left 32768 16384 x115.left.left.right.left = true := by decide +kernel
theorem y3_ok : y3.ok sub120Knots samples sector3.right 0 262144 = true := by decide +kernel
theorem x99LRRL_head : rootCheck sector99.left 98304 16384 x99.left.right.right.left = true := by decide +kernel
theorem x99LLLRR_head : rootCheck sector99.left 24576 8192 x99.left.left.left.right.right = true := by decide +kernel
theorem tiles147ABBD_ok : tiles147ABBD.ok sector147 81920 49152 16384 x147.left.right.left.right y147.left.left.right.right = true := by decide +kernel
theorem x67LRL_head : rootCheck sector67.left 65536 32768 x67.left.right.left = true := by decide +kernel
theorem tiles163AAAAB_ok : tiles163AAAAB.ok sector163 8192 0 8192 x163.left.left.left.left.right y163.left.left.left.left.left = true := by decide +kernel
theorem tiles99AABDD_ok : tiles99AABDD.ok sector99 57344 24576 8192 x99.left.left.right.right.right y99.left.left.left.right.right = true := by decide +kernel
theorem tiles99ABDAB_ok : tiles99ABDAB.ok sector99 98304 40960 8192 x99.left.right.right.left.left y99.left.left.right.left.right = true := by decide +kernel
theorem tiles147AAACC_ok : tiles147AAACC.ok sector147 24576 24576 8192 x147.left.left.left.right.right y147.left.left.left.right.right = true := by decide +kernel
theorem tiles99ABAA_ok : tiles99ABAA.ok sector99 65536 0 16384 x99.left.right.left.left y99.left.left.left.left = true := by decide +kernel
theorem tiles83ABAC_ok : tiles83ABAC.ok sector83 81920 0 16384 x83.left.right.left.right y83.left.left.left.left = true := by decide +kernel
theorem tiles51ABD_ok : tiles51ABD.ok sector51 98304 32768 32768 x51.left.right.right y51.left.left.right = true := by decide +kernel
theorem tiles147ABBA_ok : tiles147ABBA.ok sector147 65536 32768 16384 x147.left.right.left.left y147.left.left.right.left = true := by decide +kernel
theorem tiles131ABBC_ok : tiles131ABBC.ok sector131 81920 32768 16384 x131.left.right.left.right y131.left.left.right.left = true := by decide +kernel
theorem tiles131AAABBC_ok : tiles131AAABBC.ok sector131 20480 8192 4096 x131.left.left.left.right.left.right y131.left.left.left.left.right.left = true := by decide +kernel
theorem tiles115AABDC_ok : tiles115AABDC.ok sector115 57344 16384 8192 x115.left.left.right.right.right y115.left.left.left.right.left = true := by decide +kernel
end PerdewSunFx.Sub120
