import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y144LLRRL_ok : y144.left.left.right.right.left.ok sub120Knots samples sector144.right 49152 8192 = true := by decide +kernel
theorem y160LLLLRRL_ok : y160.left.left.left.left.right.right.left.ok sub120Knots samples sector160.right 12288 2048 = true := by decide +kernel
theorem x160LLLRLR_ok : x160.left.left.left.right.left.right.ok sub120Knots samples sector160.left 20480 4096 = true := by decide +kernel
theorem y144LLLLL_ok : y144.left.left.left.left.left.ok sub120Knots samples sector144.right 0 8192 = true := by decide +kernel
theorem x144LLRRL_ok : x144.left.left.right.right.left.ok sub120Knots samples sector144.left 49152 8192 = true := by decide +kernel
theorem y160LLLRRL_ok : y160.left.left.left.right.right.left.ok sub120Knots samples sector160.right 24576 4096 = true := by decide +kernel
theorem y128LLLLRLL_ok : y128.left.left.left.left.right.left.left.ok sub120Knots samples sector128.right 8192 2048 = true := by decide +kernel
theorem x128LLRLL_ok : x128.left.left.right.left.left.ok sub120Knots samples sector128.left 32768 8192 = true := by decide +kernel
theorem x112LLRRR_ok : x112.left.left.right.right.right.ok sub120Knots samples sector112.left 57344 8192 = true := by decide +kernel
theorem x96LLRLL_ok : x96.left.left.right.left.left.ok sub120Knots samples sector96.left 32768 8192 = true := by decide +kernel
theorem x96LLRLR_ok : x96.left.left.right.left.right.ok sub120Knots samples sector96.left 40960 8192 = true := by decide +kernel
theorem y96LLLLRR_ok : y96.left.left.left.left.right.right.ok sub120Knots samples sector96.right 12288 4096 = true := by decide +kernel
theorem y160LLLLLLLR_ok : y160.left.left.left.left.left.left.left.right.ok sub120Knots samples sector160.right 1024 1024 = true := by decide +kernel
theorem sector32_ok : sector32.ok ends = true := by decide +kernel
theorem x80LRRR_ok : x80.left.right.right.right.ok sub120Knots samples sector80.left 114688 16384 = true := by decide +kernel
theorem tiles160AAAACB_ok : tiles160AAAACB.ok sector160 12288 8192 4096 x160.left.left.left.left.right.right y160.left.left.left.left.right.left = true := by decide +kernel
theorem y48LLLR_ok : y48.left.left.left.right.ok sub120Knots samples sector48.right 16384 16384 = true := by decide +kernel
theorem y96LLLLL_ok : y96.left.left.left.left.left.ok sub120Knots samples sector96.right 0 8192 = true := by decide +kernel
theorem x160LLLLRLL_ok : x160.left.left.left.left.right.left.left.ok sub120Knots samples sector160.left 8192 2048 = true := by decide +kernel
theorem tiles144AABBB_ok : tiles144AABBB.ok sector144 32768 24576 8192 x144.left.left.right.left.left y144.left.left.left.right.right = true := by decide +kernel
theorem tiles80AABA_ok : tiles80AABA.ok sector80 32768 0 16384 x80.left.left.right.left y80.left.left.left.left = true := by decide +kernel
theorem tiles112ABBCD_ok : tiles112ABBCD.ok sector112 90112 40960 8192 x112.left.right.left.right.right y112.left.left.right.left.right = true := by decide +kernel
theorem tiles160AACCB_ok : tiles160AACCB.ok sector160 57344 49152 8192 x160.left.left.right.right.right y160.left.left.right.right.left = true := by decide +kernel
theorem tiles128ABBAB_ok : tiles128ABBAB.ok sector128 65536 40960 8192 x128.left.right.left.left.left y128.left.left.right.left.right = true := by decide +kernel
theorem tiles32ABC_ok : tiles32ABC.ok sector32 98304 0 32768 x32.left.right.right y32.left.left.left = true := by decide +kernel
theorem tiles96ABABD_ok : tiles96ABABD.ok sector96 73728 24576 8192 x96.left.right.left.left.right y96.left.left.left.right.right = true := by decide +kernel
theorem y160LLLLRLR_head : rootCheck sector160.right 10240 2048 y160.left.left.left.left.right.left.right = true := by decide +kernel
theorem y144LLLR_head : rootCheck sector144.right 16384 16384 y144.left.left.left.right = true := by decide +kernel
theorem y128LLL_head : rootCheck sector128.right 0 32768 y128.left.left.left = true := by decide +kernel
theorem x160LRLLL_head : rootCheck sector160.left 65536 8192 x160.left.right.left.left.left = true := by decide +kernel
theorem x160LLLLR_head : rootCheck sector160.left 8192 8192 x160.left.left.left.left.right = true := by decide +kernel
theorem y112LLR_head : rootCheck sector112.right 32768 32768 y112.left.left.right = true := by decide +kernel
theorem x144LR_head : rootCheck sector144.left 65536 65536 x144.left.right = true := by decide +kernel
theorem x144LLLRL_head : rootCheck sector144.left 16384 8192 x144.left.left.left.right.left = true := by decide +kernel
theorem tiles160AACAB_ok : tiles160AACAB.ok sector160 40960 32768 8192 x160.left.left.right.left.right y160.left.left.right.left.left = true := by decide +kernel
theorem x128LRLLL_head : rootCheck sector128.left 65536 8192 x128.left.right.left.left.left = true := by decide +kernel
theorem x128LLLRLL_head : rootCheck sector128.left 16384 4096 x128.left.left.left.right.left.left = true := by decide +kernel
theorem x112LRR_head : rootCheck sector112.left 98304 32768 x112.left.right.right = true := by decide +kernel
theorem x112LLRR_head : rootCheck sector112.left 49152 16384 x112.left.left.right.right = true := by decide +kernel
theorem tiles112AABA_ok : tiles112AABA.ok sector112 32768 0 16384 x112.left.left.right.left y112.left.left.left.left = true := by decide +kernel
theorem x96LLL_head : rootCheck sector96.left 0 32768 x96.left.left.left = true := by decide +kernel
theorem y48LL_head : rootCheck sector48.right 0 65536 y48.left.left = true := by decide +kernel
theorem x80LRRL_head : rootCheck sector80.left 98304 16384 x80.left.right.right.left = true := by decide +kernel
theorem tiles144ABBA_ok : tiles144ABBA.ok sector144 65536 32768 16384 x144.left.right.left.left y144.left.left.right.left = true := by decide +kernel
theorem tiles144ABBBAD_ok : tiles144ABBBAD.ok sector144 69632 53248 4096 x144.left.right.left.left.left.right y144.left.left.right.right.left.right = true := by decide +kernel
theorem tiles96AAABA_ok : tiles96AAABA.ok sector96 16384 0 8192 x96.left.left.left.right.left y96.left.left.left.left.left = true := by decide +kernel
theorem tiles160C_ok : tiles160C.ok sector160 131072 131072 131072 x160.right y160.right = true := by decide +kernel
theorem tiles96C_ok : tiles96C.ok sector96 131072 131072 131072 x96.right y96.right = true := by decide +kernel
theorem tiles96ABAC_ok : tiles96ABAC.ok sector96 81920 0 16384 x96.left.right.left.right y96.left.left.left.left = true := by decide +kernel
theorem tiles80C_ok : tiles80C.ok sector80 131072 131072 131072 x80.right y80.right = true := by decide +kernel
theorem tiles64C_ok : tiles64C.ok sector64 131072 131072 131072 x64.right y64.right = true := by decide +kernel
theorem tiles32ABD_ok : tiles32ABD.ok sector32 98304 32768 32768 x32.left.right.right y32.left.left.right = true := by decide +kernel
theorem tiles144AABD_ok : tiles144AABD.ok sector144 49152 16384 16384 x144.left.left.right.right y144.left.left.left.right = true := by decide +kernel
theorem tiles128ABA_ok : tiles128ABA.ok sector128 65536 0 32768 x128.left.right.left y128.left.left.left = true := by decide +kernel
theorem tiles112ABBCC_ok : tiles112ABBCC.ok sector112 90112 32768 8192 x112.left.right.left.right.right y112.left.left.right.left.left = true := by decide +kernel
theorem tiles112AAABBD_ok : tiles112AAABBD.ok sector112 20480 12288 4096 x112.left.left.left.right.left.right y112.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
