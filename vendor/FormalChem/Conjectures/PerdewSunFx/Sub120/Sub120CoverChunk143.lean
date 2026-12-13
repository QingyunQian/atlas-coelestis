import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y144LLLRL_ok : y144.left.left.left.right.left.ok sub120Knots samples sector144.right 16384 8192 = true := by decide +kernel
theorem y160LLRLL_ok : y160.left.left.right.left.left.ok sub120Knots samples sector160.right 32768 8192 = true := by decide +kernel
theorem x160LLLRLL_ok : x160.left.left.left.right.left.left.ok sub120Knots samples sector160.left 16384 4096 = true := by decide +kernel
theorem x112LRRL_ok : x112.left.right.right.left.ok sub120Knots samples sector112.left 98304 16384 = true := by decide +kernel
theorem y144LLRLR_ok : y144.left.left.right.left.right.ok sub120Knots samples sector144.right 40960 8192 = true := by decide +kernel
theorem x128LRLLLR_ok : x128.left.right.left.left.left.right.ok sub120Knots samples sector128.left 69632 4096 = true := by decide +kernel
theorem x160LLLLRRR_ok : x160.left.left.left.left.right.right.right.ok sub120Knots samples sector160.left 14336 2048 = true := by decide +kernel
theorem x128LLLRLLR_ok : x128.left.left.left.right.left.left.right.ok sub120Knots samples sector128.left 18432 2048 = true := by decide +kernel
theorem x112LLRLR_ok : x112.left.left.right.left.right.ok sub120Knots samples sector112.left 40960 8192 = true := by decide +kernel
theorem x144LLLRLR_ok : x144.left.left.left.right.left.right.ok sub120Knots samples sector144.left 20480 4096 = true := by decide +kernel
theorem x96LRRLL_ok : x96.left.right.right.left.left.ok sub120Knots samples sector96.left 98304 8192 = true := by decide +kernel
theorem y160LLLLRRR_ok : y160.left.left.left.left.right.right.right.ok sub120Knots samples sector160.right 14336 2048 = true := by decide +kernel
theorem y128LLLLRR_ok : y128.left.left.left.left.right.right.ok sub120Knots samples sector128.right 12288 4096 = true := by decide +kernel
theorem sector16_ok : sector16.ok ends = true := by decide +kernel
theorem x64LLRR_ok : x64.left.left.right.right.ok sub120Knots samples sector64.left 49152 16384 = true := by decide +kernel
theorem x144LRR_ok : x144.left.right.right.ok sub120Knots samples sector144.left 98304 32768 = true := by decide +kernel
theorem x48LRRL_ok : x48.left.right.right.left.ok sub120Knots samples sector48.left 98304 16384 = true := by decide +kernel
theorem tiles144AAACB_ok : tiles144AAACB.ok sector144 24576 16384 8192 x144.left.left.left.right.right y144.left.left.left.right.left = true := by decide +kernel
theorem tiles144AAAB_ok : tiles144AAAB.ok sector144 16384 0 16384 x144.left.left.left.right y144.left.left.left.left = true := by decide +kernel
theorem tiles112AAABD_ok : tiles112AAABD.ok sector112 24576 8192 8192 x112.left.left.left.right.right y112.left.left.left.left.right = true := by decide +kernel
theorem y144R_ok : y144.right.ok sub120Knots samples sector144.right 131072 131072 = true := by decide +kernel
theorem tiles64ABC_ok : tiles64ABC.ok sector64 98304 0 32768 x64.left.right.right y64.left.left.left = true := by decide +kernel
theorem tiles96AABA_ok : tiles96AABA.ok sector96 32768 0 16384 x96.left.left.right.left y96.left.left.left.left = true := by decide +kernel
theorem tiles160AAACAC_ok : tiles160AAACAC.ok sector160 20480 20480 4096 x160.left.left.left.right.left.right y160.left.left.left.right.left.right = true := by decide +kernel
theorem tiles48B_ok : tiles48B.ok sector48 131072 0 131072 x48.right y48.left = true := by decide +kernel
theorem tiles112AABBA_ok : tiles112AABBA.ok sector112 32768 16384 8192 x112.left.left.right.left.left y112.left.left.left.right.left = true := by decide +kernel
theorem y144_head : rootCheck sector144.right 0 262144 y144 = true := by decide +kernel
theorem y144LLLLRLR_head : rootCheck sector144.right 10240 2048 y144.left.left.left.left.right.left.right = true := by decide +kernel
theorem y128LLLLRL_head : rootCheck sector128.right 8192 4096 y128.left.left.left.left.right.left = true := by decide +kernel
theorem x160LLRLL_head : rootCheck sector160.left 32768 8192 x160.left.left.right.left.left = true := by decide +kernel
theorem x160LLLLL_head : rootCheck sector160.left 0 8192 x160.left.left.left.left.left = true := by decide +kernel
theorem y112LLLLR_head : rootCheck sector112.right 8192 8192 y112.left.left.left.left.right = true := by decide +kernel
theorem x144LLRR_head : rootCheck sector144.left 49152 16384 x144.left.left.right.right = true := by decide +kernel
theorem tiles32ABA_ok : tiles32ABA.ok sector32 65536 0 32768 x32.left.right.left y32.left.left.left = true := by decide +kernel
theorem y96LLL_head : rootCheck sector96.right 0 32768 y96.left.left.left = true := by decide +kernel
theorem x128_head : rootCheck sector128.left 0 262144 x128 = true := by decide +kernel
theorem x128LLRR_head : rootCheck sector128.left 49152 16384 x128.left.left.right.right = true := by decide +kernel
theorem tiles144AAAAA_ok : tiles144AAAAA.ok sector144 0 0 8192 x144.left.left.left.left.left y144.left.left.left.left.left = true := by decide +kernel
theorem tiles112ABBAA_ok : tiles112ABBAA.ok sector112 65536 32768 8192 x112.left.right.left.left.left y112.left.left.right.left.left = true := by decide +kernel
theorem x96LRL_head : rootCheck sector96.left 65536 32768 x96.left.right.left = true := by decide +kernel
theorem x96LLRL_head : rootCheck sector96.left 32768 16384 x96.left.left.right.left = true := by decide +kernel
theorem y48L_head : rootCheck sector48.right 0 131072 y48.left = true := by decide +kernel
theorem x80LR_head : rootCheck sector80.left 65536 65536 x80.left.right = true := by decide +kernel
theorem tiles128B_ok : tiles128B.ok sector128 131072 0 131072 x128.right y128.left = true := by decide +kernel
theorem x48L_head : rootCheck sector48.left 0 131072 x48.left = true := by decide +kernel
theorem x48LRL_head : rootCheck sector48.left 65536 32768 x48.left.right.left = true := by decide +kernel
theorem tiles96ABABA_ok : tiles96ABABA.ok sector96 65536 16384 8192 x96.left.right.left.left.left y96.left.left.left.right.left = true := by decide +kernel
theorem tiles128AAABBC_ok : tiles128AAABBC.ok sector128 20480 8192 4096 x128.left.left.left.right.left.right y128.left.left.left.left.right.left = true := by decide +kernel
theorem tiles80ABB_ok : tiles80ABB.ok sector80 65536 32768 32768 x80.left.right.left y80.left.left.right = true := by decide +kernel
theorem tiles48AC_ok : tiles48AC.ok sector48 65536 65536 65536 x48.left.right y48.left.right = true := by decide +kernel
theorem tiles144ABBBB_ok : tiles144ABBBB.ok sector144 65536 57344 8192 x144.left.right.left.left.left y144.left.left.right.right.right = true := by decide +kernel
theorem tiles144AAAACBC_ok : tiles144AAAACBC.ok sector144 14336 8192 2048 x144.left.left.left.left.right.right.right y144.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles128AAABA_ok : tiles128AAABA.ok sector128 16384 0 8192 x128.left.left.left.right.left y128.left.left.left.left.left = true := by decide +kernel
theorem tiles112AABC_ok : tiles112AABC.ok sector112 49152 0 16384 x112.left.left.right.right y112.left.left.left.left = true := by decide +kernel
theorem y64LR_ok : y64.left.right.ok sub120Knots samples sector64.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
