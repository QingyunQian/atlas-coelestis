import Conjectures.PerdewSunFx.Sub120.Sub120CoverData0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y160LR_ok : y160.left.right.ok sub120Knots samples sector160.right 65536 65536 = true := by decide +kernel
theorem y96LLLLRL_ok : y96.left.left.left.left.right.left.ok sub120Knots samples sector96.right 8192 4096 = true := by decide +kernel
theorem y144LLLRR_ok : y144.left.left.left.right.right.ok sub120Knots samples sector144.right 24576 8192 = true := by decide +kernel
theorem y160LLLRLR_ok : y160.left.left.left.right.left.right.ok sub120Knots samples sector160.right 20480 4096 = true := by decide +kernel
theorem x128LRLLR_ok : x128.left.right.left.left.right.ok sub120Knots samples sector128.left 73728 8192 = true := by decide +kernel
theorem x144LLRRR_ok : x144.left.left.right.right.right.ok sub120Knots samples sector144.left 57344 8192 = true := by decide +kernel
theorem y112LLLLRLR_ok : y112.left.left.left.left.right.left.right.ok sub120Knots samples sector112.right 10240 2048 = true := by decide +kernel
theorem x128LLRRR_ok : x128.left.left.right.right.right.ok sub120Knots samples sector128.left 57344 8192 = true := by decide +kernel
theorem x112LLLRLRR_ok : x112.left.left.left.right.left.right.right.ok sub120Knots samples sector112.left 22528 2048 = true := by decide +kernel
theorem x64R_ok : x64.right.ok sub120Knots samples sector64.left 131072 131072 = true := by decide +kernel
theorem y80LLR_ok : y80.left.left.right.ok sub120Knots samples sector80.right 32768 32768 = true := by decide +kernel
theorem y32_ok : y32.ok sub120Knots samples sector32.right 0 262144 = true := by decide +kernel
theorem y128LR_ok : y128.left.right.ok sub120Knots samples sector128.right 65536 65536 = true := by decide +kernel
theorem sector48_ok : sector48.ok ends = true := by decide +kernel
theorem x64LRLL_ok : x64.left.right.left.left.ok sub120Knots samples sector64.left 65536 16384 = true := by decide +kernel
theorem x48LRLR_ok : x48.left.right.left.right.ok sub120Knots samples sector48.left 81920 16384 = true := by decide +kernel
theorem x160LRLLR_ok : x160.left.right.left.left.right.ok sub120Knots samples sector160.left 73728 8192 = true := by decide +kernel
theorem tiles112AAABBC_ok : tiles112AAABBC.ok sector112 20480 8192 4096 x112.left.left.left.right.left.right y112.left.left.left.left.right.left = true := by decide +kernel
theorem tiles144AAAACBA_ok : tiles144AAAACBA.ok sector144 12288 8192 2048 x144.left.left.left.left.right.right.left y144.left.left.left.left.right.left.left = true := by decide +kernel
theorem x64LLL_ok : x64.left.left.left.ok sub120Knots samples sector64.left 0 32768 = true := by decide +kernel
theorem tiles144AACA_ok : tiles144AACA.ok sector144 32768 32768 16384 x144.left.left.right.left y144.left.left.right.left = true := by decide +kernel
theorem tiles128AAAA_ok : tiles128AAAA.ok sector128 0 0 16384 x128.left.left.left.left y128.left.left.left.left = true := by decide +kernel
theorem tiles128AABBA_ok : tiles128AABBA.ok sector128 32768 16384 8192 x128.left.left.right.left.left y128.left.left.left.right.left = true := by decide +kernel
theorem y48LLR_ok : y48.left.left.right.ok sub120Knots samples sector48.right 32768 32768 = true := by decide +kernel
theorem tiles80AAA_ok : tiles80AAA.ok sector80 0 0 32768 x80.left.left.left y80.left.left.left = true := by decide +kernel
theorem y160LLRL_head : rootCheck sector160.right 32768 16384 y160.left.left.right.left = true := by decide +kernel
theorem y160LLLLL_head : rootCheck sector160.right 0 8192 y160.left.left.left.left.left = true := by decide +kernel
theorem y144LLLL_head : rootCheck sector144.right 0 16384 y144.left.left.left.left = true := by decide +kernel
theorem y128LLLR_head : rootCheck sector128.right 16384 16384 y128.left.left.left.right = true := by decide +kernel
theorem x160LL_head : rootCheck sector160.left 0 65536 x160.left.left = true := by decide +kernel
theorem x160LLLLRR_head : rootCheck sector160.left 12288 4096 x160.left.left.left.left.right.right = true := by decide +kernel
theorem y112LLRL_head : rootCheck sector112.right 32768 16384 y112.left.left.right.left = true := by decide +kernel
theorem x144LRL_head : rootCheck sector144.left 65536 32768 x144.left.right.left = true := by decide +kernel
theorem x144LLLL_head : rootCheck sector144.left 0 16384 x144.left.left.left.left = true := by decide +kernel
theorem tiles144AC_ok : tiles144AC.ok sector144 65536 65536 65536 x144.left.right y144.left.right = true := by decide +kernel
theorem x128LL_head : rootCheck sector128.left 0 65536 x128.left.left = true := by decide +kernel
theorem tiles16B_ok : tiles16B.ok sector16 131072 0 131072 x16.right y16.left = true := by decide +kernel
theorem x112LRL_head : rootCheck sector112.left 65536 32768 x112.left.right.left = true := by decide +kernel
theorem x112LLRL_head : rootCheck sector112.left 32768 16384 x112.left.left.right.left = true := by decide +kernel
theorem x96_head : rootCheck sector96.left 0 262144 x96 = true := by decide +kernel
theorem x96LRLR_head : rootCheck sector96.left 81920 16384 x96.left.right.left.right = true := by decide +kernel
theorem tiles112ABA_ok : tiles112ABA.ok sector112 65536 0 32768 x112.left.right.left y112.left.left.left = true := by decide +kernel
theorem tiles160AACCA_ok : tiles160AACCA.ok sector160 49152 49152 8192 x160.left.left.right.right.left y160.left.left.right.right.left = true := by decide +kernel
theorem x64LLR_head : rootCheck sector64.left 32768 32768 x64.left.left.right = true := by decide +kernel
theorem tiles112AAAA_ok : tiles112AAAA.ok sector112 0 0 16384 x112.left.left.left.left y112.left.left.left.left = true := by decide +kernel
theorem tiles32AA_ok : tiles32AA.ok sector32 0 0 65536 x32.left.left y32.left.left = true := by decide +kernel
theorem tiles112AAABA_ok : tiles112AAABA.ok sector112 16384 0 8192 x112.left.left.left.right.left y112.left.left.left.left.left = true := by decide +kernel
theorem tiles96AC_ok : tiles96AC.ok sector96 65536 65536 65536 x96.left.right y96.left.right = true := by decide +kernel
theorem tiles96ABABC_ok : tiles96ABABC.ok sector96 73728 16384 8192 x96.left.right.left.left.right y96.left.left.left.right.left = true := by decide +kernel
theorem tiles80AC_ok : tiles80AC.ok sector80 65536 65536 65536 x80.left.right y80.left.right = true := by decide +kernel
theorem tiles64AC_ok : tiles64AC.ok sector64 65536 65536 65536 x64.left.right y64.left.right = true := by decide +kernel
theorem tiles32ABB_ok : tiles32ABB.ok sector32 65536 32768 32768 x32.left.right.left y32.left.left.right = true := by decide +kernel
theorem tiles144AABC_ok : tiles144AABC.ok sector144 49152 0 16384 x144.left.left.right.right y144.left.left.left.left = true := by decide +kernel
theorem tiles128AABC_ok : tiles128AABC.ok sector128 49152 0 16384 x128.left.left.right.right y128.left.left.left.left = true := by decide +kernel
theorem tiles112ABBB_ok : tiles112ABBB.ok sector112 65536 49152 16384 x112.left.right.left.left y112.left.left.right.right = true := by decide +kernel
theorem tiles112AAABBB_ok : tiles112AAABBB.ok sector112 16384 12288 4096 x112.left.left.left.right.left.left y112.left.left.left.left.right.right = true := by decide +kernel
end PerdewSunFx.Sub120
