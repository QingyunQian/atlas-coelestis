import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLRLL_ok : y166.left.left.left.left.right.left.left.ok sub120Knots samples sector166.right 8192 2048 = true := by decide +kernel
theorem x166LLLLLRLR_ok : x166.left.left.left.left.left.right.left.right.ok sub120Knots samples sector166.left 5120 1024 = true := by decide +kernel
theorem y150LLRLR_ok : y150.left.left.right.left.right.ok sub120Knots samples sector150.right 40960 8192 = true := by decide +kernel
theorem x134LLLLRRRR_ok : x134.left.left.left.left.right.right.right.right.ok sub120Knots samples sector134.left 15360 1024 = true := by decide +kernel
theorem x166LLRLRL_ok : x166.left.left.right.left.right.left.ok sub120Knots samples sector166.left 40960 4096 = true := by decide +kernel
theorem x150LLLRR_ok : x150.left.left.left.right.right.ok sub120Knots samples sector150.left 24576 8192 = true := by decide +kernel
theorem y118LLRLR_ok : y118.left.left.right.left.right.ok sub120Knots samples sector118.right 40960 8192 = true := by decide +kernel
theorem y118LLLLRLL_ok : y118.left.left.left.left.right.left.left.ok sub120Knots samples sector118.right 8192 2048 = true := by decide +kernel
theorem y134LLLLL_ok : y134.left.left.left.left.left.ok sub120Knots samples sector134.right 0 8192 = true := by decide +kernel
theorem x118LRLRL_ok : x118.left.right.left.right.left.ok sub120Knots samples sector118.left 81920 8192 = true := by decide +kernel
theorem x118LRR_ok : x118.left.right.right.ok sub120Knots samples sector118.left 98304 32768 = true := by decide +kernel
theorem x150LRLR_ok : x150.left.right.left.right.ok sub120Knots samples sector150.left 81920 16384 = true := by decide +kernel
theorem x70R_ok : x70.right.ok sub120Knots samples sector70.left 131072 131072 = true := by decide +kernel
theorem sector54_ok : sector54.ok ends = true := by decide +kernel
theorem x70LRLL_ok : x70.left.right.left.left.ok sub120Knots samples sector70.left 65536 16384 = true := by decide +kernel
theorem x166LRLLR_ok : x166.left.right.left.left.right.ok sub120Knots samples sector166.left 73728 8192 = true := by decide +kernel
theorem x54LLRR_ok : x54.left.left.right.right.ok sub120Knots samples sector54.left 49152 16384 = true := by decide +kernel
theorem y70LLR_ok : y70.left.left.right.ok sub120Knots samples sector70.right 32768 32768 = true := by decide +kernel
theorem x134LLLLRRL_ok : x134.left.left.left.left.right.right.left.ok sub120Knots samples sector134.left 12288 2048 = true := by decide +kernel
theorem x38LL_ok : x38.left.left.ok sub120Knots samples sector38.left 0 65536 = true := by decide +kernel
theorem x6R_ok : x6.right.ok sub120Knots samples sector6.left 131072 131072 = true := by decide +kernel
theorem x134LLLLRL_ok : x134.left.left.left.left.right.left.ok sub120Knots samples sector134.left 8192 4096 = true := by decide +kernel
theorem tiles118AABBA_ok : tiles118AABBA.ok sector118 32768 16384 8192 x118.left.left.right.left.left y118.left.left.left.right.left = true := by decide +kernel
theorem tiles102AABA_ok : tiles102AABA.ok sector102 32768 0 16384 x102.left.left.right.left y102.left.left.left.left = true := by decide +kernel
theorem x6L_ok : x6.left.ok sub120Knots samples sector6.left 0 131072 = true := by decide +kernel
theorem tiles54B_ok : tiles54B.ok sector54 131072 0 131072 x54.right y54.left = true := by decide +kernel
theorem y166LLLRR_head : rootCheck sector166.right 24576 8192 y166.left.left.left.right.right = true := by decide +kernel
theorem y166LLLLLLR_head : rootCheck sector166.right 2048 2048 y166.left.left.left.left.left.left.right = true := by decide +kernel
theorem y150LLLLRL_head : rootCheck sector150.right 8192 4096 y150.left.left.left.left.right.left = true := by decide +kernel
theorem x166_head : rootCheck sector166.left 0 262144 x166 = true := by decide +kernel
theorem x166LLLR_head : rootCheck sector166.left 16384 16384 x166.left.left.left.right = true := by decide +kernel
theorem x166LLLLLL_head : rootCheck sector166.left 0 4096 x166.left.left.left.left.left.left = true := by decide +kernel
theorem y118LLLLR_head : rootCheck sector118.right 8192 8192 y118.left.left.left.left.right = true := by decide +kernel
theorem x150LLL_head : rootCheck sector150.left 0 32768 x150.left.left.left = true := by decide +kernel
theorem y102LL_head : rootCheck sector102.right 0 65536 y102.left.left = true := by decide +kernel
theorem y102LLLLRL_head : rootCheck sector102.right 8192 4096 y102.left.left.left.left.right.left = true := by decide +kernel
theorem x134LLLRL_head : rootCheck sector134.left 16384 8192 x134.left.left.left.right.left = true := by decide +kernel
theorem y86L_head : rootCheck sector86.right 0 131072 y86.left = true := by decide +kernel
theorem x118LRL_head : rootCheck sector118.left 65536 32768 x118.left.right.left = true := by decide +kernel
theorem tiles118ABBCD_ok : tiles118ABBCD.ok sector118 90112 40960 8192 x118.left.right.left.right.right y118.left.left.right.left.right = true := by decide +kernel
theorem x102LL_head : rootCheck sector102.left 0 65536 x102.left.left = true := by decide +kernel
theorem tiles86B_ok : tiles86B.ok sector86 131072 0 131072 x86.right y86.left = true := by decide +kernel
theorem tiles102ABDAA_ok : tiles102ABDAA.ok sector102 98304 32768 8192 x102.left.right.right.left.left y102.left.left.right.left.left = true := by decide +kernel
theorem x86LRLR_head : rootCheck sector86.left 81920 16384 x86.left.right.left.right = true := by decide +kernel
theorem tiles118AAC_ok : tiles118AAC.ok sector118 32768 32768 32768 x118.left.left.right y118.left.left.right = true := by decide +kernel
theorem x54L_head : rootCheck sector54.left 0 131072 x54.left = true := by decide +kernel
theorem tiles70AAA_ok : tiles70AAA.ok sector70 0 0 32768 x70.left.left.left y70.left.left.left = true := by decide +kernel
theorem x22_head : rootCheck sector22.left 0 262144 x22 = true := by decide +kernel
theorem x22L_head : rootCheck sector22.left 0 131072 x22.left = true := by decide +kernel
theorem tiles70AC_ok : tiles70AC.ok sector70 65536 65536 65536 x70.left.right y70.left.right = true := by decide +kernel
theorem tiles38C_ok : tiles38C.ok sector38 131072 131072 131072 x38.right y38.right = true := by decide +kernel
theorem tiles150AAAACBC_ok : tiles150AAAACBC.ok sector150 14336 8192 2048 x150.left.left.left.left.right.right.right y150.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles134AAABA_ok : tiles134AAABA.ok sector134 16384 0 8192 x134.left.left.left.right.left y134.left.left.left.left.left = true := by decide +kernel
theorem tiles118AAABBB_ok : tiles118AAABBB.ok sector118 16384 12288 4096 x118.left.left.left.right.left.left y118.left.left.left.left.right.right = true := by decide +kernel
theorem tiles102ABAC_ok : tiles102ABAC.ok sector102 81920 0 16384 x102.left.right.left.right y102.left.left.left.left = true := by decide +kernel
theorem y54R_ok : y54.right.ok sub120Knots samples sector54.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
