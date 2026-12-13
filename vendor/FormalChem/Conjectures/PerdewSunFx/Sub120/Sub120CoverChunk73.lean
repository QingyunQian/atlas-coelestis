import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y166LLLLLRLR_ok : y166.left.left.left.left.left.right.left.right.ok sub120Knots samples sector166.right 5120 1024 = true := by decide +kernel
theorem x166LLLLLRLL_ok : x166.left.left.left.left.left.right.left.left.ok sub120Knots samples sector166.left 4096 1024 = true := by decide +kernel
theorem y150LLLLL_ok : y150.left.left.left.left.left.ok sub120Knots samples sector150.right 0 8192 = true := by decide +kernel
theorem y86LLLLR_ok : y86.left.left.left.left.right.ok sub120Knots samples sector86.right 8192 8192 = true := by decide +kernel
theorem y166LLLLLRRL_ok : y166.left.left.left.left.left.right.right.left.ok sub120Knots samples sector166.right 6144 1024 = true := by decide +kernel
theorem y166LLRLRL_ok : y166.left.left.right.left.right.left.ok sub120Knots samples sector166.right 40960 4096 = true := by decide +kernel
theorem y134LLRLR_ok : y134.left.left.right.left.right.ok sub120Knots samples sector134.right 40960 8192 = true := by decide +kernel
theorem x102LLLRRLL_ok : x102.left.left.left.right.right.left.left.ok sub120Knots samples sector102.left 24576 2048 = true := by decide +kernel
theorem y38_ok : y38.ok sub120Knots samples sector38.right 0 262144 = true := by decide +kernel
theorem x118LRLLL_ok : x118.left.right.left.left.left.ok sub120Knots samples sector118.left 65536 8192 = true := by decide +kernel
theorem x86LLRR_ok : x86.left.left.right.right.ok sub120Knots samples sector86.left 49152 16384 = true := by decide +kernel
theorem x102LLRLL_ok : x102.left.left.right.left.left.ok sub120Knots samples sector102.left 32768 8192 = true := by decide +kernel
theorem x86LRLRL_ok : x86.left.right.left.right.left.ok sub120Knots samples sector86.left 81920 8192 = true := by decide +kernel
theorem x118R_ok : x118.right.ok sub120Knots samples sector118.left 131072 131072 = true := by decide +kernel
theorem x70LLRLR_ok : x70.left.left.right.left.right.ok sub120Knots samples sector70.left 40960 8192 = true := by decide +kernel
theorem x134R_ok : x134.right.ok sub120Knots samples sector134.left 131072 131072 = true := by decide +kernel
theorem y118LR_ok : y118.left.right.ok sub120Knots samples sector118.right 65536 65536 = true := by decide +kernel
theorem x166LRLR_ok : x166.left.right.left.right.ok sub120Knots samples sector166.left 81920 16384 = true := by decide +kernel
theorem tiles166AAACC_ok : tiles166AAACC.ok sector166 24576 24576 8192 x166.left.left.left.right.right y166.left.left.left.right.right = true := by decide +kernel
theorem tiles102AAABB_ok : tiles102AAABB.ok sector102 16384 8192 8192 x102.left.left.left.right.left y102.left.left.left.left.right = true := by decide +kernel
theorem tiles150AAAB_ok : tiles150AAAB.ok sector150 16384 0 16384 x150.left.left.left.right y150.left.left.left.left = true := by decide +kernel
theorem y54LLR_ok : y54.left.left.right.ok sub120Knots samples sector54.right 32768 32768 = true := by decide +kernel
theorem tiles86AAA_ok : tiles86AAA.ok sector86 0 0 32768 x86.left.left.left y86.left.left.left = true := by decide +kernel
theorem tiles118ABBAA_ok : tiles118ABBAA.ok sector118 65536 32768 8192 x118.left.right.left.left.left y118.left.left.right.left.left = true := by decide +kernel
theorem tiles166AACACAA_ok : tiles166AACACAA.ok sector166 40960 40960 2048 x166.left.left.right.left.right.left.left y166.left.left.right.left.right.left.left = true := by decide +kernel
theorem tiles86ABDA_ok : tiles86ABDA.ok sector86 98304 32768 16384 x86.left.right.right.left y86.left.left.right.left = true := by decide +kernel
theorem y166LLRR_head : rootCheck sector166.right 49152 16384 y166.left.left.right.right = true := by decide +kernel
theorem y166LLLLRL_head : rootCheck sector166.right 8192 4096 y166.left.left.left.left.right.left = true := by decide +kernel
theorem y150LLRR_head : rootCheck sector150.right 49152 16384 y150.left.left.right.right = true := by decide +kernel
theorem y134LLRL_head : rootCheck sector134.right 32768 16384 y134.left.left.right.left = true := by decide +kernel
theorem x166LLR_head : rootCheck sector166.left 32768 32768 x166.left.left.right = true := by decide +kernel
theorem x166LLLLRR_head : rootCheck sector166.left 12288 4096 x166.left.left.left.left.right.right = true := by decide +kernel
theorem y118LL_head : rootCheck sector118.right 0 65536 y118.left.left = true := by decide +kernel
theorem x150LR_head : rootCheck sector150.left 65536 65536 x150.left.right = true := by decide +kernel
theorem x150LLLLRR_head : rootCheck sector150.left 12288 4096 x150.left.left.left.left.right.right = true := by decide +kernel
theorem x134_head : rootCheck sector134.left 0 262144 x134 = true := by decide +kernel
theorem x134LLLRLL_head : rootCheck sector134.left 16384 4096 x134.left.left.left.right.left.left = true := by decide +kernel
theorem y86LL_head : rootCheck sector86.right 0 65536 y86.left.left = true := by decide +kernel
theorem x118LRLR_head : rootCheck sector118.left 81920 16384 x118.left.right.left.right = true := by decide +kernel
theorem tiles118AAAA_ok : tiles118AAAA.ok sector118 0 0 16384 x118.left.left.left.left y118.left.left.left.left = true := by decide +kernel
theorem x102LLR_head : rootCheck sector102.left 32768 32768 x102.left.left.right = true := by decide +kernel
theorem y54_head : rootCheck sector54.right 0 262144 y54 = true := by decide +kernel
theorem tiles166AAACB_ok : tiles166AAACB.ok sector166 24576 16384 8192 x166.left.left.left.right.right y166.left.left.left.right.left = true := by decide +kernel
theorem x86LL_head : rootCheck sector86.left 0 65536 x86.left.left = true := by decide +kernel
theorem x70_head : rootCheck sector70.left 0 262144 x70 = true := by decide +kernel
theorem x70LLRL_head : rootCheck sector70.left 32768 16384 x70.left.left.right.left = true := by decide +kernel
theorem tiles102AAAA_ok : tiles102AAAA.ok sector102 0 0 16384 x102.left.left.left.left y102.left.left.left.left = true := by decide +kernel
theorem tiles166AAAAACB_ok : tiles166AAAAACB.ok sector166 6144 4096 2048 x166.left.left.left.left.left.right.right y166.left.left.left.left.left.right.left = true := by decide +kernel
theorem x6_head : rootCheck sector6.left 0 262144 x6 = true := by decide +kernel
theorem tiles86ABDD_ok : tiles86ABDD.ok sector86 114688 49152 16384 x86.left.right.right.right y86.left.left.right.right = true := by decide +kernel
theorem tiles70ABD_ok : tiles70ABD.ok sector70 98304 32768 32768 x70.left.right.right y70.left.left.right = true := by decide +kernel
theorem tiles38AC_ok : tiles38AC.ok sector38 65536 65536 65536 x38.left.right y38.left.right = true := by decide +kernel
theorem tiles134C_ok : tiles134C.ok sector134 131072 131072 131072 x134.right y134.right = true := by decide +kernel
theorem tiles118C_ok : tiles118C.ok sector118 131072 131072 131072 x118.right y118.right = true := by decide +kernel
theorem tiles118AAABA_ok : tiles118AAABA.ok sector118 16384 0 8192 x118.left.left.left.right.left y118.left.left.left.left.left = true := by decide +kernel
theorem tiles102ABABC_ok : tiles102ABABC.ok sector102 73728 16384 8192 x102.left.right.left.left.right y102.left.left.left.right.left = true := by decide +kernel
theorem y54LR_ok : y54.left.right.ok sub120Knots samples sector54.right 65536 65536 = true := by decide +kernel
end PerdewSunFx.Sub120
