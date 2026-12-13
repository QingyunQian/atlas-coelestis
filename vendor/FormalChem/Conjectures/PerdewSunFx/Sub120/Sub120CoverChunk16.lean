import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem y150LLRRL_ok : y150.left.left.right.right.left.ok sub120Knots samples sector150.right 49152 8192 = true := by decide +kernel
theorem y134LLLLRLR_ok : y134.left.left.left.left.right.left.right.ok sub120Knots samples sector134.right 10240 2048 = true := by decide +kernel
theorem y166LLLRLLR_ok : y166.left.left.left.right.left.left.right.ok sub120Knots samples sector166.right 18432 2048 = true := by decide +kernel
theorem y134LLRR_ok : y134.left.left.right.right.ok sub120Knots samples sector134.right 49152 16384 = true := by decide +kernel
theorem y70LLLL_ok : y70.left.left.left.left.ok sub120Knots samples sector70.right 0 16384 = true := by decide +kernel
theorem x150LRLLR_ok : x150.left.right.left.left.right.ok sub120Knots samples sector150.left 73728 8192 = true := by decide +kernel
theorem x150LLLRLL_ok : x150.left.left.left.right.left.left.ok sub120Knots samples sector150.left 16384 4096 = true := by decide +kernel
theorem x134LRLLR_ok : x134.left.right.left.left.right.ok sub120Knots samples sector134.left 73728 8192 = true := by decide +kernel
theorem x118LLLRR_ok : x118.left.left.left.right.right.ok sub120Knots samples sector118.left 24576 8192 = true := by decide +kernel
theorem y166LLLLLRRR_ok : y166.left.left.left.left.left.right.right.right.ok sub120Knots samples sector166.right 7168 1024 = true := by decide +kernel
theorem x166LLLLLRRR_ok : x166.left.left.left.left.left.right.right.right.ok sub120Knots samples sector166.left 7168 1024 = true := by decide +kernel
theorem y118LLLLRR_ok : y118.left.left.left.left.right.right.ok sub120Knots samples sector118.right 12288 4096 = true := by decide +kernel
theorem y118LLLLL_ok : y118.left.left.left.left.left.ok sub120Knots samples sector118.right 0 8192 = true := by decide +kernel
theorem x102R_ok : x102.right.ok sub120Knots samples sector102.left 131072 131072 = true := by decide +kernel
theorem x70LRLR_ok : x70.left.right.left.right.ok sub120Knots samples sector70.left 81920 16384 = true := by decide +kernel
theorem x70LLRLL_ok : x70.left.left.right.left.left.ok sub120Knots samples sector70.left 32768 8192 = true := by decide +kernel
theorem x150R_ok : x150.right.ok sub120Knots samples sector150.left 131072 131072 = true := by decide +kernel
theorem x22LR_ok : x22.left.right.ok sub120Knots samples sector22.left 65536 65536 = true := by decide +kernel
theorem tiles166AAAAACC_ok : tiles166AAAAACC.ok sector166 6144 6144 2048 x166.left.left.left.left.left.right.right y166.left.left.left.left.left.right.right = true := by decide +kernel
theorem tiles102AAABD_ok : tiles102AAABD.ok sector102 24576 8192 8192 x102.left.left.left.right.right y102.left.left.left.left.right = true := by decide +kernel
theorem tiles134ABBA_ok : tiles134ABBA.ok sector134 65536 32768 16384 x134.left.right.left.left y134.left.left.right.left = true := by decide +kernel
theorem tiles118AAABBC_ok : tiles118AAABBC.ok sector118 20480 8192 4096 x118.left.left.left.right.left.right y118.left.left.left.left.right.left = true := by decide +kernel
theorem tiles166AACACAB_ok : tiles166AACACAB.ok sector166 43008 40960 2048 x166.left.left.right.left.right.left.right y166.left.left.right.left.right.left.left = true := by decide +kernel
theorem y6_ok : y6.ok sub120Knots samples sector6.right 0 262144 = true := by decide +kernel
theorem tiles102AABB_ok : tiles102AABB.ok sector102 32768 16384 16384 x102.left.left.right.left y102.left.left.left.right = true := by decide +kernel
theorem y166LR_head : rootCheck sector166.right 65536 65536 y166.left.right = true := by decide +kernel
theorem y166LLR_head : rootCheck sector166.right 32768 32768 y166.left.left.right = true := by decide +kernel
theorem y166LLLLRR_head : rootCheck sector166.right 12288 4096 y166.left.left.left.left.right.right = true := by decide +kernel
theorem y150LLR_head : rootCheck sector150.right 32768 32768 y150.left.left.right = true := by decide +kernel
theorem y134LLR_head : rootCheck sector134.right 32768 32768 y134.left.left.right = true := by decide +kernel
theorem x166LL_head : rootCheck sector166.left 0 65536 x166.left.left = true := by decide +kernel
theorem x166LLLLR_head : rootCheck sector166.left 8192 8192 x166.left.left.left.left.right = true := by decide +kernel
theorem y118L_head : rootCheck sector118.right 0 131072 y118.left = true := by decide +kernel
theorem x150L_head : rootCheck sector150.left 0 131072 x150.left = true := by decide +kernel
theorem x150LLLLR_head : rootCheck sector150.left 8192 8192 x150.left.left.left.left.right = true := by decide +kernel
theorem y102LLLR_head : rootCheck sector102.right 16384 16384 y102.left.left.left.right = true := by decide +kernel
theorem x134LLRL_head : rootCheck sector134.left 32768 16384 x134.left.left.right.left = true := by decide +kernel
theorem tiles70AABC_ok : tiles70AABC.ok sector70 49152 0 16384 x70.left.left.right.right y70.left.left.left.left = true := by decide +kernel
theorem x118LLLR_head : rootCheck sector118.left 16384 16384 x118.left.left.left.right = true := by decide +kernel
theorem tiles86AABD_ok : tiles86AABD.ok sector86 49152 16384 16384 x86.left.left.right.right y86.left.left.left.right = true := by decide +kernel
theorem x102LRL_head : rootCheck sector102.left 65536 32768 x102.left.right.left = true := by decide +kernel
theorem x102LLLRRL_head : rootCheck sector102.left 24576 4096 x102.left.left.left.right.right.left = true := by decide +kernel
theorem tiles118AAAC_ok : tiles118AAAC.ok sector118 16384 16384 16384 x118.left.left.left.right y118.left.left.left.right = true := by decide +kernel
theorem tiles118ABBAD_ok : tiles118ABBAD.ok sector118 73728 40960 8192 x118.left.right.left.left.right y118.left.left.right.left.right = true := by decide +kernel
theorem x70LLR_head : rootCheck sector70.left 32768 32768 x70.left.left.right = true := by decide +kernel
theorem x54_head : rootCheck sector54.left 0 262144 x54 = true := by decide +kernel
theorem x54LLR_head : rootCheck sector54.left 32768 32768 x54.left.left.right = true := by decide +kernel
theorem tiles102AAABA_ok : tiles102AAABA.ok sector102 16384 0 8192 x102.left.left.left.right.left y102.left.left.left.left.left = true := by decide +kernel
theorem tiles166AAAAAAB_ok : tiles166AAAAAAB.ok sector166 2048 0 2048 x166.left.left.left.left.left.left.right y166.left.left.left.left.left.left.left = true := by decide +kernel
theorem tiles86AABB_ok : tiles86AABB.ok sector86 32768 16384 16384 x86.left.left.right.left y86.left.left.left.right = true := by decide +kernel
theorem tiles54ABD_ok : tiles54ABD.ok sector54 98304 32768 32768 x54.left.right.right y54.left.left.right = true := by decide +kernel
theorem tiles150ABA_ok : tiles150ABA.ok sector150 65536 0 32768 x150.left.right.left y150.left.left.left = true := by decide +kernel
theorem tiles134AABA_ok : tiles134AABA.ok sector134 32768 0 16384 x134.left.left.right.left y134.left.left.left.left = true := by decide +kernel
theorem tiles118AABA_ok : tiles118AABA.ok sector118 32768 0 16384 x118.left.left.right.left y118.left.left.left.left = true := by decide +kernel
theorem tiles102ABBB_ok : tiles102ABBB.ok sector102 65536 49152 16384 x102.left.right.left.left y102.left.left.right.right = true := by decide +kernel
theorem y70R_ok : y70.right.ok sub120Knots samples sector70.right 131072 131072 = true := by decide +kernel
end PerdewSunFx.Sub120
