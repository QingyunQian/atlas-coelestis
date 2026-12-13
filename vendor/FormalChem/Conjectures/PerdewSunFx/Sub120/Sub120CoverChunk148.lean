import Conjectures.PerdewSunFx.Sub120.Sub120CoverData6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem x166LLRRR_ok : x166.left.left.right.right.right.ok sub120Knots samples sector166.left 57344 8192 = true := by decide +kernel
theorem y150LLRLL_ok : y150.left.left.right.left.left.ok sub120Knots samples sector150.right 32768 8192 = true := by decide +kernel
theorem x150LLRLR_ok : x150.left.left.right.left.right.ok sub120Knots samples sector150.left 40960 8192 = true := by decide +kernel
theorem x150LLLLRRLR_ok : x150.left.left.left.left.right.right.left.right.ok sub120Knots samples sector150.left 13312 1024 = true := by decide +kernel
theorem x134LLLRLLL_ok : x134.left.left.left.right.left.left.left.ok sub120Knots samples sector134.left 16384 2048 = true := by decide +kernel
theorem x134LLRRR_ok : x134.left.left.right.right.right.ok sub120Knots samples sector134.left 57344 8192 = true := by decide +kernel
theorem x166LLRLLR_ok : x166.left.left.right.left.left.right.ok sub120Knots samples sector166.left 36864 4096 = true := by decide +kernel
theorem y118LLLLRLR_ok : y118.left.left.left.left.right.left.right.ok sub120Knots samples sector118.right 10240 2048 = true := by decide +kernel
theorem x134LLRLL_ok : x134.left.left.right.left.left.ok sub120Knots samples sector134.left 32768 8192 = true := by decide +kernel
theorem y166LLRLRR_ok : y166.left.left.right.left.right.right.ok sub120Knots samples sector166.right 45056 4096 = true := by decide +kernel
theorem y134LR_ok : y134.left.right.ok sub120Knots samples sector134.right 65536 65536 = true := by decide +kernel
theorem y102LLRLR_ok : y102.left.left.right.left.right.ok sub120Knots samples sector102.right 40960 8192 = true := by decide +kernel
theorem x86LRRLR_ok : x86.left.right.right.left.right.ok sub120Knots samples sector86.left 106496 8192 = true := by decide +kernel
theorem x86LLRLL_ok : x86.left.left.right.left.left.ok sub120Knots samples sector86.left 32768 8192 = true := by decide +kernel
theorem x134LLLRLLR_ok : x134.left.left.left.right.left.left.right.ok sub120Knots samples sector134.left 18432 2048 = true := by decide +kernel
theorem x102LLLRRLR_ok : x102.left.left.left.right.right.left.right.ok sub120Knots samples sector102.left 26624 2048 = true := by decide +kernel
theorem x118LLLRLLL_ok : x118.left.left.left.right.left.left.left.ok sub120Knots samples sector118.left 16384 2048 = true := by decide +kernel
theorem y102LLLLL_ok : y102.left.left.left.left.left.ok sub120Knots samples sector102.right 0 8192 = true := by decide +kernel
theorem tiles166AAAACAA_ok : tiles166AAAACAA.ok sector166 8192 8192 2048 x166.left.left.left.left.right.left.left y166.left.left.left.left.right.left.left = true := by decide +kernel
theorem tiles166AAAACAC_ok : tiles166AAAACAC.ok sector166 10240 10240 2048 x166.left.left.left.left.right.left.right y166.left.left.left.left.right.left.right = true := by decide +kernel
theorem x102LLLRLL_ok : x102.left.left.left.right.left.left.ok sub120Knots samples sector102.left 16384 4096 = true := by decide +kernel
theorem tiles150AACA_ok : tiles150AACA.ok sector150 32768 32768 16384 x150.left.left.right.left y150.left.left.right.left = true := by decide +kernel
theorem tiles134AABBD_ok : tiles134AABBD.ok sector134 40960 24576 8192 x134.left.left.right.left.right y134.left.left.left.right.right = true := by decide +kernel
theorem tiles118ABBCB_ok : tiles118ABBCB.ok sector118 81920 40960 8192 x118.left.right.left.right.left y118.left.left.right.left.right = true := by decide +kernel
theorem tiles150AAAAA_ok : tiles150AAAAA.ok sector150 0 0 8192 x150.left.left.left.left.left y150.left.left.left.left.left = true := by decide +kernel
theorem tiles38B_ok : tiles38B.ok sector38 131072 0 131072 x38.right y38.left = true := by decide +kernel
theorem y166LLRLL_head : rootCheck sector166.right 32768 8192 y166.left.left.right.left.left = true := by decide +kernel
theorem y166LLLLLRR_head : rootCheck sector166.right 6144 2048 y166.left.left.left.left.left.right.right = true := by decide +kernel
theorem y150LLLR_head : rootCheck sector150.right 16384 16384 y150.left.left.left.right = true := by decide +kernel
theorem y134LLLL_head : rootCheck sector134.right 0 16384 y134.left.left.left.left = true := by decide +kernel
theorem x166LLRLR_head : rootCheck sector166.left 40960 8192 x166.left.left.right.left.right = true := by decide +kernel
theorem x166LLLLLR_head : rootCheck sector166.left 4096 4096 x166.left.left.left.left.left.right = true := by decide +kernel
theorem y118LLL_head : rootCheck sector118.right 0 32768 y118.left.left.left = true := by decide +kernel
theorem x150LLR_head : rootCheck sector150.left 32768 32768 x150.left.left.right = true := by decide +kernel
theorem tiles118AABBC_ok : tiles118AABBC.ok sector118 40960 16384 8192 x118.left.left.right.left.right y118.left.left.left.right.left = true := by decide +kernel
theorem x134LLR_head : rootCheck sector134.left 32768 32768 x134.left.left.right = true := by decide +kernel
theorem tiles166AB_ok : tiles166AB.ok sector166 65536 0 65536 x166.left.right y166.left.left = true := by decide +kernel
theorem x118_head : rootCheck sector118.left 0 262144 x118 = true := by decide +kernel
theorem x118L_head : rootCheck sector118.left 0 131072 x118.left = true := by decide +kernel
theorem x118LLLRLL_head : rootCheck sector118.left 16384 4096 x118.left.left.left.right.left.left = true := by decide +kernel
theorem x102LR_head : rootCheck sector102.left 65536 65536 x102.left.right = true := by decide +kernel
theorem x102LLLR_head : rootCheck sector102.left 16384 16384 x102.left.left.left.right = true := by decide +kernel
theorem tiles150AAACC_ok : tiles150AAACC.ok sector150 24576 24576 8192 x150.left.left.left.right.right y150.left.left.left.right.right = true := by decide +kernel
theorem tiles134B_ok : tiles134B.ok sector134 131072 0 131072 x134.right y134.left = true := by decide +kernel
theorem x70LRL_head : rootCheck sector70.left 65536 32768 x70.left.right.left = true := by decide +kernel
theorem tiles134AACBD_ok : tiles134AACBD.ok sector134 57344 40960 8192 x134.left.left.right.right.right y134.left.left.right.left.right = true := by decide +kernel
theorem tiles166AAAAB_ok : tiles166AAAAB.ok sector166 8192 0 8192 x166.left.left.left.left.right y166.left.left.left.left.left = true := by decide +kernel
theorem tiles86AABC_ok : tiles86AABC.ok sector86 49152 0 16384 x86.left.left.right.right y86.left.left.left.left = true := by decide +kernel
theorem tiles166ACB_ok : tiles166ACB.ok sector166 98304 65536 32768 x166.left.right.right y166.left.right.left = true := by decide +kernel
theorem tiles86ABAA_ok : tiles86ABAA.ok sector86 65536 0 16384 x86.left.right.left.left y86.left.left.left.left = true := by decide +kernel
theorem tiles54C_ok : tiles54C.ok sector54 131072 131072 131072 x54.right y54.right = true := by decide +kernel
theorem tiles150ABBBC_ok : tiles150ABBBC.ok sector150 73728 49152 8192 x150.left.right.left.left.right y150.left.left.right.right.left = true := by decide +kernel
theorem tiles134AABC_ok : tiles134AABC.ok sector134 49152 0 16384 x134.left.left.right.right y134.left.left.left.left = true := by decide +kernel
theorem tiles118AABC_ok : tiles118AABC.ok sector118 49152 0 16384 x118.left.left.right.right y118.left.left.left.left = true := by decide +kernel
theorem tiles102ABBCD_ok : tiles102ABBCD.ok sector102 90112 40960 8192 x102.left.right.left.right.right y102.left.left.right.left.right = true := by decide +kernel
theorem tiles102AAABC_ok : tiles102AAABC.ok sector102 24576 0 8192 x102.left.left.left.right.right y102.left.left.left.left.left = true := by decide +kernel
end PerdewSunFx.Sub120
